module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonicUnit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Bell Polynomial Expansions of Gamma Quotients

Explicit exponential Bell polynomial Taylor expansions, multiple harmonic generating functions,
integer-pole Laurent/Taylor expansions, and central Gamma-ratio expansions for `Complex.Gamma`:

1. `Complex.gammaExpTaylorCoeff`, `Complex.gammaExpInvTaylorCoeff`,
   `Complex.gammaExpTaylorCoeffZero`, `Complex.gammaExpInvTaylorCoeffZero` (`n = 0, 1, 2, 3`).
2. `Complex.iteratedDeriv_gamma_mul_exp`, `Complex.iteratedDeriv_inv_gamma_mul_exp`.
3. `Complex.hasSum_gamma_mul_exp_eulerMascheroni`,
   `Complex.hasSum_inv_gamma_mul_exp_eulerMascheroni`,
   `Complex.hasSum_gamma_add_one_mul_exp`, `Complex.hasSum_inv_gamma_add_one_mul_exp`.
4. `Complex.prod_one_sub_div_natCast_eq_sum_multipleHarmonicUnit`,
   `Complex.hasSum_unsignedHarmonicStar_replicate_one_mul_pow`.
5. `Complex.gammaPoleLaurentCoeff`, `Complex.gammaInvZeroTaylorCoeff`,
   `Complex.hasSum_add_nat_mul_gamma_mul_exp`, `Complex.hasSum_inv_gamma_mul_exp_at_neg_nat`.
6. `Complex.centralGammaTaylorCoeff`, `Complex.centralGammaTaylorCoeff_eq_bellPoly`,
   `Complex.hasSum_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_at`,
   `Complex.hasSum_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow`,
   `Complex.centralGammaPoleCoeff`, `Complex.centralGammaPoleCoeff_zero`,
   `Complex.hasSum_add_nat_mul_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow`.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped Nat

namespace Complex

/-! ### Exponential Bell Taylor Coefficients and Low-Order Evaluations -/

/-- Bell Taylor coefficient `C_n(a) = Γ(a + 1) * Y_n(ψ(a + 1) + γ, ψ^{(1)}(a + 1), ...)`. -/
@[expose] def gammaExpTaylorCoeff (n : ℕ) (a : ℂ) : ℂ :=
  Gamma (a + 1) * Combinatorics.completeBellPoly n
    (fun m ↦ if m = 1 then digamma (a + 1) + Real.eulerMascheroniConstant
      else polygamma (m - 1) (a + 1))

/-- Definitional expansion of `Complex.gammaExpTaylorCoeff`. -/
theorem gammaExpTaylorCoeff_def (n : ℕ) (a : ℂ) :
    gammaExpTaylorCoeff n a = Gamma (a + 1) * Combinatorics.completeBellPoly n
      (fun m ↦ if m = 1 then digamma (a + 1) + Real.eulerMascheroniConstant
        else polygamma (m - 1) (a + 1)) := rfl

/-- At order `n = 0`, `C_0(a) = Γ(a + 1)`. -/
@[simp, grind =] theorem gammaExpTaylorCoeff_zero (a : ℂ) :
    gammaExpTaylorCoeff 0 a = Gamma (a + 1) := by
  simp [gammaExpTaylorCoeff_def, Combinatorics.completeBellPoly_zero]

/-- Bell Taylor coefficient `D_n(a) = Γ(a + 1)⁻¹ * Y_n(-(ψ(a + 1) + γ), -ψ^{(1)}(a + 1), ...)`. -/
@[expose] def gammaExpInvTaylorCoeff (n : ℕ) (a : ℂ) : ℂ :=
  (Gamma (a + 1))⁻¹ * Combinatorics.completeBellPoly n
    (fun m ↦ -(if m = 1 then digamma (a + 1) + Real.eulerMascheroniConstant
      else polygamma (m - 1) (a + 1)))

/-- Definitional expansion of `Complex.gammaExpInvTaylorCoeff`. -/
theorem gammaExpInvTaylorCoeff_def (n : ℕ) (a : ℂ) :
    gammaExpInvTaylorCoeff n a = (Gamma (a + 1))⁻¹ * Combinatorics.completeBellPoly n
      (fun m ↦ -(if m = 1 then digamma (a + 1) + Real.eulerMascheroniConstant
        else polygamma (m - 1) (a + 1))) := rfl

/-- At order `n = 0`, `D_0(a) = Γ(a + 1)⁻¹`. -/
@[simp, grind =] theorem gammaExpInvTaylorCoeff_zero (a : ℂ) :
    gammaExpInvTaylorCoeff 0 a = (Gamma (a + 1))⁻¹ := by
  simp [gammaExpInvTaylorCoeff_def, Combinatorics.completeBellPoly_zero]

/-- Normalized Bell Taylor coefficient `C_n = C_n(0)` of `Γ(s + 1) * exp(γ * s)` at `s = 0`. -/
@[expose] def gammaExpTaylorCoeffZero (n : ℕ) : ℂ := gammaExpTaylorCoeff n 0

/-- Definitional expansion of `Complex.gammaExpTaylorCoeffZero`. -/
theorem gammaExpTaylorCoeffZero_def (n : ℕ) :
    gammaExpTaylorCoeffZero n = gammaExpTaylorCoeff n 0 := rfl

/-- Normalized Bell Taylor coefficient `D_n = D_n(0)` of `(Γ(s + 1) * exp(γ * s))⁻¹` at `s = 0`.
-/
@[expose] def gammaExpInvTaylorCoeffZero (n : ℕ) : ℂ := gammaExpInvTaylorCoeff n 0

/-- Definitional expansion of `Complex.gammaExpInvTaylorCoeffZero`. -/
theorem gammaExpInvTaylorCoeffZero_def (n : ℕ) :
    gammaExpInvTaylorCoeffZero n = gammaExpInvTaylorCoeff n 0 := rfl

private lemma one_add_nat_ne_zero (k : ℕ) : (1 : ℂ) + k ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  norm_num [Complex.add_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma zero_add_one_add_nat_ne_zero (k : ℕ) : (0 : ℂ) + 1 + k ≠ 0 := by
  simpa using one_add_nat_ne_zero k

private lemma polygamma_one_one_eq_zeta : polygamma 1 1 = riemannZeta 2 := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, polygamma_ofReal 1 one_add_nat_ne_zero,
    Real.polygamma_one_one, riemannZeta_two]; norm_num

private lemma polygamma_two_one_eq_zeta : polygamma 2 1 = -2 * riemannZeta 3 := by
  have hreal : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 3) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide))
  have hzeta : HasSum (fun k : ℕ ↦ 1 / (k + 1 : ℂ) ^ 3) (riemannZeta 3) := by
    convert ((Complex.hasSum_ofReal.mpr hreal.hasSum).summable.congr fun k ↦ by
      push_cast; rfl).hasSum using 1
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)]
    exact tsum_congr fun k ↦ by norm_num
  refine (hasSum_polygamma (m := 2) (by decide) one_add_nat_ne_zero).unique
    ((hzeta.mul_left (-2 : ℂ)).congr_fun fun k ↦ ?_)
  rw [show ((Nat.factorial 2 : ℕ) : ℂ) = 2 by norm_num,
    show (-1 : ℂ) ^ (2 + 1) = -1 by norm_num, add_comm (1 : ℂ) (k : ℂ)]; ring

/-- Origin evaluation `C_0 = 1`. -/
@[simp, grind =] theorem gammaExpTaylorCoeffZero_zero : gammaExpTaylorCoeffZero 0 = 1 := by
  simp [gammaExpTaylorCoeffZero_def]

/-- First-order origin evaluation `C_1 = 0`. -/
@[simp, grind =] theorem gammaExpTaylorCoeffZero_one : gammaExpTaylorCoeffZero 1 = 0 := by
  simp [gammaExpTaylorCoeffZero_def, gammaExpTaylorCoeff_def,
    Combinatorics.completeBellPoly_one, digamma_one]

/-- Second-order origin evaluation `C_2 = ζ(2)`. -/
theorem gammaExpTaylorCoeffZero_two : gammaExpTaylorCoeffZero 2 = riemannZeta 2 := by
  simp only [gammaExpTaylorCoeffZero_def, gammaExpTaylorCoeff_def, zero_add,
    Combinatorics.completeBellPoly_two, OfNat.ofNat_ne_one, ↓reduceIte, Nat.add_one_sub_one,
    polygamma_one_one_eq_zeta, digamma_one, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Gamma_one, one_mul]

/-- Third-order origin evaluation `C_3 = -2 * ζ(3)`. -/
theorem gammaExpTaylorCoeffZero_three : gammaExpTaylorCoeffZero 3 = -2 * riemannZeta 3 := by
  simp only [gammaExpTaylorCoeffZero_def, gammaExpTaylorCoeff_def, zero_add,
    Combinatorics.completeBellPoly_three, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceSub,
    polygamma_two_one_eq_zeta, digamma_one, neg_add_cancel, mul_zero, zero_mul, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Gamma_one, one_mul]

/-- Origin evaluation `D_0 = 1`. -/
@[simp, grind =] theorem gammaExpInvTaylorCoeffZero_zero : gammaExpInvTaylorCoeffZero 0 = 1 := by
  simp [gammaExpInvTaylorCoeffZero_def]

/-- First-order origin evaluation `D_1 = 0`. -/
@[simp, grind =] theorem gammaExpInvTaylorCoeffZero_one : gammaExpInvTaylorCoeffZero 1 = 0 := by
  simp [gammaExpInvTaylorCoeffZero_def, gammaExpInvTaylorCoeff_def,
    Combinatorics.completeBellPoly_one, digamma_one]

/-- Second-order origin evaluation `D_2 = -ζ(2)`. -/
theorem gammaExpInvTaylorCoeffZero_two : gammaExpInvTaylorCoeffZero 2 = -riemannZeta 2 := by
  simp only [gammaExpInvTaylorCoeffZero_def, gammaExpInvTaylorCoeff_def, zero_add,
    Combinatorics.completeBellPoly_two, OfNat.ofNat_ne_one, ↓reduceIte, Nat.add_one_sub_one,
    polygamma_one_one_eq_zeta, digamma_one, neg_add_cancel, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Gamma_one, inv_one, one_mul]

/-- Third-order origin evaluation `D_3 = 2 * ζ(3)`. -/
theorem gammaExpInvTaylorCoeffZero_three : gammaExpInvTaylorCoeffZero 3 = 2 * riemannZeta 3 := by
  simp only [gammaExpInvTaylorCoeffZero_def, gammaExpInvTaylorCoeff_def, zero_add,
    Combinatorics.completeBellPoly_three, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceSub,
    polygamma_two_one_eq_zeta, digamma_one, neg_add_cancel, neg_zero, mul_zero, zero_mul,
    add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Gamma_one, inv_one, one_mul,
    neg_mul, neg_neg]

/-! ### Iterated Derivatives via Leibniz's Rule and Complete Bell Recurrence -/

private lemma completeBellPoly_congr {N : ℕ} {x y : ℕ → ℂ}
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ N → x m = y m) :
    Combinatorics.completeBellPoly N x = Combinatorics.completeBellPoly N y := by
  revert h; refine Nat.strong_induction_on N fun n ih h ↦ ?_
  cases n with
  | zero => simp [Combinatorics.completeBellPoly_zero]
  | succ k =>
    rw [Combinatorics.completeBellPoly_succ_eq_sum_choose,
      Combinatorics.completeBellPoly_succ_eq_sum_choose]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [h (j + 1) (by omega) (by omega),
      ih (k - j) (by omega) (fun m hm1 hm2 ↦ h m hm1 (by omega))]

private lemma iteratedDeriv_eq_bellPoly_of_deriv_eq_mul {U : Set ℂ} (hU : IsOpen U)
    {H u : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) (hu : DifferentiableOn ℂ u U)
    (hderiv : ∀ s ∈ U, deriv H s = H s * u s) :
    ∀ (N : ℕ) {s : ℂ}, s ∈ U →
      iteratedDeriv N H s =
        H s * Combinatorics.completeBellPoly N (fun m ↦ iteratedDeriv (m - 1) u s) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs; cases n with
    | zero => simp [Combinatorics.completeBellPoly_zero]
    | succ k =>
      have heq : Set.EqOn (deriv H) (H * u) U := fun w hw ↦ hderiv w hw
      rw [iteratedDeriv_succ', heq.iteratedDeriv_of_isOpen hU k hs, iteratedDeriv_mul
        ((hH.analyticOnNhd hU s hs).contDiffAt.of_le le_top)
        ((hu.analyticOnNhd hU s hs).contDiffAt.of_le le_top), ← Finset.sum_range_reflect
          (fun i ↦ (k.choose i : ℂ) * iteratedDeriv i H s * iteratedDeriv (k - i) u s) (k + 1)]
      have hsum : (∑ j ∈ Finset.range (k + 1), (k.choose (k + 1 - 1 - j) : ℂ) *
            iteratedDeriv (k + 1 - 1 - j) H s * iteratedDeriv (k - (k + 1 - 1 - j)) u s) =
          H s * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * iteratedDeriv ((j + 1) - 1) u s *
            Combinatorics.completeBellPoly (k - j) (fun m ↦ iteratedDeriv (m - 1) u s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega,
          Nat.choose_symm hj_le, ih (k - j) (by omega) hs, Nat.add_sub_cancel]; ring
      rw [hsum, Combinatorics.completeBellPoly_succ_eq_sum_choose]

private lemma isOpen_add_const_not_neg_nat (c : ℂ) :
    IsOpen {s : ℂ | ∀ k : ℕ, s + c + k ≠ 0} :=
  isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)

private lemma hasDerivAt_gamma_add_const (c : ℂ) {s : ℂ} (hs : ∀ k : ℕ, s + c + k ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Gamma (w + c)) (Gamma (s + c) * digamma (s + c)) s := by
  have hs' : ∀ k : ℕ, s + c ≠ -(k : ℂ) := fun k hk ↦ hs k (by linear_combination hk)
  have hcomp : HasDerivAt (fun w : ℂ ↦ Gamma (w + c)) (deriv Gamma (s + c)) s := by
    simpa [Function.comp_def] using
      (differentiableAt_Gamma (s + c) hs').hasDerivAt.comp s ((hasDerivAt_id' s).add_const c)
  rwa [show deriv Gamma (s + c) = Gamma (s + c) * digamma (s + c) from by
    rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero hs')]] at hcomp

private lemma iteratedDeriv_digamma_add_const (m : ℕ) (c : ℂ) {s : ℂ}
    (hs : ∀ k : ℕ, s + c + k ≠ 0) :
    iteratedDeriv m (fun w : ℂ ↦ digamma (w + c)) s = polygamma m (s + c) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hev : (fun w : ℂ ↦ iteratedDeriv m (fun z : ℂ ↦ digamma (z + c)) w) =ᶠ[𝓝 s]
        fun w : ℂ ↦ polygamma m (w + c) := by
      filter_upwards [(isOpen_add_const_not_neg_nat c).mem_nhds hs] with w hw; exact ih hw
    have hcomp : HasDerivAt (fun w : ℂ ↦ polygamma m (w + c)) (deriv (polygamma m) (s + c)) s := by
      simpa [Function.comp_def] using
        (differentiableAt_polygamma m hs).hasDerivAt.comp s ((hasDerivAt_id' s).add_const c)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, ← polygamma_succ]

private lemma contDiffAt_digamma_add_const (k : ℕ) (c : ℂ) {s : ℂ}
    (hs : ∀ l : ℕ, s + c + l ≠ 0) : ContDiffAt ℂ k (fun w : ℂ ↦ digamma (w + c)) s := by
  rw [show (fun w : ℂ ↦ digamma (w + c)) = fun w : ℂ ↦ polygamma 0 (w + c) from by ext; simp]
  exact (((analyticAt_polygamma 0 hs).comp_of_eq
    ((analyticAt_id (z := s)).add analyticAt_const) (by simp)).contDiffAt).of_le le_top

private lemma iteratedDeriv_digamma_add_const_add (m : ℕ) (c d : ℂ) {s : ℂ}
    (hs : ∀ k : ℕ, s + c + k ≠ 0) :
    iteratedDeriv m (fun w : ℂ ↦ digamma (w + c) + d) s =
      if m + 1 = 1 then digamma (s + c) + d else polygamma m (s + c) := by
  cases m with
  | zero => simp
  | succ m =>
    have hev : deriv (fun w : ℂ ↦ digamma (w + c) + d) =ᶠ[𝓝 s]
        deriv (fun w : ℂ ↦ digamma (w + c)) :=
      Eventually.of_forall fun w ↦ deriv_add_const (f := fun z ↦ digamma (z + c)) d
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ← iteratedDeriv_succ',
      iteratedDeriv_digamma_add_const (m + 1) c hs]; simp

private lemma iteratedDeriv_bell_of_hasDerivAt {H u : ℂ → ℂ}
    (hH : ∀ s : ℂ, (∀ k : ℕ, s + 1 + k ≠ 0) → HasDerivAt H (H s * u s) s)
    (hu : DifferentiableOn ℂ u {s : ℂ | ∀ k : ℕ, s + 1 + k ≠ 0})
    (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0) :
    iteratedDeriv n H a =
      H a * Combinatorics.completeBellPoly n (fun m ↦ iteratedDeriv (m - 1) u a) :=
  iteratedDeriv_eq_bellPoly_of_deriv_eq_mul (isOpen_add_const_not_neg_nat 1)
    (fun s hs ↦ (hH s hs).differentiableAt.differentiableWithinAt) hu
    (fun s hs ↦ (hH s hs).deriv) n ha

/-- For `a : ℂ` avoiding negative integers (`∀ k : ℕ, a + 1 + k ≠ 0`), the `n`-th derivative of
`s ↦ Γ(s + 1) * exp(γ * (s - a))` at `s = a` equals `Complex.gammaExpTaylorCoeff n a`. -/
theorem iteratedDeriv_gamma_mul_exp (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0) :
    iteratedDeriv n
        (fun s : ℂ ↦ Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a))) a =
      gammaExpTaylorCoeff n a := by
  let H : ℂ → ℂ := fun s ↦ Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a))
  let u : ℂ → ℂ := fun s ↦ digamma (s + 1) + Real.eulerMascheroniConstant
  have hbell := iteratedDeriv_bell_of_hasDerivAt (H := H) (u := u)
    (fun s hs ↦ ((hasDerivAt_gamma_add_const 1 hs).mul
      ((((hasDerivAt_id' s).sub_const a).const_mul
        (Real.eulerMascheroniConstant : ℂ)).cexp)).congr_deriv (by dsimp only [H, u]; ring))
    (fun s hs ↦ ((contDiffAt_digamma_add_const 1 1 hs).differentiableAt
      one_ne_zero |>.add_const _).differentiableWithinAt) n ha
  rw [hbell, show H a = Gamma (a + 1) by simp [H], gammaExpTaylorCoeff_def]
  congr 1; refine completeBellPoly_congr fun m hm1 _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  exact iteratedDeriv_digamma_add_const_add k 1 (Real.eulerMascheroniConstant : ℂ) ha

/-- For `a : ℂ` avoiding negative integers (`∀ k : ℕ, a + 1 + k ≠ 0`), the `n`-th derivative of
`s ↦ (Γ(s + 1) * exp(γ * (s - a)))⁻¹` at `s = a` equals `Complex.gammaExpInvTaylorCoeff n a`. -/
theorem iteratedDeriv_inv_gamma_mul_exp (n : ℕ) {a : ℂ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0) :
    iteratedDeriv n
        (fun s : ℂ ↦ (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a)))⁻¹) a =
      gammaExpInvTaylorCoeff n a := by
  let H : ℂ → ℂ := fun s ↦ (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a)))⁻¹
  let u : ℂ → ℂ := -(fun s ↦ digamma (s + 1) + Real.eulerMascheroniConstant)
  have hbell := iteratedDeriv_bell_of_hasDerivAt (H := H) (u := u)
    (fun s hs ↦ by
      have hs' : ∀ k : ℕ, s + 1 ≠ -(k : ℂ) := fun k hk ↦ hs k (by linear_combination hk)
      have hne : Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a)) ≠ 0 :=
        mul_ne_zero (Gamma_ne_zero hs') (Complex.exp_ne_zero _)
      have hprod : HasDerivAt
          (fun w : ℂ ↦ Gamma (w + 1) * exp (Real.eulerMascheroniConstant * (w - a)))
          (Gamma (s + 1) * digamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a)) +
            Gamma (s + 1) * (exp (Real.eulerMascheroniConstant * (s - a)) *
              (Real.eulerMascheroniConstant * 1))) s :=
        (hasDerivAt_gamma_add_const 1 hs).mul
          ((((hasDerivAt_id' s).sub_const a).const_mul (Real.eulerMascheroniConstant : ℂ)).cexp)
      refine (hprod.inv hne).congr_deriv ?_; dsimp only [H, u, Pi.neg_apply]; field_simp [hne])
    (fun s hs ↦ ((contDiffAt_digamma_add_const 1 1 hs).differentiableAt
      one_ne_zero |>.add_const _).neg.differentiableWithinAt) n ha
  rw [hbell, show H a = (Gamma (a + 1))⁻¹ by simp [H], gammaExpInvTaylorCoeff_def]
  congr 1; refine completeBellPoly_congr fun m hm1 _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  dsimp only [u]
  rw [Nat.add_sub_cancel, iteratedDeriv_neg k
      (fun w : ℂ ↦ digamma (w + 1) + (Real.eulerMascheroniConstant : ℂ)) a,
    iteratedDeriv_digamma_add_const_add k 1 (Real.eulerMascheroniConstant : ℂ) ha]

/-! ### Taylor Expansions of `Γ(s + 1) * exp(γ * (s - a))` and its Reciprocal -/

private lemma add_one_add_nat_ne_zero_of_ball {a : ℂ} {r : ℝ}
    (hr : ∀ k : ℕ, r ≤ ‖a + 1 + k‖) {s : ℂ} (hs : s ∈ Metric.ball a r) (k : ℕ) :
    s + 1 + k ≠ 0 := fun h0 ↦ by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  linarith [hr k, show ‖a + 1 + k‖ = ‖s - a‖ by
    rw [show a + 1 + (k : ℂ) = -(s - a) by linear_combination h0, norm_neg]]

/-- Taylor series of `s ↦ Γ(s + 1) * exp(γ * (s - a))` around `a` on `‖s - a‖ < r` whenever
`∀ k : ℕ, a + 1 + k ≠ 0` and `∀ k : ℕ, r ≤ ‖a + 1 + k‖`. -/
theorem hasSum_gamma_mul_exp_eulerMascheroni {a : ℂ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0)
    {r : ℝ} (hr : ∀ k : ℕ, r ≤ ‖a + 1 + k‖) {s : ℂ} (hs : ‖s - a‖ < r) :
    HasSum (fun n : ℕ ↦ gammaExpTaylorCoeff n a / (n ! : ℂ) * (s - a) ^ n)
      (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a))) := by
  have hf : DifferentiableOn ℂ
      (fun w : ℂ ↦ Gamma (w + 1) * exp (Real.eulerMascheroniConstant * (w - a)))
      (Metric.ball a r) := fun w hw ↦
    ((hasDerivAt_gamma_add_const 1 (add_one_add_nat_ne_zero_of_ball hr hw)).mul
      ((((hasDerivAt_id' w).sub_const a).const_mul
        (Real.eulerMascheroniConstant : ℂ)).cexp)).differentiableAt.differentiableWithinAt
  refine (Complex.hasSum_taylorSeries_on_ball hf (by rwa [Metric.mem_ball, dist_eq_norm])).congr_fun
    fun n ↦ ?_
  rw [iteratedDeriv_gamma_mul_exp n ha]; simp only [smul_eq_mul, div_eq_mul_inv]; ring

private lemma hasSum_inv_gamma_mul_exp_eulerMascheroni_entire {a : ℂ}
    (ha : ∀ k : ℕ, a + 1 + k ≠ 0) (s : ℂ) :
    HasSum (fun n : ℕ ↦ gammaExpInvTaylorCoeff n a / (n ! : ℂ) * (s - a) ^ n)
      (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a)))⁻¹ := by
  let g : ℂ → ℂ := fun w ↦ (Gamma (w + 1))⁻¹ * exp (-Real.eulerMascheroniConstant * (w - a))
  have hg_eq : ∀ w : ℂ, (Gamma (w + 1) * exp (Real.eulerMascheroniConstant * (w - a)))⁻¹ = g w :=
    fun w ↦ by dsimp only [g]; rw [mul_inv, ← Complex.exp_neg]; ring_nf
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).mul
      (((differentiable_id.sub_const a).const_mul (-Real.eulerMascheroniConstant : ℂ)).cexp)
  have htaylor := Complex.hasSum_taylorSeries_of_entire hg_diff a s
  rw [← hg_eq s] at htaylor
  refine htaylor.congr_fun fun n ↦ ?_
  rw [show g = fun w : ℂ ↦ (Gamma (w + 1) * exp (Real.eulerMascheroniConstant * (w - a)))⁻¹
    from funext fun w ↦ (hg_eq w).symm, iteratedDeriv_inv_gamma_mul_exp n ha]
  simp only [smul_eq_mul, div_eq_mul_inv]; ring

/-- Entire Taylor series of `s ↦ (Γ(s + 1) * exp(γ * (s - a)))⁻¹` around `a` whenever
`∀ k : ℕ, a + 1 + k ≠ 0`. -/
theorem hasSum_inv_gamma_mul_exp_eulerMascheroni {a : ℂ} (ha : ∀ k : ℕ, a + 1 + k ≠ 0) (s : ℂ) :
    HasSum (fun n : ℕ ↦ gammaExpInvTaylorCoeff n a / (n ! : ℂ) * (s - a) ^ n)
      (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * (s - a)))⁻¹ :=
  hasSum_inv_gamma_mul_exp_eulerMascheroni_entire ha s

private lemma one_le_norm_zero_add_one_add_nat (k : ℕ) : (1 : ℝ) ≤ ‖(0 : ℂ) + 1 + k‖ := by
  rw [show (0 : ℂ) + 1 + k = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  exact_mod_cast Nat.succ_pos k

/-- Unit-disc Taylor expansion `Γ(s + 1) * exp(γ * s) = ∑_{n=0}^∞ (C_n / n!) * s ^ n` (`‖s‖ < 1`).
-/
theorem hasSum_gamma_add_one_mul_exp {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun n : ℕ ↦ gammaExpTaylorCoeffZero n / (n ! : ℂ) * s ^ n)
      (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * s)) := by
  simpa [gammaExpTaylorCoeffZero_def] using hasSum_gamma_mul_exp_eulerMascheroni
    zero_add_one_add_nat_ne_zero one_le_norm_zero_add_one_add_nat (by simpa using hs)

/-- Entire Taylor expansion `(Γ(s + 1) * exp(γ * s))⁻¹ = ∑_{n=0}^∞ (D_n / n!) * s ^ n`. -/
theorem hasSum_inv_gamma_add_one_mul_exp (s : ℂ) :
    HasSum (fun n : ℕ ↦ gammaExpInvTaylorCoeffZero n / (n ! : ℂ) * s ^ n)
      (Gamma (s + 1) * exp (Real.eulerMascheroniConstant * s))⁻¹ := by
  simpa [gammaExpInvTaylorCoeffZero_def] using
    hasSum_inv_gamma_mul_exp_eulerMascheroni zero_add_one_add_nat_ne_zero s

/-! ### Unit-Weight Multiple Harmonic Sums and Generating Identities -/

private lemma unsignedHarmonicStar_replicate_one_succ_rec (n k : ℕ) :
    MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate k 1) =
      ∑ j ∈ Finset.range (k + 1),
        (1 / ((n : ℝ) + 1) ^ (k - j)) *
          MultipleZeta.unsignedHarmonicStar n (List.replicate j 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, MultipleZeta.unsignedHarmonicStar_cons (Nat.succ_pos n),
      Nat.succ_sub_one, show ((n.succ : ℕ) : ℝ) = (n : ℝ) + 1 from Nat.cast_succ n, ih,
      Finset.mul_sum, Finset.sum_range_succ _ (k + 1), Nat.sub_self, pow_zero, div_one, one_mul,
      ← List.replicate_succ, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']; field_simp; ring

/-- Finite product polynomial identity:
`∏_{m=1}^n (1 - w / m) = ∑_{k=0}^n (-1)^k * ζ_n({1}_k) * w^k`. -/
theorem prod_one_sub_div_natCast_eq_sum_multipleHarmonicUnit (n : ℕ) (w : ℂ) :
    ∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (MultipleZeta.multipleHarmonicUnit n k : ℂ) * w ^ k := by
  induction n with
  | zero => simp [MultipleZeta.multipleHarmonicUnit_zero_right]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (MultipleZeta.multipleHarmonicUnit n k : ℂ) * w ^ k) *
          (1 - w / ((n + 1 : ℕ) : ℂ)) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (MultipleZeta.multipleHarmonicUnit n k : ℂ) * w ^ k) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) *
              ((MultipleZeta.multipleHarmonicUnit n k : ℂ) / ((n + 1 : ℕ) : ℂ)) * w ^ (k + 1) := by
      rw [mul_sub, mul_one, sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, pow_succ]; ring
    rw [hsplit, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ n,
      Finset.sum_range_succ _ n]
    simp only [pow_zero, mul_one, MultipleZeta.multipleHarmonicUnit_zero_right,
      Complex.ofReal_one]
    have htop : MultipleZeta.multipleHarmonicUnit n (n + 1) = 0 :=
      MultipleZeta.multipleHarmonicUnit_eq_zero_of_lt (Nat.lt_succ_self n)
    have hlast :
        (-1 : ℂ) ^ (n + 1) * (MultipleZeta.multipleHarmonicUnit (n + 1) (n + 1) : ℂ) *
            w ^ (n + 1) =
          (-1 : ℂ) ^ (n + 1) *
            ((MultipleZeta.multipleHarmonicUnit n n : ℂ) / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1) := by
      rw [MultipleZeta.multipleHarmonicUnit_succ_succ, htop, zero_add]
      push_cast; rfl
    rw [Finset.sum_range_succ _ n, hlast]
    have hmid :
        ∑ k ∈ Finset.range n,
            (-1 : ℂ) ^ (k + 1) * (MultipleZeta.multipleHarmonicUnit n (k + 1) : ℂ) * w ^ (k + 1) +
          ∑ k ∈ Finset.range n,
            (-1 : ℂ) ^ (k + 1) *
              ((MultipleZeta.multipleHarmonicUnit n k : ℂ) / ((n + 1 : ℕ) : ℂ)) * w ^ (k + 1) =
          ∑ k ∈ Finset.range n,
            (-1 : ℂ) ^ (k + 1) * (MultipleZeta.multipleHarmonicUnit (n + 1) (k + 1) : ℂ) *
              w ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MultipleZeta.multipleHarmonicUnit_succ_succ]; push_cast; ring
    rw [← hmid]; ring

private lemma summable_and_hasSum_unsignedHarmonicStar_replicate_one (n : ℕ) {w : ℂ}
    (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ ↦
        ‖(MultipleZeta.unsignedHarmonicStar n (List.replicate k 1) : ℂ) * w ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (MultipleZeta.unsignedHarmonicStar n (List.replicate k 1) : ℂ) * w ^ k)
        (∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))⁻¹) := by
  induction n with
  | zero =>
    have hsum : HasSum
        (fun k : ℕ ↦ (MultipleZeta.unsignedHarmonicStar 0 (List.replicate k 1) : ℂ) * w ^ k)
        (∏ m ∈ Finset.Icc (1 : ℕ) 0, (1 - w / (m : ℂ))⁻¹) := by
      rw [show Finset.Icc (1 : ℕ) 0 = ∅ from rfl, Finset.prod_empty]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun k ↦ ?_
      cases k with
      | zero => simp
      | succ k =>
        rw [List.replicate_succ, MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil
          (List.cons_ne_nil _ _), Complex.ofReal_zero, zero_mul]
        by_cases h : (0 : ℕ) = k + 1
        · exact absurd h (Nat.succ_ne_zero k).symm
        · simp
    exact ⟨hsum.summable.norm, hsum⟩
  | succ n ih =>
    have hnorm_div : ‖w / ((n + 1 : ℕ) : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_lt_one (by positivity)).mpr (hw.trans_le (by exact_mod_cast Nat.succ_pos n))
    have hg_norm : Summable (fun j : ℕ ↦ ‖(w / ((n + 1 : ℕ) : ℂ)) ^ j‖) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hnorm_div).congr fun j ↦ (norm_pow _ j).symm
    have hmul_eq : ∀ k : ℕ,
        (MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate k 1) : ℂ) * w ^ k =
          ∑ j ∈ Finset.range (k + 1), (w / ((n + 1 : ℕ) : ℂ)) ^ j *
            ((MultipleZeta.unsignedHarmonicStar n (List.replicate (k - j) 1) : ℂ) *
              w ^ (k - j)) := fun k ↦ by
      rw [← Finset.sum_range_reflect (fun j ↦ (w / ((n + 1 : ℕ) : ℂ)) ^ j *
          ((MultipleZeta.unsignedHarmonicStar n (List.replicate (k - j) 1) : ℂ) * w ^ (k - j)))
        (k + 1), unsignedHarmonicStar_replicate_one_succ_rec, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_w : w ^ (k - j) * w ^ j = w ^ k := by rw [← pow_add, Nat.sub_add_cancel hj_le]
      rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, div_pow,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, ← hpow_w]
      push_cast; rw [div_eq_mul_inv]; ring
    refine ⟨(summable_norm_sum_mul_range_of_summable_norm hg_norm ih.1).congr fun k ↦ by
      rw [hmul_eq k], ?_⟩
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hg_norm ih.1
    rw [(hasSum_geometric_of_norm_lt_one hnorm_div).tsum_eq, ih.2.tsum_eq,
      mul_comm _ (∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))⁻¹),
      ← Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)
        (fun m : ℕ ↦ (1 - w / (m : ℂ))⁻¹)] at hcauchy
    refine hcauchy.congr_fun fun k ↦ ?_; rw [hmul_eq k]

/-- Unit-disc generating series for unit-weight multiple harmonic star sums:
`∏_{m=1}^n (1 - w / m)⁻¹ = ∑_{k=0}^∞ ζ_n^⋆({1}_k) * w^k` for `‖w‖ < 1`. -/
theorem hasSum_unsignedHarmonicStar_replicate_one_mul_pow (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum
      (fun k : ℕ ↦ (MultipleZeta.unsignedHarmonicStar n (List.replicate k 1) : ℂ) * w ^ k)
      (∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))⁻¹) :=
  (summable_and_hasSum_unsignedHarmonicStar_replicate_one n hw).2

/-! ### Laurent and Taylor Expansions Around Nonpositive Integers `-n` -/

/-- Laurent coefficient `A_k(n) = ∑_{k_1 + k_2 = k} ζ_n^⋆({1}_{k_1}) * C_{k_2} / k_2!` around `-n`.
-/
@[expose] def gammaPoleLaurentCoeff (n k : ℕ) : ℂ :=
  ∑ x ∈ Finset.antidiagonal k,
    (MultipleZeta.unsignedHarmonicStar n (List.replicate x.1 1) : ℂ) *
      (gammaExpTaylorCoeffZero x.2 / (x.2 ! : ℂ))

/-- Definitional expansion of `Complex.gammaPoleLaurentCoeff`. -/
theorem gammaPoleLaurentCoeff_def (n k : ℕ) :
    gammaPoleLaurentCoeff n k =
      ∑ x ∈ Finset.antidiagonal k,
        (MultipleZeta.unsignedHarmonicStar n (List.replicate x.1 1) : ℂ) *
          (gammaExpTaylorCoeffZero x.2 / (x.2 ! : ℂ)) := rfl

/-- At order `k = 0`, `A_0(n) = 1`. -/
@[simp, grind =] theorem gammaPoleLaurentCoeff_zero (n : ℕ) : gammaPoleLaurentCoeff n 0 = 1 := by
  simp [gammaPoleLaurentCoeff_def]

/-- Taylor coefficient `B_k(n) = ∑_{k_1 + k_2 = k} (-1)^{k_1} * ζ_n({1}_{k_1}) * D_{k_2} / k_2!`.
-/
@[expose] def gammaInvZeroTaylorCoeff (n k : ℕ) : ℂ :=
  ∑ x ∈ Finset.antidiagonal k,
    (-1 : ℂ) ^ x.1 * (MultipleZeta.multipleHarmonicUnit n x.1 : ℂ) *
      (gammaExpInvTaylorCoeffZero x.2 / (x.2 ! : ℂ))

/-- Definitional expansion of `Complex.gammaInvZeroTaylorCoeff`. -/
theorem gammaInvZeroTaylorCoeff_def (n k : ℕ) :
    gammaInvZeroTaylorCoeff n k =
      ∑ x ∈ Finset.antidiagonal k,
        (-1 : ℂ) ^ x.1 * (MultipleZeta.multipleHarmonicUnit n x.1 : ℂ) *
          (gammaExpInvTaylorCoeffZero x.2 / (x.2 ! : ℂ)) := rfl

/-- At order `k = 0`, `B_0(n) = 1`. -/
@[simp, grind =]
theorem gammaInvZeroTaylorCoeff_zero (n : ℕ) : gammaInvZeroTaylorCoeff n 0 = 1 := by
  simp [gammaInvZeroTaylorCoeff_def, MultipleZeta.multipleHarmonicUnit_zero_right]

private lemma summable_norm_pow_series_of_ball {a s : ℂ} {r : ℝ} {u : ℕ → ℂ}
    (hu : ∀ w : ℂ, ‖w - a‖ < r → HasSum (fun n : ℕ ↦ u n * (w - a) ^ n)
      (∑' n : ℕ, u n * (w - a) ^ n))
    (hs : ‖s - a‖ < r) : Summable (fun n : ℕ ↦ ‖u n * (s - a) ^ n‖) := by
  obtain ⟨t, hst, htr⟩ := exists_between hs
  have ht_pos : 0 < t := lt_of_le_of_lt (norm_nonneg _) hst
  let w₀ : ℂ := a + (t : ℂ)
  have hw₀ : ‖w₀ - a‖ < r := by
    simpa [w₀, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using htr
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by
    simpa using (hu w₀ hw₀).summable.tendsto_atTop_zero.norm :
      Tendsto (fun n : ℕ ↦ ‖u n * (w₀ - a) ^ n‖) atTop (𝓝 0)) 1 one_pos
  refine (summable_geometric_of_lt_one (by positivity)
    ((div_lt_one ht_pos).mpr hst)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle1 : ‖u n‖ * t ^ n ≤ 1 := by
    have h := (hN n hn).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      show ‖w₀ - a‖ = t by simp [w₀, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]] at h
    exact h
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, show ‖u n‖ * ‖s - a‖ ^ n =
    (‖u n‖ * t ^ n) * (‖s - a‖ / t) ^ n from by
      rw [div_pow]; have ht_pow : t ^ n ≠ 0 := pow_ne_zero n ht_pos.ne'; field_simp [ht_pow]]
  exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)

private lemma hasSum_cauchyProduct_pow {a s : ℂ} {r : ℝ} {u v : ℕ → ℂ} {f g : ℂ → ℂ}
    (hf : ∀ w : ℂ, ‖w - a‖ < r → HasSum (fun n : ℕ ↦ u n * (w - a) ^ n) (f w))
    (hg : ∀ w : ℂ, ‖w - a‖ < r → HasSum (fun n : ℕ ↦ v n * (w - a) ^ n) (g w))
    (hs : ‖s - a‖ < r) :
    HasSum (fun m : ℕ ↦ (∑ x ∈ Finset.antidiagonal m, u x.1 * v x.2) * (s - a) ^ m)
      (f s * g s) := by
  have hc := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_pow_series_of_ball (fun w hw ↦ by rw [(hf w hw).tsum_eq]; exact hf w hw) hs)
    (summable_norm_pow_series_of_ball (fun w hw ↦ by rw [(hg w hw).tsum_eq]; exact hg w hw) hs)
  rw [(hf s hs).tsum_eq, (hg s hs).tsum_eq] at hc
  refine hc.congr_fun fun m ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ u i * v j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : (s - a) ^ k * (s - a) ^ (m - k) = (s - a) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [← hpow]; ring

private lemma ne_natCast_of_mem_Icc_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) {n m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) : w ≠ (m : ℂ) := fun heq ↦ by
  linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (Finset.mem_Icc.mp hm).1,
    show ‖w‖ = (m : ℝ) by rw [heq, Complex.norm_natCast]]

private lemma gamma_add_one_eq_neg_one_pow_mul_factorial_mul_prod (n : ℕ) {w : ℂ}
    (hw0 : w ≠ 0) (hwm : ∀ m ∈ Finset.Icc 1 n, w ≠ (m : ℂ)) :
    Gamma (w + 1) =
      (-1 : ℂ) ^ n * (n ! : ℂ) * w * (∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))) * Gamma (w - n) := by
  induction n with
  | zero => simp [Gamma_add_one w hw0]
  | succ n ih =>
    have hwn1 : w - ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
      hwm (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by linear_combination h0)
    have hstep : Gamma (w - (n : ℂ)) =
        -((n + 1 : ℕ) : ℂ) * (1 - w / ((n + 1 : ℕ) : ℂ)) * Gamma (w - ((n + 1 : ℕ) : ℂ)) := by
      rw [show w - (n : ℂ) = (w - ((n + 1 : ℕ) : ℂ)) + 1 by push_cast; ring, Gamma_add_one _ hwn1]
      field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
      ring
    rw [ih (fun m hm ↦ hwm m (Finset.Icc_subset_Icc_right (Nat.le_succ n) hm)), hstep,
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.factorial_succ]
    push_cast; ring

private lemma prod_one_sub_div_natCast_ne_zero_of_norm_lt_one (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]; intro m hm h0
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  exact ne_natCast_of_mem_Icc_of_norm_lt_one hw hm
    (by field_simp [hm_ne] at h0; linear_combination -h0)

private lemma gamma_sub_nat_eq_and_ne_zero (n : ℕ) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    Gamma (w - (n : ℂ)) =
        (-1 : ℂ) ^ n / (n ! : ℂ) * w⁻¹ *
          (∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))⁻¹) * Gamma (w + 1) ∧
      Gamma (w + 1) ≠ 0 := by
  have hΓ := gamma_add_one_eq_neg_one_pow_mul_factorial_mul_prod n hw0
    (fun m hm ↦ ne_natCast_of_mem_Icc_of_norm_lt_one hw1 hm)
  have hprod_ne := prod_one_sub_div_natCast_ne_zero_of_norm_lt_one n hw1
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hneg_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hΓ_sub_ne : Gamma (w - (n : ℂ)) ≠ 0 := Gamma_ne_zero fun k hwk ↦ by
    have hw_int : w = (((n : ℤ) - (k : ℤ) : ℤ) : ℂ) := by push_cast; linear_combination hwk
    have hnk0 : (n : ℤ) - (k : ℤ) ≠ 0 := fun h0 ↦ hw0 (by rw [hw_int, h0, Int.cast_zero])
    linarith [show (1 : ℝ) ≤ ‖w‖ by
      rw [hw_int, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hnk0]
  refine ⟨?_, by rw [hΓ]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    hneg_ne hfac_ne) hw0) hprod_ne) hΓ_sub_ne⟩
  rw [hΓ, Finset.prod_inv_distrib]; field_simp [hprod_ne, hfac_ne, hneg_ne, hw0]
  rw [show ((-1 : ℂ) ^ n) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]

private lemma hasSum_add_nat_mul_gamma_mul_exp_aux (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ n / (n ! : ℂ) * gammaPoleLaurentCoeff n k * w ^ k)
      ((-1 : ℂ) ^ n / (n ! : ℂ) *
        ((Gamma (w + 1) * exp (Real.eulerMascheroniConstant * w)) *
          ∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))⁻¹)) := by
  have hc := hasSum_cauchyProduct_pow (a := (0 : ℂ)) (r := 1)
    (u := fun k ↦ (MultipleZeta.unsignedHarmonicStar n (List.replicate k 1) : ℂ))
    (v := fun k ↦ gammaExpTaylorCoeffZero k / (k ! : ℂ))
    (f := fun z ↦ ∏ m ∈ Finset.Icc 1 n, (1 - z / (m : ℂ))⁻¹)
    (g := fun z ↦ Gamma (z + 1) * exp (Real.eulerMascheroniConstant * z))
    (fun z hz ↦ by
      simpa only [sub_zero] using
        hasSum_unsignedHarmonicStar_replicate_one_mul_pow n (by simpa using hz))
    (fun z hz ↦ by simpa using hasSum_gamma_add_one_mul_exp (by simpa using hz))
    (by simpa using hw)
  convert hc.mul_left ((-1 : ℂ) ^ n / (n ! : ℂ)) using 1
  · ext k; simp only [sub_zero, gammaPoleLaurentCoeff_def]; ring
  · ring

/-- Laurent expansion `(s + n) * Γ(s) * exp(γ * (s + n)) = ((-1)^n / n!) * ∑ A_k(n) (s + n)^k`
on `0 < ‖s + n‖ < 1`. -/
theorem hasSum_add_nat_mul_gamma_mul_exp (n : ℕ) {s : ℂ} (hs0 : s + n ≠ 0) (hs1 : ‖s + n‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ n / (n ! : ℂ) * gammaPoleLaurentCoeff n k * (s + n) ^ k)
      ((s + n) * Gamma s * exp (Real.eulerMascheroniConstant * (s + n))) := by
  set w : ℂ := s + n
  convert hasSum_add_nat_mul_gamma_mul_exp_aux n hs1 using 1
  obtain ⟨hΓ_sub, _⟩ := gamma_sub_nat_eq_and_ne_zero n hs0 hs1
  rw [← show w - (n : ℂ) = s by simp [w], hΓ_sub]; field_simp [hs0]

/-- Taylor expansion `(Γ(s) * exp(γ * (s + n)))⁻¹ = (-1)^n * n! * ∑ B_k(n) (s + n)^{k + 1}` on
`‖s + n‖ < 1`. -/
theorem hasSum_inv_gamma_mul_exp_at_neg_nat (n : ℕ) {s : ℂ} (hs : ‖s + n‖ < 1) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℂ) ^ n * (n ! : ℂ) * gammaInvZeroTaylorCoeff n k * (s + n) ^ (k + 1))
      (Gamma s * exp (Real.eulerMascheroniConstant * (s + n)))⁻¹ := by
  set w : ℂ := s + n
  have hpoly : ∀ z : ℂ,
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * (MultipleZeta.multipleHarmonicUnit n k : ℂ)) * z ^ k)
        (∏ m ∈ Finset.Icc 1 n, (1 - z / (m : ℂ))) := fun z ↦ by
    rw [prod_one_sub_div_natCast_eq_sum_multipleHarmonicUnit]
    refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_).congr_fun
      fun k ↦ by ring
    simp [MultipleZeta.multipleHarmonicUnit_eq_zero_of_lt (by simpa using hk)]
  have hc := hasSum_cauchyProduct_pow (a := (0 : ℂ)) (r := 1)
    (u := fun k ↦ (-1 : ℂ) ^ k * (MultipleZeta.multipleHarmonicUnit n k : ℂ))
    (v := fun k ↦ gammaExpInvTaylorCoeffZero k / (k ! : ℂ))
    (f := fun z ↦ ∏ m ∈ Finset.Icc 1 n, (1 - z / (m : ℂ)))
    (g := fun z ↦ (Gamma (z + 1) * exp (Real.eulerMascheroniConstant * z))⁻¹)
    (fun z _ ↦ by simpa using hpoly z)
    (fun z _ ↦ by simpa using hasSum_inv_gamma_add_one_mul_exp z)
    (by simpa using hs)
  convert hc.mul_left ((-1 : ℂ) ^ n * (n ! : ℂ) * w) using 1
  · ext k; simp only [sub_zero, gammaInvZeroTaylorCoeff_def, pow_succ]; ring
  · by_cases hw0 : w = 0
    · rw [show s = -(n : ℂ) by linear_combination hw0, Complex.Gamma_neg_nat_eq_zero, zero_mul,
        inv_zero, hw0]; simp
    · have hΓ := gamma_add_one_eq_neg_one_pow_mul_factorial_mul_prod n hw0
        (fun m hm ↦ ne_natCast_of_mem_Icc_of_norm_lt_one hs hm)
      have hpre_ne : (-1 : ℂ) ^ n * (n ! : ℂ) * w * ∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hw0)
          (prod_one_sub_div_natCast_ne_zero_of_norm_lt_one n hs)
      have hinv_eq : (Gamma (w - (n : ℂ)))⁻¹ = (-1 : ℂ) ^ n * (n ! : ℂ) * w *
          (∏ m ∈ Finset.Icc 1 n, (1 - w / (m : ℂ))) * (Gamma (w + 1))⁻¹ := by
        rw [hΓ, mul_inv, mul_inv_cancel_left₀ hpre_ne]
      rw [mul_inv, ← Complex.exp_neg, ← show w - (n : ℂ) = s by simp [w], hinv_eq, mul_inv,
        Complex.exp_neg]; ring

/-! ### Central Gamma-Ratio Expansions via Legendre's Duplication Formula -/

private lemma four_cpow_mul_two_cpow_eq_one (s : ℂ) :
    (4 : ℂ) ^ s * (2 : ℂ) ^ (1 - 2 * (s + 1 / 2)) = 1 := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
    ← Complex.exp_add]
  have hlog4 : Complex.log (4 : ℂ) = 2 * Complex.log 2 := by
    rw [show (4 : ℂ) = (((2 : ℝ) ^ 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      Real.log_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_log (by norm_num)]
    push_cast; ring
  rw [hlog4, show 2 * Complex.log 2 * s + Complex.log 2 * (1 - 2 * (s + 1 / 2)) = 0 by ring,
    Complex.exp_zero]

private lemma gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_eq (s : ℂ) :
    Gamma (1 + s) ^ 2 / Gamma (1 + 2 * s) * (4 : ℂ) ^ s =
      (Real.pi.sqrt : ℂ) * (Gamma (1 + s) * (Gamma (s + 1 / 2))⁻¹) := by
  by_cases h1 : Gamma (s + 1 / 2) = 0
  · obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp h1
    have h2 : Gamma (1 + 2 * s) = 0 := by
      rw [show 1 + 2 * s = -((2 * m : ℕ) : ℂ) by push_cast; linear_combination 2 * hm,
        Complex.Gamma_neg_nat_eq_zero]
    rw [h1, h2]; simp
  · by_cases h2 : Gamma (1 + 2 * s) = 0
    · obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp h2
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact absurd (by rw [show s + 1 / 2 = -(q : ℂ) by
          push_cast at hm ⊢; linear_combination hm / 2, Complex.Gamma_neg_nat_eq_zero]) h1
      · rw [show Gamma (1 + s) = 0 by rw [show 1 + s = -(q : ℂ) by
          push_cast at hm ⊢; linear_combination hm / 2, Complex.Gamma_neg_nat_eq_zero]]; simp
    · have hdup := Complex.Gamma_mul_Gamma_add_half (s + 1 / 2)
      have harg1 : (s + 1 / 2) + 1 / 2 = 1 + s := by ring
      have harg2 : 2 * (s + 1 / 2) = 1 + 2 * s := by ring
      rw [harg1, harg2] at hdup
      have hpow := four_cpow_mul_two_cpow_eq_one s; rw [harg2] at hpow
      calc Gamma (1 + s) ^ 2 / Gamma (1 + 2 * s) * (4 : ℂ) ^ s
          = (Gamma (s + 1 / 2) * Gamma (1 + s)) * Gamma (1 + s) *
              (Gamma (1 + 2 * s))⁻¹ * (Gamma (s + 1 / 2))⁻¹ * (4 : ℂ) ^ s := by
            rw [div_eq_mul_inv, sq]
            have hc : Gamma (s + 1 / 2) * Gamma (1 + s) * Gamma (1 + s) *
                (Gamma (1 + 2 * s))⁻¹ * (Gamma (s + 1 / 2))⁻¹ * (4 : ℂ) ^ s =
                Gamma (1 + s) * Gamma (1 + s) * (Gamma (1 + 2 * s))⁻¹ * (4 : ℂ) ^ s *
                  (Gamma (s + 1 / 2) * (Gamma (s + 1 / 2))⁻¹) := by ring
            rw [hc, mul_inv_cancel₀ h1, mul_one]
        _ = (Gamma (1 + 2 * s) * (Gamma (1 + 2 * s))⁻¹) *
              ((4 : ℂ) ^ s * (2 : ℂ) ^ (1 - (1 + 2 * s))) *
              ((Real.pi.sqrt : ℂ) * (Gamma (1 + s) * (Gamma (s + 1 / 2))⁻¹)) := by rw [hdup]; ring
        _ = (Real.pi.sqrt : ℂ) * (Gamma (1 + s) * (Gamma (s + 1 / 2))⁻¹) := by
            rw [mul_inv_cancel₀ h2, hpow, one_mul, one_mul]

/-- Taylor coefficient of `s ↦ (Γ(1 + s)^2 / Γ(1 + 2s)) * 4^s` around `s = a`:
`E_m(a) = √π * ∑_{k_1 + k_2 = m} (C_{k_1}(a) / k_1!) * (D_{k_2}(a - 1/2) / k_2!)`. -/
@[expose] def centralGammaTaylorCoeff (m : ℕ) (a : ℂ) : ℂ :=
  (Real.pi.sqrt : ℂ) * ∑ x ∈ Finset.antidiagonal m,
    (gammaExpTaylorCoeff x.1 a / (x.1 ! : ℂ)) *
      (gammaExpInvTaylorCoeff x.2 (a - 1 / 2) / (x.2 ! : ℂ))

/-- Definitional expansion of `Complex.centralGammaTaylorCoeff`. -/
theorem centralGammaTaylorCoeff_def (m : ℕ) (a : ℂ) :
    centralGammaTaylorCoeff m a =
      (Real.pi.sqrt : ℂ) * ∑ x ∈ Finset.antidiagonal m,
        (gammaExpTaylorCoeff x.1 a / (x.1 ! : ℂ)) *
          (gammaExpInvTaylorCoeff x.2 (a - 1 / 2) / (x.2 ! : ℂ)) := rfl

/-- At order `m = 0`, `centralGammaTaylorCoeff 0 a = (Γ(1 + a)^2 / Γ(1 + 2a)) * 4^a`. -/
@[simp, grind =] theorem centralGammaTaylorCoeff_zero (a : ℂ) :
    centralGammaTaylorCoeff 0 a = Gamma (1 + a) ^ 2 / Gamma (1 + 2 * a) * (4 : ℂ) ^ a := by
  rw [centralGammaTaylorCoeff_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    gammaExpTaylorCoeff_zero, gammaExpInvTaylorCoeff_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, div_one, show a + 1 = 1 + a by ring, show a - 1 / 2 + 1 = a + 1 / 2 by ring,
    ← gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_eq a]

private lemma add_half_add_nat_ne_zero {a : ℂ} (ha2 : ∀ k : ℕ, 2 * a + 1 + k ≠ 0) (k : ℕ) :
    a + 1 / 2 + k ≠ 0 := fun h0 ↦ ha2 (2 * k) (by push_cast; linear_combination 2 * h0)

/-- Taylor series expansion of `s ↦ (Γ(1 + s)^2 / Γ(1 + 2s)) * 4^s` around `a` on `‖s - a‖ < r`
whenever `∀ k : ℕ, a + 1 + k ≠ 0`, `∀ k : ℕ, 2 * a + 1 + k ≠ 0`, and
`∀ k : ℕ, r ≤ ‖a + 1 + k‖`. -/
theorem hasSum_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_at {a : ℂ}
    (ha1 : ∀ k : ℕ, a + 1 + k ≠ 0) (ha2 : ∀ k : ℕ, 2 * a + 1 + k ≠ 0)
    {r : ℝ} (hr : ∀ k : ℕ, r ≤ ‖a + 1 + k‖) {s : ℂ} (hs : ‖s - a‖ < r) :
    HasSum (fun m : ℕ ↦ centralGammaTaylorCoeff m a * (s - a) ^ m)
      (Gamma (1 + s) ^ 2 / Gamma (1 + 2 * s) * (4 : ℂ) ^ s) := by
  have ha_half : ∀ k : ℕ, (a - 1 / 2) + 1 + k ≠ 0 := fun k hk ↦
    add_half_add_nat_ne_zero ha2 k (by linear_combination hk)
  have hc := hasSum_cauchyProduct_pow (a := a) (r := r)
    (u := fun k ↦ gammaExpTaylorCoeff k a / (k ! : ℂ))
    (v := fun k ↦ gammaExpInvTaylorCoeff k (a - 1 / 2) / (k ! : ℂ))
    (f := fun w ↦ Gamma (w + 1) * exp (Real.eulerMascheroniConstant * (w - a)))
    (g := fun w ↦ (Gamma ((w - 1 / 2) + 1) *
      exp (Real.eulerMascheroniConstant * ((w - 1 / 2) - (a - 1 / 2))))⁻¹)
    (fun w hw ↦ hasSum_gamma_mul_exp_eulerMascheroni ha1 hr hw)
    (fun w _ ↦ by
      simpa [show (w - 1 / 2) - (a - 1 / 2) = w - a by ring] using
        hasSum_inv_gamma_mul_exp_eulerMascheroni ha_half (w - 1 / 2))
    hs
  convert hc.mul_left (Real.pi.sqrt : ℂ) using 1
  · ext m; simp only [centralGammaTaylorCoeff_def]; ring
  · rw [gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_eq s,
      show (s - 1 / 2) - (a - 1 / 2) = s - a by ring,
      show s + 1 = 1 + s by ring, show s - 1 / 2 + 1 = s + 1 / 2 by ring, mul_inv]
    have hexp : exp (Real.eulerMascheroniConstant * (s - a)) *
        (exp (Real.eulerMascheroniConstant * (s - a)))⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.exp_ne_zero _)
    calc (Real.pi.sqrt : ℂ) * (Gamma (1 + s) * (Gamma (s + 1 / 2))⁻¹)
        = (Real.pi.sqrt : ℂ) * (Gamma (1 + s) * (Gamma (s + 1 / 2))⁻¹) *
            (exp (Real.eulerMascheroniConstant * (s - a)) *
              (exp (Real.eulerMascheroniConstant * (s - a)))⁻¹) := by rw [hexp, mul_one]
      _ = (Real.pi.sqrt : ℂ) *
            (Gamma (1 + s) * exp (Real.eulerMascheroniConstant * (s - a)) *
              ((Gamma (s + 1 / 2))⁻¹ * (exp (Real.eulerMascheroniConstant * (s - a)))⁻¹)) := by
            ring

/-- Exponential Bell polynomial expression for `Complex.centralGammaTaylorCoeff m a`. -/
theorem centralGammaTaylorCoeff_eq_bellPoly (m : ℕ) {a : ℂ}
    (ha1 : ∀ k : ℕ, a + 1 + k ≠ 0) (ha2 : ∀ k : ℕ, 2 * a + 1 + k ≠ 0) :
    centralGammaTaylorCoeff m a =
      (Gamma (1 + a) ^ 2 / Gamma (1 + 2 * a) * (4 : ℂ) ^ a / (m ! : ℂ)) *
        Combinatorics.completeBellPoly m
          (fun j ↦ if j = 1 then digamma (a + 1) - digamma (a + 1 / 2)
            else polygamma (j - 1) (a + 1) - polygamma (j - 1) (a + 1 / 2)) := by
  let U : Set ℂ := {s : ℂ | (∀ k : ℕ, s + 1 + k ≠ 0) ∧ (∀ k : ℕ, 2 * s + 1 + k ≠ 0)}
  have hU_open : IsOpen U := (isOpen_add_const_not_neg_nat 1).inter
    (isOpen_forall_add_natCast_ne_zero.preimage
      ((continuous_const.mul continuous_id).add continuous_const))
  let H : ℂ → ℂ := fun s ↦ Gamma (1 + s) ^ 2 / Gamma (1 + 2 * s) * (4 : ℂ) ^ s
  let u : ℂ → ℂ := fun s ↦ digamma (s + 1) - digamma (s + 1 / 2)
  have hH_deriv : ∀ s ∈ U, HasDerivAt H (H s * u s) s := fun s ⟨hs1, hs2⟩ ↦ by
    have hs_half := add_half_add_nat_ne_zero hs2
    have hne : Gamma (s + 1 / 2) ≠ 0 :=
      Gamma_ne_zero fun k hk ↦ hs_half k (by linear_combination hk)
    have hΓ2_inv : HasDerivAt (fun w : ℂ ↦ (Gamma (w + 1 / 2))⁻¹)
        (-(Gamma (s + 1 / 2))⁻¹ * digamma (s + 1 / 2)) s := by
      refine ((hasDerivAt_gamma_add_const (1 / 2) hs_half).inv hne).congr_deriv ?_
      field_simp [hne]
    refine (((hasDerivAt_gamma_add_const 1 hs1).mul hΓ2_inv).const_mul
      (Real.pi.sqrt : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Pi.mul_apply, H]
      rw [gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_eq w, add_comm (1 : ℂ) w]
    · dsimp only [H, u]
      rw [gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_eq s, add_comm (1 : ℂ) s]; ring
  have hH_diff : DifferentiableOn ℂ H U := fun s hs ↦
    (hH_deriv s hs).differentiableAt.differentiableWithinAt
  have hu_diff : DifferentiableOn ℂ u U := fun s ⟨hs1, hs2⟩ ↦
    (((contDiffAt_digamma_add_const 1 1 hs1).differentiableAt one_ne_zero).sub
      ((contDiffAt_digamma_add_const 1 (1 / 2)
        (add_half_add_nat_ne_zero hs2)).differentiableAt one_ne_zero)).differentiableWithinAt
  have hbell := iteratedDeriv_eq_bellPoly_of_deriv_eq_mul hU_open hH_diff hu_diff
    (fun s hs ↦ (hH_deriv s hs).deriv) m ⟨ha1, ha2⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open a ⟨ha1, ha2⟩
  have hr_bound : ∀ k : ℕ, r ≤ ‖a + 1 + k‖ := fun k ↦ by
    by_contra hlt; rw [not_le] at hlt
    have hmem : -(1 : ℂ) - k ∈ Metric.ball a r := by
      rw [Metric.mem_ball, dist_eq_norm, ← norm_neg]
      simpa [show -(-(1 : ℂ) - k - a) = a + 1 + k by ring] using hlt
    exact (hr_sub hmem).1 k (by ring)
  have hfp1 : HasFPowerSeriesAt H
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ centralGammaTaylorCoeff n a)) a := by
    rw [hasFPowerSeriesAt_iff']; filter_upwards [Metric.ball_mem_nhds a hr_pos] with s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    simpa [H, smul_eq_mul, mul_comm] using
      hasSum_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_at ha1 ha2 hr_bound hs
  have hfp2 : HasFPowerSeriesAt H
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n H a / (n ! : ℂ))) a := by
    rw [hasFPowerSeriesAt_iff']; filter_upwards [Metric.ball_mem_nhds a hr_pos] with s hs
    refine (Complex.hasSum_taylorSeries_on_ball (hH_diff.mono hr_sub) hs).congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, div_eq_mul_inv]; ring
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff m)
    (hfp1.eq_formalMultilinearSeries hfp2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hfront : (Gamma (1 + a) ^ 2 / Gamma (1 + 2 * a) * (4 : ℂ) ^ a *
      Combinatorics.completeBellPoly m (fun j ↦ iteratedDeriv (j - 1) u a)) / (m ! : ℂ) =
      (Gamma (1 + a) ^ 2 / Gamma (1 + 2 * a) * (4 : ℂ) ^ a / (m ! : ℂ)) *
        Combinatorics.completeBellPoly m (fun j ↦ iteratedDeriv (j - 1) u a) := by ring
  rw [hcoeff, hbell, hfront]; congr 1; refine completeBellPoly_congr fun j hj1 _ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have ha_half := add_half_add_nat_ne_zero ha2
  rw [Nat.add_sub_cancel, show u = (fun w : ℂ ↦ digamma (w + 1)) -
      (fun w : ℂ ↦ digamma (w + 1 / 2)) from rfl,
    iteratedDeriv_sub (contDiffAt_digamma_add_const k 1 ha1)
      (contDiffAt_digamma_add_const k (1 / 2) ha_half),
    iteratedDeriv_digamma_add_const k 1 ha1, iteratedDeriv_digamma_add_const k (1 / 2) ha_half]
  cases k <;> simp

/-- Unit-disc Taylor series expansion of `s ↦ (Γ(1 + s)^2 / Γ(1 + 2s)) * 4^s` around `s = 0`. -/
theorem hasSum_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun m : ℕ ↦ centralGammaTaylorCoeff m 0 * s ^ m)
      (Gamma (1 + s) ^ 2 / Gamma (1 + 2 * s) * (4 : ℂ) ^ s) := by
  simpa using hasSum_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_at
    zero_add_one_add_nat_ne_zero (fun k ↦ by simpa using zero_add_one_add_nat_ne_zero k)
    one_le_norm_zero_add_one_add_nat (by simpa using hs)

/-- Simple-pole Laurent coefficient of `(s + n) * (Γ(1 + s)^2 / Γ(1 + 2s)) * 4^s` around `s = -n`
for `n ≥ 1`. -/
@[expose] def centralGammaPoleCoeff (n m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n - 1) * (Real.pi.sqrt : ℂ) / ((n - 1)! : ℂ) *
    ∑ x ∈ Finset.antidiagonal m,
      gammaPoleLaurentCoeff (n - 1) x.1 *
        (gammaExpInvTaylorCoeff x.2 (-(n : ℂ) - 1 / 2) / (x.2 ! : ℂ))

/-- Definitional expansion of `Complex.centralGammaPoleCoeff`. -/
theorem centralGammaPoleCoeff_def (n m : ℕ) :
    centralGammaPoleCoeff n m =
      (-1 : ℂ) ^ (n - 1) * (Real.pi.sqrt : ℂ) / ((n - 1)! : ℂ) *
        ∑ x ∈ Finset.antidiagonal m,
          gammaPoleLaurentCoeff (n - 1) x.1 *
            (gammaExpInvTaylorCoeff x.2 (-(n : ℂ) - 1 / 2) / (x.2 ! : ℂ)) := rfl

private lemma gamma_neg_nat_add_half_mul (n : ℕ) :
    Gamma (-(n : ℂ) + 1 / 2) *
        ((-1 : ℂ) ^ n * ((2 * n)! : ℂ) / ((4 : ℂ) ^ n * (n ! : ℂ))) =
      (Real.pi.sqrt : ℂ) := by
  induction n with
  | zero =>
    simp only [CharP.cast_eq_zero, neg_zero, zero_add, pow_zero, mul_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one]
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]; norm_num
  | succ n ih =>
    have hne : -((n + 1 : ℕ) : ℂ) + 1 / 2 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      norm_num [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hre
      have h2' : (2 * n + 1 : ℤ) = 0 := by
        exact_mod_cast (show (2 * n + 1 : ℝ) = 0 by linear_combination -2 * hre)
      omega
    have hstep : Gamma (-(n : ℂ) + 1 / 2) =
        (-((n + 1 : ℕ) : ℂ) + 1 / 2) * Gamma (-((n + 1 : ℕ) : ℂ) + 1 / 2) := by
      rw [show -(n : ℂ) + 1 / 2 = (-((n + 1 : ℕ) : ℂ) + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one _ hne]
    rw [hstep] at ih; rw [← ih]
    rw [show (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring,
      Nat.factorial_succ n]
    have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; rw [pow_succ (-1 : ℂ), pow_succ (4 : ℂ)]; field_simp [h4, hn1, hnf]; ring

/-- Residue evaluation at `s = -n` (`n ≥ 1`):
`centralGammaPoleCoeff n 0 = -n / 4^n * (2 * n).choose n`. -/
theorem centralGammaPoleCoeff_zero {n : ℕ} (hn : 1 ≤ n) :
    centralGammaPoleCoeff n 0 = -(n : ℂ) / (4 : ℂ) ^ n * ((2 * n).choose n : ℂ) := by
  rw [centralGammaPoleCoeff_def, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    gammaPoleLaurentCoeff_zero, gammaExpInvTaylorCoeff_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, show -(n : ℂ) - 1 / 2 + 1 = -(n : ℂ) + 1 / 2 by ring]
  have hpi_ne : (Real.pi.sqrt : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hmul : Gamma ((1 / 2 : ℂ) - (n : ℂ)) *
      ((-1 : ℂ) ^ n * ((2 * n)! : ℂ) / ((4 : ℂ) ^ n * (n ! : ℂ))) = (Real.pi.sqrt : ℂ) := by
    rw [show (1 / 2 : ℂ) - (n : ℂ) = -(n : ℂ) + 1 / 2 by ring]
    exact gamma_neg_nat_add_half_mul n
  have h4_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hnf_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1_ne : ((n - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have h4nf_ne : (4 : ℂ) ^ n * (n ! : ℂ) ≠ 0 := mul_ne_zero h4_ne hnf_ne
  have hinv : (Gamma (-(n : ℂ) + 1 / 2))⁻¹ =
      (-1 : ℂ) ^ n * ((2 * n)! : ℂ) / ((4 : ℂ) ^ n * (n ! : ℂ) * (Real.pi.sqrt : ℂ)) := by
    have hΓ_ne : Gamma ((1 / 2 : ℂ) - (n : ℂ)) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hmul; exact hpi_ne hmul.symm
    have hmul_eq : Gamma ((1 / 2 : ℂ) - (n : ℂ)) * ((-1 : ℂ) ^ n * ((2 * n)! : ℂ)) =
        (Real.pi.sqrt : ℂ) * ((4 : ℂ) ^ n * (n ! : ℂ)) := by
      rw [← hmul, mul_div_assoc', div_mul_cancel₀ _ h4nf_ne]
    rw [show -(n : ℂ) + 1 / 2 = (1 / 2 : ℂ) - (n : ℂ) by ring,
      eq_div_iff (mul_ne_zero h4nf_ne hpi_ne)]
    calc (Gamma ((1 / 2 : ℂ) - (n : ℂ)))⁻¹ * ((4 : ℂ) ^ n * (n ! : ℂ) * (Real.pi.sqrt : ℂ))
        = (Gamma ((1 / 2 : ℂ) - (n : ℂ)))⁻¹ *
            ((Real.pi.sqrt : ℂ) * ((4 : ℂ) ^ n * (n ! : ℂ))) := by ring
      _ = (Gamma ((1 / 2 : ℂ) - (n : ℂ)))⁻¹ *
            (Gamma ((1 / 2 : ℂ) - (n : ℂ)) * ((-1 : ℂ) ^ n * ((2 * n)! : ℂ))) := by rw [hmul_eq]
      _ = (-1 : ℂ) ^ n * ((2 * n)! : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ hΓ_ne, one_mul]
  have hchoose : ((2 * n)! : ℂ) = ((2 * n).choose n : ℂ) * (n ! : ℂ) * (n ! : ℂ) := by
    have hc := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [show n + n = 2 * n by omega] at hc; exact_mod_cast hc.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfac_n : (((m + 1)! : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * ((m ! : ℕ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + 1) = -1 := by
    rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
  rw [hinv, hchoose]; simp only [Nat.add_sub_cancel] at hfac_n hn1_ne ⊢
  rw [hfac_n]; field_simp [h4_ne, hn1_ne, hnf_ne, hpi_ne]; rw [hsign]; ring

/-- Simple-pole expansion of `(s + n) * (Γ(1 + s)^2 / Γ(1 + 2s)) * 4^s` around `s = -n` for
`n ≥ 1` on `0 < ‖s + n‖ < 1`. -/
theorem hasSum_add_nat_mul_gamma_sq_div_gamma_two_mul_add_one_mul_four_pow {n : ℕ} (hn : 1 ≤ n)
    {s : ℂ} (hs0 : s + n ≠ 0) (hs1 : ‖s + n‖ < 1) :
    HasSum (fun m : ℕ ↦ centralGammaPoleCoeff n m * (s + n) ^ m)
      ((s + n) * (Gamma (1 + s) ^ 2 / Gamma (1 + 2 * s) * (4 : ℂ) ^ s)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  let w : ℂ := s + ((q + 1 : ℕ) : ℂ)
  have ha_half : ∀ k : ℕ, (-((q + 1 : ℕ) : ℂ) - 1 / 2) + 1 + k ≠ 0 := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    norm_num [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re] at hre
    have h2' : (2 * k : ℤ) = 2 * q + 1 := by
      exact_mod_cast (show (2 * k : ℝ) = (2 * q + 1 : ℝ) by linear_combination 2 * hre)
    omega
  have hsub : ∀ z : ℂ, (z - ((q + 1 : ℕ) : ℂ) - 1 / 2) - (-((q + 1 : ℕ) : ℂ) - 1 / 2) = z - 0 :=
    fun z ↦ by ring
  have hc := hasSum_cauchyProduct_pow (a := (0 : ℂ)) (r := 1)
    (u := fun k ↦ (-1 : ℂ) ^ q / (q ! : ℂ) * gammaPoleLaurentCoeff q k)
    (v := fun k ↦ gammaExpInvTaylorCoeff k (-((q + 1 : ℕ) : ℂ) - 1 / 2) / (k ! : ℂ))
    (f := fun z ↦ (-1 : ℂ) ^ q / (q ! : ℂ) *
      ((Gamma (z + 1) * exp (Real.eulerMascheroniConstant * z)) *
        ∏ m ∈ Finset.Icc 1 q, (1 - z / (m : ℂ))⁻¹))
    (g := fun z ↦ (Gamma ((z - (q + 1 : ℕ) - 1 / 2) + 1) *
      exp (Real.eulerMascheroniConstant * (z - 0)))⁻¹)
    (fun z hz ↦ by
      simpa only [sub_zero] using hasSum_add_nat_mul_gamma_mul_exp_aux q (by simpa using hz))
    (fun z _ ↦ by
      simpa only [hsub z] using
        hasSum_inv_gamma_mul_exp_eulerMascheroni_entire ha_half (z - (q + 1 : ℕ) - 1 / 2))
    (by simpa [w] using hs1)
  convert hc.mul_left (Real.pi.sqrt : ℂ) using 1
  · ext m; simp only [sub_zero, centralGammaPoleCoeff_def, Nat.add_sub_cancel, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; ring]; ring
  · obtain ⟨hΓ_sub, _⟩ := gamma_sub_nat_eq_and_ne_zero q hs0 hs1
    rw [show s + ((q : ℂ) + 1) = w by simp [w],
      gamma_sq_div_gamma_two_mul_add_one_mul_four_pow_eq s,
      ← show w - (q : ℂ) = 1 + s by simp [w]; ring, hΓ_sub,
      show (w - ((q + 1 : ℕ) : ℂ) - 1 / 2) + 1 = s + 1 / 2 by simp [w]; ring, sub_zero, mul_inv]
    field_simp [hs0]; dsimp only [w]; ring

end Complex

end
