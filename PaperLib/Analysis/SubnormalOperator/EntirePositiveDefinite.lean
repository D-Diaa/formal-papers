module

public import PaperLib.Analysis.SubnormalOperator.Semispectral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Analysis.InnerProductSpace.DiagonalNorm
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Entire Functions with Nonnegative Taylor Coefficients and Subnormality

Theory of nonconstant entire functions with nonnegative Taylor coefficients at the origin and Jan
Stochel's open problem on subnormality of Hilbert space contractions, proved under standard Lean
axioms:

- The class `ContinuousLinearMap.IsNonconstEntireNonnegTaylor` of nonconstant entire functions
  `Φ : ℂ → ℂ` whose iterated derivatives at `0` are real and nonnegative, together with its
  everywhere-convergent power-series characterization
  `isNonconstEntireNonnegTaylor_iff_exists_hasSum`, real-line nonnegativity, closure under
  addition and positive scaling, and membership of `Complex.exp` and positive-degree monomials
  `z ↦ z ^ d`.
- Stochel's open conjecture `ContinuousLinearMap.StochelEntireSubnormalConjecture` asking whether
  every Hilbert space contraction `T` for which `n ↦ Φ(‖T^n h‖²)` is positive definite for all
  `h` and some `Φ` in this class must be subnormal, together with its conditional specialization.
- The unconditional converse (`IsSubnormal.entire_norm_pow_sq_posSemidef`): for every bounded
  subnormal operator `T` (without any norm bound) and every `Φ` in the class, the sequence
  `n ↦ Φ(‖T^n h‖²)` is positive definite for every vector `h`.
- Sharpness of the contractivity hypothesis (`exists_not_isSubnormal_entire_posSemidef`): a
  bounded non-contractive unilateral weighted shift `T` on `ℓ²(ℕ)` (`w_n = √((n + 2)/(n + 1))`)
  such that `n ↦ exp(‖T^n h‖²)` is positive definite for every `h`, yet `T` is not subnormal.

## Main declarations

- `ContinuousLinearMap.IsNonconstEntireNonnegTaylor`, `isNonconstEntireNonnegTaylor_def`,
  `isNonconstEntireNonnegTaylor_iff`, `isNonconstEntireNonnegTaylor_iff_exists_hasSum`.
- `ContinuousLinearMap.IsNonconstEntireNonnegTaylor.im_ofReal_eq_zero`,
  `ContinuousLinearMap.IsNonconstEntireNonnegTaylor.ofReal_re_ofReal`,
  `ContinuousLinearMap.IsNonconstEntireNonnegTaylor.re_ofReal_nonneg`.
- `ContinuousLinearMap.isNonconstEntireNonnegTaylor_exp`,
  `ContinuousLinearMap.isNonconstEntireNonnegTaylor_pow`,
  `ContinuousLinearMap.IsNonconstEntireNonnegTaylor.add`,
  `ContinuousLinearMap.IsNonconstEntireNonnegTaylor.const_mul`.
- `ContinuousLinearMap.StochelEntireSubnormalConjecture`,
  `stochelEntireSubnormalConjecture_def`, `stochelEntireSubnormalConjecture_iff`,
  `ContinuousLinearMap.IsSubnormal.of_stochelEntireSubnormalConjecture`.
- `ContinuousLinearMap.IsSubnormal.entire_norm_pow_sq_posSemidef`,
  `ContinuousLinearMap.exists_not_isSubnormal_entire_posSemidef`.

## References

* J. Stochel, *Characterizations of subnormal operators*, Studia Math. **97** (1991), no. 3,
  227–238 (Theorem 5.1, Example 5.4, and Problem on p. 237).
-/

public section

open Filter MeasureTheory TauCeti Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace ContinuousLinearMap

universe u

section EntireClass

/-- A function `Φ : ℂ → ℂ` belongs to the class of nonconstant entire functions with nonnegative
Taylor coefficients at `0` if `Φ` is complex differentiable on `ℂ`, nonconstant, and every
iterated derivative `iteratedDeriv n Φ 0` is real with nonnegative real part. -/
def IsNonconstEntireNonnegTaylor (Φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Φ ∧ (∃ z w : ℂ, Φ z ≠ Φ w) ∧
    ∀ n : ℕ, 0 ≤ (iteratedDeriv n Φ 0).re ∧ (iteratedDeriv n Φ 0).im = 0

theorem isNonconstEntireNonnegTaylor_def (Φ : ℂ → ℂ) :
    IsNonconstEntireNonnegTaylor Φ = (Differentiable ℂ Φ ∧ (∃ z w : ℂ, Φ z ≠ Φ w) ∧
      ∀ n : ℕ, 0 ≤ (iteratedDeriv n Φ 0).re ∧ (iteratedDeriv n Φ 0).im = 0) := by rfl

@[simp]
theorem isNonconstEntireNonnegTaylor_iff (Φ : ℂ → ℂ) :
    IsNonconstEntireNonnegTaylor Φ ↔ Differentiable ℂ Φ ∧ (∃ z w : ℂ, Φ z ≠ Φ w) ∧
      ∀ n : ℕ, 0 ≤ (iteratedDeriv n Φ 0).re ∧ (iteratedDeriv n Φ 0).im = 0 := by rfl

private lemma radius_ofScalars_eq_top_of_forall_hasSum {a : ℕ → ℝ} {Φ : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (Φ z)) :
    (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦ (a n : ℂ))).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  let R : ℝ := 2 * max (r : ℝ) 1
  have hR_pos : 0 < R := by positivity
  have hrR : (r : ℝ) / R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR_pos two_pos]
    linarith [le_max_left (r : ℝ) 1, le_max_right (r : ℝ) 1]
  have hs : Summable fun n : ℕ ↦ ‖(a n : ℂ) * (R : ℂ) ^ n‖ := (hsum R).summable.norm
  have hdom : Summable fun n : ℕ ↦ ‖(a n : ℂ) * (R : ℂ) ^ n‖ * (1 / 2 : ℝ) ^ n := by
    obtain ⟨C, hC⟩ := hs.tendsto_cofinite_zero.bddAbove_range_of_cofinite
    have hgeom : Summable fun n : ℕ ↦ max C 0 * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
    exact mul_le_mul_of_nonneg_right
      ((hC ⟨n, rfl⟩).trans (le_max_left C 0)) (by positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  rw [FormalMultilinearSeries.ofScalars_norm]
  have h1 : ‖(a n : ℂ)‖ * (r : ℝ) ^ n =
      ‖(a n : ℂ) * (R : ℂ) ^ n‖ * ((r : ℝ) / R) ^ n := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hR_pos.ne')]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrR n) (norm_nonneg _)

/-- Power-series characterization of `IsNonconstEntireNonnegTaylor`: `Φ` belongs to the class if
and only if `Φ(z) = ∑_{n=0}^∞ a_n z^n` on all of `ℂ` for real coefficients `a_n ≥ 0` with at
least one `a_n > 0` for `n ≥ 1`. -/
theorem isNonconstEntireNonnegTaylor_iff_exists_hasSum (Φ : ℂ → ℂ) :
    IsNonconstEntireNonnegTaylor Φ ↔
      ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a n) ∧ (∃ n : ℕ, 1 ≤ n ∧ 0 < a n) ∧
        ∀ z : ℂ, HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (Φ z) := by
  constructor
  · rintro ⟨hdiff, ⟨z₁, z₂, hne⟩, hderiv⟩
    let a : ℕ → ℝ := fun n ↦ (Nat.factorial n : ℝ)⁻¹ * (iteratedDeriv n Φ 0).re
    have ha_nonneg (n : ℕ) : 0 ≤ a n :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hderiv n).1
    have hsum (z : ℂ) : HasSum (fun n : ℕ ↦ (a n : ℂ) * z ^ n) (Φ z) := by
      refine (Complex.hasSum_taylorSeries_of_entire hdiff 0 z).congr_fun fun n ↦ ?_
      have him : ((iteratedDeriv n Φ 0).re : ℂ) = iteratedDeriv n Φ 0 :=
        Complex.ext rfl (hderiv n).2.symm
      simp only [a, sub_zero, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, him]
      ring
    refine ⟨a, ha_nonneg, ?_, hsum⟩
    by_contra! hzero
    have hconst (z : ℂ) : Φ z = a 0 := by
      refine (hsum z).unique ?_
      convert hasSum_single (f := fun n : ℕ ↦ (a n : ℂ) * z ^ n) 0 (fun n hn ↦ ?_) using 1
      · simp
      · have ha0 : a n = 0 := le_antisymm (hzero n (Nat.one_le_iff_ne_zero.mpr hn)) (ha_nonneg n)
        simp [ha0]
    exact hne ((hconst z₁).trans (hconst z₂).symm)
  · rintro ⟨a, ha_nonneg, ⟨m, hm1, hm_pos⟩, hsum⟩
    let c : ℕ → ℂ := fun n ↦ (a n : ℂ)
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
    have hrad : p.radius = ⊤ := radius_ofScalars_eq_top_of_forall_hasSum hsum
    have hp_sum : p.sum = Φ := by
      ext z
      change FormalMultilinearSeries.ofScalarsSum c z = Φ z
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum z).tsum_eq
    have hfp : HasFPowerSeriesOnBall Φ p 0 ⊤ := by
      rw [← hp_sum, ← hrad]
      exact p.hasFPowerSeriesOnBall (by simp [hrad])
    have hdiff : Differentiable ℂ Φ := by
      rw [← differentiableOn_univ]
      simpa using hfp.differentiableOn
    have hiter (n : ℕ) : iteratedDeriv n Φ 0 = ((Nat.factorial n : ℝ) * a n : ℝ) := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      have hfac := hfp.factorial_smul (y := (1 : ℂ)) n
      simp only [p, c, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
        mul_one] at hfac
      rw [← hfac]
      push_cast
      ring
    refine ⟨hdiff, ?_, fun n ↦ ?_⟩
    · refine ⟨0, 1, fun h01 ↦ ?_⟩
      have h0 : Φ 0 = a 0 := by
        refine (hsum 0).unique ?_
        convert hasSum_single (f := fun n : ℕ ↦ (a n : ℂ) * (0 : ℂ) ^ n) 0
          (fun n hn ↦ by simp [zero_pow hn]) using 1
        simp
      have h1_re : HasSum (fun n : ℕ ↦ a n) (Φ 1).re := by
        simpa using Complex.reCLM.hasSum (hsum 1)
      have hle : a 0 + a m ≤ (Φ 1).re := by
        have hpair : ({0, m} : Finset ℕ).sum a = a 0 + a m :=
          Finset.sum_pair (by omega)
        rw [← hpair]
        exact sum_le_hasSum _ (fun n _ ↦ ha_nonneg n) h1_re
      have heq_re : (Φ 1).re = a 0 := by
        rw [← h01, h0, Complex.ofReal_re]
      linarith
    · rw [hiter n, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (ha_nonneg n), rfl⟩

/-- Every `Φ` with `IsNonconstEntireNonnegTaylor Φ` takes real values on the real axis. -/
theorem IsNonconstEntireNonnegTaylor.im_ofReal_eq_zero {Φ : ℂ → ℂ}
    (hΦ : IsNonconstEntireNonnegTaylor Φ) (x : ℝ) : (Φ (x : ℂ)).im = 0 := by
  obtain ⟨a, _, _, hsum⟩ := (isNonconstEntireNonnegTaylor_iff_exists_hasSum Φ).mp hΦ
  have him := Complex.imCLM.hasSum (hsum (x : ℂ))
  have hzero : (fun n : ℕ ↦ (Complex.imCLM ((a n : ℂ) * (x : ℂ) ^ n))) = fun _ ↦ 0 := by
    ext n; simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hzero] at him
  exact him.unique hasSum_zero

/-- Reconstructing `Φ (x : ℂ)` from its real part for real arguments `x`. -/
theorem IsNonconstEntireNonnegTaylor.ofReal_re_ofReal {Φ : ℂ → ℂ}
    (hΦ : IsNonconstEntireNonnegTaylor Φ) (x : ℝ) : ((Φ (x : ℂ)).re : ℂ) = Φ (x : ℂ) :=
  Complex.ext rfl (hΦ.im_ofReal_eq_zero x).symm

/-- Every `Φ` with `IsNonconstEntireNonnegTaylor Φ` is nonnegative on `[0, ∞)`. -/
theorem IsNonconstEntireNonnegTaylor.re_ofReal_nonneg {Φ : ℂ → ℂ}
    (hΦ : IsNonconstEntireNonnegTaylor Φ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (Φ (x : ℂ)).re := by
  obtain ⟨a, ha, _, hsum⟩ := (isNonconstEntireNonnegTaylor_iff_exists_hasSum Φ).mp hΦ
  have hre : HasSum (fun n : ℕ ↦ a n * x ^ n) (Φ (x : ℂ)).re := by
    refine (Complex.reCLM.hasSum (hsum (x : ℂ))).congr_fun fun n ↦ ?_
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact hre.nonneg fun n ↦ mul_nonneg (ha n) (pow_nonneg hx n)

/-- The complex exponential `Complex.exp` is a nonconstant entire function with nonnegative Taylor
coefficients at `0`. -/
theorem isNonconstEntireNonnegTaylor_exp : IsNonconstEntireNonnegTaylor Complex.exp := by
  rw [isNonconstEntireNonnegTaylor_iff_exists_hasSum]
  refine ⟨fun n ↦ (Nat.factorial n : ℝ)⁻¹, fun n ↦ by positivity, ⟨1, le_rfl, by norm_num⟩,
    fun z ↦ ?_⟩
  rw [Complex.exp_eq_exp_ℂ]
  simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z

/-- Every positive-degree monomial `z ↦ z ^ d` (`1 ≤ d`) belongs to
`IsNonconstEntireNonnegTaylor`. -/
theorem isNonconstEntireNonnegTaylor_pow {d : ℕ} (hd : 1 ≤ d) :
    IsNonconstEntireNonnegTaylor (fun z : ℂ ↦ z ^ d) := by
  rw [isNonconstEntireNonnegTaylor_iff_exists_hasSum]
  refine ⟨fun n ↦ if n = d then 1 else 0, fun n ↦ by dsimp; split_ifs <;> positivity,
    ⟨d, hd, by simp⟩, fun z ↦ ?_⟩
  convert hasSum_ite_eq d (z ^ d) using 1
  ext n
  split_ifs with h <;> simp [h]

/-- Closure of `IsNonconstEntireNonnegTaylor` under pointwise addition. -/
theorem IsNonconstEntireNonnegTaylor.add {Φ Ψ : ℂ → ℂ}
    (hΦ : IsNonconstEntireNonnegTaylor Φ) (hΨ : IsNonconstEntireNonnegTaylor Ψ) :
    IsNonconstEntireNonnegTaylor (fun z ↦ Φ z + Ψ z) := by
  rw [isNonconstEntireNonnegTaylor_iff_exists_hasSum] at hΦ hΨ ⊢
  obtain ⟨a, ha, ⟨m, hm1, hm_pos⟩, hsumΦ⟩ := hΦ
  obtain ⟨b, hb, _, hsumΨ⟩ := hΨ
  refine ⟨fun n ↦ a n + b n, fun n ↦ add_nonneg (ha n) (hb n),
    ⟨m, hm1, add_pos_of_pos_of_nonneg hm_pos (hb m)⟩, fun z ↦ ?_⟩
  simpa [add_mul] using (hsumΦ z).add (hsumΨ z)

/-- Closure of `IsNonconstEntireNonnegTaylor` under positive real scalar multiplication. -/
theorem IsNonconstEntireNonnegTaylor.const_mul {Φ : ℂ → ℂ}
    (hΦ : IsNonconstEntireNonnegTaylor Φ) {c : ℝ} (hc : 0 < c) :
    IsNonconstEntireNonnegTaylor (fun z ↦ (c : ℂ) * Φ z) := by
  rw [isNonconstEntireNonnegTaylor_iff_exists_hasSum] at hΦ ⊢
  obtain ⟨a, ha, ⟨m, hm1, hm_pos⟩, hsum⟩ := hΦ
  refine ⟨fun n ↦ c * a n, fun n ↦ mul_nonneg hc.le (ha n),
    ⟨m, hm1, mul_pos hc hm_pos⟩, fun z ↦ ?_⟩
  simpa [mul_assoc] using (hsum z).mul_left (c : ℂ)

end EntireClass

section StochelConjecture

/-- **Stochel's open conjecture**: if `T : H →L[ℂ] H` is a contraction on a complex Hilbert space
`H` and `Φ : ℂ → ℂ` is a nonconstant entire function with nonnegative Taylor coefficients at `0`
such that `n ↦ Φ(‖T^n h‖²)` is positive definite for every `h : H`, then `T` is subnormal. -/
def StochelEntireSubnormalConjecture : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (Φ : ℂ → ℂ),
    ‖T‖ ≤ 1 → IsNonconstEntireNonnegTaylor Φ →
    (∀ (h : H) (k : ℕ) (c : Fin (k + 1) → ℂ),
      0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        Φ ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)).re) →
    T.IsSubnormal

theorem stochelEntireSubnormalConjecture_def :
    StochelEntireSubnormalConjecture.{u} =
      (∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : H →L[ℂ] H) (Φ : ℂ → ℂ),
        ‖T‖ ≤ 1 → IsNonconstEntireNonnegTaylor Φ →
        (∀ (h : H) (k : ℕ) (c : Fin (k + 1) → ℂ),
          0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            Φ ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)).re) →
        T.IsSubnormal) := by rfl

@[simp]
theorem stochelEntireSubnormalConjecture_iff :
    StochelEntireSubnormalConjecture.{u} ↔
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : H →L[ℂ] H) (Φ : ℂ → ℂ),
        ‖T‖ ≤ 1 → IsNonconstEntireNonnegTaylor Φ →
        (∀ (h : H) (k : ℕ) (c : Fin (k + 1) → ℂ),
          0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            Φ ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)).re) →
        T.IsSubnormal := by rfl

/-- Conditional specialization of `StochelEntireSubnormalConjecture` to a concrete contraction
`T` and entire function `Φ`. -/
theorem IsSubnormal.of_stochelEntireSubnormalConjecture
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hconj : StochelEntireSubnormalConjecture.{u}) {T : H →L[ℂ] H} {Φ : ℂ → ℂ}
    (hT : ‖T‖ ≤ 1) (hΦ : IsNonconstEntireNonnegTaylor Φ)
    (hpd : ∀ (h : H) (k : ℕ) (c : Fin (k + 1) → ℂ),
      0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        Φ ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)).re) :
    T.IsSubnormal :=
  hconj T Φ hT hΦ hpd

private def IsPDRealSeq (γ : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (c : Fin (k + 1) → ℂ),
    0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re

private lemma hankel_quadForm_im_eq_zero (γ : ℕ → ℝ) (k : ℕ) (c : Fin (k + 1) → ℂ) :
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (γ (i.1 + j.1) : ℂ) * c i * star (c j)).im = 0 := by
  let S : ℂ := ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (γ (i.1 + j.1) : ℂ) * c i * star (c j)
  have hstar : star S = S := by
    simp only [S, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.add_comm i.1 j.1]; ring
  exact Complex.conj_eq_iff_im.mp hstar

private lemma isPDRealSeq_iff_posSemidef (γ : ℕ → ℝ) :
    IsPDRealSeq γ ↔
      ∀ k : ℕ, (Matrix.of fun i j : Fin (k + 1) ↦ (γ (i.1 + j.1) : ℂ)).PosSemidef := by
  refine ⟨fun hγ k ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [Matrix.conjTranspose_apply, Nat.add_comm], fun x ↦ ?_⟩,
    fun h k c ↦ ?_⟩
  · let c : Fin (k + 1) → ℂ := fun i ↦ star (x i)
    have h0 : (0 : ℂ) ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (γ (i.1 + j.1) : ℂ) * c i * star (c j) :=
      Complex.nonneg_iff.mpr ⟨hγ k c, (hankel_quadForm_im_eq_zero γ k c).symm⟩
    refine h0.trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [star_star]; ring
  · let x : Fin (k + 1) → ℂ := fun i ↦ star (c i)
    refine (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (h k)).2 x)).1
      |>.trans_eq (congrArg Complex.re ?_)
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, x, star_star,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isPDRealSeq_pow {γ : ℕ → ℝ} (hγ : IsPDRealSeq γ) (m : ℕ) :
    IsPDRealSeq (fun n ↦ γ n ^ m) := by
  rw [isPDRealSeq_iff_posSemidef] at hγ ⊢
  intro k
  have heq : (Matrix.of fun i j : Fin (k + 1) ↦ ((γ (i.1 + j.1) ^ m : ℝ) : ℂ)) =
      fun i j ↦ (Matrix.of fun a b : Fin (k + 1) ↦ (γ (a.1 + b.1) : ℂ)) i j ^ m := by
    ext i j; simp [Complex.ofReal_pow]
  exact heq ▸ (hγ k).hadamard_pow m

private lemma isPDRealSeq_of_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {r : X → ℝ} (hint : ∀ n : ℕ, Integrable (fun x ↦ r x ^ n) μ) :
    IsPDRealSeq (fun n ↦ ∫ x, r x ^ n ∂μ) := by
  intro k c
  have hre : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        ((∫ x, r x ^ (i.1 + j.1) ∂μ : ℝ) : ℂ) * c i * star (c j)).re =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (c i * star (c j)).re * ∫ x, r x ^ (i.1 + j.1) ∂μ := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Complex.re_ofReal_mul, mul_comm]
  rw [hre]
  have hint_ij (i j : Fin (k + 1)) :
      Integrable (fun x ↦ (c i * star (c j)).re * r x ^ (i.1 + j.1)) μ :=
    (hint (i.1 + j.1)).const_mul _
  have hsum_int : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (c i * star (c j)).re * ∫ x, r x ^ (i.1 + j.1) ∂μ) =
      ∫ x, ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (c i * star (c j)).re * r x ^ (i.1 + j.1) ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  rw [hsum_int]
  refine integral_nonneg fun x ↦ ?_
  let z : ℂ := ∑ i : Fin (k + 1), c i * (r x : ℂ) ^ i.1
  have hz : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (c i * star (c j)).re * r x ^ (i.1 + j.1)) = (z * star z).re := by
    have hstar : star z = ∑ j : Fin (k + 1), star (c j) * (r x : ℂ) ^ j.1 := by
      simp [z, star_sum]
    rw [hstar, Fintype.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : c i * (r x : ℂ) ^ i.1 * (star (c j) * (r x : ℂ) ^ j.1) =
        ((r x ^ (i.1 + j.1) : ℝ) : ℂ) * (c i * star (c j)) := by
      rw [Complex.ofReal_pow, pow_add]; ring
    rw [h1, Complex.re_ofReal_mul, mul_comm]
  rw [hz, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg z

private lemma isPDRealSeq_norm_pow_sq_of_isStarNormal
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : K →L[ℂ] K} [IsStarNormal N] (ξ : K) :
    IsPDRealSeq (fun n ↦ ‖(N ^ n) ξ‖ ^ 2) := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · intro k c
    simp [Subsingleton.elim ((N ^ _) ξ) 0]
  set μ : Measure (spectrum ℂ N) := N.diagMeasure ξ
  have hmom (n : ℕ) : ‖(N ^ n) ξ‖ ^ 2 =
      ∫ x : spectrum ℂ N, (‖(x : ℂ)‖ ^ 2) ^ n ∂μ := by
    let f : C(spectrum ℂ N, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ N)
    have hcfc : cfcHom (a := N) ‹_› (f ^ n) = N ^ n := by
      rw [map_pow, cfcHom_id]
    rw [← hcfc, ← N.integral_norm_sq_diagMeasure ξ (f ^ n)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖(x : ℂ) ^ n‖ ^ 2 = (‖(x : ℂ)‖ ^ 2) ^ n
    rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  have heq : (fun n : ℕ ↦ ‖(N ^ n) ξ‖ ^ 2) =
      fun n ↦ ∫ x : spectrum ℂ N, (‖(x : ℂ)‖ ^ 2) ^ n ∂μ := funext hmom
  rw [heq]
  refine isPDRealSeq_of_integral μ fun n ↦ ?_
  refine (integrable_const ((‖N‖ ^ 2) ^ n)).mono'
    (((continuous_subtype_val.norm.pow 2).pow n).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) n)]
  exact pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ (norm_nonneg _) (spectrum.norm_le_norm_of_mem z.2) 2) n

private lemma hasSum_quadForm_entire {γ a : ℕ → ℝ} {Φ : ℂ → ℂ}
    (ha : ∀ m : ℕ, 0 ≤ a m) (hpd : IsPDRealSeq γ)
    (hsum : ∀ z : ℂ, HasSum (fun m : ℕ ↦ (a m : ℂ) * z ^ m) (Φ z))
    (k : ℕ) (c : Fin (k + 1) → ℂ) :
    0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      Φ (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re := by
  have hterm_nonneg (m : ℕ) : 0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (a m : ℂ) * (γ (i.1 + j.1) : ℂ) ^ m * c i * star (c j)).re := by
    have hpow := isPDRealSeq_pow hpd m k c
    have heq : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          (a m : ℂ) * (γ (i.1 + j.1) : ℂ) ^ m * c i * star (c j)).re =
        a m * (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          ((γ (i.1 + j.1) ^ m : ℝ) : ℂ) * c i * star (c j)).re := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul]
      congr 1
      refine congrArg Complex.re
        (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Complex.ofReal_pow]
    rw [heq]
    exact mul_nonneg (ha m) hpow
  have hhasSum_quad : HasSum (fun m : ℕ ↦ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (a m : ℂ) * (γ (i.1 + j.1) : ℂ) ^ m * c i * star (c j)).re)
      (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        Φ (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re := by
    refine Complex.reCLM.hasSum ?_
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    simpa [mul_assoc] using
      ((hsum (γ (i.1 + j.1) : ℂ)).mul_right (c i)).mul_right (star (c j))
  exact hhasSum_quad.nonneg hterm_nonneg

/-- **Unconditional converse of Stochel's problem**: for every bounded subnormal operator
`T : H →L[ℂ] H` (without assuming `‖T‖ ≤ 1`) and every `Φ` satisfying
`IsNonconstEntireNonnegTaylor Φ`, the sequence `n ↦ Φ(‖T^n h‖²)` is positive definite for every
vector `h : H`. -/
theorem IsSubnormal.entire_norm_pow_sq_posSemidef
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (hT : T.IsSubnormal) {Φ : ℂ → ℂ} (hΦ : IsNonconstEntireNonnegTaylor Φ)
    (h : H) (k : ℕ) (c : Fin (k + 1) → ℂ) :
    0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      Φ ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)).re := by
  obtain ⟨a, ha, _, hsum⟩ := (isNonconstEntireNonnegTaylor_iff_exists_hasSum Φ).mp hΦ
  have hpd_base : IsPDRealSeq (fun n ↦ ‖(T ^ n) h‖ ^ 2) := by
    obtain ⟨K, _, _, _, ι, N, hN⟩ := T.isSubnormal_iff.mp hT
    have : IsStarNormal N := hN.isStarNormal
    have hnorm : (fun n : ℕ ↦ ‖(T ^ n) h‖ ^ 2) = fun n ↦ ‖(N ^ n) (ι h)‖ ^ 2 := by
      ext n; rw [← ι.norm_map ((T ^ n) h), ← hN.pow n h]
    rw [hnorm]
    exact isPDRealSeq_norm_pow_sq_of_isStarNormal (ι h)
  exact hasSum_quadForm_entire ha hpd_base hsum k c

/-- **Sharpness of contractivity in Stochel's problem**: there exists a bounded operator `T` on
`ℓ²(ℕ)` (with `‖T‖ = √2 > 1`) such that `n ↦ exp(‖T^n h‖²)` is positive definite for every
`h ∈ ℓ²(ℕ)`, yet `T` is not subnormal. -/
theorem exists_not_isSubnormal_entire_posSemidef :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ (h : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) (c : Fin (k + 1) → ℂ),
        0 ≤ (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          Complex.exp ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)).re) ∧
      ¬ T.IsSubnormal := by
  let w : ℕ → ℝ := fun n ↦ Real.sqrt (((n : ℝ) + 2) / ((n : ℝ) + 1))
  have hw_nonneg (n : ℕ) : 0 ≤ w n := Real.sqrt_nonneg _
  have hw_sq (n : ℕ) : w n ^ 2 = ((n : ℝ) + 2) / ((n : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hw_le (n : ℕ) : w n ≤ Real.sqrt 2 := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  let A : ℕ → (ℂ →L[ℂ] ℂ) := fun n ↦ (w n : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hA_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖A n‖) := by
    refine ⟨Real.sqrt 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [A, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg n), norm_id,
      mul_one]
    exact hw_le n
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.shiftDiagCLM (-1) A hA_bdd
  have hT_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : (T x) (n + 1) = (w n : ℂ) * x n := by
    have h := lp.shiftDiagCLM_apply_diagIndex (-1) A hA_bdd x n
    rw [lp.diagIndex_of_neg (by norm_num : (-1 : ℤ) < 0)] at h
    simpa [T, A] using h
  have hT_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) : (T x) 0 = 0 :=
    lp.shiftDiagCLM_apply_of_lt_neg (by norm_num : (-1 : ℤ) < 0) A hA_bdd x (by norm_num)
  have hpow_succ_apply (m : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      (T ^ (m + 1)) x = T ((T ^ m) x) := by
    rw [pow_succ', mul_apply_eq_comp]
  have hpow_coord (m : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      (∀ r < m, ((T ^ m) x) r = 0) ∧
        ∀ n : ℕ, ((T ^ m) x) (n + m) =
          (∏ l ∈ Finset.range m, (w (n + l) : ℂ)) * x n := by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨fun r hr ↦ ?_, fun n ↦ ?_⟩
      · rcases r with _ | r
        · rw [hpow_succ_apply, hT_zero]
        · rw [hpow_succ_apply, hT_succ, ih.1 r (by omega), mul_zero]
      · rw [hpow_succ_apply, show n + (m + 1) = (n + m) + 1 by omega,
          hT_succ, ih.2 n, Finset.prod_range_succ, ← mul_assoc, mul_comm (w (n + m) : ℂ),
          mul_assoc]
  have hprod_sq (n m : ℕ) :
      (∏ l ∈ Finset.range m, w (n + l)) ^ 2 = ((n + m : ℝ) + 1) / ((n : ℝ) + 1) := by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_pow, Nat.cast_zero, add_zero]
      exact (div_self (by positivity)).symm
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, hw_sq, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (n : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have hnorm_pow (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
      ‖(T ^ m) x‖ ^ 2 = ‖x‖ ^ 2 + (m : ℝ) * ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
    have hx_sum : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    have hTm_sum : HasSum (fun k : ℕ ↦ ‖((T ^ m) x) k‖ ^ 2) (‖(T ^ m) x‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((T ^ m) x)
    have hshift : HasSum (fun n : ℕ ↦ ‖((T ^ m) x) (n + m)‖ ^ 2) (‖(T ^ m) x‖ ^ 2) := by
      have hsplit := (hasSum_nat_add_iff' m).mpr hTm_sum
      have hbot : ∑ i ∈ Finset.range m, ‖((T ^ m) x) i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [(hpow_coord m x).1 i (Finset.mem_range.mp hi)]
      simpa [hbot] using hsplit
    have hterm (n : ℕ) : ‖((T ^ m) x) (n + m)‖ ^ 2 =
        ‖x n‖ ^ 2 + (m : ℝ) * ((1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) := by
      rw [(hpow_coord m x).2 n, norm_mul, mul_pow]
      have hp : ‖∏ l ∈ Finset.range m, (w (n + l) : ℂ)‖ = ∏ l ∈ Finset.range m, w (n + l) := by
        rw [norm_prod]
        exact Finset.prod_congr rfl fun l _ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hw_nonneg _)]
      rw [hp, hprod_sq, show ((n + m : ℝ) + 1) / ((n : ℝ) + 1) =
        1 + (m : ℝ) * (1 / ((n : ℝ) + 1)) by field_simp; ring]
      ring
    have hd_sum : Summable fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hx_sum.summable
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      nlinarith [sq_nonneg ‖x n‖]
    refine hshift.unique ?_
    simp_rw [hterm]
    exact hx_sum.add (hd_sum.hasSum.mul_left (m : ℝ))
  refine ⟨T, fun h k c ↦ ?_, fun hsub ↦ ?_⟩
  · let D : ℝ := ∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖h n‖ ^ 2
    let R : ℝ := Real.exp D
    let z : ℂ := ∑ i : Fin (k + 1), c i * (R : ℂ) ^ i.1
    have heq : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          Complex.exp ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) * c i * star (c j)) =
        (Real.exp (‖h‖ ^ 2) : ℂ) * (z * star z) := by
      have hstar_z : star z = ∑ j : Fin (k + 1), star (c j) * (R : ℂ) ^ j.1 := by
        simp [z, star_sum]
      rw [hstar_z, Fintype.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Complex.exp ((‖(T ^ (i.1 + j.1)) h‖ ^ 2 : ℝ) : ℂ) =
          (Real.exp (‖h‖ ^ 2) : ℂ) * (R : ℂ) ^ i.1 * (R : ℂ) ^ j.1 := by
        rw [hnorm_pow h (i.1 + j.1),
          show (∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖h n‖ ^ 2) = D from rfl,
          ← Complex.ofReal_exp, Nat.cast_add, add_mul, Real.exp_add, Real.exp_add,
          Real.exp_nat_mul, Real.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_pow]
        dsimp only [R]
        ring
      rw [hexp]
      ring
    rw [heq, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact mul_nonneg (Real.exp_nonneg _) (Complex.normSq_nonneg z)
  · have hpara := hsub.isParanormal
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
    have he₀ : ‖e₀‖ ^ 2 = 1 := by
      have h0 : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
      rw [h0, one_pow]
    have hD_e₀ : (∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖e₀ n‖ ^ 2) = 1 := by
      rw [tsum_eq_single 0]
      · simp [e₀]
      · intro n hn; simp [e₀, hn]
    have hTe₀ : ‖T e₀‖ ^ 2 = 2 := by
      have h1 := hnorm_pow e₀ 1
      rw [pow_one, he₀, hD_e₀] at h1
      norm_num at h1 ⊢
      exact h1
    have hT2e₀ : ‖(T ^ 2) e₀‖ ^ 2 = 3 := by
      have h2 := hnorm_pow e₀ 2
      rw [he₀, hD_e₀] at h2
      norm_num at h2 ⊢
      exact h2
    have hineq := (T.isParanormal_iff.mp hpara) e₀
    have hsq_ineq : (‖T e₀‖ ^ 2) ^ 2 ≤ ‖(T ^ 2) e₀‖ ^ 2 * ‖e₀‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hineq 2
      simpa [mul_pow] using h1
    rw [hTe₀, hT2e₀, he₀] at hsq_ineq
    norm_num at hsq_ineq

end StochelConjecture

end ContinuousLinearMap
