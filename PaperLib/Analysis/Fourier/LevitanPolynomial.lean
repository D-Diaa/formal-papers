module

public import PaperLib.Analysis.Fourier.Bernstein.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.Fourier.AbsFourierSeries
import PaperLib.Analysis.Fourier.PaleyWienerEntire
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.TwoSided
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.PSeries

/-!
# Levitan's Trigonometric Polynomials, Bernstein's Inequality, and Completeness of $B_\alpha$

This module develops Levitan's trigonometric polynomial approximation in the Bernstein space
`PaperLib.Complex.BernsteinSpace α` ($B_\alpha$), Bernstein's sharp derivative inequality on
$\mathbb{R}$ and horizontal strips, the real-line $C^\infty$ iterated-derivative characterization
of $B_\alpha$, Montel normal-family compactness, and Banach completeness of $B_\alpha$ under
standard Lean axioms.

## Main definitions

* `PaperLib.Complex.BernsteinSpace.levitanCoeff`, `PaperLib.Complex.BernsteinSpace.levitanPoly`,
  `PaperLib.Complex.BernsteinSpace.derivCLM`

## Main results

* `PaperLib.Complex.BernsteinSpace.hasSum_sinc_sq_add_pi_mul`,
  `PaperLib.Complex.BernsteinSpace.tsum_sinc_sq_add_pi_mul`,
  `PaperLib.Complex.BernsteinSpace.levitanPoly_apply_real`,
  `PaperLib.Complex.BernsteinSpace.norm_levitanPoly_le`,
  `PaperLib.Complex.BernsteinSpace.tendstoUniformlyOn_levitanPoly_succ`,
  `PaperLib.Complex.BernsteinSpace.tendstoUniformlyOn_levitanPoly`
* `PaperLib.Complex.BernsteinSpace.norm_deriv_real_le`,
  `PaperLib.Complex.BernsteinSpace.norm_derivCLM_le`,
  `PaperLib.Complex.BernsteinSpace.norm_derivCLM_expChar`,
  `PaperLib.Complex.BernsteinSpace.norm_derivCLM_eq`,
  `PaperLib.Complex.BernsteinSpace.norm_iteratedDeriv_real_le`,
  `PaperLib.Complex.BernsteinSpace.norm_iteratedDeriv_le`,
  `PaperLib.Complex.BernsteinSpace.lipschitzWith_real`,
  `PaperLib.Complex.BernsteinSpace.uniformContinuous_real`,
  `PaperLib.Complex.BernsteinSpace.exists_bernsteinSpace_of_iteratedDeriv_le`,
  `PaperLib.Complex.BernsteinSpace.exists_bernsteinSpace_iff_iteratedDeriv_le`
* `PaperLib.Complex.BernsteinSpace.tendstoUniformlyOn_closedBall_iteratedDeriv`,
  `PaperLib.Complex.BernsteinSpace.tendstoUniformlyOn_strip_iteratedDeriv`,
  `PaperLib.Complex.BernsteinSpace.exists_subseq_compactConv`,
  `PaperLib.Complex.BernsteinSpace.instCompleteSpace`

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  DOI `10.1007/978-3-662-02888-9`.
* B. Ya. Levin, *Lectures on Entire Functions*, AMS Translations of Mathematical Monographs 150,
  1996, DOI `10.1090/mmono/150`.
* Q. I. Rahman and Q. M. Tariq, *On Bernstein's inequality for entire functions of exponential
  type*, J. Math. Anal. Appl. 359 (2009), 168–180, DOI `10.1016/j.jmaa.2009.05.035`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal Real Interval ContDiff

namespace PaperLib.Complex

open _root_.Complex

namespace BernsteinSpace

/-! ### 1. Levitan's Trigonometric Polynomials and Bernstein's Inequality -/

section LevitanAndBernstein

/-- The `k`-th Levitan Fourier coefficient of `φ : BernsteinSpace α` of order `n`:
`(1 / (2π)) * ∫ x : ℝ, exp (-I * k * α * x / n) * sinc (α * x / (2n)) ^ 2 * φ x`. -/
def levitanCoeff (α : ℝ) (n : ℕ) (φ : BernsteinSpace α) (k : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ) * (x : ℂ) / (n : ℂ)) *
      ((Real.sinc (α * x / (2 * (n : ℝ))) : ℝ) : ℂ) ^ 2 * φ (x : ℂ)

/-- Definitional unfolding of `PaperLib.Complex.BernsteinSpace.levitanCoeff`. -/
theorem levitanCoeff_def (α : ℝ) (n : ℕ) (φ : BernsteinSpace α) (k : ℤ) :
    levitanCoeff α n φ k =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ) * (x : ℂ) / (n : ℂ)) *
          ((Real.sinc (α * x / (2 * (n : ℝ))) : ℝ) : ℂ) ^ 2 * φ (x : ℂ) := by rfl

private lemma abs_mul_div_le_of_mem_Icc {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(n : ℤ)) n) : |(k : ℝ) * α / (n : ℝ)| ≤ α := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_abs : |(k : ℝ)| ≤ (n : ℝ) := by
    have h1 := Finset.mem_Icc.mp hk
    exact abs_le.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos hn_pos, div_le_iff₀ hn_pos, mul_comm α]
  exact mul_le_mul_of_nonneg_right hk_abs hα

/-- The `n`-th **Levitan trigonometric polynomial** of `φ : BernsteinSpace α` (`0 ≤ α`, `1 ≤ n`),
constructed directly inside `BernsteinSpace α` as a finite linear combination of characters
`expChar α (k * α / n)`. -/
def levitanPoly (α : ℝ) (hα : 0 ≤ α) (n : ℕ) (hn : 1 ≤ n) (φ : BernsteinSpace α) :
    BernsteinSpace α :=
  ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).attach,
    (((α / (n : ℝ) : ℝ) : ℂ) * levitanCoeff α n φ k.1) •
      expChar α ((k.1 : ℝ) * α / (n : ℝ)) hα (abs_mul_div_le_of_mem_Icc hα hn k.2)

/-- Explicit evaluation formula for `levitanPoly α hα n hn φ z`. -/
@[simp, grind =] theorem levitanPoly_apply (α : ℝ) (hα : 0 ≤ α) (n : ℕ) (hn : 1 ≤ n)
    (φ : BernsteinSpace α) (z : ℂ) :
    levitanPoly α hα n hn φ z =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((α / (n : ℝ) : ℝ) : ℂ) * levitanCoeff α n φ k *
          Complex.exp (Complex.I * (k : ℂ) * (α : ℂ) * z / (n : ℂ)) := by
  dsimp only [levitanPoly]
  rw [sum_apply, ← Finset.sum_attach (Finset.Icc (-(n : ℤ)) n)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, expChar_apply]; congr 2; push_cast; ring

private lemma sincSq_mollifier_bound {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (φ : BernsteinSpace β) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ,
      ‖φ z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2‖ ≤
        D * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((β + 2 * δ) * |z.im|) := by
  obtain ⟨Cs, hCs, hCs_bd⟩ := Complex.exists_norm_sinc_le_inv_add_one_mul_exp_im
  let m : ℝ := min δ 1
  have hm_pos : 0 < m := lt_min hδ zero_lt_one
  refine ⟨‖φ‖ * (Cs * m⁻¹) ^ 2, by positivity, fun z ↦ ?_⟩
  have hnorm_δz : ‖(δ : ℂ) * z‖ = δ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have him_δz : |((δ : ℂ) * z).im| = δ * |z.im| := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
      abs_of_pos hδ]
  have hm_le : m * (1 + ‖z‖) ≤ 1 + ‖(δ : ℂ) * z‖ := by
    rw [hnorm_δz]; nlinarith [min_le_right δ 1, min_le_left δ 1, norm_nonneg z]
  have hinv_le : (1 + ‖(δ : ℂ) * z‖)⁻¹ ≤ m⁻¹ * (1 + ‖z‖)⁻¹ := by
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + ‖(δ : ℂ) * z‖)]
    calc (1 : ℝ) = m⁻¹ * (1 + ‖z‖)⁻¹ * (m * (1 + ‖z‖)) := by
            field_simp [hm_pos.ne', (by positivity : 1 + ‖z‖ ≠ 0)]
      _ ≤ m⁻¹ * (1 + ‖z‖)⁻¹ * (1 + ‖(δ : ℂ) * z‖) := by gcongr
  have hsinc1 : ‖PaperLib.Complex.sinc ((δ : ℂ) * z)‖ ≤
      Cs * m⁻¹ * (1 + ‖z‖)⁻¹ * Real.exp (δ * |z.im|) := by
    calc ‖PaperLib.Complex.sinc ((δ : ℂ) * z)‖
        ≤ Cs * (1 + ‖(δ : ℂ) * z‖)⁻¹ * Real.exp |((δ : ℂ) * z).im| := hCs_bd ((δ : ℂ) * z)
      _ ≤ Cs * (m⁻¹ * (1 + ‖z‖)⁻¹) * Real.exp (δ * |z.im|) := by rw [him_δz]; gcongr
      _ = Cs * m⁻¹ * (1 + ‖z‖)⁻¹ * Real.exp (δ * |z.im|) := by ring
  have hsinc2 : ‖PaperLib.Complex.sinc ((δ : ℂ) * z) ^ 2‖ ≤
      (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp (2 * δ * |z.im|) := by
    rw [norm_pow]
    calc ‖PaperLib.Complex.sinc ((δ : ℂ) * z)‖ ^ 2
        ≤ (Cs * m⁻¹ * (1 + ‖z‖)⁻¹ * Real.exp (δ * |z.im|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsinc1 2
      _ = (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp (2 * δ * |z.im|) := by
          rw [mul_pow, mul_pow, inv_pow, ← Real.exp_nat_mul]
          congr 1; push_cast; ring_nf
  have hexp_sum : Real.exp (β * |z.im|) * Real.exp (2 * δ * |z.im|) =
      Real.exp ((β + 2 * δ) * |z.im|) := by rw [← Real.exp_add]; congr 1; ring
  calc ‖φ z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2‖
      = ‖φ z‖ * ‖(PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2‖ := norm_mul _ _
    _ ≤ (Real.exp (β * |z.im|) * ‖φ‖) *
          ((Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp (2 * δ * |z.im|)) :=
        mul_le_mul (norm_apply_le_exp_im hβ φ z) hsinc2 (norm_nonneg _) (by positivity)
    _ = ‖φ‖ * (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ *
          (Real.exp (β * |z.im|) * Real.exp (2 * δ * |z.im|)) := by ring
    _ = ‖φ‖ * (Cs * m⁻¹) ^ 2 * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((β + 2 * δ) * |z.im|) := by
        rw [hexp_sum]

private lemma summable_int_inv_one_add_mul_sq {T : ℝ} (hT : 0 < T) :
    Summable fun m : ℤ ↦ ((1 + |(m : ℝ)| * T) ^ 2)⁻¹ := by
  have hbase : Summable fun m : ℤ ↦ (1 + (m : ℝ) ^ 2)⁻¹ := by
    refine (TauCeti.hasSum_int_inv_sq.summable.add
      (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun m hm ↦ by
        simp at hm; simp [hm] : Summable fun m : ℤ ↦ if m = 0 then (1 : ℝ) else 0)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte, add_zero]; exact inv_anti₀ (by positivity) (by nlinarith)
  let c : ℝ := min 1 (T ^ 2)
  have _hc : 0 < c := lt_min zero_lt_one (sq_pos_of_pos hT)
  refine (hbase.mul_left c⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have h1 : c * (1 + (m : ℝ) ^ 2) ≤ (1 + |(m : ℝ)| * T) ^ 2 := by
    have hcross : 0 ≤ 2 * |(m : ℝ)| * T := by positivity
    nlinarith [min_le_left (1 : ℝ) (T ^ 2), min_le_right (1 : ℝ) (T ^ 2), sq_abs (m : ℝ)]
  rw [← mul_inv]; exact inv_anti₀ (by positivity) h1

private lemma inv_one_add_norm_shift_le {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T)
    {z : ℂ} (hz : |z.re| ≤ R) (m : ℤ) :
    ((1 + ‖z + ((m : ℝ) * T : ℂ)‖) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((1 + |(m : ℝ)| * T) ^ 2)⁻¹ := by
  have htri : |(m : ℝ)| * T ≤ |z.re| + ‖z + ((m : ℝ) * T : ℂ)‖ := by
    have hre : |z.re + (m : ℝ) * T| ≤ ‖z + ((m : ℝ) * T : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z + ((m : ℝ) * T : ℂ))
    have hsub : |(m : ℝ)| * T - |z.re| ≤ |z.re + (m : ℝ) * T| := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * T) (-z.re)
      simpa [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hT] using this
    linarith
  have hmul : 1 + |(m : ℝ)| * T ≤ (1 + R) * (1 + ‖z + ((m : ℝ) * T : ℂ)‖) := by
    nlinarith [norm_nonneg (z + ((m : ℝ) * T : ℂ))]
  have hsq : (1 + |(m : ℝ)| * T) ^ 2 ≤ (1 + R) ^ 2 * (1 + ‖z + ((m : ℝ) * T : ℂ)‖) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hmul 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

private lemma integral_exp_mul_sincSq_eq_zero {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (φ : BernsteinSpace β) {ξ : ℝ} (hξ : β + 2 * δ ≤ |ξ|) :
    (∫ x : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
      (φ (x : ℂ) * (PaperLib.Complex.sinc ((δ : ℂ) * (x : ℂ))) ^ 2)) = 0 := by
  have hint_pos : ∀ {η : ℝ}, β + 2 * δ ≤ η → ∀ (ψ : BernsteinSpace β),
      (∫ x : ℝ, Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ)) *
        (ψ (x : ℂ) * (PaperLib.Complex.sinc ((δ : ℂ) * (x : ℂ))) ^ 2)) = 0 := fun {η} hη ψ ↦ by
    obtain ⟨D', hD', hbd'⟩ := sincSq_mollifier_bound hβ hδ ψ
    let g : ℂ → ℂ := fun z ↦
      Complex.exp (-Complex.I * (η : ℂ) * z) * (ψ z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2)
    have hg_diff : Differentiable ℂ g :=
      (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).mul
        (ψ.differentiable.mul
          ((PaperLib.Complex.differentiable_sinc.comp
            (differentiable_id.const_mul (δ : ℂ))).pow 2))
    have hg_bd : ∀ z : ℂ, z.im ≤ 0 → ‖g z‖ ≤ D' * ((1 + ‖z‖) ^ 2)⁻¹ := fun z hz ↦ by
      dsimp only [g]
      have hre : (-Complex.I * (η : ℂ) * z).re = η * z.im := by simp [mul_re, mul_im]
      rw [norm_mul, Complex.norm_exp, hre]
      have h1 := hbd' z; rw [abs_of_nonpos hz] at h1
      have hexp : Real.exp (η * z.im) * Real.exp ((β + 2 * δ) * -z.im) =
          Real.exp ((η - (β + 2 * δ)) * z.im) := by rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (η * z.im) * ‖ψ z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2‖
          ≤ Real.exp (η * z.im) *
              (D' * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((β + 2 * δ) * -z.im)) := by gcongr
        _ = D' * ((1 + ‖z‖) ^ 2)⁻¹ *
              (Real.exp (η * z.im) * Real.exp ((β + 2 * δ) * -z.im)) := by ring
        _ = D' * ((1 + ‖z‖) ^ 2)⁻¹ * Real.exp ((η - (β + 2 * δ)) * z.im) := by rw [hexp]
        _ ≤ D' * ((1 + ‖z‖) ^ 2)⁻¹ * 1 := by
            gcongr; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) hz)
        _ = D' * ((1 + ‖z‖) ^ 2)⁻¹ := mul_one _
    have hg_int : Integrable (fun x : ℝ ↦ g (x : ℂ)) volume :=
      (integrable_inv_one_add_sq.const_mul D').mono'
        (hg_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (.of_forall fun x ↦ (hg_bd (x : ℂ) (by simp)).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by
            rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg x, sq_abs x])) hD'))
    exact PaleyWiener.integral_real_eq_zero_of_lowerHalfPlane_bound hD'
      (fun z _ ↦ hg_diff.differentiableAt) hg_int hg_bd
  rcases le_abs.mp hξ with hpos | hneg
  · exact hint_pos hpos φ
  · let φneg : BernsteinSpace β :=
      ⟨fun z ↦ φ (-z),
        isExponentialTypeLE_iff.mpr ⟨φ.differentiable.comp differentiable_neg, fun ε hε ↦
          let ⟨C, hC, hb⟩ := (isExponentialTypeLE_iff.mp φ.isExponentialTypeLE).2 ε hε
          ⟨C, hC, fun z ↦ by simpa [norm_neg] using hb (-z)⟩⟩,
        let ⟨M, hM⟩ := φ.bddAbove_range_norm_real
        ⟨M, by rintro _ ⟨x, rfl⟩; simpa [Complex.ofReal_neg] using hM ⟨-x, rfl⟩⟩⟩
    rw [← MeasureTheory.integral_neg_eq_self]
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans (hint_pos hneg φneg)
    have hsinc_neg : PaperLib.Complex.sinc ((δ : ℂ) * ((-x : ℝ) : ℂ)) =
        PaperLib.Complex.sinc ((δ : ℂ) * (x : ℂ)) := by
      rw [Complex.ofReal_neg, mul_neg, PaperLib.Complex.sinc_neg]
    have hexp_neg : Complex.exp (-Complex.I * (ξ : ℂ) * ((-x : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((-ξ : ℝ) : ℂ) * (x : ℂ)) := by congr 1; push_cast; ring
    have hφneg : φneg (x : ℂ) = φ ((-x : ℝ) : ℂ) := by
      dsimp only [φneg]; rw [coe_mk, Complex.ofReal_neg]
    rw [hexp_neg, hsinc_neg, hφneg]

private lemma periodized_sincSq_eq_sum {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (N : ℕ)
    (hβN : β ≤ 2 * δ * (N : ℝ)) (φ : BernsteinSpace β) (x : ℝ) :
    HasSum
      (fun m : ℤ ↦ φ ((x + (m : ℝ) * (Real.pi / δ) : ℝ) : ℂ) *
        ((Real.sinc (δ * x + (m : ℝ) * Real.pi) : ℝ) : ℂ) ^ 2)
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((δ / Real.pi : ℝ) : ℂ) *
          (∫ u : ℝ, Complex.exp (-Complex.I * (2 * δ * (k : ℝ) : ℝ) * (u : ℂ)) *
            (φ (u : ℂ) * ((Real.sinc (δ * u) : ℝ) : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (2 * δ * (k : ℝ) : ℝ) * (x : ℂ))) := by
  let r : ℝ := Real.pi / (2 * δ)
  have hr : 0 < r := by positivity
  have h2r : 2 * r = Real.pi / δ := by dsimp [r]; field_simp [hδ.ne']
  let fδ : ℂ → ℂ := fun z ↦ φ z * (PaperLib.Complex.sinc ((δ : ℂ) * z)) ^ 2
  have hfδ_diff : Differentiable ℂ fδ :=
    φ.differentiable.mul
      ((PaperLib.Complex.differentiable_sinc.comp (differentiable_id.const_mul (δ : ℂ))).pow 2)
  obtain ⟨D, hD, hfδ_bd⟩ := sincSq_mollifier_bound hβ hδ φ
  let F : ℤ → ℂ → ℂ := fun m z ↦ fδ (z + (((m : ℝ) * (2 * r) : ℝ) : ℂ))
  have hF_diff : ∀ m : ℤ, Differentiable ℂ (F m) := fun m ↦
    hfδ_diff.comp (differentiable_id.add_const _)
  have hF_bd : ∀ (R : ℝ), 0 ≤ R → ∀ (m : ℤ) (z : ℂ), |z.re| ≤ R → |z.im| ≤ 1 / 2 →
      ‖F m z‖ ≤ D * Real.exp ((β + 2 * δ) * (1 / 2)) * (1 + R) ^ 2 *
        ((1 + |(m : ℝ)| * (2 * r)) ^ 2)⁻¹ := fun R hR m z hre him ↦ by
    have him' : |(z + (((m : ℝ) * (2 * r) : ℝ) : ℂ)).im| ≤ 1 / 2 := by simpa using him
    have h1 := hfδ_bd (z + (((m : ℝ) * (2 * r) : ℝ) : ℂ))
    have h2 : Real.exp ((β + 2 * δ) * |(z + (((m : ℝ) * (2 * r) : ℝ) : ℂ)).im|) ≤
        Real.exp ((β + 2 * δ) * (1 / 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him' (by positivity))
    have h3 := inv_one_add_norm_shift_le hR (by positivity : 0 < 2 * r) hre m
    calc ‖F m z‖
        ≤ D * ((1 + ‖z + (((m : ℝ) * (2 * r) : ℝ) : ℂ)‖) ^ 2)⁻¹ *
            Real.exp ((β + 2 * δ) * (1 / 2)) := h1.trans (by gcongr)
      _ ≤ D * ((1 + R) ^ 2 * ((1 + |(m : ℝ)| * (2 * r)) ^ 2)⁻¹) *
            Real.exp ((β + 2 * δ) * (1 / 2)) := by
          gcongr; simpa [Complex.ofReal_mul] using h3
      _ = D * Real.exp ((β + 2 * δ) * (1 / 2)) * (1 + R) ^ 2 *
            ((1 + |(m : ℝ)| * (2 * r)) ^ 2)⁻¹ := by ring
  let U : Set ℂ := {z : ℂ | |z.re| < 2 * r + 1 ∧ |z.im| < 1 / 2}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  let P_ℂ : ℂ → ℂ := fun z ↦ ∑' m : ℤ, F m z
  let P : ℝ → ℂ := fun t ↦ P_ℂ (t : ℂ)
  have hP_strip : DifferentiableOn ℂ P_ℂ U :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_int_inv_one_add_mul_sq (by positivity : 0 < 2 * r)).mul_left
        (D * Real.exp ((β + 2 * δ) * (1 / 2)) * (1 + (2 * r + 1)) ^ 2))
      (fun m ↦ (hF_diff m).differentiableOn) hU
      fun m w hw ↦ hF_bd (2 * r + 1) (by positivity) m w hw.1.le hw.2.le
  have hmemU : ∀ t ∈ Icc (0 : ℝ) (2 * r), (t : ℂ) ∈ U := fun t ht ↦
    ⟨by simp [abs_of_nonneg ht.1]; linarith [ht.2], by simp⟩
  have hP_hasDeriv : ∀ t ∈ Icc (0 : ℝ) (2 * r),
      HasDerivAt P (_root_.deriv P_ℂ (t : ℂ)) t := fun t ht ↦
    (hP_strip.differentiableAt (hU.mem_nhds (hmemU t ht))).hasDerivAt.comp_ofReal
  have hP'_cont : ContinuousOn (fun t : ℝ ↦ _root_.deriv P_ℂ (t : ℂ)) (Icc 0 (2 * r)) :=
    ((hP_strip.analyticOnNhd hU).deriv.continuousOn).comp Complex.continuous_ofReal.continuousOn
      hmemU
  have hP_per : Function.Periodic P (2 * r) := fun t ↦ by
    dsimp only [P, P_ℂ]
    rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [F, Equiv.coe_addRight]
    congr 1; push_cast; ring
  have hP_ftc : ∀ t ∈ Icc (0 : ℝ) (2 * r),
      P t - P 0 = ∫ s in (0 : ℝ)..t, _root_.deriv P_ℂ (s : ℂ) := fun t ht ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hP_hasDeriv s (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
      ((hP'_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
        |>.intervalIntegrable)).symm
  have hP_coeff : ∀ k : ℤ, FourierSeries.periodicFourierCoeff r P k =
      ((δ / Real.pi : ℝ) : ℂ) *
        ∫ u : ℝ, Complex.exp (-Complex.I * (2 * δ * (k : ℝ) : ℝ) * (u : ℂ)) * fδ (u : ℂ) := by
    intro k
    have hcoeff_eq : (2 * (r : ℂ))⁻¹ = ((δ / Real.pi : ℝ) : ℂ) := by
      rw [show (2 * (r : ℂ)) = ((2 * r : ℝ) : ℂ) by push_cast; rfl, h2r]
      push_cast; field_simp [hδ.ne', Real.pi_ne_zero]
    rw [FourierSeries.periodicFourierCoeff_def, hcoeff_eq]; congr 1
    let ξ : ℝ := 2 * δ * (k : ℝ)
    have hexp_eq : ∀ t : ℝ,
        Complex.exp (-Complex.I * (t : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := fun t ↦ by
      congr 1; dsimp [ξ, r]; push_cast; field_simp [hδ.ne', Real.pi_ne_zero]
    have hint_f : Integrable
        (fun u : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ)) * fδ (u : ℂ)) volume := by
      refine (integrable_inv_one_add_sq.const_mul D).mono'
        ((by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ))).mul
          (hfδ_diff.continuous.comp Complex.continuous_ofReal)).aestronglyMeasurable
        (.of_forall fun u ↦ ?_)
      rw [norm_mul, show -Complex.I * (ξ : ℂ) * (u : ℂ) = ((-(ξ * u) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hu := hfδ_bd (u : ℂ)
      simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at hu
      refine hu.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hD)
      rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg u, sq_abs u]
    have hsum_int : HasSum
        (fun m : ℤ ↦ ∫ t in (0 : ℝ)..(2 * r),
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * F m (t : ℂ))
        (∫ t in (0 : ℝ)..(2 * r), Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * P t) := by
      let bound : ℤ → ℝ → ℝ := fun m _ ↦
        D * Real.exp ((β + 2 * δ) * (1 / 2)) * (1 + 2 * r) ^ 2 *
          ((1 + |(m : ℝ)| * (2 * r)) ^ 2)⁻¹
      have hsumm_b : Summable fun m : ℤ ↦ bound m 0 :=
        (summable_int_inv_one_add_mul_sq (by positivity : 0 < 2 * r)).mul_left _
      have h1 := MeasureTheory.hasSum_integral_of_dominated_convergence
        (μ := volume.restrict (Ioc 0 (2 * r)))
        (F := fun m t ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * F m (t : ℂ))
        (f := fun t ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * P t) bound
        (fun m ↦ ((by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))).mul
          ((hF_diff m).continuous.comp Complex.continuous_ofReal)).aestronglyMeasurable)
        (fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
          dsimp only [bound]
          rw [norm_mul, show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hF_bd (2 * r) (by positivity) m (t : ℂ)
            (by simp [abs_of_nonneg ht.1.le, ht.2]) (by simp))
        (.of_forall fun _ ↦ hsumm_b)
        (integrableOn_const (C := ∑' m : ℤ, bound m 0) (hs := measure_Ioc_lt_top.ne))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          (Summable.of_norm (hsumm_b.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
            hF_bd (2 * r) (by positivity) m (t : ℂ)
              (by simp [abs_of_nonneg ht.1.le, ht.2]) (by simp))).hasSum.mul_left _)
      simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * r)] using h1
    have hsum_full : HasSum
        (fun m : ℤ ↦ ∫ t in (0 : ℝ)..(2 * r),
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * F m (t : ℂ))
        (∫ u : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ)) * fδ (u : ℂ)) := by
      let G : ℝ → ℂ := fun u ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ)) * fδ (u : ℂ)
      have hper_int := (hint_f.comp_mul_left' (by positivity : (2 * r : ℝ) ≠ 0))
        |>.hasSum_intervalIntegral_comp_add_int.const_smul (2 * r : ℝ)
      have hfull_eq : (2 * r : ℝ) • ∫ s : ℝ, G (2 * r * s) = ∫ u : ℝ, G u := by
        rw [MeasureTheory.Measure.integral_comp_mul_left G (2 * r),
          abs_inv, abs_of_pos (by positivity : 0 < 2 * r), smul_smul,
          mul_inv_cancel₀ (by positivity : (2 * r : ℝ) ≠ 0), one_smul]
      rw [hfull_eq] at hper_int
      refine hper_int.congr_fun fun m ↦ ?_
      have hmul_int : (2 * r : ℝ) • ∫ s in (0 : ℝ)..1, G (2 * r * (s + (m : ℝ))) =
          ∫ t in (0 : ℝ)..(2 * r), G (t + (m : ℝ) * (2 * r)) := by
        have hcomp := intervalIntegral.smul_integral_comp_mul_left
          (f := fun t : ℝ ↦ G (t + (m : ℝ) * (2 * r))) (a := (0 : ℝ)) (b := 1) (2 * r)
        simp only [mul_zero, mul_one] at hcomp; rw [← hcomp]
        congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by congr 1; ring
      rw [hmul_int]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [G, F]
      have hper_exp : Complex.exp (-Complex.I * (ξ : ℂ) * ((t + (m : ℝ) * (2 * r) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
        rw [show -Complex.I * (ξ : ℂ) * ((t + (m : ℝ) * (2 * r) : ℝ) : ℂ) =
          -Complex.I * (ξ : ℂ) * (t : ℂ) +
            ((-(m * k) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
              dsimp [ξ]; rw [h2r]; push_cast; field_simp [hδ.ne']; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper_exp]; push_cast; rfl
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans (hsum_int.unique hsum_full)
    rw [hexp_eq t]
  have hP_four := FourierSeries.hasSum_periodicFourierCoeff_mul_exp hr hP_per
    ((hP'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hP'_cont)) hP_ftc x
  have hvanish : ∀ k : ℤ, k ∉ Finset.Icc (-(N : ℤ)) N →
      FourierSeries.periodicFourierCoeff r P k = 0 := fun k hk ↦ by
    rw [hP_coeff k]
    have hge : β + 2 * δ ≤ |2 * δ * (k : ℝ)| := by
      have hk_gt : (N : ℤ) + 1 ≤ |k| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with h | h
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hk_gt' : (N : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast hk_gt
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]; nlinarith
    rw [integral_exp_mul_sincSq_eq_zero hβ hδ φ hge, mul_zero]
  have hP_eq_sum : P x = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      ((δ / Real.pi : ℝ) : ℂ) *
        (∫ u : ℝ, Complex.exp (-Complex.I * (2 * δ * (k : ℝ) : ℝ) * (u : ℂ)) *
          (φ (u : ℂ) * ((Real.sinc (δ * u) : ℝ) : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (2 * δ * (k : ℝ) : ℝ) * (x : ℂ)) := by
    have hfin : HasSum
        (fun k : ℤ ↦ FourierSeries.periodicFourierCoeff r P k *
          Complex.exp (Complex.I * (x : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ)))
        (∑ k ∈ Finset.Icc (-(N : ℤ)) N, FourierSeries.periodicFourierCoeff r P k *
          Complex.exp (Complex.I * (x : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ))) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by rw [hvanish k hk, zero_mul]
    rw [hP_four.unique hfin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : Complex.I * (x : ℂ) * (Real.pi : ℂ) * (k : ℂ) / (r : ℂ) =
        Complex.I * (2 * δ * (k : ℝ) : ℝ) * (x : ℂ) := by
      dsimp [r]; push_cast; field_simp [hδ.ne', Real.pi_ne_zero]
    rw [hP_coeff k, harg]
    congr 2
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [fδ]; rw [← Complex.ofReal_mul, PaperLib.Complex.sinc_ofReal]
  have hsumm_x : Summable fun m : ℤ ↦ F m (x : ℂ) :=
    Summable.of_norm (((summable_int_inv_one_add_mul_sq (by positivity : 0 < 2 * r)).mul_left
      (D * Real.exp ((β + 2 * δ) * (1 / 2)) * (1 + |x|) ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ hF_bd |x| (abs_nonneg x) m (x : ℂ) (by simp) (by simp))
  have hhas : HasSum (fun m : ℤ ↦ F m (x : ℂ)) (P x) := hsumm_x.hasSum
  rw [hP_eq_sum] at hhas
  refine hhas.congr_fun fun m ↦ ?_
  dsimp only [F, fδ]
  rw [h2r, ← Complex.ofReal_add, ← Complex.ofReal_mul, PaperLib.Complex.sinc_ofReal]
  congr 3; field_simp [hδ.ne']

/-- **Cardinally shifted `sinc²` partition of unity** (`HasSum` form):
`∑' m : ℤ, Real.sinc (u + m * π) ^ 2 = 1` for every `u : ℝ`. -/
theorem hasSum_sinc_sq_add_pi_mul (u : ℝ) :
    HasSum (fun m : ℤ ↦ Real.sinc (u + (m : ℝ) * Real.pi) ^ 2) 1 := by
  have h := periodized_sincSq_eq_sum (β := 0) (δ := 1) le_rfl zero_lt_one 0 (by simp)
    (const 0 le_rfl 1) u
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
    mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, const_apply,
    div_one] at h
  have hint : (∫ x : ℝ, ((Real.sinc x : ℝ) : ℂ) ^ 2) = (Real.pi : ℂ) := by
    have heq : (fun x : ℝ ↦ ((Real.sinc x : ℝ) : ℂ) ^ 2) =
        fun x : ℝ ↦ (((Real.sinc x) ^ 2 : ℝ) : ℂ) := by ext x; push_cast; rfl
    rw [heq]
    exact (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ Real.sinc x ^ 2)).trans
      (by rw [MeasureTheory.integral_sinc_sq])
  have hpi : ((1 / Real.pi : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hint, hpi] at h
  simpa only [Complex.reCLM_apply, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    using Complex.reCLM.hasSum h

/-- **Cardinally shifted `sinc²` partition of unity** (`tsum` form). -/
@[simp] theorem tsum_sinc_sq_add_pi_mul (u : ℝ) :
    ∑' m : ℤ, Real.sinc (u + (m : ℝ) * Real.pi) ^ 2 = 1 :=
  (hasSum_sinc_sq_add_pi_mul u).tsum_eq

/-- **Levitan's real-axis interpolation identity** for `0 < α`, `1 ≤ n`, `φ : BernsteinSpace α`. -/
theorem levitanPoly_apply_real {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    (φ : BernsteinSpace α) (x : ℝ) :
    HasSum
      (fun m : ℤ ↦ φ ((x + (m : ℝ) * (2 * Real.pi * (n : ℝ) / α) : ℝ) : ℂ) *
        ((Real.sinc (α * x / (2 * (n : ℝ)) + (m : ℝ) * Real.pi) : ℝ) : ℂ) ^ 2)
      (levitanPoly α hα.le n hn φ (x : ℂ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let δ : ℝ := α / (2 * (n : ℝ))
  have hδ : 0 < δ := by positivity
  have hβN : α ≤ 2 * δ * (n : ℝ) := by
    have : 2 * δ * (n : ℝ) = α := by dsimp [δ]; field_simp [hn_pos.ne']
    linarith
  have h := periodized_sincSq_eq_sum hα.le hδ n hβN φ x
  have hstep_eq : Real.pi / δ = 2 * Real.pi * (n : ℝ) / α := by
    dsimp [δ]; field_simp [hα.ne', hn_pos.ne']
  have harg_eq : δ * x = α * x / (2 * (n : ℝ)) := by dsimp [δ]; ring
  have hsum_eq :
      (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        ((δ / Real.pi : ℝ) : ℂ) *
          (∫ u : ℝ, Complex.exp (-Complex.I * (2 * δ * (k : ℝ) : ℝ) * (u : ℂ)) *
            (φ (u : ℂ) * ((Real.sinc (δ * u) : ℝ) : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (2 * δ * (k : ℝ) : ℝ) * (x : ℂ))) =
      levitanPoly α hα.le n hn φ (x : ℂ) := by
    rw [levitanPoly_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [levitanCoeff_def]
    have hcoeff : ((δ / Real.pi : ℝ) : ℂ) =
        ((α / (n : ℝ) : ℝ) : ℂ) * (1 / (2 * (Real.pi : ℂ))) := by
      dsimp [δ]; push_cast; field_simp [Real.pi_ne_zero, hn_pos.ne']
    have h2δk_r : (2 * δ * (k : ℝ) : ℝ) = (k : ℝ) * α / (n : ℝ) := by
      dsimp [δ]; field_simp [hn_pos.ne']
    have h2δk_c : ((2 * δ * (k : ℝ) : ℝ) : ℂ) = (k : ℂ) * (α : ℂ) / (n : ℂ) := by
      rw [h2δk_r]; push_cast; rfl
    rw [hcoeff, mul_assoc ((α / (n : ℝ) : ℝ) : ℂ) (1 / (2 * (Real.pi : ℂ)))]
    congr 1
    · congr 2
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      have harg_u : δ * u = α * u / (2 * (n : ℝ)) := by dsimp [δ]; ring
      rw [harg_u, h2δk_c]; ring_nf
    · rw [h2δk_c]; congr 1; ring
  rw [hsum_eq] at h
  exact h.congr_fun fun m ↦ by rw [hstep_eq, harg_eq]

/-- **Contraction bound for Levitan's polynomials**: `‖levitanPoly α hα.le n hn φ‖ ≤ ‖φ‖`. -/
theorem norm_levitanPoly_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (φ : BernsteinSpace α) :
    ‖levitanPoly α hα.le n hn φ‖ ≤ ‖φ‖ := by
  rw [norm_le_iff (norm_nonneg φ)]; intro x
  have hhas := levitanPoly_apply_real hα hn φ x
  have h1 := hasSum_sinc_sq_add_pi_mul (α * x / (2 * (n : ℝ)))
  have hdom : Summable fun m : ℤ ↦
      ‖φ‖ * Real.sinc (α * x / (2 * (n : ℝ)) + (m : ℝ) * Real.pi) ^ 2 :=
    h1.summable.mul_left ‖φ‖
  have hterm : ∀ m : ℤ,
      ‖φ ((x + (m : ℝ) * (2 * Real.pi * (n : ℝ) / α) : ℝ) : ℂ) *
        ((Real.sinc (α * x / (2 * (n : ℝ)) + (m : ℝ) * Real.pi) : ℝ) : ℂ) ^ 2‖ ≤
        ‖φ‖ * Real.sinc (α * x / (2 * (n : ℝ)) + (m : ℝ) * Real.pi) ^ 2 := fun m ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (norm_apply_real_le φ _) (sq_nonneg _)
  have hnorm_sum := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← hhas.tsum_eq]
  exact ((norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hdom)).trans_eq
    (by rw [tsum_mul_left, h1.tsum_eq, mul_one])

private lemma tendstoLocallyUniformlyOn_levitanPoly_succ {α : ℝ} (hα : 0 < α)
    (φ : BernsteinSpace α) :
    TendstoLocallyUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦ levitanPoly α hα.le (n + 1) (Nat.succ_pos n) φ z)
      φ atTop univ := by
  let F : ℕ → ℂ → ℂ := fun n z ↦ levitanPoly α hα.le (n + 1) (Nat.succ_pos n) φ z
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) univ := fun n ↦
    (levitanPoly α hα.le (n + 1) (Nat.succ_pos n) φ).differentiable.differentiableOn
  have hF_lb : TauCeti.IsLocallyBoundedOn F univ := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨Real.exp (α * max R 0) * ‖φ‖, fun n z hz ↦ ?_⟩
    have him : |z.im| ≤ max R 0 := (Complex.abs_im_le_norm z).trans
      ((by simpa [mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0))
    calc ‖F n z‖ ≤ Real.exp (α * |z.im|) * ‖levitanPoly α hα.le (n + 1) (Nat.succ_pos n) φ‖ :=
          norm_apply_le_exp_im hα.le _ z
      _ ≤ Real.exp (α * max R 0) * ‖φ‖ :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him hα.le))
            (norm_levitanPoly_le hα (Nat.succ_pos n) φ) (norm_nonneg _) (Real.exp_nonneg _)
  have hpt : ∀ z ∈ Set.range ((↑) : ℝ → ℂ), Tendsto (fun n : ℕ ↦ F n z) atTop (𝓝 (φ z)) := by
    rintro _ ⟨x, rfl⟩
    let u : ℕ → ℝ := fun n ↦ α * x / (2 * ((n + 1 : ℕ) : ℝ))
    have hu : Tendsto u atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (α * x / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (α * x / 2)
      exact h0.congr fun n ↦ by
        dsimp [u]; push_cast
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1]
    have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
    let f : ℕ → ℤ → ℂ := fun n m ↦
      φ ((x + (m : ℝ) * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) / α) : ℝ) : ℂ) *
        ((Real.sinc (u n + (m : ℝ) * Real.pi) : ℝ) : ℂ) ^ 2
    let g : ℤ → ℂ := fun m ↦ if m = 0 then φ (x : ℂ) else 0
    simp_rw [show ∀ n : ℕ, F n (x : ℂ) = ∑' m : ℤ, f n m from
      fun n ↦ (levitanPoly_apply_real hα (Nat.succ_pos n) φ x).tsum_eq.symm]
    have hg_tsum : φ (x : ℂ) = ∑' m : ℤ, g m := by simp [g]
    rw [hg_tsum]
    let bound : ℤ → ℝ := fun m ↦ if m = 0 then ‖φ‖ else ‖φ‖ / ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2
    have hbound_sum : Summable bound := by
      have h1 : Summable fun m : ℤ ↦
          if m = 0 then ‖φ‖ else (4 * ‖φ‖ / Real.pi ^ 2) * ((m : ℝ) ^ 2)⁻¹ := by
        refine ((TauCeti.hasSum_int_inv_sq.summable.mul_left (4 * ‖φ‖ / Real.pi ^ 2)).add
          (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun m hm ↦ by
            simp at hm; simp [hm] : Summable fun m : ℤ ↦ if m = 0 then ‖φ‖ else 0)).of_nonneg_of_le
          (fun m ↦ by split_ifs <;> positivity) fun m ↦ ?_
        by_cases hm : m = 0
        · subst hm; simp
        · simp [hm]
      refine h1.of_nonneg_of_le (fun m ↦ by dsimp only [bound]; split_ifs <;> positivity) fun m ↦ ?_
      dsimp only [bound]
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have hsq : (|(m : ℝ)| / 2 * Real.pi) ^ 2 ≤ ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le) 2
        calc ‖φ‖ / ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2
            ≤ ‖φ‖ / (|(m : ℝ)| / 2 * Real.pi) ^ 2 :=
              div_le_div_of_nonneg_left (norm_nonneg φ) (by positivity) hsq
          _ = (4 * ‖φ‖ / Real.pi ^ 2) * ((m : ℝ) ^ 2)⁻¹ := by
              rw [mul_pow, div_pow, sq_abs]
              have hm_ne : (m : ℝ) ^ 2 ≠ 0 := by positivity
              field_simp [hm_ne, Real.pi_ne_zero]; ring
    have hdom : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, ‖f n m‖ ≤ bound m := by
      filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 hpi2)] with n hn m
      have hun : |u n| < Real.pi / 2 := by simpa [Real.dist_eq] using hn
      dsimp only [f, bound]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte]
        have hs := Real.abs_sinc_le_one (u n + ((0 : ℤ) : ℝ) * Real.pi)
        have hs2 : Real.sinc (u n + ((0 : ℤ) : ℝ) * Real.pi) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sinc (u n + ((0 : ℤ) : ℝ) * Real.pi))]
        exact (mul_le_mul (norm_apply_real_le φ _) hs2 (sq_nonneg _) (norm_nonneg φ)).trans_eq
          (mul_one _)
      · simp only [hm, ↓reduceIte]
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have hden_pos : 0 < (|(m : ℝ)| - 1 / 2) * Real.pi := mul_pos (by linarith) Real.pi_pos
        have habs_ge : (|(m : ℝ)| - 1 / 2) * Real.pi ≤ |u n + (m : ℝ) * Real.pi| := by
          have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * Real.pi) (-u n)
          rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos Real.pi_pos] at htri
          linarith
        have hne : u n + (m : ℝ) * Real.pi ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs_ge; linarith
        rw [Real.sinc_of_ne_zero hne, div_pow]
        have hsin : Real.sin (u n + (m : ℝ) * Real.pi) ^ 2 ≤ 1 := by
          have := Real.abs_sin_le_one (u n + (m : ℝ) * Real.pi)
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (u n + (m : ℝ) * Real.pi))]
        have hsq_ge : ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2 ≤ (u n + (m : ℝ) * Real.pi) ^ 2 := by
          rw [← sq_abs (u n + (m : ℝ) * Real.pi)]
          exact pow_le_pow_left₀ hden_pos.le habs_ge 2
        calc ‖φ _‖ * (Real.sin _ ^ 2 / (u n + (m : ℝ) * Real.pi) ^ 2)
            ≤ ‖φ‖ * (1 / ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2) :=
              mul_le_mul (norm_apply_real_le φ _)
                (div_le_div₀ zero_le_one hsin (by positivity) hsq_ge)
                (by positivity) (norm_nonneg φ)
          _ = ‖φ‖ / ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2 := by ring
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun m ↦ ?_) hdom
    dsimp only [f, g]
    by_cases hm : m = 0
    · subst hm; simp only [Int.cast_zero, zero_mul, add_zero, ↓reduceIte]
      have hsinc_tend : Tendsto (fun n : ℕ ↦ ((Real.sinc (u n) : ℝ) : ℂ) ^ 2) atTop (𝓝 1) := by
        have hcont : Continuous fun t : ℝ ↦ ((Real.sinc t : ℝ) : ℂ) ^ 2 :=
          (Complex.continuous_ofReal.comp Real.continuous_sinc).pow 2
        simpa [Function.comp_def, Real.sinc_zero] using (hcont.tendsto 0).comp hu
      simpa using hsinc_tend.const_mul (φ (x : ℂ))
    · simp only [hm, ↓reduceIte]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hden_pos : 0 < (|(m : ℝ)| - 1 / 2) * Real.pi := mul_pos (by linarith) Real.pi_pos
      have hsin_zero : Tendsto (fun n : ℕ ↦
          ‖φ‖ * (Real.sin (u n) ^ 2 / ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.sin (u n) ^ 2) atTop (𝓝 0) := by
          have hcont : Continuous fun t : ℝ ↦ Real.sin t ^ 2 := Real.continuous_sin.pow 2
          simpa [Function.comp_def, Real.sin_zero] using (hcont.tendsto 0).comp hu
        simpa using (h1.div_const (((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2)).const_mul ‖φ‖
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hsin_zero
      filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 hpi2)] with n hn
      have hun : |u n| < Real.pi / 2 := by simpa [Real.dist_eq] using hn
      have habs_ge : (|(m : ℝ)| - 1 / 2) * Real.pi ≤ |u n + (m : ℝ) * Real.pi| := by
        have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * Real.pi) (-u n)
        rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos Real.pi_pos] at htri
        linarith
      have hne : u n + (m : ℝ) * Real.pi ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs_ge; linarith
      have hsin_sq : Real.sin (u n + (m : ℝ) * Real.pi) ^ 2 = Real.sin (u n) ^ 2 := by
        rw [Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
          show m * (2 : ℕ) = 2 * m by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, one_mul]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sinc_of_ne_zero hne, div_pow, hsin_sq]
      have hsq_ge : ((|(m : ℝ)| - 1 / 2) * Real.pi) ^ 2 ≤ (u n + (m : ℝ) * Real.pi) ^ 2 := by
        rw [← sq_abs (u n + (m : ℝ) * Real.pi)]
        exact pow_le_pow_left₀ hden_pos.le habs_ge 2
      exact mul_le_mul (norm_apply_real_le φ _)
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq_ge)
        (by positivity) (norm_nonneg φ)
  have hacc : AccPt (0 : ℂ) (𝓟 (Set.range ((↑) : ℝ → ℂ))) := by
    rw [accPt_iff_frequently_nhdsNE]
    have htend : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k ↦ ?_⟩
      · have h1 := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Function.comp_def] using h1
      · exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact htend.frequently (.of_forall fun k ↦ ⟨1 / ((k : ℝ) + 1), rfl⟩)
  obtain ⟨q, hq_diff, hq_eq, hq_conv⟩ := TauCeti.vitali_of_tendsto isOpen_univ isPreconnected_univ
    hF_diff hF_lb (subset_univ _) (mem_univ 0) hacc hpt
  have hq_eq_φ : q = ⇑φ :=
    (differentiableOn_univ.mp hq_diff).eq_of_ofReal_eq φ.differentiable fun x ↦ hq_eq ⟨x, rfl⟩
  rwa [hq_eq_φ] at hq_conv

/-- **Uniform convergence on closed balls** of `levitanPoly α hα.le (n + 1)` to `φ` (`0 < α`). -/
theorem tendstoUniformlyOn_levitanPoly_succ {α : ℝ} (hα : 0 < α) (φ : BernsteinSpace α) (r : ℝ) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦ levitanPoly α hα.le (n + 1) (Nat.succ_pos n) φ z)
      φ atTop (Metric.closedBall 0 r) :=
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
    (tendstoLocallyUniformlyOn_levitanPoly_succ hα φ))
    (Metric.closedBall 0 r) (subset_univ _) (isCompact_closedBall 0 r)

/-- **Uniform convergence on closed balls** of `levitanPoly` (indexed by `n : ℕ`) to `φ`. -/
theorem tendstoUniformlyOn_levitanPoly {α : ℝ} (hα : 0 < α) (φ : BernsteinSpace α) (r : ℝ) :
    TendstoUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦ if hn : 1 ≤ n then levitanPoly α hα.le n hn φ z else 0)
      φ atTop (Metric.closedBall 0 r) := by
  have hsucc := tendstoUniformlyOn_levitanPoly_succ hα φ r
  rw [Metric.tendstoUniformlyOn_iff] at hsucc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsucc ε hε)
  refine eventually_atTop.mpr ⟨N + 1, fun n hn z hz ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  simpa using hN m (by omega) z hz

private lemma deriv_comp_ofReal_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℝ) :
    _root_.deriv (fun t : ℝ ↦ f (t : ℂ)) x = _root_.deriv f (x : ℂ) :=
  (hf (x : ℂ)).hasDerivAt.comp_ofReal.deriv

/-- **Bernstein's derivative inequality** on the real axis: `‖deriv φ (x : ℂ)‖ ≤ α * ‖φ‖`. -/
theorem norm_deriv_real_le {α : ℝ} (hα : 0 ≤ α) (φ : BernsteinSpace α) (x : ℝ) :
    ‖_root_.deriv φ (x : ℂ)‖ ≤ α * ‖φ‖ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hconst : (⇑φ : ℂ → ℂ) = fun _ ↦ φ 0 := funext (eq_const_of_nonpos le_rfl φ)
    rw [hconst, deriv_const, norm_zero, zero_mul]
  · have hloc := (tendstoLocallyUniformlyOn_levitanPoly_succ hα_pos φ).deriv
      (.of_forall fun n ↦
        (levitanPoly α hα_pos.le (n + 1) (Nat.succ_pos n) φ).differentiable.differentiableOn)
      isOpen_univ
    refine le_of_tendsto (tendsto_norm.comp (hloc.tendsto_at (mem_univ (x : ℂ))))
      (.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    let m : ℕ := n + 1
    have hm : 1 ≤ m := Nat.succ_pos n
    let T : ℝ := 2 * Real.pi * (m : ℝ) / α
    have hT_pos : 0 < T := by positivity
    have : Fact (0 < T) := ⟨hT_pos⟩
    let Q : C(AddCircle T, ℂ) := ∑ k ∈ Finset.Icc (-(m : ℤ)) m,
      (((α / (m : ℝ) : ℝ) : ℂ) * levitanCoeff α m φ k) • fourier (T := T) k
    have hQ_mem : Q ∈ AddCircle.trigPolySubspace T m :=
      Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (AddCircle.fourier_mem_trigPolySubspace (abs_le.mpr (Finset.mem_Icc.mp hk)))
    have hQ_eval : ∀ t : ℝ, Q (t : AddCircle T) = levitanPoly α hα_pos.le m hm φ (t : ℂ) := by
      intro t; rw [levitanPoly_apply]
      simp only [Q, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, fourier_coe_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2; dsimp [T]; push_cast; field_simp [hα_pos.ne', Real.pi_ne_zero]
    have hQ_norm : ‖Q‖ ≤ ‖φ‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg φ)]; intro y
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      change ‖Q (t : AddCircle T)‖ ≤ ‖φ‖; rw [hQ_eval t]
      exact (norm_apply_real_le _ t).trans (norm_levitanPoly_le hα_pos hm φ)
    have hderiv_eq : _root_.deriv (fun z : ℂ ↦ levitanPoly α hα_pos.le m hm φ z) (x : ℂ) =
        (AddCircle.trigPolyDeriv (T := T) m ⟨Q, hQ_mem⟩ : C(AddCircle T, ℂ)) (x : AddCircle T) := by
      rw [← deriv_comp_ofReal_eq (levitanPoly α hα_pos.le m hm φ).differentiable x,
        ← AddCircle.deriv_coe_trigPoly ⟨Q, hQ_mem⟩ x]
      congr 1; ext t; exact (hQ_eval t).symm
    change ‖_root_.deriv (fun z : ℂ ↦ levitanPoly α hα_pos.le m hm φ z) (x : ℂ)‖ ≤ α * ‖φ‖
    rw [hderiv_eq]
    calc ‖(AddCircle.trigPolyDeriv (T := T) m ⟨Q, hQ_mem⟩ : C(AddCircle T, ℂ)) (x : AddCircle T)‖
        ≤ ‖(AddCircle.trigPolyDeriv (T := T) m ⟨Q, hQ_mem⟩ : C(AddCircle T, ℂ))‖ :=
          ContinuousMap.norm_coe_le_norm _ _
      _ ≤ (2 * Real.pi * (m : ℝ) / T) * ‖Q‖ := AddCircle.norm_trigPolyDeriv_le m ⟨Q, hQ_mem⟩
      _ = α * ‖Q‖ := by dsimp [T]; field_simp [hα_pos.ne', Real.pi_ne_zero]
      _ ≤ α * ‖φ‖ := mul_le_mul_of_nonneg_left hQ_norm hα_pos.le

/-- Differentiation as a continuous linear endomorphism on `BernsteinSpace α` (`0 ≤ α`). -/
def derivCLM (α : ℝ) (hα : 0 ≤ α) : BernsteinSpace α →L[ℂ] BernsteinSpace α :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ⟨_root_.deriv φ, φ.isExponentialTypeLE.deriv hα,
          ⟨α * ‖φ‖, by rintro _ ⟨x, rfl⟩; exact norm_deriv_real_le hα φ x⟩⟩
      map_add' := fun φ ψ ↦ ext fun z ↦ by
        simp only [add_apply]
        exact (_root_.deriv_add (φ.differentiable z) (ψ.differentiable z)).trans rfl
      map_smul' := fun c φ ↦ ext fun z ↦ by
        simp only [RingHom.id_apply, smul_apply]
        change _root_.deriv (⇑(c • φ)) z = c * _root_.deriv φ z
        rw [coe_smul]
        exact _root_.deriv_const_smul c (φ.differentiable z) }
    α fun φ ↦ (norm_le_iff (mul_nonneg hα (norm_nonneg φ))).mpr fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_deriv_real_le hα φ x

@[simp, grind =] theorem derivCLM_apply {α : ℝ} (hα : 0 ≤ α) (φ : BernsteinSpace α) (z : ℂ) :
    derivCLM α hα φ z = _root_.deriv φ z := by
  dsimp only [derivCLM]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact congrFun (coe_mk _ _ _) z

/-- Operator norm bound `‖derivCLM α hα‖ ≤ α` for `0 ≤ α`. -/
theorem norm_derivCLM_le {α : ℝ} (hα : 0 ≤ α) : ‖derivCLM α hα‖ ≤ α :=
  LinearMap.mkContinuous_norm_le _ hα _

/-- **Sharpness witness for Bernstein's inequality** on `expChar α α`. -/
theorem norm_derivCLM_expChar {α : ℝ} (hα : 0 ≤ α) :
    ‖derivCLM α hα (expChar α α hα (by rw [abs_of_nonneg hα]))‖ = α := by
  have hderiv : ∀ z : ℂ,
      derivCLM α hα (expChar α α hα (by rw [abs_of_nonneg hα])) z =
        Complex.I * (α : ℂ) * Complex.exp (Complex.I * (α : ℂ) * z) := fun z ↦ by
    rw [derivCLM_apply, show (⇑(expChar α α hα (by rw [abs_of_nonneg hα])) : ℂ → ℂ) =
      fun w ↦ Complex.exp (Complex.I * (α : ℂ) * w) from funext (expChar_apply _ _ _ _)]
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (α : ℂ) * w) (Complex.I * (α : ℂ)) z := by
      simpa using (hasDerivAt_id' z).const_mul (Complex.I * (α : ℂ))
    have h1 : _root_.deriv (fun w : ℂ ↦ Complex.exp (Complex.I * (α : ℂ) * w)) z =
        Complex.exp (Complex.I * (α : ℂ) * z) * (Complex.I * (α : ℂ)) := hlin.cexp.deriv
    simpa only [mul_comm (Complex.exp _)] using h1
  refine le_antisymm ?_ ?_
  · rw [norm_le_iff hα]; intro x
    rw [hderiv (x : ℂ), norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hα,
      show Complex.I * (α : ℂ) * (x : ℂ) = ((α * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · have h0 := norm_apply_real_le (derivCLM α hα (expChar α α hα (by rw [abs_of_nonneg hα]))) 0
    simpa [hderiv 0, Real.norm_of_nonneg hα] using h0

/-- Exact operator norm `‖derivCLM α hα‖ = α` for `0 ≤ α`. -/
@[simp] theorem norm_derivCLM_eq {α : ℝ} (hα : 0 ≤ α) : ‖derivCLM α hα‖ = α := by
  refine le_antisymm (norm_derivCLM_le hα) ?_
  let e := expChar α α hα (by rw [abs_of_nonneg hα])
  have h1 := (derivCLM α hα).le_opNorm e
  rwa [norm_derivCLM_expChar hα, norm_expChar, mul_one] at h1

private lemma derivCLM_pow_apply {α : ℝ} (hα : 0 ≤ α) (φ : BernsteinSpace α) (k : ℕ) (z : ℂ) :
    ((derivCLM α hα) ^ k) φ z = _root_.iteratedDeriv k φ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, derivCLM_apply,
      iteratedDeriv_succ]
    congr 1; ext w; exact ih w

/-- **Iterated Bernstein inequality on the real axis**: `‖iteratedDeriv k φ x‖ ≤ α ^ k * ‖φ‖`. -/
theorem norm_iteratedDeriv_real_le {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (φ : BernsteinSpace α) (x : ℝ) :
    ‖_root_.iteratedDeriv k φ (x : ℂ)‖ ≤ α ^ k * ‖φ‖ := by
  rw [← derivCLM_pow_apply hα φ k (x : ℂ)]
  have hpow : ‖((derivCLM α hα) ^ k) φ‖ ≤ α ^ k * ‖φ‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ',
        mul_assoc]
      exact ((derivCLM α hα).le_opNorm _).trans
        (mul_le_mul (norm_derivCLM_le hα) ih (norm_nonneg _) hα)
  exact (norm_apply_real_le _ x).trans hpow

/-- **Iterated Bernstein–Phragmén–Lindelöf bound on `ℂ`**:
`‖iteratedDeriv k φ z‖ ≤ exp (α * |z.im|) * α ^ k * ‖φ‖`. -/
theorem norm_iteratedDeriv_le {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (φ : BernsteinSpace α) (z : ℂ) :
    ‖_root_.iteratedDeriv k φ z‖ ≤ Real.exp (α * |z.im|) * α ^ k * ‖φ‖ := by
  rw [← derivCLM_pow_apply hα φ k z]
  have h1 := norm_apply_le_exp_im hα (((derivCLM α hα) ^ k) φ) z
  have h2 : ‖((derivCLM α hα) ^ k) φ‖ ≤ α ^ k * ‖φ‖ :=
    (norm_le_iff (mul_nonneg (pow_nonneg hα k) (norm_nonneg φ))).mpr fun x ↦ by
      rw [derivCLM_pow_apply]; exact norm_iteratedDeriv_real_le hα k φ x
  calc ‖((derivCLM α hα) ^ k) φ z‖
      ≤ Real.exp (α * |z.im|) * ‖((derivCLM α hα) ^ k) φ‖ := h1
    _ ≤ Real.exp (α * |z.im|) * (α ^ k * ‖φ‖) := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = Real.exp (α * |z.im|) * α ^ k * ‖φ‖ := by ring

/-- Every `φ : BernsteinSpace α` (`0 ≤ α`) is Lipschitz on `ℝ` with constant `α * ‖φ‖`. -/
theorem lipschitzWith_real {α : ℝ} (hα : 0 ≤ α) (φ : BernsteinSpace α) :
    LipschitzWith ⟨α * ‖φ‖, mul_nonneg hα (norm_nonneg φ)⟩ (fun x : ℝ ↦ φ (x : ℂ)) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    ((φ.differentiable.restrictScalars ℝ).comp Complex.ofRealCLM.differentiable) fun x ↦ ?_
  change ‖_root_.deriv (fun t : ℝ ↦ φ (t : ℂ)) x‖ ≤ α * ‖φ‖
  rw [deriv_comp_ofReal_eq φ.differentiable x]; exact norm_deriv_real_le hα φ x

/-- Every `φ : BernsteinSpace α` (`0 ≤ α`) is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_real {α : ℝ} (hα : 0 ≤ α) (φ : BernsteinSpace α) :
    UniformContinuous (fun x : ℝ ↦ φ (x : ℂ)) := (lipschitzWith_real hα φ).uniformContinuous

private lemma differentiable_iteratedDeriv_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (k : ℕ) : Differentiable ℂ (_root_.iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact differentiableOn_univ.mp
      (ih.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn

private lemma iteratedDeriv_comp_ofReal_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ)
    (x : ℝ) :
    _root_.iteratedDeriv k (fun t : ℝ ↦ f (t : ℂ)) x = _root_.iteratedDeriv k f (x : ℂ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show _root_.iteratedDeriv k (fun t : ℝ ↦ f (t : ℂ)) =
        fun t : ℝ ↦ _root_.iteratedDeriv k f (t : ℂ) from funext ih]
    exact deriv_comp_ofReal_eq (differentiable_iteratedDeriv_of_entire hf k) x

/-- **Real-line derivative characterization of `BernsteinSpace α`** (converse, `0 ≤ α`). -/
theorem exists_bernsteinSpace_of_iteratedDeriv_le {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    {φ₀ : ℝ → ℂ} (hφ₀ : ContDiff ℝ ∞ φ₀)
    (hbd : ∀ k : ℕ, ∀ x : ℝ, ‖_root_.iteratedDeriv k φ₀ x‖ ≤ α ^ k * M) :
    ∃ φ : BernsteinSpace α, (∀ x : ℝ, φ (x : ℂ) = φ₀ x) ∧ ‖φ‖ ≤ M := by
  let c : ℕ → ℂ := fun k ↦ _root_.iteratedDeriv k φ₀ 0 / (k.factorial : ℂ)
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, (k.factorial : ℝ) * ‖c k‖ ≤ C * (α + ε) ^ k := fun ε hε ↦
    ⟨M, hM, fun k ↦ by
      dsimp only [c]
      rw [norm_div, Complex.norm_natCast,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
      calc ‖_root_.iteratedDeriv k φ₀ 0‖ ≤ α ^ k * M := hbd k 0
        _ = M * α ^ k := mul_comm _ _
        _ ≤ M * (α + ε) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα (by linarith) k) hM⟩
  obtain ⟨hsumm, hexp⟩ := summable_and_isExponentialTypeLE_of_bound hbound
  let f : ℂ → ℂ := fun z ↦ ∑' k : ℕ, c k * z ^ k
  have hagree : ∀ x : ℝ, f (x : ℂ) = φ₀ x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : ∑' k : ℕ, c k * (0 : ℂ) ^ k = c 0 := by
        rw [tsum_eq_single 0]
        · simp
        · exact fun k hk ↦ by simp [zero_pow hk]
      simp [f, h0, c]
    · have hpart : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), c k * (x : ℂ) ^ k)
          atTop (𝓝 (f (x : ℂ))) :=
        ((hsumm (x : ℂ)).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have hrem_zero : Tendsto (fun n : ℕ ↦ φ₀ x - ∑ k ∈ Finset.range (n + 1), c k * (x : ℂ) ^ k)
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun n : ℕ ↦
            M * α * |x| * ((α * |x|) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
          have hs : HasSum (fun n : ℕ ↦ (α * |x|) ^ n / (n.factorial : ℝ))
              (Real.exp (α * |x|)) := by
            rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (α * |x|)
          simpa using hs.summable.tendsto_atTop_zero.const_mul (M * α * |x|)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
        have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) := uniqueDiffOn_uIcc hx.symm
        have htay := taylor_integral_remainder (f := φ₀) (x := x) (x₀ := 0) (n := n)
          ((hφ₀.of_le (by simp)).contDiffOn)
        rw [taylor_within_apply] at htay
        have hsum_eq : (∑ k ∈ Finset.range (n + 1),
            ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) • iteratedDerivWithin k φ₀ (uIcc 0 x) 0) =
            ∑ k ∈ Finset.range (n + 1), c k * (x : ℂ) ^ k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hφ₀.of_le (by simp)).contDiffAt)
              left_mem_uIcc, sub_zero, Complex.real_smul]
            dsimp only [c]; push_cast; ring
        rw [hsum_eq] at htay; rw [htay]
        have hbd_int : ∀ t ∈ uIoc (0 : ℝ) x,
            ‖((x - t) ^ n / (n.factorial : ℝ)) •
              iteratedDerivWithin (n + 1) φ₀ (uIcc 0 x) t‖ ≤
              |x| ^ n / (n.factorial : ℝ) * (α ^ (n + 1) * M) := fun t ht ↦ by
          have ht_mem : t ∈ uIcc (0 : ℝ) x := uIoc_subset_uIcc ht
          have hfac_pos : (0 : ℝ) < n.factorial := by positivity
          rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hφ₀.of_le (by simp)).contDiffAt) ht_mem,
            norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos]
          have hxt : |x - t| ≤ |x| := by
            rcases le_total 0 x with h0x | hx0
            · rw [uIcc_of_le h0x] at ht_mem
              rw [abs_of_nonneg (by linarith [ht_mem.2]), abs_of_nonneg h0x]; linarith [ht_mem.1]
            · rw [uIcc_of_ge hx0] at ht_mem
              rw [abs_of_nonpos (by linarith [ht_mem.1]), abs_of_nonpos hx0]; linarith [ht_mem.2]
          exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxt n)
            (by positivity)) (hbd (n + 1) t) (norm_nonneg _) (by positivity)
        calc ‖∫ t in (0 : ℝ)..x, ((x - t) ^ n / (n.factorial : ℝ)) •
                iteratedDerivWithin (n + 1) φ₀ (uIcc 0 x) t‖
            ≤ (|x| ^ n / (n.factorial : ℝ) * (α ^ (n + 1) * M)) * |x - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
          _ = M * α * |x| * ((α * |x|) ^ n / (n.factorial : ℝ)) := by
              rw [sub_zero, pow_succ, mul_pow]; ring
      exact tendsto_nhds_unique hpart
        (by simpa using (tendsto_const_nhds (x := φ₀ x)).sub hrem_zero)
  have hbdd_f : BddAbove (Set.range fun x : ℝ ↦ ‖f (x : ℂ)‖) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; dsimp only; rw [hagree x]; simpa using hbd 0 x⟩
  refine ⟨⟨f, hexp, hbdd_f⟩, fun x ↦ ?_, (norm_le_iff hM).mpr fun x ↦ ?_⟩
  · exact (congrFun (coe_mk f hexp hbdd_f) (x : ℂ)).trans (hagree x)
  · rw [congrFun (coe_mk f hexp hbdd_f) (x : ℂ), hagree x]; simpa using hbd 0 x

/-- **Real-line derivative characterization of `BernsteinSpace α`** (`iff` form, `0 ≤ α`). -/
theorem exists_bernsteinSpace_iff_iteratedDeriv_le {α : ℝ} (hα : 0 ≤ α) {φ₀ : ℝ → ℂ} :
    (∃ φ : BernsteinSpace α, ∀ x : ℝ, φ (x : ℂ) = φ₀ x) ↔
      ContDiff ℝ ∞ φ₀ ∧ ∃ M : ℝ, 0 ≤ M ∧
        ∀ k : ℕ, ∀ x : ℝ, ‖_root_.iteratedDeriv k φ₀ x‖ ≤ α ^ k * M := by
  constructor
  · rintro ⟨φ, hφ⟩
    rw [show φ₀ = fun x : ℝ ↦ φ (x : ℂ) from funext fun x ↦ (hφ x).symm]
    have hcd_ℂ : ContDiff ℂ ∞ (⇑φ) :=
      contDiff_iff_contDiffAt.mpr fun z ↦
        (φ.differentiable.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)).contDiffAt
    refine ⟨(hcd_ℂ.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff, ‖φ‖, norm_nonneg φ,
      fun k x ↦ by
        rw [iteratedDeriv_comp_ofReal_eq φ.differentiable k x]
        exact norm_iteratedDeriv_real_le hα k φ x⟩
  · rintro ⟨hcd, M, hM, hbd⟩
    obtain ⟨φ, hφ, _⟩ := exists_bernsteinSpace_of_iteratedDeriv_le hα hM hcd hbd
    exact ⟨φ, hφ⟩

end LevitanAndBernstein

/-! ### 2. Derivative Convergence, Montel Compactness, and Banach Completeness -/

section CompactnessAndCompleteness

/-- Compact uniform convergence of entire functions implies compact uniform convergence of all
iterated complex derivatives `iteratedDeriv k`. -/
theorem tendstoUniformlyOn_closedBall_iteratedDeriv {Φ : ℕ → ℂ → ℂ} {φ : ℂ → ℂ}
    (hΦ : ∀ n : ℕ, Differentiable ℂ (Φ n))
    (hconv : ∀ r : ℝ, TendstoUniformlyOn Φ φ atTop (Metric.closedBall 0 r))
    (k : ℕ) (r : ℝ) :
    TendstoUniformlyOn (fun n : ℕ ↦ _root_.iteratedDeriv k (Φ n))
      (_root_.iteratedDeriv k φ) atTop (Metric.closedBall 0 r) := by
  have hloc : TendstoLocallyUniformlyOn Φ φ atTop univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr fun K _ hK ↦
      let ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ); (hconv R).mono hR
  have hloc_k : ∀ j : ℕ, TendstoLocallyUniformlyOn
      (fun n : ℕ ↦ _root_.iteratedDeriv j (Φ n)) (_root_.iteratedDeriv j φ) atTop univ := by
    intro j
    induction j with
    | zero => simpa using hloc
    | succ j ih =>
      have hstep := ih.deriv
        (.of_forall fun n ↦ (differentiable_iteratedDeriv_of_entire (hΦ n) j).differentiableOn)
        isOpen_univ
      simpa only [Function.comp_def, ← iteratedDeriv_succ] using hstep
  exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp (hloc_k k))
    (Metric.closedBall 0 r) (subset_univ _) (isCompact_closedBall 0 r)

/-- Norm convergence `Φ n → φ` in `BernsteinSpace α` (`0 ≤ α`) implies uniform convergence of
`iteratedDeriv k (Φ n)` to `iteratedDeriv k φ` on every horizontal strip `{z : ℂ | |z.im| ≤ r}`. -/
theorem tendstoUniformlyOn_strip_iteratedDeriv {α : ℝ} (hα : 0 ≤ α) {Φ : ℕ → BernsteinSpace α}
    {φ : BernsteinSpace α} (hconv : Tendsto Φ atTop (𝓝 φ)) (k : ℕ) (r : ℝ) :
    TendstoUniformlyOn (fun n : ℕ ↦ _root_.iteratedDeriv k (Φ n))
      (_root_.iteratedDeriv k φ) atTop {z : ℂ | |z.im| ≤ r} := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let C : ℝ := Real.exp (α * max r 0) * α ^ k + 1
  have hC : 0 < C := by positivity
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨N, hN⟩ := hconv (ε / C) (div_pos hε hC)
  refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
  have hsub : _root_.iteratedDeriv k (Φ n) z - _root_.iteratedDeriv k φ z =
      _root_.iteratedDeriv k (Φ n - φ) z := by
    rw [← derivCLM_pow_apply hα (Φ n) k z, ← derivCLM_pow_apply hα φ k z,
      ← derivCLM_pow_apply hα (Φ n - φ) k z, map_sub, sub_apply]
  rw [dist_comm, dist_eq_norm, hsub]
  have him : |z.im| ≤ max r 0 := hz.trans (le_max_left r 0)
  have hnorm_lt : ‖Φ n - φ‖ < ε / C := by simpa [dist_eq_norm] using hN n hn
  calc ‖_root_.iteratedDeriv k (Φ n - φ) z‖
      ≤ Real.exp (α * |z.im|) * α ^ k * ‖Φ n - φ‖ := norm_iteratedDeriv_le hα k (Φ n - φ) z
    _ ≤ (Real.exp (α * max r 0) * α ^ k) * ‖Φ n - φ‖ := by gcongr
    _ ≤ C * ‖Φ n - φ‖ := by gcongr; dsimp [C]; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hnorm_lt hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- **Montel normal-family compactness in `BernsteinSpace α`** (`0 ≤ α`): every norm-bounded
sequence admits a subsequence converging uniformly on closed balls to `ψ : BernsteinSpace α`. -/
theorem exists_subseq_compactConv {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (Φ : ℕ → BernsteinSpace α) (hbd : ∀ n : ℕ, ‖Φ n‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (ψ : BernsteinSpace α), StrictMono σ ∧ ‖ψ‖ ≤ M ∧
      ∀ r : ℝ, TendstoUniformlyOn (fun n : ℕ ↦ ⇑(Φ (σ n))) ψ atTop (Metric.closedBall 0 r) := by
  have hlb : TauCeti.IsLocallyBoundedOn (fun n : ℕ ↦ ⇑(Φ n)) univ := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨Real.exp (α * max R 0) * M, fun n z hz ↦ ?_⟩
    have him : |z.im| ≤ max R 0 := (Complex.abs_im_le_norm z).trans
      ((by simpa [mem_closedBall, dist_zero_right] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0))
    calc ‖Φ n z‖ ≤ Real.exp (α * |z.im|) * ‖Φ n‖ := norm_apply_le_exp_im hα (Φ n) z
      _ ≤ Real.exp (α * max R 0) * M :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him hα))
            (hbd n) (norm_nonneg _) (Real.exp_nonneg _)
  obtain ⟨σ, g, hσ, hg_diff, hg_conv⟩ := TauCeti.montel isOpen_univ
    (fun n ↦ (Φ n).differentiable.differentiableOn) hlb
  have hg_im : ∀ z : ℂ, ‖g z‖ ≤ Real.exp (α * |z.im|) * M := fun z ↦
    le_of_tendsto (tendsto_norm.comp (hg_conv.tendsto_at (mem_univ z)))
      (.of_forall fun n ↦ (norm_apply_le_exp_im hα (Φ (σ n)) z).trans
        (mul_le_mul_of_nonneg_left (hbd (σ n)) (Real.exp_nonneg _)))
  have hg_exp : IsExponentialTypeLE α g :=
    isExponentialTypeLE_iff.mpr ⟨differentiableOn_univ.mp hg_diff, fun ε hε ↦ ⟨M, hM, fun z ↦ by
      calc ‖g z‖ ≤ Real.exp (α * |z.im|) * M := hg_im z
        _ = M * Real.exp (α * |z.im|) := mul_comm _ _
        _ ≤ M * Real.exp ((α + ε) * ‖z‖) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hα).trans
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)))) hM⟩⟩
  have hbdd_g : BddAbove (Set.range fun x : ℝ ↦ ‖g (x : ℂ)‖) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; simpa using hg_im (x : ℂ)⟩
  refine ⟨σ, ⟨g, hg_exp, hbdd_g⟩, hσ, (norm_le_iff hM).mpr fun x ↦ ?_, fun r ↦ ?_⟩
  · rw [congrFun (coe_mk g hg_exp hbdd_g) (x : ℂ)]; simpa using hg_im (x : ℂ)
  · rw [coe_mk g hg_exp hbdd_g]
    exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hg_conv)
      (Metric.closedBall 0 r) (subset_univ _) (isCompact_closedBall 0 r)

/-- **Banach completeness** of `BernsteinSpace α` for every `α : ℝ`. -/
instance instCompleteSpace (α : ℝ) : CompleteSpace (BernsteinSpace α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun Φ hΦ ↦ ?_
  rcases lt_or_ge α 0 with hα | hα
  · refine ⟨0, ?_⟩
    rw [show Φ = fun _ ↦ 0 from funext fun n ↦ eq_zero_of_neg hα (Φ n)]
    exact tendsto_const_nhds
  · have hΦ_bcf : CauchySeq (fun n ↦ toBoundedContinuousFunction α (Φ n)) :=
      (toBoundedContinuousFunction α).isometry.uniformContinuous.comp_cauchySeq hΦ
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hΦ_bcf
    obtain ⟨M, hM⟩ := hΦ.isBounded_range.subset_closedBall (0 : BernsteinSpace α)
    have hbd : ∀ n : ℕ, ‖Φ n‖ ≤ max M 0 := fun n ↦
      (by simpa [mem_closedBall, dist_zero_right] using hM ⟨n, rfl⟩ : ‖Φ n‖ ≤ M).trans
        (le_max_left M 0)
    obtain ⟨σ, ψ, hσ, _, hψ_conv⟩ := exists_subseq_compactConv hα (le_max_right M 0) Φ hbd
    have hψ_eq_F : toBoundedContinuousFunction α ψ = F := by
      ext x
      rw [toBoundedContinuousFunction_apply]
      have h1 : Tendsto (fun n ↦ Φ (σ n) (x : ℂ)) atTop (𝓝 (ψ (x : ℂ))) :=
        (hψ_conv |x|).tendsto_at (by simp [mem_closedBall])
      have h2 : Tendsto (fun n ↦ Φ (σ n) (x : ℂ)) atTop (𝓝 (F x)) := by
        simpa [Function.comp_def] using
          ((BoundedContinuousFunction.evalCLM ℂ x).continuous.tendsto F).comp
            (hF.comp hσ.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    refine ⟨ψ, ?_⟩
    have hcomp : Tendsto ((toBoundedContinuousFunction α) ∘ Φ) atTop
        (𝓝 (toBoundedContinuousFunction α ψ)) := by rw [hψ_eq_F]; exact hF
    exact (toBoundedContinuousFunction α).isometry.tendsto_nhds_iff.mpr hcomp

end CompactnessAndCompleteness

end BernsteinSpace

end PaperLib.Complex
