module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.Compact

/-!
# Riesz-Type Kernel Derivative Identity and Mollifier Approximation

This module proves an explicit closed form for the `2k`-th derivative of the smoothed
Riesz-type kernel `s ↦ (s ^ 2 + ε ^ 2) ^ (k - 1 / 2)` and establishes a uniform `C^{2k+2}`
approximation theorem on compact intervals for smooth functions with `iteratedDeriv (2 * k) f ≥ 0`,
by nonnegative linear combinations of kernel translates plus a polynomial of degree `< 2 * k`.
All results are proved under standard Lean axioms.

## Main results

- `PaperLib.Real.iteratedDeriv_sq_add_rpow_half`: exact `2k`-th derivative of
  `s ↦ (s ^ 2 + ε ^ 2) ^ (k - 1 / 2)`.
- `PaperLib.Real.exists_mollifier_sum_approx_of_iteratedDeriv_nonneg`: uniform `C^{2k+2}`
  approximation on `[-R, R]` by nonnegative translates of the smoothed kernel plus a
  polynomial of degree `< 2 * k`.

## References

* O. Heinävaara, *Tracial joint spectral measures*, *Invent. Math.* 239(2) (2025), 505–526,
  DOI:10.1007/s00222-024-01311-0.
-/

public section

open Real
open scoped Topology
open MeasureTheory Set

namespace PaperLib.Real

/-! ### Part 1: Explicit `2k`-th derivative of `(s ^ 2 + ε ^ 2) ^ (k - 1 / 2)` -/

private lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma contDiffAt_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) (x : ℝ) :
    ContDiffAt ℝ j f x :=
  hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma contDiff_sq_add_rpow (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (s ^ 2 + ε ^ 2) ^ α) :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne (fun _ ↦ by positivity)

private lemma hasDerivAt_sq_add_rpow (α : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ α)
      (2 * α * s * (s ^ 2 + ε ^ 2) ^ (α - 1)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (ε ^ 2)
  convert h1.rpow_const (p := α) (Or.inl (by positivity)) using 1; ring

private lemma iteratedDeriv_two_sq_add_rpow (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    iteratedDeriv 2 (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ α) =
      fun s ↦ 2 * α * (2 * α - 1) * (s ^ 2 + ε ^ 2) ^ (α - 1) -
        4 * α * (α - 1) * ε ^ 2 * (s ^ 2 + ε ^ 2) ^ (α - 2) := by
  ext s
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ (t ^ 2 + ε ^ 2) ^ α) =
      fun t ↦ 2 * α * t * (t ^ 2 + ε ^ 2) ^ (α - 1) from
        funext fun t ↦ (hasDerivAt_sq_add_rpow α hε t).deriv]
  have hpos : 0 < s ^ 2 + ε ^ 2 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * α * t) (2 * α) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * α)
  have hmul : HasDerivAt (fun t : ℝ ↦ (2 * α * t) * (t ^ 2 + ε ^ 2) ^ (α - 1))
      (2 * α * (s ^ 2 + ε ^ 2) ^ (α - 1) +
        (2 * α * s) * (2 * (α - 1) * s * (s ^ 2 + ε ^ 2) ^ (α - 1 - 1))) s :=
    hlin.mul (hasDerivAt_sq_add_rpow (α - 1) hε s)
  rw [hmul.deriv, show α - 1 - 1 = α - 2 by ring]
  have hmul' : (s ^ 2 + ε ^ 2) * (s ^ 2 + ε ^ 2) ^ (α - 2) = (s ^ 2 + ε ^ 2) ^ (α - 1) := by
    have h := Real.rpow_add hpos 1 (α - 2)
    rw [Real.rpow_one, show (1 : ℝ) + (α - 2) = α - 1 by ring] at h; exact h.symm
  have hsq : s ^ 2 * (s ^ 2 + ε ^ 2) ^ (α - 2) =
      (s ^ 2 + ε ^ 2) ^ (α - 1) - ε ^ 2 * (s ^ 2 + ε ^ 2) ^ (α - 2) := by linarith
  calc 2 * α * (s ^ 2 + ε ^ 2) ^ (α - 1) +
        2 * α * s * (2 * (α - 1) * s * (s ^ 2 + ε ^ 2) ^ (α - 2))
      = 2 * α * (s ^ 2 + ε ^ 2) ^ (α - 1) +
          4 * α * (α - 1) * (s ^ 2 * (s ^ 2 + ε ^ 2) ^ (α - 2)) := by ring
    _ = 2 * α * (2 * α - 1) * (s ^ 2 + ε ^ 2) ^ (α - 1) -
          4 * α * (α - 1) * ε ^ 2 * (s ^ 2 + ε ^ 2) ^ (α - 2) := by rw [hsq]; ring

private lemma iteratedDeriv_add_eq (m n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (m + n) f = iteratedDeriv m (iteratedDeriv n f) := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private lemma doubleFactorial_two_mul_add_one (m : ℕ) :
    Nat.doubleFactorial (2 * m + 1) = (2 * m + 1) * Nat.doubleFactorial (2 * m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_two]

/-- Explicit closed form for the `2k`-th derivative of the smoothed Riesz-type kernel
`s ↦ (s ^ 2 + ε ^ 2) ^ (k - 1 / 2)`. -/
theorem iteratedDeriv_sq_add_rpow_half (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    iteratedDeriv (2 * k) (fun s : ℝ ↦ (s ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)) x =
      ((Nat.doubleFactorial (2 * k - 1) : ℝ) ^ 2) * ε ^ (2 * k) *
        (x ^ 2 + ε ^ 2) ^ (-(k : ℝ) - 1 / 2) := by
  revert x; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x; match k with
    | 0 => norm_num [iteratedDeriv_zero]
    | 1 =>
      have h2 := congr_fun (iteratedDeriv_two_sq_add_rpow (1 / 2 : ℝ) hε) x
      rw [show ((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num,
        show -((1 : ℕ) : ℝ) - 1 / 2 = (1 / 2 : ℝ) - 2 by norm_num]
      norm_num at h2 ⊢; linarith
    | m + 2 =>
      set n : ℕ := m + 1
      rw [show 2 * (m + 2) = 2 * n + 2 by omega, iteratedDeriv_add_eq]
      simp_rw [show ((m + 2 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 by simp only [n]; push_cast; ring]
      rw [iteratedDeriv_two_sq_add_rpow ((n : ℝ) + 1 / 2) hε]
      simp_rw [show (n : ℝ) + 1 / 2 - 1 = (n : ℝ) - 1 / 2 by ring,
        show (n : ℝ) + 1 / 2 - 2 = (m : ℝ) - 1 / 2 by simp only [n]; push_cast; ring]
      set c₁ : ℝ := 2 * ((n : ℝ) + 1 / 2) * (2 * ((n : ℝ) + 1 / 2) - 1)
      set c₂ : ℝ := 4 * ((n : ℝ) + 1 / 2) * ((n : ℝ) - 1 / 2) * ε ^ 2
      change iteratedDeriv (2 * n) ((fun s : ℝ ↦ c₁ * (s ^ 2 + ε ^ 2) ^ ((n : ℝ) - 1 / 2)) -
        (fun s : ℝ ↦ c₂ * (s ^ 2 + ε ^ 2) ^ ((m : ℝ) - 1 / 2))) x = _
      rw [iteratedDeriv_sub
        (contDiffAt_top (contDiff_const.mul (contDiff_sq_add_rpow _ hε)) _ x)
        (contDiffAt_top (contDiff_const.mul (contDiff_sq_add_rpow _ hε)) _ x),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, ih n (by omega) x]
      have ihm2 : iteratedDeriv (2 * n) (fun s : ℝ ↦ (s ^ 2 + ε ^ 2) ^ ((m : ℝ) - 1 / 2)) x =
          ((Nat.doubleFactorial (2 * m - 1) : ℝ) ^ 2) * ε ^ (2 * m) *
            (2 * (-(m : ℝ) - 1 / 2) * (2 * (-(m : ℝ) - 1 / 2) - 1) *
              (x ^ 2 + ε ^ 2) ^ (-(n : ℝ) - 1 / 2) -
             4 * (-(m : ℝ) - 1 / 2) * (-(m : ℝ) - 1 / 2 - 1) * ε ^ 2 *
              (x ^ 2 + ε ^ 2) ^ (-((m + 2 : ℕ) : ℝ) - 1 / 2)) := by
        rw [show 2 * n = 2 + 2 * m by omega, iteratedDeriv_add_eq,
          funext (ih m (by omega)), iteratedDeriv_const_mul_field,
          congr_fun (iteratedDeriv_two_sq_add_rpow (-(m : ℝ) - 1 / 2) hε) x,
          show -(m : ℝ) - 1 / 2 - 1 = -(n : ℝ) - 1 / 2 by simp only [n]; push_cast; ring,
          show -(m : ℝ) - 1 / 2 - 2 = -((m + 2 : ℕ) : ℝ) - 1 / 2 by push_cast; ring]
      have hdf1 : (Nat.doubleFactorial (2 * n - 1) : ℝ) =
          (2 * (m : ℝ) + 1) * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
        rw [show 2 * n - 1 = 2 * m + 1 by omega, doubleFactorial_two_mul_add_one]; push_cast; ring
      have hdf2 : (Nat.doubleFactorial (2 * n + 2 - 1) : ℝ) =
          (2 * (m : ℝ) + 3) * (2 * (m : ℝ) + 1) * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
        rw [show 2 * n + 2 - 1 = 2 * (m + 1) + 1 by omega, doubleFactorial_two_mul_add_one,
          show 2 * (m + 1) - 1 = 2 * n - 1 by omega]; push_cast; rw [hdf1]; ring
      rw [ihm2, hdf1, hdf2,
        show ε ^ (2 * n) = ε ^ (2 * m) * ε ^ 2 by rw [show 2 * n = 2 * m + 2 by omega, pow_add],
        show ε ^ (2 * n + 2) = ε ^ (2 * m) * ε ^ 4 by
          rw [show 2 * n + 2 = 2 * m + 4 by omega, pow_add]]
      simp only [c₁, c₂, n]; push_cast; ring

/-! ### Part 2: Approximate identity kernel and convolution bounds -/

private noncomputable def rieszUnitKernel (k : ℕ) (t : ℝ) : ℝ :=
  (t ^ 2 + 1) ^ (-(k : ℝ) - 1 / 2)

private lemma rieszUnitKernel_pos (k : ℕ) (t : ℝ) : 0 < rieszUnitKernel k t := by
  unfold rieszUnitKernel; positivity

private lemma rieszUnitKernel_le_inv_one_add_sq {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    rieszUnitKernel k t ≤ (1 + t ^ 2)⁻¹ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact (Real.rpow_le_rpow_of_exponent_le (by nlinarith)
    (by linarith : -(k : ℝ) - 1 / 2 ≤ -1)).trans_eq (by rw [Real.rpow_neg_one, add_comm])

private lemma continuous_rieszUnitKernel (k : ℕ) : Continuous (rieszUnitKernel k) :=
  ((continuous_pow 2).add continuous_const).rpow_const
    (fun t ↦ Or.inl (ne_of_gt (by positivity : (0 : ℝ) < t ^ 2 + 1)))

private lemma integrable_rieszUnitKernel {k : ℕ} (hk : 1 ≤ k) : Integrable (rieszUnitKernel k) :=
  integrable_inv_one_add_sq.mono' (continuous_rieszUnitKernel k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦
      (Real.norm_of_nonneg (rieszUnitKernel_pos k t).le).trans_le
        (rieszUnitKernel_le_inv_one_add_sq hk t))

private noncomputable def rieszNormConst (k : ℕ) : ℝ := ∫ t : ℝ, rieszUnitKernel k t

private lemma rieszNormConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rieszNormConst k :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := 0) (continuous_rieszUnitKernel k)
    (integrable_rieszUnitKernel hk) (fun t ↦ (rieszUnitKernel_pos k t).le)
    (rieszUnitKernel_pos k 0).ne'

private lemma setIntegral_rieszUnitKernel_tail_le {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 < M) :
    ∫ t in {t : ℝ | M ≤ |t|}, rieszUnitKernel k t ≤ 2 / M := by
  have hIoi : ∫ t in Ioi M, rieszUnitKernel k t ≤ 1 / M := by
    rw [← show ∫ t in Ioi M, t ^ (-2 : ℝ) = 1 / M by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM]
      norm_num [Real.rpow_neg_one, one_div]]
    refine MeasureTheory.setIntegral_mono_on (integrable_rieszUnitKernel hk).integrableOn
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hM) measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans hM ht
    rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
    exact (rieszUnitKernel_le_inv_one_add_sq hk t).trans (inv_anti₀ (by positivity) (by linarith))
  have hset : {t : ℝ | M ≤ |t|} = Iic (-M) ∪ Ici M := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> intro h <;> rcases h with h | h <;> [right; left; right; left] <;> linarith
  have hdisj : Disjoint (Iic (-M)) (Ici M) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    simp only [mem_Iic, mem_Ici] at h1 h2; linarith
  have hneg : ∫ t in Iic (-M), rieszUnitKernel k t = ∫ t in Ioi M, rieszUnitKernel k t := by
    have hcomp := integral_comp_neg_Ioi M (rieszUnitKernel k)
    simp_rw [show ∀ t, rieszUnitKernel k (-t) = rieszUnitKernel k t from
      fun t ↦ by simp [rieszUnitKernel]] at hcomp
    exact hcomp.symm
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
    (integrable_rieszUnitKernel hk).integrableOn (integrable_rieszUnitKernel hk).integrableOn,
    MeasureTheory.integral_Ici_eq_integral_Ioi, hneg]
  linarith [show 1 / M + 1 / M = 2 / M by ring]

private noncomputable def rieszMollifier (k : ℕ) (ε s : ℝ) : ℝ :=
  (rieszNormConst k)⁻¹ * ε ^ (2 * k) * (s ^ 2 + ε ^ 2) ^ (-(k : ℝ) - 1 / 2)

private lemma rieszMollifier_eq_rescale (k : ℕ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    rieszMollifier k ε s = (rieszNormConst k)⁻¹ * ε⁻¹ * rieszUnitKernel k (s / ε) := by
  unfold rieszMollifier rieszUnitKernel
  have hpow : (ε ^ 2) ^ (-(k : ℝ) - 1 / 2) = (ε ^ (2 * k + 1))⁻¹ := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
      show ((2 : ℕ) : ℝ) * (-(k : ℝ) - 1 / 2) = -(((2 * k + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.rpow_neg hε.le, Real.rpow_natCast]
  rw [show (s / ε) ^ 2 + 1 = (s ^ 2 + ε ^ 2) / ε ^ 2 by field_simp,
    Real.div_rpow (by positivity) (by positivity), hpow, div_inv_eq_mul, pow_succ]
  have hε_ne : ε ≠ 0 := hε.ne'; field_simp; ring

private lemma rieszMollifier_nonneg {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ rieszMollifier k ε s := by
  rw [rieszMollifier_eq_rescale k hε s]
  have := rieszNormConst_pos hk; have := rieszUnitKernel_pos k (s / ε); positivity

private lemma integral_rieszMollifier {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, rieszMollifier k ε s = 1 := by
  rw [show rieszMollifier k ε = fun s ↦ ((rieszNormConst k)⁻¹ * ε⁻¹) * rieszUnitKernel k (s / ε)
    from funext (rieszMollifier_eq_rescale k hε), MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε]
  change (rieszNormConst k)⁻¹ * ε⁻¹ * (ε * rieszNormConst k) = 1
  have hI : rieszNormConst k ≠ 0 := (rieszNormConst_pos hk).ne'; field_simp

private lemma setIntegral_rieszMollifier_tail_le {k : ℕ} (hk : 1 ≤ k)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∫ s in {s : ℝ | r ≤ |s|}, rieszMollifier k ε s ≤ (rieszNormConst k)⁻¹ * (2 * ε / r) := by
  rw [show rieszMollifier k ε = fun s ↦ ((rieszNormConst k)⁻¹ * ε⁻¹) * rieszUnitKernel k (s / ε)
    from funext (rieszMollifier_eq_rescale k hε), MeasureTheory.integral_const_mul]
  have hmeas : ∀ c : ℝ, MeasurableSet {s : ℝ | c ≤ |s|} := fun _ ↦
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hind : ∫ s in {s : ℝ | r ≤ |s|}, rieszUnitKernel k (s / ε) =
      ∫ s : ℝ, ({t : ℝ | r / ε ≤ |t|}.indicator (rieszUnitKernel k)) (s / ε) := by
    rw [← MeasureTheory.integral_indicator (hmeas r)]; congr 1; ext s
    have hiff : r / ε ≤ |s / ε| ↔ r ≤ |s| := by
      rw [abs_div, abs_of_pos hε, div_le_div_iff_of_pos_right hε]
    by_cases hs : r ≤ |s|
    · simp [Set.indicator_of_mem, hs, hiff.mpr hs]
    · simp [Set.indicator_of_notMem, hs, hiff.not.mpr hs]
  rw [hind, MeasureTheory.Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε,
    MeasureTheory.integral_indicator (hmeas (r / ε))]
  have hI : 0 ≤ (rieszNormConst k)⁻¹ := inv_nonneg.mpr (rieszNormConst_pos hk).le
  have hr_ne : r ≠ 0 := hr.ne'; have hε_ne : ε ≠ 0 := hε.ne'
  calc (rieszNormConst k)⁻¹ * ε⁻¹ * (ε * ∫ t in {t : ℝ | r / ε ≤ |t|}, rieszUnitKernel k t)
      = (rieszNormConst k)⁻¹ * ∫ t in {t : ℝ | r / ε ≤ |t|}, rieszUnitKernel k t := by field_simp
    _ ≤ (rieszNormConst k)⁻¹ * (2 / (r / ε)) :=
        mul_le_mul_of_nonneg_left (setIntegral_rieszUnitKernel_tail_le hk (div_pos hr hε)) hI
    _ = (rieszNormConst k)⁻¹ * (2 * ε / r) := by field_simp

private lemma exists_eps_approx_conv {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x : ℝ,
      |(∫ v : ℝ, h (x - v) * rieszMollifier k ε v) - h x| ≤ δ := by
  obtain ⟨M₀, hM₀⟩ := hh_cont.bounded_above_of_compact_support hh_supp
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bd : ∀ y : ℝ, |h y| ≤ M :=
    fun y ↦ (Real.norm_eq_abs (h y) ▸ hM₀ y).trans (le_max_left _ _)
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp
    (hh_supp.uniformContinuous_of_continuous hh_cont) (δ / 2) (by linarith)
  have hI_pos : 0 < rieszNormConst k := rieszNormConst_pos hk
  refine ⟨δ * r * rieszNormConst k / (8 * M), by positivity, fun ε hε hε_le x ↦ ?_⟩
  have hψ_int : Integrable (rieszMollifier k ε) := by
    rw [show rieszMollifier k ε = fun s ↦ ((rieszNormConst k)⁻¹ * ε⁻¹) * rieszUnitKernel k (s / ε)
      from funext (rieszMollifier_eq_rescale k hε)]
    exact ((integrable_rieszUnitKernel hk).comp_div hε.ne').const_mul _
  have hψ_nn := rieszMollifier_nonneg hk hε
  have hprod_int : Integrable (fun v : ℝ ↦ h (x - v) * rieszMollifier k ε v) :=
    (hψ_int.const_mul M).mono'
      ((hh_cont.comp (continuous_const.sub continuous_id)).mul
        (contDiff_const.mul (contDiff_sq_add_rpow _ hε)).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn v)]
        exact mul_le_mul_of_nonneg_right (hM_bd _) (hψ_nn v))
  have hdiff_int : Integrable (fun v : ℝ ↦ (h (x - v) - h x) * rieszMollifier k ε v) :=
    (hprod_int.sub (hψ_int.const_mul (h x))).congr
      (Filter.Eventually.of_forall fun v ↦ by simp [sub_mul])
  have hsub_eq : (∫ v : ℝ, h (x - v) * rieszMollifier k ε v) - h x =
      ∫ v : ℝ, (h (x - v) - h x) * rieszMollifier k ε v := by
    conv_lhs => rw [← show ∫ v : ℝ, h x * rieszMollifier k ε v = h x by
      rw [MeasureTheory.integral_const_mul, integral_rieszMollifier hk hε, mul_one]]
    rw [← MeasureTheory.integral_sub hprod_int (hψ_int.const_mul (h x))]
    exact congrArg _ (funext fun v ↦ by ring)
  have hmeas : MeasurableSet {v : ℝ | r ≤ |v|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hbound_set : ∀ (s : Set ℝ) (C : ℝ), MeasurableSet s →
      (∀ v ∈ s, |h (x - v) - h x| ≤ C) →
      |∫ v in s, (h (x - v) - h x) * rieszMollifier k ε v| ≤
        C * ∫ v in s, rieszMollifier k ε v := fun s C hs hC ↦ by
    have hn : |∫ v in s, (h (x - v) - h x) * rieszMollifier k ε v| ≤
        ∫ v in s, |(h (x - v) - h x) * rieszMollifier k ε v| := by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (μ := volume.restrict s) (fun v : ℝ ↦ (h (x - v) - h x) * rieszMollifier k ε v)
    refine hn.trans ?_; rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hdiff_int.abs.integrableOn
      (hψ_int.const_mul C).integrableOn hs fun v hv ↦ ?_
    rw [abs_mul, abs_of_nonneg (hψ_nn v)]
    exact mul_le_mul_of_nonneg_right (hC v hv) (hψ_nn v)
  rw [hsub_eq, ← MeasureTheory.integral_add_compl hmeas hdiff_int]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_ |>.trans (add_halves δ).le)
  · have h1 := (hbound_set _ (2 * M) hmeas fun v _ ↦
      (abs_sub _ _).trans (by linarith [hM_bd (x - v), hM_bd x])).trans
      (mul_le_mul_of_nonneg_left (setIntegral_rieszMollifier_tail_le hk hε hr_pos) (by positivity))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)] at hε_le
    refine h1.trans ?_
    rw [show (2 * M) * ((rieszNormConst k)⁻¹ * (2 * ε / r)) =
      4 * M * ε / (r * rieszNormConst k) by ring, div_le_iff₀ (by positivity)]; linarith
  · have h2 := hbound_set _ (δ / 2) hmeas.compl fun v hv ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hv
      exact le_of_lt (by
        simpa [Real.dist_eq] using hr (by simpa [Real.dist_eq, sub_sub_cancel_left] using hv))
    have hset : ∫ v in {v : ℝ | r ≤ |v|}ᶜ, rieszMollifier k ε v ≤ 1 :=
      (integral_rieszMollifier hk hε) ▸
        MeasureTheory.setIntegral_le_integral hψ_int (Filter.Eventually.of_forall hψ_nn)
    nlinarith

/-! ### Part 3: Integration by parts, Riemann sums, and Taylor polynomial remainder -/

private lemma intervalIntegral_mul_deriv_sub {a b x : ℝ} {q φ : ℝ → ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hqa : q a = 0) (hqb : q b = 0) :
    ∫ u in a..b, q u * deriv φ (x - u) = ∫ u in a..b, deriv q u * φ (x - u) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (v' := fun u : ℝ ↦ -deriv φ (x - u))
    (fun u _ ↦ (hq.differentiable (by decide)).differentiableAt.hasDerivAt)
    (fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub x
      simpa [Function.comp_def] using
        ((hφ.differentiable (by decide)).differentiableAt.hasDerivAt).comp u h1)
    ((hq.continuous_deriv (by decide)).intervalIntegrable a b)
    ((((hφ.continuous_deriv (by decide)).comp
      (continuous_const.sub continuous_id)).neg).intervalIntegrable a b)
  rw [hqa, hqb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hneg : ∫ u in a..b, q u * (-deriv φ (x - u)) = -(∫ u in a..b, q u * deriv φ (x - u)) := by
    simp_rw [mul_neg]; exact intervalIntegral.integral_neg
  linarith

private lemma intervalIntegral_mul_iteratedDeriv_sub {a b x : ℝ} {q φ : ℝ → ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hqa : ∀ j, iteratedDeriv j q a = 0) (hqb : ∀ j, iteratedDeriv j q b = 0) (ℓ : ℕ) :
    ∫ u in a..b, q u * iteratedDeriv ℓ φ (x - u) =
      ∫ u in a..b, iteratedDeriv ℓ q u * φ (x - u) := by
  induction ℓ generalizing q with
  | zero => simp [iteratedDeriv_zero]
  | succ ℓ ih =>
    have h1 := intervalIntegral_mul_deriv_sub (a := a) (b := b) (x := x) hq
      (contDiff_iteratedDeriv_infty hφ ℓ)
      (by simpa [iteratedDeriv_zero] using hqa 0) (by simpa [iteratedDeriv_zero] using hqb 0)
    have h2 := ih (contDiff_infty_iff_deriv.mp hq).2
      (fun j ↦ by rw [← iteratedDeriv_succ']; exact hqa (j + 1))
      (fun j ↦ by rw [← iteratedDeriv_succ']; exact hqb (j + 1))
    simp_rw [iteratedDeriv_succ]
    refine h1.trans (h2.trans ?_); congr 1; ext u; rw [← iteratedDeriv_succ', iteratedDeriv_succ]

private lemma intervalIntegral_eq_integral_of_zero_outside {B : ℝ} (hB : 0 < B)
    {h : ℝ → ℝ} (hzero : ∀ u : ℝ, B ≤ |u| → h u = 0) :
    ∫ u in (-B)..B, h u = ∫ u : ℝ, h u := by
  rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine congrArg _ (funext fun u ↦ ?_)
  by_cases hu : u ∈ Ioc (-B) B
  · simp [Set.indicator_of_mem hu]
  · simp only [Set.indicator_of_notMem hu]; symm; apply hzero
    by_contra hlt; apply hu
    have := abs_lt.mp (lt_of_not_ge hlt); exact ⟨this.1, this.2.le⟩

private lemma exists_riemann_sum_approx {R a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x ∈ Set.Icc (-R) R,
      |(∑ r : Fin n, ((b - a) / n) * F x (a + (r : ℝ) * ((b - a) / n))) -
        ∫ u in a..b, F x u| ≤ δ := by
  have hK : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn)
    (δ / (b - a)) (div_pos hδ (sub_pos.mpr hab))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / ρ)
  refine ⟨max N₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hn)
  set Δ : ℝ := (b - a) / n; have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hab) hn_pos
  have hΔ_lt : Δ < ρ := by
    have h1 : (b - a) / ρ < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hn)
    rw [div_lt_iff₀ hρ_pos] at h1; rw [div_lt_iff₀ hn_pos]; linarith
  set t : ℕ → ℝ := fun r ↦ a + (r : ℝ) * Δ
  have hF_int : ∀ r : ℕ, IntervalIntegrable (fun u ↦ F x u) volume (t r) (t (r + 1)) := fun r ↦
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hstep : ∀ r : ℕ, t (r + 1) - t r = Δ := fun r ↦ by simp only [t]; push_cast; ring
  have hsplit : ∫ u in a..b, F x u = ∑ r ∈ Finset.range n, ∫ u in t r..t (r + 1), F x u := by
    rw [← show t 0 = a by simp [t], ← show t n = b by simp only [t, Δ]; field_simp; ring]
    exact (intervalIntegral.sum_integral_adjacent_intervals (fun r _ ↦ hF_int r)).symm
  rw [hsplit, ← Fin.sum_univ_eq_sum_range]
  simp_rw [show ∀ r : Fin n, Δ * F x (a + (r : ℝ) * Δ) = ∫ u in t r..t (r + 1), F x (t r) from
    fun r ↦ by rw [intervalIntegral.integral_const, smul_eq_mul, hstep]]
  rw [← Finset.sum_sub_distrib]
  have ht_le : ∀ m ≤ n, t m ∈ Set.Icc a b := fun m hm ↦
    ⟨by simp only [t]; nlinarith [Nat.cast_nonneg (α := ℝ) m], by
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
      have : (m : ℝ) * Δ ≤ b - a :=
        (mul_le_mul_of_nonneg_right hm' hΔ_pos.le).trans_eq (by simp only [Δ]; field_simp)
      simp only [t]; linarith⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (δ / (b - a)) * Δ) fun r _ ↦ ?_).trans_eq ?_)
  · rw [← intervalIntegral.integral_sub intervalIntegrable_const (hF_int r)]
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / (b - a))
      (f := fun u ↦ F x (t r) - F x u) (a := t r) (b := t (r + 1)) fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith [hstep r])] at hu
      have htr := ht_le r.1 (le_of_lt r.2)
      have hdist : dist (x, t r) (x, u) < ρ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          abs_of_nonpos (by linarith [hu.1])]; linarith [hu.2, hstep r]
      simpa [Real.dist_eq, Real.norm_eq_abs] using (hρ (x, t r) ⟨hx, htr⟩ (x, u)
        ⟨hx, ⟨le_trans htr.1 hu.1.le, le_trans hu.2 (ht_le _ r.2).2⟩⟩ hdist).le
    simpa [Real.norm_eq_abs, hstep r, abs_of_pos hΔ_pos] using hni
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Δ]
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (j : ℕ) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) (x : ℝ) :
    iteratedDeriv j (fun t ↦ ∑ i ∈ s, F i t) x = ∑ i ∈ s, iteratedDeriv j (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFs : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun t ↦ ∑ i ∈ insert a s, F i t) = F a + (fun t ↦ ∑ i ∈ s, F i t) from
        funext fun t ↦ by simp [Finset.sum_insert ha],
      iteratedDeriv_add (contDiffAt_top (hF a (Finset.mem_insert_self a s)) j x)
        (contDiffAt_top (ContDiff.sum hFs) j x), ih hFs, Finset.sum_insert ha]

private lemma iteratedDeriv_pow_eq (i j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun s : ℝ ↦ s ^ i) x = (Nat.descFactorial i j : ℝ) * x ^ (i - j) := by
  revert x; induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x; rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun s : ℝ ↦ (Nat.descFactorial i j : ℝ) * s ^ (i - j))
        ((Nat.descFactorial i j : ℝ) * ((i - j : ℕ) : ℝ) * x ^ (i - j - 1)) x := by
      convert (hasDerivAt_pow (i - j) x).const_mul (Nat.descFactorial i j : ℝ) using 1; ring
    rw [hd.deriv, Nat.descFactorial_succ, show i - (j + 1) = i - j - 1 by omega]; push_cast; ring

private lemma iteratedDeriv_zero_outside {B : ℝ} {q : ℝ → ℝ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hzero : ∀ x : ℝ, B < |x| → q x = 0)
    (ℓ : ℕ) (x : ℝ) (hx : B ≤ |x|) :
    iteratedDeriv ℓ q x = 0 := by
  have hgt : ∀ y : ℝ, B < |y| → iteratedDeriv ℓ q y = 0 := fun y hy ↦ by
    have hev : q =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hy) hzero
    rw [hev.iteratedDeriv_eq ℓ]; simp
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact hgt x hlt
  · set sgn : ℝ := if 0 ≤ x then 1 else -1
    have htend : Filter.Tendsto (fun n : ℕ ↦ x + sgn * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 x) := by
      simpa [mul_zero, add_zero] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := sgn)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have hlim : Filter.Tendsto (fun n : ℕ ↦ iteratedDeriv ℓ q (x + sgn * (1 / ((n : ℝ) + 1))))
        Filter.atTop (𝓝 (iteratedDeriv ℓ q x)) :=
      ((contDiff_iteratedDeriv_infty hq ℓ).continuous.tendsto x).comp htend
    rw [show (fun n : ℕ ↦ iteratedDeriv ℓ q (x + sgn * (1 / ((n : ℝ) + 1)))) = fun _ ↦ 0 from
      funext fun n ↦ hgt _ (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        by_cases hx0 : 0 ≤ x
        · have : x = B := by rw [abs_of_nonneg hx0] at heq; linarith
          simp only [sgn, hx0, ↓reduceIte, one_mul]; rw [abs_of_nonneg (by linarith)]; linarith
        · have : x = -B := by rw [abs_of_neg (not_le.mp hx0)] at heq; linarith
          simp only [sgn, hx0, ↓reduceIte, neg_mul,
            one_mul]; rw [abs_of_neg (by linarith)]; linarith)] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma exists_poly_mvt_approx {k : ℕ} (hk : 1 ≤ k) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {h₀ : ℝ → ℝ} (hh₀ : ContDiff ℝ (⊤ : ℕ∞) h₀)
    (hbd : ∀ ℓ ≤ 2, ∀ x ∈ Set.Icc (-R) R, |iteratedDeriv (2 * k + ℓ) h₀ x| ≤ δ) :
    ∃ P : Polynomial ℝ, P.natDegree < 2 * k ∧
      ∀ j ≤ 2 * k + 2, ∀ x ∈ Set.Icc (-R) R,
        |iteratedDeriv j (fun s : ℝ ↦ h₀ s - P.eval s) x| ≤ (max 1 R) ^ (2 * k) * δ := by
  set M_R : ℝ := max 1 R; have hMR_ge : 1 ≤ M_R := le_max_left 1 R
  set c : ℕ → ℝ := fun i ↦ iteratedDeriv i h₀ 0 / (i.factorial : ℝ)
  set P : Polynomial ℝ := ∑ i ∈ Finset.range (2 * k), Polynomial.C (c i) * Polynomial.X ^ i
  have hP_deg : P.natDegree < 2 * k := by
    by_cases hP0 : P = 0
    · simp only [hP0, Polynomial.natDegree_zero]; omega
    refine (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr <|
      lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * k))).mpr fun i hi ↦ ?_)
    calc (Polynomial.C (c i) * Polynomial.X ^ i).degree
        ≤ (Polynomial.C (c i)).degree + (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
      _ < ((2 * k : ℕ) : WithBot ℕ) := by
          rw [zero_add]; exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
  have hP_eval : (fun s : ℝ ↦ P.eval s) = fun s : ℝ ↦ ∑ i ∈ Finset.range (2 * k), c i * s ^ i :=
    funext fun s ↦ by change Polynomial.evalRingHom s P = _; simp [P, map_sum]
  have hP_term_cd : ∀ i : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ c i * s ^ i) :=
    fun i ↦ contDiff_const.mul (contDiff_id.pow i)
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ P.eval s) :=
    hP_eval ▸ ContDiff.sum fun i _ ↦ hP_term_cd i
  set d : ℝ → ℝ := h₀ - (fun s : ℝ ↦ P.eval s)
  have hd_ge : ∀ ℓ ≤ 2, ∀ x ∈ Set.Icc (-R) R, |iteratedDeriv (2 * k + ℓ) d x| ≤ δ :=
    fun ℓ hℓ x hx ↦ by
    have hP0 : iteratedDeriv (2 * k + ℓ) (fun s : ℝ ↦ P.eval s) x = 0 := by
      rw [hP_eval, iteratedDeriv_finset_sum _ _ _ (fun i _ ↦ hP_term_cd i) x]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hi; omega)]; simp
    rw [iteratedDeriv_sub (contDiffAt_top hh₀ _ x) (contDiffAt_top hP_cd _ x), hP0, sub_zero]
    exact hbd ℓ hℓ x hx
  have hd_zero : ∀ i < 2 * k, iteratedDeriv i d 0 = 0 := fun i hi ↦ by
    have hPi : iteratedDeriv i (fun s : ℝ ↦ P.eval s) 0 = iteratedDeriv i h₀ 0 := by
      rw [hP_eval, iteratedDeriv_finset_sum _ _ _ (fun m _ ↦ hP_term_cd m) 0]
      simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq]
      rw [Finset.sum_eq_single i]
      · simp only [c, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
        have : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i); field_simp
      · intro b _ hbi
        rcases lt_or_gt_of_ne hbi with hlt | hgt
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        · simp [zero_pow (by omega : b - i ≠ 0)]
      · intro hni; exact False.elim (hni (Finset.mem_range.mpr hi))
    rw [iteratedDeriv_sub (contDiffAt_top hh₀ _ 0) (contDiffAt_top hP_cd _ 0), hPi, sub_self]
  have hd_down : ∀ m ≤ 2 * k, ∀ x ∈ Set.Icc (-R) R,
      |iteratedDeriv (2 * k - m) d x| ≤ M_R ^ m * δ := by
    intro m; induction m with
    | zero => intro _ x hx; simpa using hd_ge 0 (by omega) x hx
    | succ m ih =>
      intro hm x hx; set i : ℕ := 2 * k - (m + 1)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv i d)
        (fun y _ ↦ ((contDiff_iteratedDeriv_infty (hh₀.sub hP_cd) i).differentiable
          (by decide)).differentiableAt)
        (fun y hy ↦ by
          rw [← iteratedDeriv_succ, show i + 1 = 2 * k - m by omega, Real.norm_eq_abs]
          exact ih (by omega) y hy)
        (convex_Icc (-R) R) (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (-R) R) hx
      rw [hd_zero i (by omega), sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact (hmvt.trans (mul_le_mul_of_nonneg_left
        ((abs_le.mpr ⟨hx.1, hx.2⟩).trans (le_max_right 1 R)) (by positivity))).trans_eq (by ring)
  refine ⟨P, hP_deg, fun j hj x hx ↦ ?_⟩
  by_cases hjk : j ≤ 2 * k
  · have hm := hd_down (2 * k - j) (by omega) x hx
    rw [show 2 * k - (2 * k - j) = j by omega] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hMR_ge (by omega)) hδ.le)
  · rw [show j = 2 * k + (j - 2 * k) by omega]
    exact (hd_ge (j - 2 * k) (by omega) x hx).trans
      (le_mul_of_one_le_left hδ.le (one_le_pow₀ hMR_ge))

/-- Any smooth real function whose `2k`-th derivative (`k ≥ 1`) is everywhere nonnegative can be
approximated arbitrarily closely in `C^{2k+2}[-R, R]` by a nonnegative finite linear combination
of translates of `s ↦ (s ^ 2 + ε ^ 2) ^ (k - 1 / 2)` plus a polynomial of degree less than `2k`.
-/
theorem exists_mollifier_sum_approx_of_iteratedDeriv_nonneg
    {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ iteratedDeriv (2 * k) f x)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (_ : 0 < ε) (n : ℕ) (w u : Fin n → ℝ) (P : Polynomial ℝ),
      (∀ r, 0 ≤ w r) ∧ P.natDegree < 2 * k ∧
      ∀ j ≤ 2 * k + 2, ∀ x ∈ Set.Icc (-R) R,
        |iteratedDeriv j (fun s : ℝ ↦ f s -
          ((∑ r : Fin n, w r * ((s - u r) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)) +
            P.eval s)) x| ≤ η := by
  set χ : ContDiffBump (0 : ℝ) := ⟨2 * R, 3 * R, by linarith, by linarith⟩
  set gCut : ℝ → ℝ := fun x ↦ χ x * iteratedDeriv (2 * k) f x
  have hgCut_cd : ContDiff ℝ (⊤ : ℕ∞) gCut :=
    (χ.contDiff (n := (⊤ : ℕ∞))).mul (contDiff_iteratedDeriv_infty hf (2 * k))
  have hgCut_deriv_zero : ∀ ℓ : ℕ, ∀ x : ℝ, 3 * R ≤ |x| → iteratedDeriv ℓ gCut x = 0 :=
    iteratedDeriv_zero_outside hgCut_cd fun x hx ↦ by
      simp [gCut, χ.zero_of_le_dist (by simpa [Real.dist_eq] using hx.le)]
  have hgCut_supp : ∀ ℓ : ℕ, HasCompactSupport (iteratedDeriv ℓ gCut) := fun ℓ ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(3 * R)) (b := 3 * R))
      fun x hx ↦ by
        by_contra hnot; apply hx; apply hgCut_deriv_zero ℓ x
        by_contra hlt; apply hnot; exact abs_le.mp (le_of_not_ge hlt)
  have hgCut_eq_g : ∀ ℓ : ℕ, ∀ x ∈ Set.Icc (-R) R,
      iteratedDeriv ℓ gCut x = iteratedDeriv (2 * k + ℓ) f x := fun ℓ x hx ↦ by
    have hev : gCut =ᶠ[𝓝 x] iteratedDeriv (2 * k) f := by
      have hmem : Metric.ball (0 : ℝ) (2 * R) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds <| by
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [abs_le.mpr ⟨hx.1, hx.2⟩]
      filter_upwards [hmem] with y hy
      simp [gCut, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    rw [hev.iteratedDeriv_eq ℓ, show 2 * k + ℓ = ℓ + 2 * k by omega, iteratedDeriv_add_eq]
  set δ : ℝ := η / (max 1 R) ^ (2 * k)
  have hδ_pos : 0 < δ := div_pos hη (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 R)) _)
  have hε_ex : ∀ ℓ : ℕ, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x : ℝ,
      |(∫ v : ℝ, iteratedDeriv ℓ gCut (x - v) * rieszMollifier k ε v) -
        iteratedDeriv ℓ gCut x| ≤ δ / 2 := fun ℓ ↦
    exists_eps_approx_conv hk (contDiff_iteratedDeriv_infty hgCut_cd ℓ).continuous
      (hgCut_supp ℓ) (half_pos hδ_pos)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hε_ex 0; obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hε_ex 1
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hε_ex 2
  set ε : ℝ := min ε₀ (min ε₁ ε₂)
  have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min hε₁_pos hε₂_pos)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (rieszMollifier k ε) :=
    contDiff_const.mul (contDiff_sq_add_rpow _ hε_pos)
  have hibp_all : ∀ ℓ : ℕ, ∀ x : ℝ,
      ∫ u in (-3 * R)..(3 * R), gCut u * iteratedDeriv ℓ (rieszMollifier k ε) (x - u) =
        ∫ v : ℝ, iteratedDeriv ℓ gCut (x - v) * rieszMollifier k ε v := fun ℓ x ↦ by
    rw [intervalIntegral_mul_iteratedDeriv_sub hgCut_cd hψ_cd
      (fun j ↦ hgCut_deriv_zero j (-3 * R) (by rw [abs_of_neg (by linarith)]; linarith))
      (fun j ↦ hgCut_deriv_zero j (3 * R) (by rw [abs_of_pos (by linarith)])) ℓ,
      show (-3 * R : ℝ) = -(3 * R) by ring,
      intervalIntegral_eq_integral_of_zero_outside (by linarith : 0 < 3 * R)
        (fun u hu ↦ by simp [hgCut_deriv_zero ℓ u hu])]
    simpa [sub_sub_cancel] using (MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ ↦ iteratedDeriv ℓ gCut u * rieszMollifier k ε (x - u)) volume x).symm
  have hF_cont : ∀ ℓ : ℕ, Continuous (fun p : ℝ × ℝ ↦
      gCut p.2 * iteratedDeriv ℓ (rieszMollifier k ε) (p.1 - p.2)) := fun ℓ ↦
    (hgCut_cd.continuous.comp continuous_snd).mul
      ((contDiff_iteratedDeriv_infty hψ_cd ℓ).continuous.comp (continuous_fst.sub continuous_snd))
  obtain ⟨N₀, _, hN₀⟩ := exists_riemann_sum_approx (R := R)
    (F := fun x u ↦ gCut u * iteratedDeriv 0 (rieszMollifier k ε) (x - u))
    (by linarith : -3 * R < 3 * R) (half_pos hδ_pos) (hF_cont 0)
  obtain ⟨N₁, _, hN₁⟩ := exists_riemann_sum_approx (R := R)
    (F := fun x u ↦ gCut u * iteratedDeriv 1 (rieszMollifier k ε) (x - u))
    (by linarith : -3 * R < 3 * R) (half_pos hδ_pos) (hF_cont 1)
  obtain ⟨N₂, _, hN₂⟩ := exists_riemann_sum_approx (R := R)
    (F := fun x u ↦ gCut u * iteratedDeriv 2 (rieszMollifier k ε) (x - u))
    (by linarith : -3 * R < 3 * R) (half_pos hδ_pos) (hF_cont 2)
  set n : ℕ := max N₀ (max N₁ N₂); set Δ : ℝ := (3 * R - (-3 * R)) / n
  set u : Fin n → ℝ := fun r ↦ -3 * R + (r : ℝ) * Δ
  set c_k : ℝ := ((Nat.doubleFactorial (2 * k - 1) : ℝ) ^ 2 * rieszNormConst k)⁻¹
  have hck_pos : 0 < c_k := by
    have := Nat.cast_pos (α := ℝ).mpr (Nat.doubleFactorial_pos (2 * k - 1))
    have := rieszNormConst_pos hk; positivity
  set w : Fin n → ℝ := fun r ↦ c_k * (Δ * gCut (u r))
  set S : ℝ → ℝ := fun s ↦ ∑ r : Fin n, w r * ((s - u r) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)
  have hS_term_cd : ∀ r : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ w r * ((s - u r) ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)) :=
    fun r ↦ contDiff_const.mul
      ((contDiff_sq_add_rpow _ hε_pos).comp (contDiff_id.sub contDiff_const))
  have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := ContDiff.sum fun r _ ↦ hS_term_cd r
  have hS_deriv : ∀ ℓ : ℕ, ∀ x : ℝ,
      iteratedDeriv (2 * k + ℓ) S x =
        ∑ r : Fin n, Δ * gCut (u r) * iteratedDeriv ℓ (rieszMollifier k ε) (x - u r) := fun ℓ x ↦ by
    rw [iteratedDeriv_finset_sum Finset.univ (2 * k + ℓ) _ (fun r _ ↦ hS_term_cd r) x]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, show 2 * k + ℓ = ℓ + 2 * k by omega, iteratedDeriv_add_eq,
      iteratedDeriv_comp_sub_const (n := 2 * k) (s := u r)
        (f := fun s : ℝ ↦ (s ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)),
      show (fun t : ℝ ↦ iteratedDeriv (2 * k)
          (fun s : ℝ ↦ (s ^ 2 + ε ^ 2) ^ ((k : ℝ) - 1 / 2)) (t - u r)) =
        fun t : ℝ ↦ c_k⁻¹ * rieszMollifier k ε (t - u r) from funext fun t ↦ by
          rw [iteratedDeriv_sq_add_rpow_half k hε_pos (t - u r)]
          unfold rieszMollifier; simp only [c_k, inv_inv]
          have hI : rieszNormConst k ≠ 0 := (rieszNormConst_pos hk).ne'; field_simp,
      iteratedDeriv_const_mul_field,
      congr_fun (iteratedDeriv_comp_sub_const (n := ℓ) (s := u r) (f := rieszMollifier k ε)) x]
    simp only [w]; have hck_ne : c_k ≠ 0 := hck_pos.ne'; field_simp
  have hh₀_bound : ∀ ℓ ≤ 2, ∀ x ∈ Set.Icc (-R) R,
      |iteratedDeriv (2 * k + ℓ) (f - S) x| ≤ δ := by
    intro ℓ hℓ x hx
    rw [iteratedDeriv_sub (contDiffAt_top hf _ x) (contDiffAt_top hS_cd _ x),
      hS_deriv ℓ x, ← hgCut_eq_g ℓ x hx, abs_sub_comm]
    refine (abs_sub_le _ (∫ v : ℝ, iteratedDeriv ℓ gCut (x - v) * rieszMollifier k ε v) _).trans ?_
    have hmul : ∀ r : Fin n, Δ * gCut (u r) * iteratedDeriv ℓ (rieszMollifier k ε) (x - u r) =
        Δ * (gCut (u r) * iteratedDeriv ℓ (rieszMollifier k ε) (x - u r)) := fun _ ↦ mul_assoc _ _ _
    simp_rw [hmul]
    refine add_le_add ?_ ?_ |>.trans (add_halves δ).le
    · rw [← hibp_all ℓ x]
      interval_cases ℓ
      · exact hN₀ n (le_max_left _ _) x hx
      · exact hN₁ n (le_trans (le_max_left _ _) (le_max_right _ _)) x hx
      · exact hN₂ n (le_trans (le_max_right _ _) (le_max_right _ _)) x hx
    · interval_cases ℓ
      · exact hε₀ ε hε_pos (min_le_left _ _) x
      · exact hε₁ ε hε_pos (le_trans (min_le_right _ _) (min_le_left _ _)) x
      · exact hε₂ ε hε_pos (le_trans (min_le_right _ _) (min_le_right _ _)) x
  obtain ⟨P, hP_deg, hP_bd⟩ := exists_poly_mvt_approx hk hR hδ_pos (hf.sub hS_cd) hh₀_bound
  refine ⟨ε, hε_pos, n, w, u, P, fun r ↦ mul_nonneg hck_pos.le (mul_nonneg
    (div_nonneg (by linarith) (Nat.cast_nonneg n)) (mul_nonneg χ.nonneg (hf_nonneg _))),
    hP_deg, fun j hj x hx ↦ ?_⟩
  rw [show (fun s : ℝ ↦ f s - (S s + P.eval s)) = fun s : ℝ ↦ (f - S) s - P.eval s from
    funext fun s ↦ by simp only [Pi.sub_apply]; ring]
  refine (hP_bd j hj x hx).trans_eq ?_
  have : (max 1 R) ^ (2 * k) ≠ 0 :=
    (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 R)) _).ne'
  simp only [δ]; field_simp

end PaperLib.Real
