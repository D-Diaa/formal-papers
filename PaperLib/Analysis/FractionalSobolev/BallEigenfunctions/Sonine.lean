module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.RadonTransform.BesselZero

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Sonine First Integral and Jacobi–Bessel Transform

Proves Sonine's first integral for `Real.besselJ` via termwise Beta integration and the
Rodrigues-based `m`-fold integration-by-parts evaluation of
`∫₀¹ (1 - u)^α u^{β/2} P_m^{(α, β)}(2u - 1) J_β(z √u) du`.

## Main declarations

* `TauCeti.RealFracSobolev.integral_one_sub_rpow_mul_besselJ`:
  Sonine's first integral for `γ > -1`, `ν > -1`, `z > 0`.
* `TauCeti.RealFracSobolev.integral_one_sub_rpow_mul_jacobiPoly_mul_besselJ`:
  Rodrigues–Sonine Jacobi–Bessel integral for `α > -1`, `β > -1`, `m : ℕ`, `z > 0`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Polynomial Set Topology
open scoped Nat Real

private lemma gamma_add_nat_le_gamma_add_nat {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    Real.Gamma r ≤ Real.Gamma (r + m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hrk : 1 ≤ r + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by linarith)]
    exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos (by linarith)).le hrk)

private lemma tendsto_finset_sum_real {ι : Type*} {α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun u ↦ ∑ i ∈ s, f i u) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Sonine's first integral** (`Real.besselJ` form): for `γ > -1`, `ν > -1`, and `z > 0`,
`∫ u in Ioo 0 1, (1 - u)^γ * u^(ν/2) * J_ν(z √u)` equals
`Γ(γ + 1) * (z / 2)^(-(γ + 1)) * J_{ν + γ + 1}(z)`. -/
theorem integral_one_sub_rpow_mul_besselJ {γ ν z : ℝ} (hγ : -1 < γ) (hν : -1 < ν) (hz : 0 < z) :
    ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν / 2) * Real.besselJ ν (z * Real.sqrt u) =
      Real.Gamma (γ + 1) * (z / 2) ^ (-(γ + 1)) * Real.besselJ (ν + γ + 1) z := by
  let F : ℕ → ℝ → ℝ := fun j u ↦
    ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j + ν) / (j ! * Real.Gamma (j + ν + 1))) *
      ((1 - u) ^ γ * u ^ (ν + j))
  have hsum_pt : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasSum (fun j : ℕ ↦ F j u)
        ((1 - u) ^ γ * u ^ (ν / 2) * Real.besselJ ν (z * Real.sqrt u)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hs := (Real.hasSum_besselJ ν (z * Real.sqrt u)).mul_left ((1 - u) ^ γ * u ^ (ν / 2))
    refine hs.congr_fun fun j ↦ ?_
    dsimp only [F]
    have harg : (z * Real.sqrt u / 2) ^ (2 * (j : ℝ) + ν) =
        (z / 2) ^ (2 * (j : ℝ) + ν) * u ^ ((j : ℝ) + ν / 2) := by
      rw [mul_div_right_comm, Real.mul_rpow (by positivity) (Real.sqrt_nonneg u)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
      congr 1; ring
    have hupow : u ^ (ν / 2) * u ^ ((j : ℝ) + ν / 2) = u ^ (ν + j) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    rw [harg, ← hupow]
    ring
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Ioo (0 : ℝ) 1) volume := fun j ↦ by
    have hbeta : IntegrableOn (fun t : ℝ ↦ t ^ (ν + (j : ℝ) + 1 - 1) * (1 - t) ^ (γ + 1 - 1))
        (Ioo (0 : ℝ) 1) volume :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨(by linarith [Nat.cast_nonneg (α := ℝ) j] : 0 < ν + (j : ℝ) + 1),
          (by linarith : 0 < γ + 1)⟩
    have hmul : IntegrableOn (fun t : ℝ ↦ ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j + ν) /
        (j ! * Real.Gamma (j + ν + 1))) * (t ^ (ν + (j : ℝ) + 1 - 1) * (1 - t) ^ (γ + 1 - 1)))
        (Ioo (0 : ℝ) 1) volume := hbeta.const_mul _
    refine hmul.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only [F]
    rw [show ν + (j : ℝ) + 1 - 1 = ν + j by ring, show γ + 1 - 1 = γ by ring,
      mul_comm ((1 - u) ^ γ)]
  have hF_val : ∀ j : ℕ, ∫ u in Ioo (0 : ℝ) 1, F j u =
      Real.Gamma (γ + 1) * ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j + ν) /
        ((j ! : ℝ) * Real.Gamma (j + (ν + γ + 1) + 1))) := by
    intro j
    have ha : 0 < ν + (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : 0 < γ + 1 := by linarith
    have hΓj : 0 < Real.Gamma ((j : ℝ) + ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hval := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hval
    have heq : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν + j) =
        Real.Gamma (ν + j + 1) * Real.Gamma (γ + 1) / Real.Gamma (ν + j + 1 + (γ + 1)) := by
      calc ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν + j)
          = ∫ t in Ioo (0 : ℝ) 1, t ^ (ν + j + 1 - 1) * (1 - t) ^ (γ + 1 - 1) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
            rw [show ν + (j : ℝ) + 1 - 1 = ν + j by ring, show γ + 1 - 1 = γ by ring, mul_comm]
        _ = ProbabilityTheory.beta (ν + j + 1) (γ + 1) := hval
        _ = Real.Gamma (ν + j + 1) * Real.Gamma (γ + 1) /
              Real.Gamma (ν + j + 1 + (γ + 1)) := rfl
    calc ∫ u in Ioo (0 : ℝ) 1, F j u
        = ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j + ν) / ((j ! : ℝ) * Real.Gamma (j + ν + 1))) *
            ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν + j) := by
          dsimp only [F]; rw [integral_const_mul]
      _ = ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j + ν) / ((j ! : ℝ) * Real.Gamma (j + ν + 1))) *
            (Real.Gamma (ν + j + 1) * Real.Gamma (γ + 1) / Real.Gamma (ν + j + 1 + (γ + 1))) := by
          rw [heq]
      _ = Real.Gamma (γ + 1) * ((-1 : ℝ) ^ j * (z / 2) ^ (2 * j + ν) /
            ((j ! : ℝ) * Real.Gamma (j + (ν + γ + 1) + 1))) := by
          rw [show (j : ℝ) + ν + 1 = ν + j + 1 by ring,
            show ν + (j : ℝ) + 1 + (γ + 1) = j + (ν + γ + 1) + 1 by ring]
          field_simp [hΓj.ne']
  have hF_norm : ∀ j : ℕ, ∫ u in Ioo (0 : ℝ) 1, ‖F j u‖ =
      Real.Gamma (γ + 1) * ((z / 2) ^ (2 * j + ν) /
        ((j ! : ℝ) * Real.Gamma (j + (ν + γ + 1) + 1))) := by
    intro j
    have ha : 0 < ν + (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : 0 < γ + 1 := by linarith
    have hΓj : 0 < Real.Gamma ((j : ℝ) + ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hval := TauCeti.integral_rpow_mul_one_sub_rpow ha hb
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hval
    have heq : ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν + j) =
        Real.Gamma (ν + j + 1) * Real.Gamma (γ + 1) / Real.Gamma (ν + j + 1 + (γ + 1)) := by
      calc ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν + j)
          = ∫ t in Ioo (0 : ℝ) 1, t ^ (ν + j + 1 - 1) * (1 - t) ^ (γ + 1 - 1) := by
            refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
            rw [show ν + (j : ℝ) + 1 - 1 = ν + j by ring, show γ + 1 - 1 = γ by ring, mul_comm]
        _ = ProbabilityTheory.beta (ν + j + 1) (γ + 1) := hval
        _ = Real.Gamma (ν + j + 1) * Real.Gamma (γ + 1) /
              Real.Gamma (ν + j + 1 + (γ + 1)) := rfl
    have hnorm : ∀ u ∈ Ioo (0 : ℝ) 1, ‖F j u‖ =
        ((z / 2) ^ (2 * j + ν) / ((j ! : ℝ) * Real.Gamma (j + ν + 1))) *
          ((1 - u) ^ γ * u ^ (ν + j)) := fun u hu ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) hΓj),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
          (Real.rpow_nonneg hu.1.le _))]
    rw [setIntegral_congr_fun measurableSet_Ioo hnorm, integral_const_mul, heq,
      show (j : ℝ) + ν + 1 = ν + j + 1 by ring,
      show ν + (j : ℝ) + 1 + (γ + 1) = j + (ν + γ + 1) + 1 by ring]
    field_simp [hΓj.ne']
  have hsum_norm : Summable fun j : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, ‖F j u‖ := by
    simp_rw [hF_norm]
    rw [← summable_nat_add_iff 3]
    set r : ℝ := (3 : ℝ) + (ν + γ + 1) + 1
    have hr : 1 ≤ r := by dsimp [r]; linarith
    have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos (by linarith)
    have hmaj : Summable fun m : ℕ ↦
        (Real.Gamma (γ + 1) * (z / 2) ^ (2 * (3 : ℝ) + ν) / Real.Gamma r) *
          (((z / 2) ^ 2) ^ m / (m ! : ℝ)) :=
      (Real.summable_pow_div_factorial ((z / 2) ^ 2)).mul_left _
    refine hmaj.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    · have hΓ1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hΓ2 : 0 < Real.Gamma (((m + 3 : ℕ) : ℝ) + (ν + γ + 1) + 1) :=
        Real.Gamma_pos_of_pos (by push_cast; linarith)
      positivity
    · have hΓ_le : Real.Gamma r ≤ Real.Gamma (((m + 3 : ℕ) : ℝ) + (ν + γ + 1) + 1) := by
        simpa [r, add_assoc, add_comm, add_left_comm] using
          gamma_add_nat_le_gamma_add_nat hr m
      have hfac_le : (m ! : ℝ) ≤ ((m + 3)! : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (by omega))
      have hpow : (z / 2) ^ (2 * ((m + 3 : ℕ) : ℝ) + ν) =
          (z / 2) ^ (2 * (3 : ℝ) + ν) * ((z / 2) ^ 2) ^ m := by
        rw [← Real.rpow_natCast ((z / 2) ^ 2) m, ← Real.rpow_natCast (z / 2) 2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      have hΓ1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hden_pos : 0 < (m ! : ℝ) * Real.Gamma r := mul_pos (by positivity) hΓr
      rw [hpow]
      calc Real.Gamma (γ + 1) * ((z / 2) ^ (2 * (3 : ℝ) + ν) * ((z / 2) ^ 2) ^ m /
              (((m + 3)! : ℝ) * Real.Gamma (((m + 3 : ℕ) : ℝ) + (ν + γ + 1) + 1)))
          ≤ Real.Gamma (γ + 1) * ((z / 2) ^ (2 * (3 : ℝ) + ν) * ((z / 2) ^ 2) ^ m /
              ((m ! : ℝ) * Real.Gamma r)) := by
            gcongr
        _ = (Real.Gamma (γ + 1) * (z / 2) ^ (2 * (3 : ℝ) + ν) / Real.Gamma r) *
              (((z / 2) ^ 2) ^ m / (m ! : ℝ)) := by ring
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, (∑' j : ℕ, F j u) =
      ∫ u in Ioo (0 : ℝ) 1, (1 - u) ^ γ * u ^ (ν / 2) * Real.besselJ ν (z * Real.sqrt u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ (hsum_pt u hu).tsum_eq
  rw [← hcongr, ← hint_tsum]
  have hsum_rhs : HasSum (fun j : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, F j u)
      (Real.Gamma (γ + 1) * (z / 2) ^ (-(γ + 1)) * Real.besselJ (ν + γ + 1) z) := by
    have hb := ((Real.hasSum_besselJ (ν + γ + 1) z).mul_left
      (Real.Gamma (γ + 1) * (z / 2) ^ (-(γ + 1))))
    refine hb.congr_fun fun j ↦ ?_
    rw [hF_val j]
    have hzpow : (z / 2) ^ (-(γ + 1)) * (z / 2) ^ (2 * (j : ℝ) + (ν + γ + 1)) =
        (z / 2) ^ (2 * (j : ℝ) + ν) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc Real.Gamma (γ + 1) * ((-1 : ℝ) ^ j * (z / 2) ^ (2 * (j : ℝ) + ν) /
            ((j ! : ℝ) * Real.Gamma ((j : ℝ) + (ν + γ + 1) + 1)))
        = Real.Gamma (γ + 1) * ((-1 : ℝ) ^ j *
            ((z / 2) ^ (-(γ + 1)) * (z / 2) ^ (2 * (j : ℝ) + (ν + γ + 1))) /
              ((j ! : ℝ) * Real.Gamma ((j : ℝ) + (ν + γ + 1) + 1))) := by rw [hzpow]
      _ = _ := by ring
  exact hsum_rhs.tsum_eq

private lemma contDiffAt_iteratedDeriv_nat {y : ℝ} :
    ∀ {k m : ℕ} {g : ℝ → ℝ}, ContDiffAt ℝ (m + k : ℕ) g y → ContDiffAt ℝ m (iteratedDeriv k g) y
  | 0, _, _, h => by simpa using h
  | k + 1, m, _, h => by
    rw [iteratedDeriv_succ']
    exact contDiffAt_iteratedDeriv_nat (h.derivWithin (by norm_cast))

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℝ} {y : ℝ} {k : ℕ}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) g y) :
    DifferentiableAt ℝ (iteratedDeriv k g) y :=
  (contDiffAt_iteratedDeriv_nat (m := 1) (k := k)
    (h.of_le (WithTop.coe_le_coe.mpr le_top))).differentiableAt one_ne_zero

/-- Globally smooth reduced Bessel profile `g_ν(z, u) = (z / 2)^ν * besselJOrderReduced ν (z^2 * u)`
agreeing with `u^(-ν / 2) * J_ν(z √u)` on `u > 0` for `z > 0`. -/
private def reducedSqrtBessel (ν z u : ℝ) : ℝ :=
  (z / 2) ^ ν * Real.besselJOrderReduced ν (z ^ 2 * u)

private lemma contDiff_reducedSqrtBessel (ν z : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reducedSqrtBessel ν z) :=
  contDiff_const.mul ((Real.contDiff_besselJOrderReduced ν).comp (contDiff_const.mul contDiff_id))

private lemma reducedSqrtBessel_eq_of_pos (ν : ℝ) {z u : ℝ} (hz : 0 < z) (hu : 0 < u) :
    reducedSqrtBessel ν z u = u ^ (-ν / 2) * Real.besselJ ν (z * Real.sqrt u) := by
  rw [reducedSqrtBessel, Real.besselJ_eq_rpow_mul_besselJOrderReduced]
  have hsq : (z * Real.sqrt u) ^ 2 = z ^ 2 * u := by rw [mul_pow, Real.sq_sqrt hu.le]
  have hpow : (z * Real.sqrt u / 2) ^ ν = (z / 2) ^ ν * u ^ (ν / 2) := by
    rw [mul_div_right_comm, Real.mul_rpow (by positivity) (Real.sqrt_nonneg u),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]; ring_nf
  rw [hsq, hpow]
  calc (z / 2) ^ ν * Real.besselJOrderReduced ν (z ^ 2 * u)
      = (z / 2) ^ ν * (u ^ (-ν / 2) * u ^ (ν / 2)) *
          Real.besselJOrderReduced ν (z ^ 2 * u) := by
        rw [← Real.rpow_add hu, show -ν / 2 + ν / 2 = 0 by ring, Real.rpow_zero, mul_one]
    _ = _ := by ring

private lemma hasDerivAt_reducedSqrtBessel (ν : ℝ) {z : ℝ} (hz : 0 < z) (u : ℝ) :
    HasDerivAt (reducedSqrtBessel ν z) (-(z / 2) * reducedSqrtBessel (ν + 1) z u) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(z ^ 2 * t) / 4) (-(z ^ 2 / 4)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (-(z ^ 2 / 4))) (-(z ^ 2 / 4)) u := by
      simpa using (hasDerivAt_id u).mul_const (-(z ^ 2 / 4))
    refine h1.congr_of_eventuallyEq (.of_forall fun t ↦ by ring)
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    (-(z ^ 2 * u) / 4)).comp u hlin
  have hred : HasDerivAt (fun t : ℝ ↦ Real.besselJOrderReduced ν (z ^ 2 * t))
      (-(z ^ 2 / 4) * Real.besselJOrderReduced (ν + 1) (z ^ 2 * u)) u := by
    refine (hF.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_apply]
      rw [Real.besselJOrderReduced_def,
        show ((-(z ^ 2 * t) / 4 : ℝ) : ℂ) = -((z ^ 2 * t : ℝ) : ℂ) / 4 by push_cast; ring,
        Complex.ofReal_add, Complex.ofReal_one]
    · rw [Real.besselJOrderReduced_def,
        show ((-(z ^ 2 * u) / 4 : ℝ) : ℂ) = -((z ^ 2 * u : ℝ) : ℂ) / 4 by push_cast; ring,
        show ((ν + 1 : ℝ) : ℂ) + 1 = ((ν + 1 : ℝ) + 1 : ℂ) by push_cast; ring]
      ring
  refine (hred.const_mul ((z / 2) ^ ν)).congr_deriv ?_
  dsimp only [reducedSqrtBessel]
  rw [Real.rpow_add (half_pos hz), Real.rpow_one]
  ring

private lemma iteratedDeriv_rpow_one_sub_of_lt (p : ℝ) :
    ∀ (k : ℕ) {u : ℝ}, u < 1 →
      iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ p) u =
        (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose p k * (1 - u) ^ (p - k) := by
  intro k
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p - k))
        (-(p - k) * (1 - u) ^ (p - k - 1)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      refine ((Real.hasDerivAt_rpow_const (p := p - k) (Or.inl h1u.ne')).comp u h1).congr_deriv ?_
      ring
    have hev : iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ p) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose p k * (1 - t) ^ (p - k) :=
      Filter.eventually_of_mem (eventually_lt_nhds hu) fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq, (hderiv.const_mul _).deriv]
    have hch : ((k + 1)! : ℝ) * Ring.choose p (k + 1) = (k ! : ℝ) * Ring.choose p k * (p - k) := by
      have h := Ring.choose_smul_choose p (show k ≤ k + 1 by omega)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at h
      have h' : ((k : ℝ) + 1) * Ring.choose p (k + 1) = Ring.choose p k * (p - k) := by
        exact_mod_cast h
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc (((k : ℝ) + 1) * (k ! : ℝ)) * Ring.choose p (k + 1)
          = (k ! : ℝ) * (((k : ℝ) + 1) * Ring.choose p (k + 1)) := by ring
        _ = (k ! : ℝ) * (Ring.choose p k * (p - k)) := by rw [h']
        _ = _ := by ring
    rw [show p - ((k + 1 : ℕ) : ℝ) = p - k - 1 by push_cast; ring, pow_succ]
    calc (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose p k * (-(p - k) * (1 - u) ^ (p - k - 1))
        = (-1 : ℝ) ^ k * (-1) * ((k ! : ℝ) * Ring.choose p k * (p - k)) *
            (1 - u) ^ (p - k - 1) := by ring
      _ = _ := by rw [← hch]; ring

private lemma iteratedDeriv_rpow_of_pos (p : ℝ) :
    ∀ (k : ℕ) {u : ℝ}, 0 < u →
      iteratedDeriv k (fun t : ℝ ↦ t ^ p) u =
        (k ! : ℝ) * Ring.choose p k * u ^ (p - k) := by
  intro k
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ (p - k)) ((p - k) * u ^ (p - k - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hev : iteratedDeriv k (fun t : ℝ ↦ t ^ p) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (k ! : ℝ) * Ring.choose p k * t ^ (p - k) :=
      Filter.eventually_of_mem (eventually_gt_nhds hu) fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq, (hderiv.const_mul _).deriv]
    have hch : ((k + 1)! : ℝ) * Ring.choose p (k + 1) = (k ! : ℝ) * Ring.choose p k * (p - k) := by
      have h := Ring.choose_smul_choose p (show k ≤ k + 1 by omega)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
        Ring.choose_one_right] at h
      have h' : ((k : ℝ) + 1) * Ring.choose p (k + 1) = Ring.choose p k * (p - k) := by
        exact_mod_cast h
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc (((k : ℝ) + 1) * (k ! : ℝ)) * Ring.choose p (k + 1)
          = (k ! : ℝ) * (((k : ℝ) + 1) * Ring.choose p (k + 1)) := by ring
        _ = (k ! : ℝ) * (Ring.choose p k * (p - k)) := by rw [h']
        _ = _ := by ring
    rw [show p - ((k + 1 : ℕ) : ℝ) = p - k - 1 by push_cast; ring]
    calc (k ! : ℝ) * Ring.choose p k * ((p - k) * u ^ (p - k - 1))
        = ((k ! : ℝ) * Ring.choose p k * (p - k)) * u ^ (p - k - 1) := by ring
      _ = _ := by rw [← hch]

private lemma rodrigues_shifted_eq_iteratedDeriv (α β : ℝ) (m : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (1 - u) ^ α * u ^ β * (jacobiPoly ℝ α β m).eval (2 * u - 1) =
      (-1 : ℝ) ^ m / (m ! : ℝ) *
        iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u := by
  have hx : 2 * u - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv α β m hx
  have h1x : 1 - (2 * u - 1) = 2 * (1 - u) := by ring
  have hx1 : 1 + (2 * u - 1) = 2 * u := by ring
  have hw : jacobiWeight α β (2 * u - 1) =
      (2 : ℝ) ^ (α + β) * ((1 - u) ^ α * u ^ β) := by
    rw [jacobiWeight_def, h1x, hx1, Real.mul_rpow two_pos.le (by linarith [hu.2]),
      Real.mul_rpow two_pos.le hu.1.le, Real.rpow_add two_pos]
    ring
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (α + m) * t ^ (β + m)
  let G : ℝ → ℝ := fun x ↦ (1 - x) ^ (α + m) * (1 + x) ^ (β + m)
  have hG_eq : ∀ t ∈ Ioo (0 : ℝ) 1, G (2 * t - 1) = (2 : ℝ) ^ (α + β + 2 * m) * g t := by
    intro t ht
    dsimp only [G, g]
    have h1t : 1 - (2 * t - 1) = 2 * (1 - t) := by ring
    have ht1 : 1 + (2 * t - 1) = 2 * t := by ring
    rw [h1t, ht1, Real.mul_rpow two_pos.le (by linarith [ht.2]),
      Real.mul_rpow two_pos.le ht.1.le,
      show (2 : ℝ) ^ (α + m) * (1 - t) ^ (α + m) * ((2 : ℝ) ^ (β + m) * t ^ (β + m)) =
        ((2 : ℝ) ^ (α + m) * (2 : ℝ) ^ (β + m)) * ((1 - t) ^ (α + m) * t ^ (β + m)) by ring,
      ← Real.rpow_add two_pos, show α + (m : ℝ) + (β + m) = α + β + 2 * m by ring]
  have hchain : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv k g t = (2 : ℝ) ^ (-(α + β + 2 * m) + k) * iteratedDeriv k G (2 * t - 1) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      rw [iteratedDeriv_zero, iteratedDeriv_zero, Nat.cast_zero, add_zero, hG_eq t ht,
        ← mul_assoc, Real.rpow_neg two_pos.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne', one_mul]
    | succ k ih =>
      intro t ht
      have hev : iteratedDeriv k g =ᶠ[𝓝 t]
          fun y ↦ (2 : ℝ) ^ (-(α + β + 2 * m) + k) * iteratedDeriv k G (2 * y - 1) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun y hy ↦ ih y hy
      have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G (2 * t - 1) := by
        have h1t : 0 < 1 - (2 * t - 1) := by linarith [ht.2]
        have ht1 : 0 < 1 + (2 * t - 1) := by linarith [ht.1]
        exact ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne h1t.ne').mul
          ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne ht1.ne')
      have hdiff_G : DifferentiableAt ℝ (iteratedDeriv k G) (2 * t - 1) :=
        differentiableAt_iteratedDeriv_of_contDiffAt hG_cd
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
      have hcomp := (hdiff_G.hasDerivAt.comp t hlin).const_mul ((2 : ℝ) ^ (-(α + β + 2 * m) + k))
      have hcomp' : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ (-(α + β + 2 * m) + k) *
          iteratedDeriv k G (2 * y - 1))
          ((2 : ℝ) ^ (-(α + β + 2 * m) + k) * (deriv (iteratedDeriv k G) (2 * t - 1) * 2)) t :=
        hcomp
      rw [iteratedDeriv_succ, hev.deriv_eq, hcomp'.deriv, iteratedDeriv_succ]
      have h2pow : (2 : ℝ) ^ (-(α + β + 2 * m) + ((k + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-(α + β + 2 * m) + k) * 2 := by
        push_cast
        rw [show -(α + β + 2 * (m : ℝ)) + ((k : ℝ) + 1) =
          (-(α + β + 2 * (m : ℝ)) + k) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      rw [h2pow]
      ring
  have hpow2 : (2 : ℝ) ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hm_eq := hchain m u hu
  rw [hw] at hrod
  have hG_val : iteratedDeriv m G (2 * u - 1) =
      (2 : ℝ) ^ (α + β + 2 * m - m) * iteratedDeriv m g u := by
    rw [hm_eq, ← mul_assoc, ← Real.rpow_add two_pos,
      show α + β + 2 * (m : ℝ) - m + (-(α + β + 2 * (m : ℝ)) + m) = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [hG_val] at hrod
  have h2cancel : (-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m ! : ℝ)) * (2 : ℝ) ^ (α + β + 2 * m - m) =
      (2 : ℝ) ^ (α + β) * ((-1 : ℝ) ^ m / (m ! : ℝ)) := by
    have h2sub : (2 : ℝ) ^ (α + β + 2 * (m : ℝ) - m) = (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add two_pos]; congr 1; ring
    have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    rw [h2sub]
    field_simp [h2ne]
  rw [← mul_assoc ((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m ! : ℝ))), h2cancel] at hrod
  exact mul_left_cancel₀ hpow2 (by simpa [g, mul_assoc] using hrod)

private lemma iteratedDeriv_jacobiSeed_bound (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) (m r : ℕ)
    (hr : r < m) :
    (Tendsto (fun u : ℝ ↦ iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u)
      (𝓝[>] 0) (𝓝 0)) ∧
    (Tendsto (fun u : ℝ ↦ iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u)
      (𝓝[<] 1) (𝓝 0)) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (α + m)
  let g : ℝ → ℝ := fun t ↦ t ^ (β + m)
  have hfg_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k * (1 - u) ^ (α + m - k)) *
        (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) * u ^ (β + m - ((r - k : ℕ) : ℝ))) := by
    intro u hu
    have hf : ContDiffAt ℝ r f u :=
      ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_pos.mpr hu.2).ne').of_le le_top
    have hg : ContDiffAt ℝ r g u :=
      (contDiffAt_id.rpow_const_of_ne hu.1.ne').of_le le_top
    change iteratedDeriv r (f * g) u = _
    rw [iteratedDeriv_mul hf hg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_rpow_one_sub_of_lt (α + m) k hu.2,
      iteratedDeriv_rpow_of_pos (β + m) (r - k) hu.1]
  have hev0 : (fun u : ℝ ↦ iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u) =ᶠ[
      𝓝[>] 0]
      fun u : ℝ ↦ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k * (1 - u) ^ (α + m - k)) *
        (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) * u ^ (β + m - ((r - k : ℕ) : ℝ))) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hfg_eq
  have hev1 : (fun u : ℝ ↦ iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u) =ᶠ[
      𝓝[<] 1]
      fun u : ℝ ↦ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k * (1 - u) ^ (α + m - k)) *
        (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) * u ^ (β + m - ((r - k : ℕ) : ℝ))) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hfg_eq
  constructor
  · rw [tendsto_congr' hev0]
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (r + 1), (0 : ℝ) by simp]
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_pos : 0 < β + (m : ℝ) - ((r - k : ℕ) : ℝ) := by
      have : ((r - k : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r k
      have hrm : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
      linarith
    have ht1 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (α + m - k)) (𝓝[>] 0)
        (𝓝 ((1 - (0 : ℝ)) ^ (α + m - k))) :=
      (((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).rpow
        tendsto_const_nhds (Or.inl (by norm_num)))
    have ht2 : Tendsto (fun u : ℝ ↦ u ^ (β + m - ((r - k : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 0) :=
      ((continuousWithinAt_id.tendsto.rpow tendsto_const_nhds
        (Or.inr hpow_pos)).trans_eq (by simp [Real.zero_rpow hpow_pos.ne']))
    have hterm : Tendsto (fun u : ℝ ↦ (r.choose k : ℝ) *
        ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k * (1 - u) ^ (α + m - k)) *
        (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) * u ^ (β + m - ((r - k : ℕ) : ℝ))))
        (𝓝[>] 0) (𝓝 (((r.choose k : ℝ) * ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k *
          ((1 - (0 : ℝ)) ^ (α + m - k)))) * (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) * 0))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht1)).mul (tendsto_const_nhds.mul ht2)
    simpa using hterm
  · rw [tendsto_congr' hev1]
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (r + 1), (0 : ℝ) by simp]
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_pos : 0 < α + (m : ℝ) - (k : ℝ) := by
      have hkm : (k : ℝ) ≤ r := by exact_mod_cast hkr
      have hrm : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
      linarith
    have ht1 : Tendsto (fun u : ℝ ↦ (1 - u) ^ (α + m - k)) (𝓝[<] 1) (𝓝 0) :=
      ((((continuous_const.sub continuous_id).continuousWithinAt.tendsto).rpow
        tendsto_const_nhds (Or.inr hpow_pos)).trans_eq (by simp [Real.zero_rpow hpow_pos.ne']))
    have ht2 : Tendsto (fun u : ℝ ↦ u ^ (β + m - ((r - k : ℕ) : ℝ))) (𝓝[<] 1)
        (𝓝 ((1 : ℝ) ^ (β + m - ((r - k : ℕ) : ℝ)))) :=
      ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).rpow tendsto_const_nhds
        (Or.inl one_ne_zero))
    have hterm : Tendsto (fun u : ℝ ↦ (r.choose k : ℝ) *
        ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k * (1 - u) ^ (α + m - k)) *
        (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) * u ^ (β + m - ((r - k : ℕ) : ℝ))))
        (𝓝[<] 1) (𝓝 (((r.choose k : ℝ) * ((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k * 0)) *
          (((r - k)! : ℝ) * Ring.choose (β + m) (r - k) *
            ((1 : ℝ) ^ (β + m - ((r - k : ℕ) : ℝ)))))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht1)).mul (tendsto_const_nhds.mul ht2)
    simpa using hterm

private lemma integrableOn_iteratedDeriv_jacobiSeed_mul_reduced (α β z : ℝ)
    (hα : -1 < α) (hβ : -1 < β) (m r : ℕ) (hrm : r ≤ m) :
    IntegrableOn (fun u : ℝ ↦
      iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u *
        reducedSqrtBessel (β + (m - r)) z u) (Ioo (0 : ℝ) 1) volume := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (α + m)
  let g : ℝ → ℝ := fun t ↦ t ^ (β + m)
  have hcongr : ∀ u ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv r (fun t : ℝ ↦ (1 - t) ^ (α + m) * t ^ (β + m)) u *
        reducedSqrtBessel (β + (m - r)) z u =
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k *
        ((r - k)! : ℝ) * Ring.choose (β + m) (r - k) *
        ((1 - u) ^ (α + m - k) * u ^ (β + m - ((r - k : ℕ) : ℝ)) *
          reducedSqrtBessel (β + (m - r)) z u) := by
    intro u hu
    have hf : ContDiffAt ℝ r f u :=
      ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_pos.mpr hu.2).ne').of_le le_top
    have hg : ContDiffAt ℝ r g u :=
      (contDiffAt_id.rpow_const_of_ne hu.1.ne').of_le le_top
    change iteratedDeriv r (f * g) u * _ = _
    rw [iteratedDeriv_mul hf hg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_rpow_one_sub_of_lt (α + m) k hu.2,
      iteratedDeriv_rpow_of_pos (β + m) (r - k) hu.1]
    ring
  have hsum_int : IntegrableOn (fun u : ℝ ↦
      ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) *
        (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (α + m) k *
        ((r - k)! : ℝ) * Ring.choose (β + m) (r - k) *
        ((1 - u) ^ (α + m - k) * u ^ (β + m - ((r - k : ℕ) : ℝ)) *
          reducedSqrtBessel (β + (m - r)) z u)) (Ioo (0 : ℝ) 1) volume := by
    refine integrableOn_finset_sum_real (Finset.range (r + 1)) fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ha : 0 < β + (m : ℝ) - ((r - k : ℕ) : ℝ) + 1 := by
      have : ((r - k : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.sub_le r k).trans hrm
      linarith
    have hb : 0 < α + (m : ℝ) - (k : ℝ) + 1 := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hkr.trans hrm
      linarith
    have hbeta := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩
    have hcont : ContinuousOn (reducedSqrtBessel (β + (m - r)) z) (Icc 0 1) :=
      (contDiff_reducedSqrtBessel (β + (m - r)) z).continuous.continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hbeta.const_mul B).mono' ?_ ?_ |>.const_mul _
    · have hm1 : Measurable fun u : ℝ ↦ (1 - u) ^ (α + m - k) :=
        ((continuous_const.sub continuous_id).measurable.pow_const _)
      have hm2 : Measurable fun u : ℝ ↦ u ^ (β + m - ((r - k : ℕ) : ℝ)) :=
        measurable_id.pow_const _
      have hm3 : Measurable (reducedSqrtBessel (β + (m - r)) z) :=
        (contDiff_reducedSqrtBessel (β + (m - r)) z).continuous.measurable
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable.restrict
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine .of_forall fun u hu ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _)
          (Real.rpow_nonneg hu.1.le _))]
      have hBu : ‖reducedSqrtBessel (β + (m - r)) z u‖ ≤ B := hB u ⟨hu.1.le, hu.2.le⟩
      rw [Real.norm_eq_abs] at hBu
      have hrew : u ^ (β + (m : ℝ) - ((r - k : ℕ) : ℝ) + 1 - 1) *
          (1 - u) ^ (α + (m : ℝ) - (k : ℝ) + 1 - 1) =
          (1 - u) ^ (α + (m : ℝ) - (k : ℝ)) * u ^ (β + (m : ℝ) - ((r - k : ℕ) : ℝ)) := by
        ring_nf
      rw [hrew, mul_comm B]
      exact mul_le_mul_of_nonneg_left hBu
        (mul_nonneg (Real.rpow_nonneg (by linarith [hu.2]) _) (Real.rpow_nonneg hu.1.le _))
  exact hsum_int.congr_fun (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioo

/-- **Jacobi–Bessel Sonine integral**: for `α > -1`, `β > -1`, `m : ℕ`, and `z > 0`,
`∫ u in Ioo 0 1, (1 - u)^α * u^(β/2) * P_m^{(α, β)}(2u - 1) * J_β(z √u)` equals
`(-1)^m * (Γ(α + m + 1) / m!) * (z / 2)^(-(α + 1)) * J_{α + β + 2m + 1}(z)`. -/
theorem integral_one_sub_rpow_mul_jacobiPoly_mul_besselJ {α β z : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (m : ℕ) (hz : 0 < z) :
    ∫ u in Ioo (0 : ℝ) 1,
        (1 - u) ^ α * u ^ (β / 2) * (jacobiPoly ℝ α β m).eval (2 * u - 1) *
          Real.besselJ β (z * Real.sqrt u) =
      (-1 : ℝ) ^ m * (Real.Gamma (α + m + 1) / (m ! : ℝ)) * (z / 2) ^ (-(α + 1)) *
        Real.besselJ (α + β + 2 * m + 1) z := by
  let seed : ℝ → ℝ := fun t ↦ (1 - t) ^ (α + m) * t ^ (β + m)
  have hbridge : ∀ u ∈ Ioo (0 : ℝ) 1,
      (1 - u) ^ α * u ^ (β / 2) * (jacobiPoly ℝ α β m).eval (2 * u - 1) *
        Real.besselJ β (z * Real.sqrt u) =
      ((-1 : ℝ) ^ m / (m ! : ℝ)) *
        (iteratedDeriv m seed u * reducedSqrtBessel β z u) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    rw [reducedSqrtBessel_eq_of_pos β hz hu0]
    have hupow : u ^ (β / 2) = u ^ β * u ^ (-β / 2) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    have hrod := rodrigues_shifted_eq_iteratedDeriv α β m hu
    calc (1 - u) ^ α * u ^ (β / 2) * (jacobiPoly ℝ α β m).eval (2 * u - 1) *
          Real.besselJ β (z * Real.sqrt u)
        = ((1 - u) ^ α * u ^ β * (jacobiPoly ℝ α β m).eval (2 * u - 1)) *
            (u ^ (-β / 2) * Real.besselJ β (z * Real.sqrt u)) := by
          rw [hupow]; ring
      _ = _ := by rw [hrod]; ring
  have hstep : ∀ k : ℕ, k < m →
      ∫ u in Ioo (0 : ℝ) 1, iteratedDeriv (m - k) seed u * reducedSqrtBessel (β + k) z u =
        (z / 2) * ∫ u in Ioo (0 : ℝ) 1,
          iteratedDeriv (m - (k + 1)) seed u * reducedSqrtBessel (β + ((k + 1 : ℕ) : ℝ)) z u := by
    intro k hk
    have hlt : m - (k + 1) < m := by omega
    have hlim := iteratedDeriv_jacobiSeed_bound α β hα hβ m (m - (k + 1)) hlt
    have hg_cont : Continuous (reducedSqrtBessel (β + k) z) :=
      (contDiff_reducedSqrtBessel (β + k) z).continuous
    let P : ℝ → ℝ := fun u ↦ iteratedDeriv (m - (k + 1)) seed u * reducedSqrtBessel (β + k) z u
    have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
      simpa [P] using hlim.1.mul (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hP1 : Tendsto P (𝓝[<] 1) (𝓝 0) := by
      simpa [P] using hlim.2.mul (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hP_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivAt P (iteratedDeriv (m - k) seed u * reducedSqrtBessel (β + k) z u -
          (z / 2) * (iteratedDeriv (m - (k + 1)) seed u *
            reducedSqrtBessel (β + ((k + 1 : ℕ) : ℝ)) z u)) u := by
      intro u hu
      have hseed_cd : ContDiffAt ℝ (⊤ : ℕ∞) seed u :=
        ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_pos.mpr hu.2).ne').mul
          (contDiffAt_id.rpow_const_of_ne hu.1.ne')
      have hseed_diff : DifferentiableAt ℝ (iteratedDeriv (m - (k + 1)) seed) u :=
        differentiableAt_iteratedDeriv_of_contDiffAt hseed_cd
      have hd1 :
          HasDerivAt (iteratedDeriv (m - (k + 1)) seed) (iteratedDeriv (m - k) seed u) u := by
        rw [show m - k = m - (k + 1) + 1 by omega, iteratedDeriv_succ]
        exact hseed_diff.hasDerivAt
      have hd2 := hasDerivAt_reducedSqrtBessel (β + k) hz u
      rw [show (β + (k : ℝ)) + 1 = β + ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hd2
      refine (hd1.mul hd2).congr_deriv ?_
      ring
    have hint1 : IntegrableOn (fun u : ℝ ↦
        iteratedDeriv (m - k) seed u * reducedSqrtBessel (β + k) z u) (Ioo 0 1) volume := by
      have h := integrableOn_iteratedDeriv_jacobiSeed_mul_reduced α β z hα hβ m (m - k) (by omega)
      have hcast1 : (m : ℝ) - (m - k : ℕ) = (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ m)]; ring
      rwa [hcast1] at h
    have hint2 : IntegrableOn (fun u : ℝ ↦
        iteratedDeriv (m - (k + 1)) seed u *
          reducedSqrtBessel (β + ((k + 1 : ℕ) : ℝ)) z u) (Ioo 0 1) volume := by
      have h := integrableOn_iteratedDeriv_jacobiSeed_mul_reduced α β z hα hβ m
        (m - (k + 1)) (by omega)
      have hcast2 : (m : ℝ) - (m - (k + 1) : ℕ) = ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : k + 1 ≤ m)]; push_cast; ring
      rwa [hcast2] at h
    have hint2' : IntegrableOn (fun u : ℝ ↦
        (z / 2) * (iteratedDeriv (m - (k + 1)) seed u *
          reducedSqrtBessel (β + ((k + 1 : ℕ) : ℝ)) z u)) (Ioo 0 1) volume :=
      hint2.const_mul (z / 2)
    have hint_diff : IntervalIntegrable (fun u : ℝ ↦
        iteratedDeriv (m - k) seed u * reducedSqrtBessel (β + k) z u -
          (z / 2) * (iteratedDeriv (m - (k + 1)) seed u *
            reducedSqrtBessel (β + ((k + 1 : ℕ) : ℝ)) z u)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hint1.sub hint2')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hP_deriv
      hint_diff hP0 hP1
    rw [sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_sub hint1 hint2', integral_const_mul] at hftc
    exact (sub_eq_zero.mp hftc)
  have hind : ∀ k : ℕ, k ≤ m →
      ∫ u in Ioo (0 : ℝ) 1, iteratedDeriv m seed u * reducedSqrtBessel β z u =
        (z / 2) ^ k * ∫ u in Ioo (0 : ℝ) 1,
          iteratedDeriv (m - k) seed u * reducedSqrtBessel (β + k) z u := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega), hstep k (by omega), pow_succ, mul_assoc]
  have hm_eq := hind m le_rfl
  rw [Nat.sub_self, iteratedDeriv_zero] at hm_eq
  have hsonine_congr :
      ∫ u in Ioo (0 : ℝ) 1, seed u * reducedSqrtBessel (β + m) z u =
      ∫ u in Ioo (0 : ℝ) 1,
        (1 - u) ^ (α + m) * u ^ ((β + m) / 2) * Real.besselJ (β + m) (z * Real.sqrt u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    rw [reducedSqrtBessel_eq_of_pos (β + m) hz hu0]
    have hupow : u ^ (β + m) * u ^ (-(β + m) / 2) = u ^ ((β + m) / 2) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    dsimp only [seed]
    calc (1 - u) ^ (α + m) * u ^ (β + m) *
          (u ^ (-(β + m) / 2) * Real.besselJ (β + m) (z * Real.sqrt u))
        = (1 - u) ^ (α + m) * (u ^ (β + m) * u ^ (-(β + m) / 2)) *
            Real.besselJ (β + m) (z * Real.sqrt u) := by ring
      _ = _ := by rw [hupow]
  have hsonine := integral_one_sub_rpow_mul_besselJ (γ := α + m) (ν := β + m)
    (by linarith) (by linarith) hz
  rw [setIntegral_congr_fun measurableSet_Ioo hbridge, integral_const_mul, hm_eq,
    hsonine_congr, hsonine]
  have hzpow : (z / 2) ^ m * (z / 2) ^ (-((α + m) + 1)) = (z / 2) ^ (-(α + 1)) := by
    rw [← Real.rpow_natCast (z / 2) m, ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hord : (β + m) + (α + m) + 1 = α + β + 2 * m + 1 := by ring
  rw [hord]
  calc ((-1 : ℝ) ^ m / (m ! : ℝ)) *
        ((z / 2) ^ m * (Real.Gamma (α + m + 1) * (z / 2) ^ (-(α + m + 1)) *
          Real.besselJ (α + β + 2 * m + 1) z))
      = (-1 : ℝ) ^ m * (Real.Gamma (α + m + 1) / (m ! : ℝ)) *
          ((z / 2) ^ m * (z / 2) ^ (-((α + m) + 1))) *
          Real.besselJ (α + β + 2 * m + 1) z := by ring
    _ = _ := by rw [hzpow]

end TauCeti.RealFracSobolev
