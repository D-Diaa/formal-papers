module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreEdge

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Soft-Edge Laguerre Asymptotics, Total Integrals, and Rank-One LOE/LUE Fredholm Limits

This module completes the (under standard Lean axioms) soft-edge asymptotic package for the Laguerre
Orthogonal
(`β = 1`, LOE) and Laguerre Unitary (`β = 2`, LUE) ensembles by re-exporting all Laguerre
polynomial, contour, saddle-point, Plancherel--Rotach, and Christoffel--Darboux Fredholm limit
results from `LaguerreEdge` (and its transitive public imports `LaguerreAiry`, `LaguerreSaddle`,
`LaguerreContour`, `LaguerrePoly`) and proving:

* Exact total integrals of the normalized Laguerre functions `laguerrePsi`:
  `ProbabilityTheory.integral_laguerrePsi_Ioi_zero_odd` (`∫_{0}^{∞} ψ_{2m+1}^{(d)} = 0`),
  `ProbabilityTheory.integral_laguerrePsi_Ioi_zero_even` (closed Gamma formula), and
  `ProbabilityTheory.tendsto_half_total_integral_laguerrePsi_even`
  (`(1/2) * a_{2m}^{1/2} * ∫_{0}^{∞} ψ_{2m}^{(d)} → 1`).
* Lower-tail convergence for `laguerrePsi` at even and odd shifts, including the exact
  Ferrari--Spohn LOE rank-one factor
  `(1/2) * a_{2m}^{1/2} * (∫_{0}^{μ+σv} ψ_{2m-2j} - ∫_{0}^{μ+σv} ψ_{2m-(2j'+1)}) → 1 - ∫_v^∞ Ai`.
* Under standard Lean axioms, rank-one perturbed Fredholm determinant limits converging to
  `(tracyWidomGOECdf s) ^ 2`
  (and square-root convergence to `tracyWidomGOECdf s`):
  `ProbabilityTheory.tendsto_fredholmDet_add_rankOne`,
  `ProbabilityTheory.tendsto_fredholmDet_laguerreCDKernel_add_rankOne`,
  `ProbabilityTheory.tendsto_fredholmDet_laguerreLOERankOne`,
  `ProbabilityTheory.tendsto_fredholmDet_laguerreLOELowerTail`, and
  `ProbabilityTheory.tendsto_sqrt_fredholmDet_laguerreLOERankOne`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Exact Total Integrals of `laguerrePsi` on `(0, ∞)` -/

private lemma integrableOn_rpow_exp_neg_half {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-(1 / 2 : ℝ) * x)) (Set.Ioi (0 : ℝ)) volume := by
  have hg : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((p + 1) - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-u)) (Set.Ioi 0) volume :=
    hg.congr_fun (fun u _ ↦ by rw [add_sub_cancel_right, mul_comm]) measurableSet_Ioi
  have hcomp : IntegrableOn (fun x : ℝ ↦ ((1 / 2 : ℝ) * x) ^ p * Real.exp (-((1 / 2 : ℝ) * x)))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ p * Real.exp (-u)) 0
      (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by simpa using h1)
  have hmul : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) ^ (-p) *
      (((1 / 2 : ℝ) * x) ^ p * Real.exp (-((1 / 2 : ℝ) * x)))) (Set.Ioi (0 : ℝ)) volume :=
    hcomp.const_mul ((1 / 2 : ℝ) ^ (-p))
  refine hmul.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx
  dsimp only
  rw [Real.mul_rpow (by norm_num) hx0.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), neg_add_cancel, Real.rpow_zero, one_mul,
    neg_mul]

/-- `laguerrePsi d k` is integrable on `(0, ∞)` for all `d, k : ℕ` (including `d = 0`). -/
theorem integrableOn_laguerrePsi_Ioi_zero (d k : ℕ) :
    IntegrableOn (laguerrePsi d k) (Set.Ioi (0 : ℝ)) volume := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ), laguerrePsi d k x =
      ∑ j ∈ Finset.range (k + 1),
        (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
          ((-1 : ℝ) ^ j * (Nat.choose (k + d) (k - j) : ℝ) / (j.factorial : ℝ))) *
          (x ^ (((d : ℝ) - 1) / 2 + (j : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x)) := by
    intro x hx
    have hx0 : 0 < x := hx
    simp only [laguerrePsi_def, laguerrePoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add hx0, Real.rpow_natCast,
      show Real.exp (-x / 2) = Real.exp (-(1 / 2 : ℝ) * x) by congr 1; ring]; ring
  refine IntegrableOn.congr_fun ?_ (fun x hx ↦ (heq x hx).symm) measurableSet_Ioi
  refine integrable_finsetSum _ fun j _ ↦ (integrableOn_rpow_exp_neg_half ?_).const_mul _
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) j]

private lemma tendsto_mul_laguerrePsi_zero_all (d k : ℕ) :
    Tendsto (fun x : ℝ ↦ x * laguerrePsi d k x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  have hrp : Tendsto (fun x : ℝ ↦ x ^ (((d : ℝ) + 1) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ x ^ (((d : ℝ) + 1) / 2)) 0 :=
      (Real.continuous_rpow_const hp.le).continuousAt
    have h := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Real.zero_rpow hp.ne'] at h
  have hcont : Continuous (fun x : ℝ ↦
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        Real.exp (-x / 2) * laguerrePoly d k x) := by
    simp only [laguerrePoly_def]; fun_prop
  have hprod : Tendsto (fun x : ℝ ↦ x ^ (((d : ℝ) + 1) / 2) *
      (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        Real.exp (-x / 2) * laguerrePoly d k x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hrp.mul (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  rw [laguerrePsi_def]
  have hpow : x * x ^ (((d : ℝ) - 1) / 2) = x ^ (((d : ℝ) + 1) / 2) := by
    calc x * x ^ (((d : ℝ) - 1) / 2)
        = x ^ (1 : ℝ) * x ^ (((d : ℝ) - 1) / 2) := by rw [Real.rpow_one]
      _ = x ^ (1 + ((d : ℝ) - 1) / 2) := (Real.rpow_add hx0 _ _).symm
      _ = x ^ (((d : ℝ) + 1) / 2) := by congr 1; ring
  linear_combination -(Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
    Real.exp (-x / 2) * laguerrePoly d k x) * hpow

private lemma integral_laguerrePsi_ladder (d k : ℕ) :
    laguerreRecCoeff d (k + 1) * ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (k + 1) x =
      laguerreRecCoeff d k * ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (k - 1) x := by
  have hint_deriv : IntegrableOn (fun x : ℝ ↦
      (1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) x -
        laguerreRecCoeff d k * laguerrePsi d (k - 1) x)) (Set.Ioi (0 : ℝ)) volume :=
    (((integrableOn_laguerrePsi_Ioi_zero d (k + 1)).const_mul _).sub
      ((integrableOn_laguerrePsi_Ioi_zero d (k - 1)).const_mul _)).const_mul _
  have hcont0 : ContinuousWithinAt (fun x : ℝ ↦ x * laguerrePsi d k x) (Set.Ici 0) 0 := by
    have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [hIci, continuousWithinAt_insert_self]
    simpa [ContinuousWithinAt] using tendsto_mul_laguerrePsi_zero_all d k
  have hzero : ∫ x in Set.Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) x -
        laguerreRecCoeff d k * laguerrePsi d (k - 1) x) = 0 := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0
      (fun x hx ↦ hasDerivAt_mul_laguerrePsi d k hx) hint_deriv
      (tendsto_mul_laguerrePsi_atTop d k)
    simpa using h
  rw [integral_const_mul,
    integral_sub ((integrableOn_laguerrePsi_Ioi_zero d (k + 1)).const_mul _)
      ((integrableOn_laguerrePsi_Ioi_zero d (k - 1)).const_mul _),
    integral_const_mul, integral_const_mul] at hzero
  linarith

/-- The total integral of every odd-index normalized Laguerre function on `(0, ∞)` vanishes:
`∫ x in Ioi 0, laguerrePsi d (2 * m + 1) x = 0`. -/
theorem integral_laguerrePsi_Ioi_zero_odd (d m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (2 * m + 1) x = 0 := by
  induction m with
  | zero =>
    have h := integral_laguerrePsi_ladder d 0
    rw [laguerreRecCoeff_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (laguerreRecCoeff_pos (d := d) le_rfl).ne'
  | succ m ih =>
    have h := integral_laguerrePsi_ladder d (2 * m + 2)
    have h1 : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
    have h2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [← h1, h2, ih, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left
      (laguerreRecCoeff_pos (d := d) (by omega : 1 ≤ 2 * (m + 1) + 1)).ne'

/-- Exact Gamma formula for the total integral of every even-index `laguerrePsi` on `(0, ∞)`:
`∫_{0}^{∞} ψ_{2m}^{(d)}(x) dx = √((2m)! / (2m+d)!) * 2^((d+1)/2) * Γ(m + (d+1)/2) / m!`. -/
theorem integral_laguerrePsi_Ioi_zero_even (d m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (2 * m) x =
      Real.sqrt (((2 * m).factorial : ℝ) / ((2 * m + d).factorial : ℝ)) *
        ((2 : ℝ) ^ (((d : ℝ) + 1) / 2) *
          Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) / (m.factorial : ℝ)) := by
  induction m with
  | zero =>
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, div_one, zero_add]
    have hpsi : ∀ x ∈ Set.Ioi (0 : ℝ), laguerrePsi d 0 x =
        Real.sqrt (1 / (d.factorial : ℝ)) *
          (x ^ (((d : ℝ) - 1) / 2) * Real.exp (-(1 / 2 : ℝ) * x)) := by
      intro x _
      rw [laguerrePsi_def, laguerrePoly_zero, mul_one]
      simp only [Nat.factorial_zero, Nat.cast_one, Nat.zero_add]
      rw [show Real.exp (-x / 2) = Real.exp (-(1 / 2 : ℝ) * x) by congr 1; ring]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpsi, integral_const_mul]
    congr 1
    have hgam := Real.Gamma_eq_integral (s := ((d : ℝ) + 1) / 2) (by positivity)
    have hsubst := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (((d : ℝ) + 1) / 2 - 1)) 0
      (by norm_num : (0 : ℝ) < 1 / 2)
    simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hsubst
    rw [← hgam] at hsubst
    have hcongr : ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-(2⁻¹ * x)) * (2⁻¹ * x) ^ (((d : ℝ) + 1) / 2 - 1) =
        (2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) *
          ∫ x in Set.Ioi (0 : ℝ), x ^ (((d : ℝ) - 1) / 2) * Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      have hp : ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 := by ring
      rw [hp, Real.mul_rpow (by positivity) hx0.le, Real.inv_rpow two_pos.le,
        ← Real.rpow_neg two_pos.le, show -(2⁻¹ * x) = -(1 / 2 : ℝ) * x by ring]
      ring
    rw [hcongr] at hsubst
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) = (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) / 2)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + ((d : ℝ) - 1) / 2) := (Real.rpow_add two_pos _ _).symm
        _ = (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by congr 1; ring
    have h2ne : (2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hinv : ((2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)))⁻¹ = (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by
      rw [Real.rpow_neg two_pos.le, inv_inv]
    calc ∫ x in Set.Ioi (0 : ℝ), x ^ (((d : ℝ) - 1) / 2) * Real.exp (-(1 / 2 : ℝ) * x)
        = ((2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)))⁻¹ *
            ((2 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) *
              ∫ x in Set.Ioi (0 : ℝ), x ^ (((d : ℝ) - 1) / 2) * Real.exp (-(1 / 2 : ℝ) * x)) := by
              rw [inv_mul_cancel_left₀ h2ne]
      _ = (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * (2 * Real.Gamma (((d : ℝ) + 1) / 2)) := by
            rw [hinv, hsubst]
      _ = (2 * (2 : ℝ) ^ (((d : ℝ) - 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2) := by ring
      _ = (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) := by rw [h2]
  | succ m ih =>
    have hl := integral_laguerrePsi_ladder d (2 * m + 1)
    have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have h2 : 2 * m + 1 - 1 = 2 * m := by omega
    rw [h1, h2, ih] at hl
    have ha2 : laguerreRecCoeff d (2 * (m + 1)) ≠ 0 :=
      (laguerreRecCoeff_pos (by omega : 1 ≤ 2 * (m + 1))).ne'
    rw [mul_comm, ← eq_div_iff ha2] at hl
    rw [hl]
    have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) + ((d : ℝ) + 1) / 2) =
        ((m : ℝ) + ((d : ℝ) + 1) / 2) * Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) := by
      rw [Nat.cast_add, Nat.cast_one, add_right_comm,
        Real.Gamma_add_one (by positivity)]
    have hfac_m : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2m : ((2 * (m + 1)).factorial : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac_2md : ((2 * (m + 1) + d).factorial : ℝ) =
        (2 * (m : ℝ) + (d : ℝ) + 2) * (2 * (m : ℝ) + (d : ℝ) + 1) *
          ((2 * m + d).factorial : ℝ) := by
      rw [show 2 * (m + 1) + d = (2 * m + d + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hsqrt_rat :
        Real.sqrt (((2 * (m + 1)).factorial : ℝ) / ((2 * (m + 1) + d).factorial : ℝ)) =
        Real.sqrt (((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) /
          ((2 * (m : ℝ) + (d : ℝ) + 2) * (2 * (m : ℝ) + (d : ℝ) + 1))) *
        Real.sqrt (((2 * m).factorial : ℝ) / ((2 * m + d).factorial : ℝ)) := by
      rw [hfac_2m, hfac_2md, mul_div_mul_comm, Real.sqrt_mul (by positivity)]
    have hratio : laguerreRecCoeff d (2 * m + 1) / laguerreRecCoeff d (2 * (m + 1)) =
        Real.sqrt (((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) /
          ((2 * (m : ℝ) + (d : ℝ) + 2) * (2 * (m : ℝ) + (d : ℝ) + 1))) *
          (((m : ℝ) + ((d : ℝ) + 1) / 2) / ((m : ℝ) + 1)) := by
      rw [laguerreRecCoeff_def, laguerreRecCoeff_def]
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      push_cast
      have hne1 : (2 * (m : ℝ) + (d : ℝ) + 2) ≠ 0 := by positivity
      have hne2 : (2 * (m : ℝ) + (d : ℝ) + 1) ≠ 0 := by positivity
      have hne3 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hne4 : (2 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + (d : ℝ))) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3, hne4]; ring
    rw [hsqrt_rat, hgam, hfac_m]
    calc laguerreRecCoeff d (2 * m + 1) *
            (Real.sqrt (((2 * m).factorial : ℝ) / ((2 * m + d).factorial : ℝ)) *
              (2 ^ (((d : ℝ) + 1) / 2) * Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) /
                (m.factorial : ℝ))) /
            laguerreRecCoeff d (2 * (m + 1))
        = (laguerreRecCoeff d (2 * m + 1) / laguerreRecCoeff d (2 * (m + 1))) *
            (Real.sqrt (((2 * m).factorial : ℝ) / ((2 * m + d).factorial : ℝ)) *
              (2 ^ (((d : ℝ) + 1) / 2) * Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) /
                (m.factorial : ℝ))) := by ring
      _ = _ := by
          rw [hratio]
          have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hmf]

private lemma gamma_nat_add_half (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) =
      ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ)) * Real.sqrt Real.pi := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, div_one, one_mul]
    exact Real.Gamma_one_half_eq
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one (by positivity), ih]
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    push_cast
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h4, hf, hn1]; ring

private lemma stirling_even_total_sq {m r : ℕ} (hm : 1 ≤ m) :
    ((1 / 2 : ℝ) * laguerreRecCoeff (2 * r) (2 * m) ^ (1 / 2 : ℝ) *
      ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * r) (2 * m) x) ^ 2 =
      Stirling.stirlingSeq (2 * m) * Stirling.stirlingSeq (2 * (m + r)) * Real.pi /
        (Stirling.stirlingSeq m ^ 2 * Stirling.stirlingSeq (m + r) ^ 2) := by
  rw [integral_laguerrePsi_Ioi_zero_even (2 * r) m]
  have hrp : (laguerreRecCoeff (2 * r) (2 * m) ^ (1 / 2 : ℝ)) ^ 2 =
      laguerreRecCoeff (2 * r) (2 * m) := by
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (laguerreRecCoeff_pos (d := 2 * r) (by omega : 1 ≤ 2 * m)).le]
    norm_num
  have h2pow : ((2 : ℝ) ^ (((2 * r : ℕ) + (1 : ℝ)) / 2)) ^ 2 = 2 * (4 : ℝ) ^ r := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
      show (((2 * r : ℕ) + (1 : ℝ)) / 2) * ((2 : ℕ) : ℝ) = (2 * r : ℕ) + 1 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_one,
      show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
    ring
  have hgam : Real.Gamma ((m : ℝ) + (((2 * r : ℕ) : ℝ) + 1) / 2) =
      ((2 * (m + r)).factorial : ℝ) / (4 ^ (m + r) * ((m + r).factorial : ℝ)) *
        Real.sqrt Real.pi := by
    rw [show (m : ℝ) + (((2 * r : ℕ) : ℝ) + 1) / 2 = ((m + r : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    exact gamma_nat_add_half (m + r)
  have hmr : 2 * m + 2 * r = 2 * (m + r) := by omega
  rw [mul_pow, mul_pow, mul_pow, div_pow (2 ^ _ * _), mul_pow, hrp,
    Real.sq_sqrt (by positivity), h2pow, hgam, mul_pow,
    div_pow ((2 * (m + r)).factorial : ℝ), mul_pow, Real.sq_sqrt Real.pi_pos.le, hmr]
  have hfac_eq (k : ℕ) (hk : 1 ≤ k) :
      (k.factorial : ℝ) = Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) *
        ((k : ℝ) / Real.exp 1) ^ k := by
    have hs : Stirling.stirlingSeq k =
        (k.factorial : ℝ) / (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := rfl
    have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [eq_div_iff hden] at hs; linear_combination -hs
  have hspos (k : ℕ) (hk : 1 ≤ k) : 0 < Stirling.stirlingSeq k := by
    cases k with
    | zero => omega
    | succ k => exact Stirling.stirlingSeq'_pos k
  have hf2m := hfac_eq (2 * m) (by omega)
  have hf2mr := hfac_eq (2 * (m + r)) (by omega)
  have hfm := hfac_eq m hm
  have hfmr := hfac_eq (m + r) (by omega)
  have hrec : laguerreRecCoeff (2 * r) (2 * m) =
      2 * Real.sqrt ((m : ℝ) * ((m + r : ℕ) : ℝ)) := by
    rw [laguerreRecCoeff_def, hmr]
    have h1 : ((2 * m : ℕ) : ℝ) * ((2 * (m + r) : ℕ) : ℝ) =
        2 ^ 2 * ((m : ℝ) * ((m + r : ℕ) : ℝ)) := by push_cast; ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  have hsq2m : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    rw [show 2 * ((2 * m : ℕ) : ℝ) = 2 ^ 2 * (m : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  have hsq2mr : Real.sqrt (2 * ((2 * (m + r) : ℕ) : ℝ)) = 2 * Real.sqrt ((m + r : ℕ) : ℝ) := by
    rw [show 2 * ((2 * (m + r) : ℕ) : ℝ) = 2 ^ 2 * ((m + r : ℕ) : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  have hsq_prod : Real.sqrt ((m : ℝ) * ((m + r : ℕ) : ℝ)) *
      (Real.sqrt (m : ℝ) * Real.sqrt ((m + r : ℕ) : ℝ)) = (m : ℝ) * ((m + r : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.mul_self_sqrt (by positivity)]
  have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [show ((2 * m : ℕ) : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow, pow_mul (2 : ℝ) 2 m, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_comm 2 m, pow_mul ((m : ℝ) / Real.exp 1) m 2]
  have hpow2mr : (((2 * (m + r) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + r)) =
      (4 : ℝ) ^ (m + r) * ((((m + r : ℕ) : ℝ) / Real.exp 1) ^ (m + r)) ^ 2 := by
    rw [show ((2 * (m + r) : ℕ) : ℝ) / Real.exp 1 = 2 * (((m + r : ℕ) : ℝ) / Real.exp 1) by
        push_cast; ring,
      mul_pow, pow_mul (2 : ℝ) 2 (m + r), show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_comm 2 (m + r), pow_mul (((m + r : ℕ) : ℝ) / Real.exp 1) (m + r) 2]
  have h4pow : ((4 : ℝ) ^ (m + r)) ^ 2 = (4 : ℝ) ^ r * (4 : ℝ) ^ m * (4 : ℝ) ^ (m + r) := by
    rw [sq, pow_add (4 : ℝ) m r]; ring
  have hfac2mr_ne : ((2 * (m + r)).factorial : ℝ) ≠ 0 := by positivity
  have hred : ((2 * m).factorial : ℝ) / ((2 * (m + r)).factorial : ℝ) *
      (((2 * (m + r)).factorial : ℝ) ^ 2 /
        (((4 : ℝ) ^ (m + r)) ^ 2 * ((m + r).factorial : ℝ) ^ 2)) =
      ((2 * m).factorial : ℝ) * ((2 * (m + r)).factorial : ℝ) /
        (((4 : ℝ) ^ (m + r)) ^ 2 * ((m + r).factorial : ℝ) ^ 2) := by
    field_simp [hfac2mr_ne]
  rw [show (1 / 2 : ℝ) ^ 2 * laguerreRecCoeff (2 * r) (2 * m) *
        (((2 * m).factorial : ℝ) / ((2 * (m + r)).factorial : ℝ) *
          (2 * (4 : ℝ) ^ r *
            (((2 * (m + r)).factorial : ℝ) ^ 2 /
              (((4 : ℝ) ^ (m + r)) ^ 2 * ((m + r).factorial : ℝ) ^ 2) * Real.pi) /
            ((m.factorial : ℝ) ^ 2))) =
      (1 / 2 : ℝ) ^ 2 * laguerreRecCoeff (2 * r) (2 * m) * (2 * (4 : ℝ) ^ r * Real.pi) *
        (((2 * m).factorial : ℝ) / ((2 * (m + r)).factorial : ℝ) *
          (((2 * (m + r)).factorial : ℝ) ^ 2 /
            (((4 : ℝ) ^ (m + r)) ^ 2 * ((m + r).factorial : ℝ) ^ 2))) /
        ((m.factorial : ℝ) ^ 2) by ring,
    hred, hrec, hf2m, hf2mr, hfm, hfmr, hsq2m, hsq2mr, hpow2m, hpow2mr, h4pow]
  have hne_s1 : Stirling.stirlingSeq m ≠ 0 := (hspos m hm).ne'
  have hne_s2 : Stirling.stirlingSeq (m + r) ≠ 0 := (hspos (m + r) (by omega)).ne'
  have hne_m : (m : ℝ) ≠ 0 := by positivity
  have hne_mr : ((m + r : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_4r : (4 : ℝ) ^ r ≠ 0 := by positivity
  have hne_4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hne_4mr : (4 : ℝ) ^ (m + r) ≠ 0 := by positivity
  have hne_pm : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have hne_pmr : (((m + r : ℕ) : ℝ) / Real.exp 1) ^ (m + r) ≠ 0 := by positivity
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp [hne_s1, hne_s2, hne_m, hne_mr, hne_4r, hne_4m, hne_4mr, hne_pm, hne_pmr]
  linear_combination
    (Stirling.stirlingSeq (2 * m) * Stirling.stirlingSeq (2 * (m + r))) * hsq_prod

private lemma stirling_odd_total_sq {m r : ℕ} (hm : 1 ≤ m) :
    ((1 / 2 : ℝ) * laguerreRecCoeff (2 * r + 1) (2 * m) ^ (1 / 2 : ℝ) *
      ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * r + 1) (2 * m) x) ^ 2 =
      (Stirling.stirlingSeq (2 * m) * Stirling.stirlingSeq (m + r) ^ 2 /
        (Stirling.stirlingSeq (2 * (m + r)) * Stirling.stirlingSeq m ^ 2)) *
        Real.sqrt (((2 * (m + r) : ℕ) : ℝ) / ((2 * (m + r) + 1 : ℕ) : ℝ)) := by
  rw [integral_laguerrePsi_Ioi_zero_even (2 * r + 1) m]
  have hrp : (laguerreRecCoeff (2 * r + 1) (2 * m) ^ (1 / 2 : ℝ)) ^ 2 =
      laguerreRecCoeff (2 * r + 1) (2 * m) := by
    rw [← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (laguerreRecCoeff_pos (d := 2 * r + 1) (by omega : 1 ≤ 2 * m)).le]
    norm_num
  have h2pow : ((2 : ℝ) ^ (((2 * r + 1 : ℕ) + (1 : ℝ)) / 2)) ^ 2 = 4 * (4 : ℝ) ^ r := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
      show (((2 * r + 1 : ℕ) + (1 : ℝ)) / 2) * ((2 : ℕ) : ℝ) = (2 * r : ℕ) + 2 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
    ring
  have hgam : Real.Gamma ((m : ℝ) + (((2 * r + 1 : ℕ) : ℝ) + 1) / 2) =
      ((m + r).factorial : ℝ) := by
    rw [show (m : ℝ) + (((2 * r + 1 : ℕ) : ℝ) + 1) / 2 = ((m + r : ℕ) : ℝ) + 1 by
      push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hmr1 : 2 * m + (2 * r + 1) = 2 * (m + r) + 1 := by omega
  rw [mul_pow, mul_pow, mul_pow, div_pow (2 ^ _ * _), mul_pow, hrp,
    Real.sq_sqrt (by positivity), h2pow, hgam, hmr1, Nat.factorial_succ]
  have hfac_eq (k : ℕ) (hk : 1 ≤ k) :
      (k.factorial : ℝ) = Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) *
        ((k : ℝ) / Real.exp 1) ^ k := by
    have hs : Stirling.stirlingSeq k =
        (k.factorial : ℝ) / (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := rfl
    have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
    rw [eq_div_iff hden] at hs; linear_combination -hs
  have hspos (k : ℕ) (hk : 1 ≤ k) : 0 < Stirling.stirlingSeq k := by
    cases k with
    | zero => omega
    | succ k => exact Stirling.stirlingSeq'_pos k
  have hf2m := hfac_eq (2 * m) (by omega)
  have hf2mr := hfac_eq (2 * (m + r)) (by omega)
  have hfm := hfac_eq m hm
  have hfmr := hfac_eq (m + r) (by omega)
  have hrec : laguerreRecCoeff (2 * r + 1) (2 * m) =
      Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * (m + r) + 1 : ℕ) : ℝ) := by
    rw [laguerreRecCoeff_def, hmr1, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hsq2m : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt (m : ℝ) := by
    rw [show 2 * ((2 * m : ℕ) : ℝ) = 2 ^ 2 * (m : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  have hsq2m' : Real.sqrt ((2 * m : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (m : ℝ) := by
    rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring, Real.sqrt_mul two_pos.le]
  have hsq2mr : Real.sqrt (2 * ((2 * (m + r) : ℕ) : ℝ)) = 2 * Real.sqrt ((m + r : ℕ) : ℝ) := by
    rw [show 2 * ((2 * (m + r) : ℕ) : ℝ) = 2 ^ 2 * ((m + r : ℕ) : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le]
  have hsq_rat : Real.sqrt (((2 * (m + r) : ℕ) : ℝ) / ((2 * (m + r) + 1 : ℕ) : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((m + r : ℕ) : ℝ) / Real.sqrt ((2 * (m + r) + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _),
      show ((2 * (m + r) : ℕ) : ℝ) = 2 * ((m + r : ℕ) : ℝ) by push_cast; ring,
      Real.sqrt_mul two_pos.le]
  have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [show ((2 * m : ℕ) : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow, pow_mul (2 : ℝ) 2 m, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_comm 2 m, pow_mul ((m : ℝ) / Real.exp 1) m 2]
  have hpow2mr : (((2 * (m + r) : ℕ) : ℝ) / Real.exp 1) ^ (2 * (m + r)) =
      (4 : ℝ) ^ (m + r) * ((((m + r : ℕ) : ℝ) / Real.exp 1) ^ (m + r)) ^ 2 := by
    rw [show ((2 * (m + r) : ℕ) : ℝ) / Real.exp 1 = 2 * (((m + r : ℕ) : ℝ) / Real.exp 1) by
        push_cast; ring,
      mul_pow, pow_mul (2 : ℝ) 2 (m + r), show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_comm 2 (m + r), pow_mul (((m + r : ℕ) : ℝ) / Real.exp 1) (m + r) 2]
  have h4mr : (4 : ℝ) ^ (m + r) = (4 : ℝ) ^ m * (4 : ℝ) ^ r := pow_add 4 m r
  rw [hrec, hsq2m', hsq_rat, Nat.cast_mul, hf2m, hf2mr, hfm, hfmr, hsq2m, hsq2mr,
    hpow2m, hpow2mr, h4mr, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hne_s1 : Stirling.stirlingSeq m ≠ 0 := (hspos m hm).ne'
  have hne_s2 : Stirling.stirlingSeq (2 * (m + r)) ≠ 0 := (hspos (2 * (m + r)) (by omega)).ne'
  have hne_m : (m : ℝ) ≠ 0 := by positivity
  have hne_mr : ((m + r : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_sqmr : Real.sqrt ((m + r : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_sq21 : Real.sqrt ((2 * (m + r) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_21 : ((2 * (m + r) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_4r : (4 : ℝ) ^ r ≠ 0 := by positivity
  have hne_4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hne_pm : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have hne_pmr : (((m + r : ℕ) : ℝ) / Real.exp 1) ^ (m + r) ≠ 0 := by positivity
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsq_mr : Real.sqrt ((m + r : ℕ) : ℝ) ^ 2 = ((m + r : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hsq_21 : Real.sqrt ((2 * (m + r) + 1 : ℕ) : ℝ) ^ 2 = ((2 * (m + r) + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  field_simp [hne_s1, hne_s2, hne_m, hne_mr, hne_sqmr, hne_sq21, hne_21, hne_4r, hne_4m,
    hne_pm, hne_pmr]
  rw [hsq_m, hsq_mr, hsq_21]; ring

/-- As `m n → ∞` (for any sequence `d n : ℕ`), the normalized even total integral satisfies
`(1 / 2) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2) * ∫_{0}^{∞} ψ_{2 m n}^{(d n)} → 1`. -/
theorem tendsto_half_total_integral_laguerrePsi_even {m d : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ (1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n) x) atTop (nhds 1) := by
  have hm2 : Tendsto (fun n ↦ 2 * m n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hm b
      exact ⟨M, fun n hn ↦ by have := hM n hn; omega⟩
  have hmr : Tendsto (fun n ↦ m n + d n / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hm b
      exact ⟨M, fun n hn ↦ le_trans (hM n hn) (Nat.le_add_right _ _)⟩
  have h2mr : Tendsto (fun n ↦ 2 * (m n + d n / 2)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hmr b
      exact ⟨M, fun n hn ↦ by have := hM n hn; omega⟩
  have hs_m := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm
  have hs_2m := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm2
  have hs_mr := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hmr
  have hs_2mr := Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2mr
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hE : Tendsto (fun n ↦
      Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (2 * (m n + d n / 2)) * Real.pi /
        (Stirling.stirlingSeq (m n) ^ 2 * Stirling.stirlingSeq (m n + d n / 2) ^ 2))
      atTop (nhds 1) := by
    have h := ((hs_2m.mul hs_2mr).mul_const Real.pi).div
      ((hs_m.pow 2).mul (hs_mr.pow 2)) (by positivity)
    have hval : Real.sqrt Real.pi * Real.sqrt Real.pi * Real.pi /
        (Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi ^ 2) = 1 := by
      rw [Real.mul_self_sqrt Real.pi_pos.le, Real.sq_sqrt Real.pi_pos.le]
      field_simp [Real.pi_pos.ne']
    rwa [hval] at h
  have hO : Tendsto (fun n ↦
      (Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (m n + d n / 2) ^ 2 /
        (Stirling.stirlingSeq (2 * (m n + d n / 2)) * Stirling.stirlingSeq (m n) ^ 2)) *
        Real.sqrt (((2 * (m n + d n / 2) : ℕ) : ℝ) / ((2 * (m n + d n / 2) + 1 : ℕ) : ℝ)))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦
        Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (m n + d n / 2) ^ 2 /
          (Stirling.stirlingSeq (2 * (m n + d n / 2)) * Stirling.stirlingSeq (m n) ^ 2))
        atTop (nhds 1) := by
      have h := (hs_2m.mul (hs_mr.pow 2)).div (hs_2mr.mul (hs_m.pow 2)) (by positivity)
      have hval : Real.sqrt Real.pi * Real.sqrt Real.pi ^ 2 /
          (Real.sqrt Real.pi * Real.sqrt Real.pi ^ 2) = 1 :=
        div_self (by positivity)
      rwa [hval] at h
    have h2 : Tendsto (fun n ↦ Real.sqrt (((2 * (m n + d n / 2) : ℕ) : ℝ) /
        ((2 * (m n + d n / 2) + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
      have hinv : Tendsto (fun n ↦ (((2 * (m n + d n / 2) : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h2mr)
      have hq : Tendsto (fun n ↦ (1 + (((2 * (m n + d n / 2) : ℕ) : ℝ))⁻¹)⁻¹) atTop (nhds 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
        simpa using h
      have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hq
      rw [Real.sqrt_one] at hs
      refine hs.congr' ?_
      filter_upwards [h2mr.eventually (eventually_ge_atTop 1)] with n hn
      dsimp only [Function.comp_apply]
      congr 1
      have hpos : (0 : ℝ) < ((m n : ℝ) + ((d n / 2 : ℕ) : ℝ)) := by
        have : 1 ≤ m n + d n / 2 := by omega
        exact_mod_cast (by omega : 0 < m n + d n / 2)
      push_cast; field_simp [hpos.ne']
    simpa using h1.mul h2
  have hsq : Tendsto (fun n ↦
      ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n) x) ^ 2) atTop (nhds 1) := by
    have hlo := hE.min hO
    have hhi := hE.max hO
    rw [min_self] at hlo; rw [max_self] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
      rcases Nat.even_or_odd (d n) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hd_eq : d n = 2 * r := by omega
        have hdiv : d n / 2 = r := by omega
        have hval : ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n) x) ^ 2 =
            Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (2 * (m n + d n / 2)) *
              Real.pi /
              (Stirling.stirlingSeq (m n) ^ 2 * Stirling.stirlingSeq (m n + d n / 2) ^ 2) := by
          rw [hdiv, hd_eq]; exact stirling_even_total_sq hn
        rw [hval]; exact min_le_left _ _
      · have hdiv : d n / 2 = r := by omega
        have hval : ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n) x) ^ 2 =
            (Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (m n + d n / 2) ^ 2 /
              (Stirling.stirlingSeq (2 * (m n + d n / 2)) * Stirling.stirlingSeq (m n) ^ 2)) *
              Real.sqrt (((2 * (m n + d n / 2) : ℕ) : ℝ) /
                ((2 * (m n + d n / 2) + 1 : ℕ) : ℝ)) := by
          rw [hdiv, hr]; exact stirling_odd_total_sq hn
        rw [hval]; exact min_le_right _ _
    · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
      rcases Nat.even_or_odd (d n) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hd_eq : d n = 2 * r := by omega
        have hdiv : d n / 2 = r := by omega
        have hval : ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n) x) ^ 2 =
            Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (2 * (m n + d n / 2)) *
              Real.pi /
              (Stirling.stirlingSeq (m n) ^ 2 * Stirling.stirlingSeq (m n + d n / 2) ^ 2) := by
          rw [hdiv, hd_eq]; exact stirling_even_total_sq hn
        rw [hval]; exact le_max_left _ _
      · have hdiv : d n / 2 = r := by omega
        have hval : ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
            ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n) x) ^ 2 =
            (Stirling.stirlingSeq (2 * m n) * Stirling.stirlingSeq (m n + d n / 2) ^ 2 /
              (Stirling.stirlingSeq (2 * (m n + d n / 2)) * Stirling.stirlingSeq (m n) ^ 2)) *
              Real.sqrt (((2 * (m n + d n / 2) : ℕ) : ℝ) /
                ((2 * (m n + d n / 2) + 1 : ℕ) : ℝ)) := by
          rw [hdiv, hr]; exact stirling_odd_total_sq hn
        rw [hval]; exact le_max_right _ _
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
  dsimp only [Function.comp_apply]
  refine Real.sqrt_sq ?_
  rw [integral_laguerrePsi_Ioi_zero_even (d n) (m n)]
  have hgam_pos : 0 < Real.Gamma ((m n : ℝ) + ((d n : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hrec_pos : 0 ≤ laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (laguerreRecCoeff_pos (by omega : 1 ≤ 2 * m n)).le _
  positivity

/-! ### Rank-One Perturbed Fredholm Determinants and LOE (`β = 1`) Edge Limits -/

/-- **General (under standard Lean axioms) rank-one Fredholm limit**: if `K n` converges to the real
Airy kernel and
`f n`, `g n` converge to `Ai` and `1 - ∫_·^∞ Ai` with a uniform row exponential bound on
`K n` and `f n` and a uniform bound on `g n`, then
`bbpFredDet (fun u v ↦ K n u v + f n u * g n v) s → (tracyWidomGOECdf s) ^ 2`. -/
theorem tendsto_fredholmDet_add_rankOne {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {K : ι → ℝ → ℝ → ℝ} {f g : ι → ℝ → ℝ} {s c AK Af Ag : ℝ}
    (hc : 0 < c) (hAK : 0 ≤ AK) (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hK_meas : ∀ n, Measurable (Function.uncurry (K n)))
    (hf_meas : ∀ n, Measurable (f n)) (hg_meas : ∀ n, Measurable (g n))
    (hK_bnd : ∀ᶠ n in l, ∀ u > s, ∀ v > s, |K n u v| ≤ AK * Real.exp (-c * u))
    (hf_bnd : ∀ᶠ n in l, ∀ u > s, |f n u| ≤ Af * Real.exp (-c * u))
    (hg_bnd : ∀ᶠ n in l, ∀ v > s, |g n v| ≤ Ag)
    (hK_lim : ∀ u > s, ∀ v > s, Tendsto (fun n ↦ K n u v) l (nhds (airyKernel (u : ℂ) (v : ℂ)).re))
    (hf_lim : ∀ u > s, Tendsto (fun n ↦ f n u) l (nhds (Real.airyAi u)))
    (hg_lim : ∀ v > s, Tendsto (fun n ↦ g n v) l
      (nhds (1 - ∫ w in Set.Ioi v, Real.airyAi w))) :
    Tendsto (fun n ↦ bbpFredDet (fun u v ↦ K n u v + f n u * g n v) s) l
      (nhds ((tracyWidomGOECdf s) ^ 2)) := by
  rw [← airyGOERankOneDet_eq_sq s, airyGOERankOneDet_def]
  refine tendsto_fredholmDet_of_row_exp_bound (c := c) (A := AK + Af * Ag) hc
    (by positivity) ?_ ?_ ?_
  · intro n
    exact (hK_meas n).add (((hf_meas n).comp measurable_fst).mul ((hg_meas n).comp measurable_snd))
  · filter_upwards [hK_bnd, hf_bnd, hg_bnd] with n hKb hfb hgb u hu v hv
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc |K n u v| + |f n u| * |g n v|
        ≤ AK * Real.exp (-c * u) + (Af * Real.exp (-c * u)) * Ag :=
          add_le_add (hKb u hu v hv)
            (mul_le_mul (hfb u hu) (hgb v hv) (abs_nonneg _) (by positivity))
      _ = (AK + Af * Ag) * Real.exp (-c * u) := by ring
  · intro u hu v hv
    rw [airyGOERankOneKernel_def]
    exact (hK_lim u hu v hv).add ((hf_lim u hu).mul (hg_lim v hv))

/-- **Rank-one perturbed Laguerre Christoffel--Darboux Fredholm limit**: adding any measurable
rank-one term `f n u * g n v → Ai(u) * (1 - ∫_v^∞ Ai)` with uniform exponential decay on `f n`
and uniform boundedness on `g n` to the rescaled `laguerreCDKernel` converges to
`(tracyWidomGOECdf s) ^ 2`. -/
theorem tendsto_fredholmDet_laguerreCDKernel_add_rankOne {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (j : ℕ) (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    {f g : ℕ → ℝ → ℝ} {s c Af Ag : ℝ} (hc : 0 < c) (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hf_meas : ∀ n, Measurable (f n)) (hg_meas : ∀ n, Measurable (g n))
    (hf_bnd : ∀ᶠ n in atTop, ∀ u > s, |f n u| ≤ Af * Real.exp (-c * u))
    (hg_bnd : ∀ᶠ n in atTop, ∀ v > s, |g n v| ≤ Ag)
    (hf_lim : ∀ u > s, Tendsto (fun n ↦ f n u) atTop (nhds (Real.airyAi u)))
    (hg_lim : ∀ v > s, Tendsto (fun n ↦ g n v) atTop
      (nhds (1 - ∫ w in Set.Ioi v, Real.airyAi w))) :
    Tendsto (fun n ↦ bbpFredDet (fun u v ↦
        edgeScale (N n) (d n) *
          laguerreCDKernel (d n) (N n - j)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v) +
        f n u * g n v) s) atTop (nhds ((tracyWidomGOECdf s) ^ 2)) := by
  obtain ⟨CK, hCK, N₀, hN₀⟩ :=
    uniform_exp_bound_scaled_laguerreCDKernel hγ0 j hN hratio s hc
  refine tendsto_fredholmDet_add_rankOne hc (by positivity : 0 ≤ CK * Real.exp (-c * s)) hAf hAg
    ?_ hf_meas hg_meas ?_ hf_bnd hg_bnd ?_ hf_lim hg_lim
  · intro n
    change Measurable (fun p : ℝ × ℝ ↦ edgeScale (N n) (d n) *
      laguerreCDKernel (d n) (N n - j)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * p.1)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * p.2))
    simp only [laguerreCDKernel_def, laguerrePhi_def, laguerrePoly_def]; fun_prop
  · filter_upwards [eventually_ge_atTop N₀] with n hn u hu v hv
    have hb := hN₀ n hn u (le_of_lt hu) v (le_of_lt hv)
    calc _ ≤ CK * Real.exp (-c * (u + v)) := hb
      _ ≤ CK * Real.exp (-c * (u + s)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [show s < v from hv])) hCK.le
      _ = CK * Real.exp (-c * s) * Real.exp (-c * u) := by
          rw [show -c * (u + s) = -c * s + -c * u by ring, Real.exp_add]; ring
  · intro u _ v _
    exact tendsto_scaled_laguerreCDKernel hγ0 j hN hratio u v

private lemma measurable_setIntegral_Ioi {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun a : ℝ ↦ ∫ t in Set.Ioi a, f t) := by
  have heq : (fun a : ℝ ↦ ∫ t in Set.Ioi a, f t) =
      fun a ↦ ∫ t : ℝ, Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p ↦ f p.2) (a, t) := by
    ext a
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1
  rw [heq]
  have hm : Measurable (Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p : ℝ × ℝ ↦ f p.2)) :=
    (hf.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_setIntegral_Ioc_zero {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun a : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) a, f t) := by
  have heq : (fun a : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) a, f t) =
      fun a ↦ ∫ t : ℝ, Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}
        (fun p ↦ f p.2) (a, t) := by
    ext a
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
  rw [heq]
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hm : Measurable (Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} (fun p : ℝ × ℝ ↦ f p.2)) :=
    (hf.comp measurable_snd).indicator hset
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma integral_Ioc_zero_eq_sub_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0) volume)
    {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioc (0 : ℝ) a, f t =
      (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in Set.Ioi a, f t := by
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi_same
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi ha.le))
  rw [← hU] at hadd; linarith

/-- **Concrete Laguerre LOE (`β = 1`) rank-one Fredholm determinant limit**: for any fixed shifts
`j, j₁, j₂ : ℕ` and scalar prefactors `α n → 1`, `β n → 1`, the rescaled Laguerre kernel plus
the Ferrari--Spohn rank-one tail perturbation converges in Fredholm determinant to
`(tracyWidomGOECdf s) ^ 2`. -/
theorem tendsto_fredholmDet_laguerreLOERankOne {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (j j₁ j₂ : ℕ) (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    {α β : ℕ → ℝ} (hα : Tendsto α atTop (nhds 1)) (hβ : Tendsto β atTop (nhds 1)) (s : ℝ) :
    Tendsto (fun n ↦ bbpFredDet (fun u v ↦
        edgeScale (N n) (d n) *
          laguerreCDKernel (d n) (N n - j)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v) +
        (α n * (-1 : ℝ) ^ (N n - j₁) * edgeScale (N n) (d n) *
          laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
          laguerrePsi (d n) (N n - j₁)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)) *
        (β n - (-1 : ℝ) ^ (N n - j₂) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
          ∫ t in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v),
            laguerrePsi (d n) (N n - j₂) t)) s)
      atTop (nhds ((tracyWidomGOECdf s) ^ 2)) := by
  obtain ⟨Cf, hCf, Nf, hNf⟩ :=
    uniform_exp_bound_scaled_laguerrePsi hγ0 j₁ hN hratio s zero_lt_one
  obtain ⟨Cg, hCg, Ng, hNg⟩ :=
    uniform_exp_bound_scaled_laguerrePsi_tail hγ0 j₂ hN hratio s zero_lt_one
  refine tendsto_fredholmDet_laguerreCDKernel_add_rankOne hγ0 j hN hratio
    (c := 1) (Af := 2 * Cf) (Ag := 2 + Cg * Real.exp (-s)) zero_lt_one (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    simp only [laguerrePsi_def, laguerrePoly_def]; fun_prop
  · intro n
    have hpsi : Measurable (fun x : ℝ ↦ laguerrePsi (d n) (N n - j₂) x) := by
      simp only [laguerrePsi_def, laguerrePoly_def]; fun_prop
    have htail : Measurable (fun v : ℝ ↦
        ∫ t in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v),
          laguerrePsi (d n) (N n - j₂) t) :=
      (measurable_setIntegral_Ioi hpsi).comp
        (measurable_const.add (measurable_const.mul measurable_id))
    exact measurable_const.sub (measurable_const.mul htail)
  · filter_upwards [eventually_ge_atTop Nf,
      hα.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with n hn hαb u hu
    have hα_le : |α n| ≤ 2 := by
      have h : |α n - 1| < 1 := by simpa [Real.dist_eq] using hαb
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    have hfb := hNf n hn u (le_of_lt hu)
    rw [show α n * (-1 : ℝ) ^ (N n - j₁) * edgeScale (N n) (d n) *
        laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        laguerrePsi (d n) (N n - j₁) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u) =
      (α n * (-1 : ℝ) ^ (N n - j₁)) * (edgeScale (N n) (d n) *
        laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        laguerrePsi (d n) (N n - j₁) (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u))
      by ring, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    calc |α n| * _ ≤ 2 * (Cf * Real.exp (-1 * u)) :=
          mul_le_mul hα_le hfb (abs_nonneg _) zero_le_two
      _ = 2 * Cf * Real.exp (-1 * u) := by ring
  · filter_upwards [eventually_ge_atTop Ng,
      hβ.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with n hn hβb v hv
    have hβ_le : |β n| ≤ 2 := by
      have h : |β n - 1| < 1 := by simpa [Real.dist_eq] using hβb
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    have hgb := hNg n hn v (le_of_lt hv)
    refine (abs_sub _ _).trans ?_
    rw [mul_assoc ((-1 : ℝ) ^ (N n - j₂)), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hexp : Real.exp (-1 * v) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by linarith [show s < v from hv])
    calc |β n| + _ ≤ 2 + Cg * Real.exp (-1 * v) := add_le_add hβ_le hgb
      _ ≤ 2 + Cg * Real.exp (-s) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hCg.le)
  · intro u _
    have h := hα.mul (tendsto_scaled_laguerrePsi hγ0 j₁ hN hratio (tendsto_const_nhds (x := u)))
    rw [one_mul] at h
    exact h.congr fun n ↦ by ring
  · intro v _
    exact hβ.sub (tendsto_scaled_laguerrePsi_tail hγ0 j₂ hN hratio v)

/-- **Square-root LOE (`β = 1`) Tracy--Widom convergence**: taking `Real.sqrt` of the rank-one
Laguerre Fredholm determinant converges directly to `tracyWidomGOECdf s` (using (Lean with standard
axioms)
nonnegativity `tracyWidomGOECdf_nonneg`). -/
theorem tendsto_sqrt_fredholmDet_laguerreLOERankOne {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (j j₁ j₂ : ℕ) (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    {α β : ℕ → ℝ} (hα : Tendsto α atTop (nhds 1)) (hβ : Tendsto β atTop (nhds 1)) (s : ℝ) :
    Tendsto (fun n ↦ Real.sqrt (bbpFredDet (fun u v ↦
        edgeScale (N n) (d n) *
          laguerreCDKernel (d n) (N n - j)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v) +
        (α n * (-1 : ℝ) ^ (N n - j₁) * edgeScale (N n) (d n) *
          laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
          laguerrePsi (d n) (N n - j₁)
            (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)) *
        (β n - (-1 : ℝ) ^ (N n - j₂) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
          ∫ t in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v),
            laguerrePsi (d n) (N n - j₂) t)) s))
      atTop (nhds (tracyWidomGOECdf s)) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_fredholmDet_laguerreLOERankOne hγ0 j j₁ j₂ hN hratio hα hβ s)
  rwa [Real.sqrt_sq (tracyWidomGOECdf_nonneg s)] at h

/-- **Exact even-`N` Laguerre LOE lower-tail rank-one limit**: for even sizes `N n = 2 * m n`,
the difference of even and odd lower-tail integrals
`(1/2) * a_{2 m n}^{1/2} * (∫_0^{μ+σv} ψ_{2 m n - 2 j_e} - ∫_0^{μ+σv} ψ_{2 m n - (2 j_o + 1)})`
converges to `1 - ∫_v^∞ Ai`, so the corresponding Laguerre rank-one Fredholm determinant converges
to `(tracyWidomGOECdf s) ^ 2`. -/
theorem tendsto_fredholmDet_laguerreLOELowerTail {m d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (j j₁ je jo : ℕ) (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n ↦ ((2 * m n : ℕ) : ℝ) / ((2 * m n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (s : ℝ) :
    Tendsto (fun n ↦ bbpFredDet (fun u v ↦
        edgeScale (2 * m n) (d n) *
          laguerreCDKernel (d n) (2 * m n - j)
            (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * u)
            (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v) +
        ((-1 : ℝ) ^ (2 * m n - j₁) * edgeScale (2 * m n) (d n) *
          laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
          laguerrePsi (d n) (2 * m n - j₁)
            (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * u)) *
        ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
          ((∫ t in Set.Ioc (0 : ℝ) (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
              laguerrePsi (d n) (2 * m n - 2 * je) t) -
            (∫ t in Set.Ioc (0 : ℝ) (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
              laguerrePsi (d n) (2 * m n - (2 * jo + 1)) t)))) s)
      atTop (nhds ((tracyWidomGOECdf s) ^ 2)) := by
  let N : ℕ → ℕ := fun n ↦ 2 * m n
  have hN : Tendsto N atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hm b
      exact ⟨M, fun n hn ↦ by dsimp only [N]; have := hM n hn; omega⟩
  have hmj : Tendsto (fun n ↦ m n - je) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hm (b + je)
      exact ⟨M, fun n hn ↦ by have := hM n hn; omega⟩
  have ha_rat : Tendsto (fun n ↦
      (laguerreRecCoeff (d n) (2 * m n) / laguerreRecCoeff (d n) (2 * (m n - je))) ^ (1 / 2 : ℝ))
      atTop (nhds 1) := by
    have hinvN : Tendsto (fun n ↦ ((2 * m n : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have hinvNd : Tendsto (fun n ↦ (((2 * m n + d n : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
          obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hN b
          exact ⟨M, fun n hn ↦ le_trans (hM n hn) (Nat.le_add_right _ _)⟩))
    have hq : Tendsto (fun n ↦
        laguerreRecCoeff (d n) (2 * m n) / laguerreRecCoeff (d n) (2 * (m n - je)))
        atTop (nhds 1) := by
      have ha : Tendsto (fun n ↦ (1 - ((2 * je : ℕ) : ℝ) * ((2 * m n : ℕ) : ℝ)⁻¹) *
          (1 - ((2 * je : ℕ) : ℝ) * (((2 * m n + d n : ℕ) : ℝ))⁻¹)) atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvN.const_mul _)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinvNd.const_mul _))
      have hb := (Real.continuous_sqrt.continuousAt.tendsto.comp ha).inv₀ (by norm_num)
      rw [Real.sqrt_one, inv_one] at hb
      refine hb.congr' ?_
      filter_upwards [hm.eventually (eventually_ge_atTop (je + 1))] with n hn
      dsimp only [Function.comp_apply]
      have h1 : (0 : ℝ) < ((2 * m n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m n)
      have h2 : (0 : ℝ) < ((2 * m n + d n : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * m n + d n)
      rw [laguerreRecCoeff_def, laguerreRecCoeff_def, ← Real.sqrt_div (by positivity),
        show 2 * (m n - je) = 2 * m n - 2 * je by omega,
        show 2 * m n - 2 * je + d n = 2 * m n + d n - 2 * je by omega,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← Real.sqrt_inv]
      congr 1; field_simp [h1.ne', h2.ne']
    have hr := (Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp hq
    rw [Real.one_rpow] at hr; exact hr
  have htot_lim : Tendsto (fun n ↦
      (1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - 2 * je) t) atTop (nhds 1) := by
    have hbase := tendsto_half_total_integral_laguerrePsi_even (d := d) hmj
    have hprod := ha_rat.mul hbase
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm.eventually (eventually_ge_atTop (je + 1))] with n hn
    have h1 : 2 * (m n - je) = 2 * m n - 2 * je := by omega
    rw [← h1]
    have ha1 := laguerreRecCoeff_pos (d := d n) (by omega : 1 ≤ 2 * m n)
    have ha2 := laguerreRecCoeff_pos (d := d n) (by omega : 1 ≤ 2 * (m n - je))
    have hrp : (laguerreRecCoeff (d n) (2 * m n) / laguerreRecCoeff (d n) (2 * (m n - je))) ^
          (1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * (m n - je)) ^ (1 / 2 : ℝ) =
        laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) ha2.le, div_mul_cancel₀ _ ha2.ne']
    linear_combination ((1 / 2 : ℝ) *
      ∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * (m n - je)) t) * hrp
  obtain ⟨Cf, hCf, Nf, hNf⟩ :=
    uniform_exp_bound_scaled_laguerrePsi hγ0 j₁ hN hratio s zero_lt_one
  obtain ⟨Ce, hCe, Ne, hNe⟩ :=
    uniform_exp_bound_scaled_laguerrePsi_tail hγ0 (2 * je) hN hratio s zero_lt_one
  obtain ⟨Co, hCo, No, hNo⟩ :=
    uniform_exp_bound_scaled_laguerrePsi_tail hγ0 (2 * jo + 1) hN hratio s zero_lt_one
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hs1s : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s|)
      atTop (nhds 0) := by simpa using hs1.mul_const |s|
  refine tendsto_fredholmDet_laguerreCDKernel_add_rankOne hγ0 j hN hratio
    (c := 1) (Af := Cf) (Ag := 2 + ((Ce + Co) / 2) * Real.exp (-s)) zero_lt_one hCf.le
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    simp only [laguerrePsi_def, laguerrePoly_def]; fun_prop
  · intro n
    have hpe : Measurable (fun x : ℝ ↦ laguerrePsi (d n) (2 * m n - 2 * je) x) := by
      simp only [laguerrePsi_def, laguerrePoly_def]; fun_prop
    have hpo : Measurable (fun x : ℝ ↦ laguerrePsi (d n) (2 * m n - (2 * jo + 1)) x) := by
      simp only [laguerrePsi_def, laguerrePoly_def]; fun_prop
    have haff : Measurable (fun v : ℝ ↦
        edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v) :=
      measurable_const.add (measurable_const.mul measurable_id)
    exact measurable_const.mul
      (((measurable_setIntegral_Ioc_zero hpe).comp haff).sub
        ((measurable_setIntegral_Ioc_zero hpo).comp haff))
  · filter_upwards [eventually_ge_atTop Nf] with n hn u hu
    rw [mul_assoc ((-1 : ℝ) ^ _), mul_assoc ((-1 : ℝ) ^ _),
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hNf n hn u (le_of_lt hu)
  · filter_upwards [eventually_ge_atTop Ne, eventually_ge_atTop No,
      hm.eventually (eventually_ge_atTop (max je jo + 1)),
      htot_lim.eventually (Metric.ball_mem_nhds 1 zero_lt_one),
      hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hne hno hmn htotb hs1b v hv
    have hN1 : 1 ≤ N n := by dsimp only [N]; omega
    have hmu : 0 < edgeCenter (N n) (d n) := edgeCenter_pos hN1
    have hsig : 0 < edgeScale (N n) (d n) := edgeScale_pos hN1
    have hx_pos : 0 < edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v := by
      have h1 : edgeScale (N n) (d n) / edgeCenter (N n) (d n) * (-v) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs s, show s < v from hv])
          (by positivity)).trans hs1b
      rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
    have he_eq := integral_Ioc_zero_eq_sub_Ioi
      (integrableOn_laguerrePsi_Ioi_zero (d n) (2 * m n - 2 * je)) hx_pos
    have ho_eq := integral_Ioc_zero_eq_sub_Ioi
      (integrableOn_laguerrePsi_Ioi_zero (d n) (2 * m n - (2 * jo + 1))) hx_pos
    have ho_zero : ∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - (2 * jo + 1)) t = 0 := by
      have hodd : 2 * m n - (2 * jo + 1) = 2 * (m n - jo - 1) + 1 := by omega
      rw [hodd]; exact integral_laguerrePsi_Ioi_zero_odd (d n) _
    rw [he_eq, ho_eq, ho_zero, zero_sub, sub_neg_eq_add]
    have htot_le : |(1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
        ∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - 2 * je) t| ≤ 2 := by
      have h : |(1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
          (∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - 2 * je) t) - 1| < 1 := by
        simpa [Real.dist_eq] using htotb
      rw [abs_le]; constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    have hbe := hNe n hne v (le_of_lt hv)
    have hbo := hNo n hno v (le_of_lt hv)
    have hexp : Real.exp (-1 * v) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by linarith [show s < v from hv])
    set T := (1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
      ∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - 2 * je) t
    set E := laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
      ∫ t in Set.Ioi (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
        laguerrePsi (d n) (2 * m n - 2 * je) t
    set O := laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
      ∫ t in Set.Ioi (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
        laguerrePsi (d n) (2 * m n - (2 * jo + 1)) t
    have hsplit : (1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
        (((∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - 2 * je) t) -
          ∫ t in Set.Ioi (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
            laguerrePsi (d n) (2 * m n - 2 * je) t) +
          ∫ t in Set.Ioi (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
            laguerrePsi (d n) (2 * m n - (2 * jo + 1)) t) =
        T + (-(1 / 2 : ℝ) * E + (1 / 2 : ℝ) * O) := by dsimp only [T, E, O]; ring
    rw [hsplit]
    calc |T + (-(1 / 2 : ℝ) * E + (1 / 2 : ℝ) * O)|
        ≤ |T| + (|-(1 / 2 : ℝ) * E| + |(1 / 2 : ℝ) * O|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ = |T| + ((1 / 2 : ℝ) * |E| + (1 / 2 : ℝ) * |O|) := by
          rw [abs_mul (-(1 / 2 : ℝ)), abs_mul (1 / 2 : ℝ), abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 2 + ((1 / 2 : ℝ) * (Ce * Real.exp (-1 * v)) + (1 / 2 : ℝ) * (Co * Real.exp (-1 * v))) :=
          add_le_add htot_le (add_le_add (mul_le_mul_of_nonneg_left hbe (by norm_num))
            (mul_le_mul_of_nonneg_left hbo (by norm_num)))
      _ = 2 + ((Ce + Co) / 2) * Real.exp (-1 * v) := by ring
      _ ≤ 2 + ((Ce + Co) / 2) * Real.exp (-s) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (by positivity))
  · intro u _
    exact tendsto_scaled_laguerrePsi hγ0 j₁ hN hratio (tendsto_const_nhds (x := u))
  · intro v hv
    have hte := tendsto_scaled_laguerrePsi_tail hγ0 (2 * je) hN hratio v
    have hto := tendsto_scaled_laguerrePsi_tail hγ0 (2 * jo + 1) hN hratio v
    have hcomb : Tendsto (fun n ↦
        (1 / 2 : ℝ) * laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
          (∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - 2 * je) t) -
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ (2 * m n - 2 * je) *
          laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
          ∫ t in Set.Ioi (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
            laguerrePsi (d n) (2 * m n - 2 * je) t) -
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ (2 * m n - (2 * jo + 1)) *
          laguerreRecCoeff (d n) (2 * m n) ^ (1 / 2 : ℝ) *
          ∫ t in Set.Ioi (edgeCenter (2 * m n) (d n) + edgeScale (2 * m n) (d n) * v),
            laguerrePsi (d n) (2 * m n - (2 * jo + 1)) t))
        atTop (nhds (1 - ∫ w in Set.Ioi v, Real.airyAi w)) := by
      have h := (htot_lim.sub (hte.const_mul (1 / 2 : ℝ))).sub (hto.const_mul (1 / 2 : ℝ))
      rwa [show (1 : ℝ) - 1 / 2 * (∫ w in Set.Ioi v, Real.airyAi w) -
          1 / 2 * (∫ w in Set.Ioi v, Real.airyAi w) =
          1 - ∫ w in Set.Ioi v, Real.airyAi w by ring] at h
    refine hcomb.congr' ?_
    filter_upwards [hm.eventually (eventually_ge_atTop (max je jo + 1)),
      hs1s.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hmn hs1b
    have hN1 : 1 ≤ N n := by dsimp only [N]; omega
    have hmu : 0 < edgeCenter (N n) (d n) := edgeCenter_pos hN1
    have hsig : 0 < edgeScale (N n) (d n) := edgeScale_pos hN1
    have hx_pos : 0 < edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v := by
      have h1 : edgeScale (N n) (d n) / edgeCenter (N n) (d n) * (-v) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs s, show s < v from hv])
          (by positivity)).trans hs1b
      rw [div_mul_eq_mul_div, div_le_iff₀ hmu] at h1; linarith
    have he_eq := integral_Ioc_zero_eq_sub_Ioi
      (integrableOn_laguerrePsi_Ioi_zero (d n) (2 * m n - 2 * je)) hx_pos
    have ho_eq := integral_Ioc_zero_eq_sub_Ioi
      (integrableOn_laguerrePsi_Ioi_zero (d n) (2 * m n - (2 * jo + 1))) hx_pos
    have ho_zero : ∫ t in Set.Ioi (0 : ℝ), laguerrePsi (d n) (2 * m n - (2 * jo + 1)) t = 0 := by
      have hodd : 2 * m n - (2 * jo + 1) = 2 * (m n - jo - 1) + 1 := by omega
      rw [hodd]; exact integral_laguerrePsi_Ioi_zero_odd (d n) _
    have hsign_e : (-1 : ℝ) ^ (2 * m n - 2 * je) = 1 := by
      rw [show 2 * m n - 2 * je = 2 * (m n - je) by omega, pow_mul]; norm_num
    have hsign_o : (-1 : ℝ) ^ (2 * m n - (2 * jo + 1)) = -1 := by
      rw [show 2 * m n - (2 * jo + 1) = 2 * (m n - jo - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [he_eq, ho_eq, ho_zero, hsign_e, hsign_o]; ring

end ProbabilityTheory

