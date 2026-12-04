/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.Distribution.Basic
public import PaperLib.NumberTheory.Padics.Distribution.Lipschitz
public import PaperLib.NumberTheory.Padics.Distribution.RhoQNumbers
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral

import PaperLib.NumberTheory.Padics.TeichmullerQBracket
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-adic $(\rho, q)$-Distributions and $(\rho, q)$-Volkenborn Integration

For any prime $p$, complete ultrametric field extension $K / \mathbb{Q}_p$, complete ultrametric
normed $K$-vector space $E$, and parameters $\rho, q \in K$ satisfying
$\lVert \rho - 1 \rVert < r_p = p^{-1/(p-1)}$ and $\lVert q - 1 \rVert < r_p$, this module
develops:
1. the $p$-adic exponential bridge (`PaperLib.PadicInt.padicQPow_eq_exp_mul_degLog`,
   `PaperLib.PadicInt.contDiffOne_padicQPow`, `PaperLib.PadicInt.volkenbornIntegral_padicQPow_eq`,
   `PaperLib.PadicInt.norm_rhoQInt_pow_prime`) and continuous $(\rho, q)$-brackets
   `PaperLib.PadicInt.padicRhoQBracket` in $C^1(\mathbb{Z}_p, K)$;
2. the $p$-adic $(\rho, q)$-distribution $\mu_{\rho, q}$ (`PaperLib.PadicInt.rhoQDistribution`)
   assigning coset mass $\frac{\rho^{p^N}}{[p^N]_{\rho, q}} (q / \rho)^{a \bmod p^N}$ to
   $a + p^N \mathbb{Z}_p$, which is unbounded;
3. the $(\rho, q)$-Volkenborn integral $I_{\rho, q}(f)$
   (`PaperLib.PadicInt.rhoQVolkenbornIntegral`) on $C^1(\mathbb{Z}_p, E)$, proved via exact
   finite-level algebraic reduction to classical Volkenborn integrals with $q/\rho$-exponential
   weights, together with block convergence, coset ball scaling, sharp $n = 0$ and $n \ge 1$ norm
   bounds, Carlitz $(\rho, q)$-Bernoulli moments $\beta_{0:a}(\rho, q)$, and a Mahler binomial
   recurrence.

## Main declarations

* `PaperLib.PadicInt.padicQPow_eq_exp_mul_degLog`, `PaperLib.PadicInt.contDiffOne_padicQPow`,
  `PaperLib.PadicInt.volkenbornIntegral_padicQPow_eq`,
  `PaperLib.PadicInt.norm_volkenbornIntegral_padicQPow`,
  `PaperLib.PadicInt.norm_rhoQInt_pow_prime`, `PaperLib.PadicInt.norm_pow_prime_sub_pow_prime`,
  `PaperLib.PadicInt.padicRhoQBracket`, `PaperLib.PadicInt.contDiffOne_padicRhoQBracket`.
* `PaperLib.PadicInt.rhoQDistribution`,
  `PaperLib.PadicInt.not_isBoundedDistribution_rhoQDistribution`.
* `PaperLib.PadicInt.rhoQVolkenbornSum`, `PaperLib.PadicInt.HasRhoQVolkenbornIntegral`,
  `PaperLib.PadicInt.RhoQVolkenbornIntegrable`, `PaperLib.PadicInt.rhoQVolkenbornIntegral`,
  `PaperLib.ContinuousLinearMap.map_rhoQVolkenbornIntegral`,
  `PaperLib.PadicInt.ContDiffOne.rhoQVolkenbornIntegrable`,
  `PaperLib.PadicInt.ContDiffOne.rhoQVolkenbornIntegral_ballCharFn`,
  `PaperLib.PadicInt.ContDiffOne.norm_rhoQVolkenbornIntegral_le`,
  `PaperLib.PadicInt.ContDiffOne.norm_rhoQVolkenbornIntegral_comp_add_pow_le`.
* `PaperLib.PadicInt.padicExpAvgRatio`, `PaperLib.PadicInt.rhoQBernoulliZero`,
  `PaperLib.PadicInt.rhoQBernoulliZero_eq`, `PaperLib.PadicInt.rhoQBernoulliZero_zero`,
  `PaperLib.PadicInt.rhoQBernoulliZero_eq_div`, `PaperLib.PadicInt.hasPadicDerivAt_mahler_zero`,
  `PaperLib.PadicInt.volkenbornIntegral_mahler_padicQPow_recurrence`.
* `PaperLib.PadicInt.rhoQVolkenborn_witness_padic_three`,
  `PaperLib.PadicInt.rhoQVolkenborn_witness_padicComplex_three`.
-/

public section

open Filter Topology Finset PadicInt QAnalogue

namespace PaperLib

namespace PadicInt

/-! ### 1. $p$-adic exponential bridge and $(\rho, q)$-brackets on $\mathbb{Z}_p$ -/

section PadicExpBridge

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_padic_coe_le_one (x : ℤ_[p]) : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
  rw [norm_algebraMap', PadicInt.norm_coe]
  exact PadicInt.norm_le_one x

omit [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
/-- Closedness of the exponential convergence disc `‖· - 1‖ < expRadius p` under quotients. -/
theorem norm_div_sub_one_lt {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : ‖q / ρ - 1‖ < Padic.expRadius p := by
  have hρ1 : ‖ρ‖ = 1 :=
    norm_eq_one_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mp (by rw [hρ1]; exact one_ne_zero)
  have hsub : q / ρ - 1 = ((q - 1) - (ρ - 1)) / ρ := by field_simp [hρ0]; ring
  rw [hsub, norm_div, hρ1, div_one, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hq (by rwa [norm_neg]))

private lemma degenerateExp_one_natCast {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) (n : ℕ) :
    Padic.degenerateExp (1 : K) (n : K) (u - 1) = u ^ n := by
  have hbound : ∀ y : K, ‖y‖ ≤ 1 → max ‖y‖ ‖(1 : K)‖ * ‖u - 1‖ < Padic.expRadius p :=
    fun y hy ↦ by rw [norm_one, max_eq_right hy, one_mul]; exact hu
  have hdesc0 : ∀ k : ℕ, degenerateDescFactorial (1 : K) (1 : K) (k + 2) = 0 := fun k ↦ by
    induction k with
    | zero => simp [degenerateDescFactorial_succ]
    | succ k ih => rw [degenerateDescFactorial_succ, ih, zero_mul]
  have h1 : Padic.degenerateExp (1 : K) (1 : K) (u - 1) = u := by
    rw [Padic.degenerateExp_def]
    have hzero : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) →
        degenerateDescFactorial (1 : K) (1 : K) k * ((u - 1) ^ k / (k.factorial : K)) = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by simp at hk; omega⟩
      rw [hdesc0 m, zero_mul]
    rw [tsum_eq_sum hzero, Finset.sum_pair zero_ne_one]; simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Padic.degenerateExp_add
      (hbound _ (IsUltrametricDist.norm_natCast_le_one K n)) (hbound 1 (by simp)),
      ih, h1, pow_succ]

/-- Exponential representation $u^x = \exp(x \cdot \mathrm{degLog}_1(u - 1))$ on $\mathbb{Z}_p$
for $\lVert u - 1 \rVert < \mathrm{expRadius}(p)$. -/
theorem padicQPow_eq_exp_mul_degLog {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) (x : ℤ_[p]) :
    padicQPow p u (hu.trans Padic.expRadius_lt_one) x =
      Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * Padic.degLog (1 : K) (u - 1)) := by
  have hdeg_cont : Continuous (fun y : ℤ_[p] ↦
      Padic.degenerateExp (1 : K) (algebraMap ℚ_[p] K (y : ℚ_[p])) (u - 1)) := by
    have hb : max 1 (max ‖(0 : K)‖ ‖(1 : K)‖) * ‖u - 1‖ < Padic.expRadius p := by simpa using hu
    simpa only [zero_add] using Padic.continuous_degenerateExp_add (p := p) hb
  have heq : (padicQPow p u (hu.trans Padic.expRadius_lt_one) : ℤ_[p] → K) =
      fun y : ℤ_[p] ↦ Padic.degenerateExp (1 : K) (algebraMap ℚ_[p] K (y : ℚ_[p])) (u - 1) :=
    PadicInt.denseRange_natCast.equalizer (padicQPow p u _).continuous hdeg_cont <|
      funext fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [padicQPow_natCast, PadicInt.coe_natCast, map_natCast, degenerateExp_one_natCast hu n]
  rw [congrFun heq x, Padic.degenerateExp_eq_exp_mul_degLog (p := p)]
  rwa [norm_one, max_eq_right (norm_padic_coe_le_one x), one_mul]

private lemma norm_degLog_one_sub_lt {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    ‖Padic.degLog (1 : K) (u - 1)‖ < Padic.expRadius p := by
  rwa [Padic.norm_degLog_eq (p := p) (by simpa using hu : ‖(1 : K) * (u - 1)‖ < Padic.expRadius p)]

/-- Strict $C^1$ regularity of $x \mapsto \exp(x \cdot z)$ on $\mathbb{Z}_p$ for
$\lVert z \rVert < \mathrm{expRadius}(p)$. -/
theorem contDiffOne_exp_mul_right {z : K} (hz : ‖z‖ < Padic.expRadius p) :
    ContDiffOne (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z)) := by
  have h0 : max 1 ‖(0 : K)‖ * ‖z‖ < Padic.expRadius p := by simpa using hz
  simpa only [zero_add] using Padic.contDiffOne_exp_add (p := p) h0

/-- Strict $C^1$ regularity of $x \mapsto u^x$ on $\mathbb{Z}_p$ for
$\lVert u - 1 \rVert < \mathrm{expRadius}(p)$. -/
theorem contDiffOne_padicQPow {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    ContDiffOne (fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x) := by
  have hfn : (fun x : ℤ_[p] ↦
      Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * Padic.degLog (1 : K) (u - 1))) =
      fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x :=
    funext fun x ↦ (padicQPow_eq_exp_mul_degLog hu x).symm
  exact hfn ▸ contDiffOne_exp_mul_right (p := p) (norm_degLog_one_sub_lt hu)

/-- Exact difference isometry
$\lVert u^x - u^y \rVert = \lVert x - y \rVert \lVert u - 1 \rVert$. -/
theorem norm_padicQPow_sub_eq {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) (x y : ℤ_[p]) :
    ‖padicQPow p u (hu.trans Padic.expRadius_lt_one) x -
      padicQPow p u (hu.trans Padic.expRadius_lt_one) y‖ = ‖x - y‖ * ‖u - 1‖ := by
  set z := Padic.degLog (1 : K) (u - 1)
  have hz : ‖z‖ < Padic.expRadius p := norm_degLog_one_sub_lt hu
  have hznorm : ‖z‖ = ‖u - 1‖ := Padic.norm_degLog_eq (p := p) (by simpa using hu)
  have hyz : ‖algebraMap ℚ_[p] K (y : ℚ_[p]) * z‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (norm_padic_coe_le_one y)).trans_lt hz
  have hxyz : ‖algebraMap ℚ_[p] K ((x - y : ℤ_[p]) : ℚ_[p]) * z‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) (norm_padic_coe_le_one (x - y))).trans_lt hz
  have hdiff : padicQPow p u (hu.trans Padic.expRadius_lt_one) x -
      padicQPow p u (hu.trans Padic.expRadius_lt_one) y =
      Padic.exp (algebraMap ℚ_[p] K (y : ℚ_[p]) * z) *
        (Padic.exp (algebraMap ℚ_[p] K ((x - y : ℤ_[p]) : ℚ_[p]) * z) - 1) := by
    rw [padicQPow_eq_exp_mul_degLog hu x, padicQPow_eq_exp_mul_degLog hu y, mul_sub, mul_one,
      ← Padic.exp_add hyz hxyz]
    congr 2; rw [PadicInt.coe_sub, map_sub]; ring
  rw [hdiff, norm_mul, Padic.norm_exp_eq_one hyz, one_mul, Padic.norm_exp_sub_one_eq hxyz,
    norm_mul, norm_algebraMap', PadicInt.norm_coe, hznorm]

/-- Closed-form Volkenborn integral $\int_{\mathbb{Z}_p} \exp(x z)\, \mathrm{d}x$ inside
`Padic.expRadius p`. -/
theorem volkenbornIntegral_exp_mul_right {z : K} (hz : ‖z‖ < Padic.expRadius p) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z)) =
      @ite K (z = 0) (Classical.propDecidable (z = 0)) 1 (z / (Padic.exp z - 1)) := by
  classical
  by_cases hz0 : z = 0
  · subst hz0; simp only [mul_zero, Padic.exp_zero, ↓reduceIte]
    exact (HasVolkenbornIntegral.const (p := p) (1 : K)).volkenbornIntegral_eq
  · simp only [hz0, ↓reduceIte]
    have h0 : max 1 ‖(0 : K)‖ * ‖z‖ < Padic.expRadius p := by simpa using hz
    have hc1 := contDiffOne_exp_mul_right hz
    have hshift := hc1.volkenbornIntegral_shift_sub
    have hderiv : padicDeriv (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z)) 0 =
        z := by
      simpa only [zero_add, PadicInt.coe_zero, map_zero, zero_mul, Padic.exp_zero, mul_one] using
        Padic.padicDeriv_exp_add (p := p) h0 0
    have hfeq : (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p]) * z)) =
        fun x : ℤ_[p] ↦ Padic.exp z * Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z) := by
      ext x
      have hxz : ‖algebraMap ℚ_[p] K (x : ℚ_[p]) * z‖ < Padic.expRadius p := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg z) (norm_padic_coe_le_one x)).trans_lt hz
      rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one, add_mul, one_mul, add_comm,
        Padic.exp_add hz hxz]
    have hmul : volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.exp z * Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z)) =
        Padic.exp z * volkenbornIntegral
          (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z)) := by
      let T : K →L[ℚ_[p]] K := ContinuousLinearMap.mulLeftRight ℚ_[p] K (Padic.exp z) 1
      simpa [T] using (T.map_volkenbornIntegral hc1.volkenbornIntegrable).symm
    rw [hfeq, hmul, hderiv] at hshift
    have hexp_ne : Padic.exp z - 1 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [Padic.norm_exp_sub_one_eq hz]; exact norm_ne_zero_iff.mpr hz0)
    rw [eq_div_iff hexp_ne]; linear_combination hshift

/-- Exact unit norm $\left\lVert \int_{\mathbb{Z}_p} \exp(x z)\, \mathrm{d}x \right\rVert = 1$. -/
theorem norm_volkenbornIntegral_exp_mul_right {z : K} (hz : ‖z‖ < Padic.expRadius p) :
    ‖volkenbornIntegral (fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * z))‖ = 1 := by
  classical
  rw [volkenbornIntegral_exp_mul_right (p := p) hz]
  split_ifs with hz0
  · exact norm_one
  · rw [norm_div, Padic.norm_exp_sub_one_eq hz, div_self (norm_ne_zero_iff.mpr hz0)]

/-- Exact unit norm $\left\lVert \int_{\mathbb{Z}_p} u^x\, \mathrm{d}x \right\rVert = 1$ for
$\lVert u - 1 \rVert < \mathrm{expRadius}(p)$. -/
theorem norm_volkenbornIntegral_padicQPow {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    ‖volkenbornIntegral (fun x : ℤ_[p] ↦
      padicQPow p u (hu.trans Padic.expRadius_lt_one) x)‖ = 1 := by
  have hfn : (fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x) =
      fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * Padic.degLog (1 : K) (u - 1)) :=
    funext (padicQPow_eq_exp_mul_degLog hu)
  rw [hfn]; exact norm_volkenbornIntegral_exp_mul_right (p := p) (norm_degLog_one_sub_lt hu)

/-- Nonvanishing $\int_{\mathbb{Z}_p} u^x\, \mathrm{d}x \ne 0$ for
$\lVert u - 1 \rVert < \mathrm{expRadius}(p)$. -/
theorem volkenbornIntegral_padicQPow_ne_zero {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_volkenbornIntegral_padicQPow hu]; exact one_ne_zero)

/-- Closed-form Volkenborn integral $\int_{\mathbb{Z}_p} u^x\, \mathrm{d}x$ for
$\lVert u - 1 \rVert < \mathrm{expRadius}(p)$. -/
theorem volkenbornIntegral_padicQPow_eq {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x) =
      @ite K (u = 1) (Classical.propDecidable (u = 1)) 1
        (Padic.degLog (1 : K) (u - 1) / (u - 1)) := by
  classical
  by_cases hu1 : u = 1
  · subst hu1; simp [padicQPow_one_left]
  · simp only [hu1, ↓reduceIte]
    have hz : ‖Padic.degLog (1 : K) (u - 1)‖ < Padic.expRadius p := norm_degLog_one_sub_lt hu
    have hz0 : Padic.degLog (1 : K) (u - 1) ≠ 0 :=
      Padic.degLog_ne_zero (p := p) (sub_ne_zero.mpr hu1) (by simpa using hu)
    have hexp1 : Padic.exp (Padic.degLog (1 : K) (u - 1)) = u := by
      have h := padicQPow_eq_exp_mul_degLog hu 1
      simpa only [padicQPow_one_right, PadicInt.coe_one, map_one, one_mul] using h.symm
    have hfn : (fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x) =
        fun x : ℤ_[p] ↦
          Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * Padic.degLog (1 : K) (u - 1)) :=
      funext (padicQPow_eq_exp_mul_degLog hu)
    rw [hfn, volkenbornIntegral_exp_mul_right hz]; simp [hz0, hexp1]

/-- Exact norm identity $\lVert u^r - 1 \rVert = \lVert r \rVert \lVert u - 1 \rVert$ for
$\lVert u - 1 \rVert < \mathrm{expRadius}(p)$ and $r \in \mathbb{N}$. -/
theorem norm_pow_sub_one_eq_of_norm_sub_one_lt {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) (r : ℕ) :
    ‖u ^ r - 1‖ = ‖(r : K)‖ * ‖u - 1‖ := by
  set z := Padic.degLog (1 : K) (u - 1)
  have hz : ‖z‖ < Padic.expRadius p := norm_degLog_one_sub_lt hu
  have hznorm : ‖z‖ = ‖u - 1‖ := Padic.norm_degLog_eq (p := p) (by simpa using hu)
  have hrz : ‖(r : K) * z‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z)
      (IsUltrametricDist.norm_natCast_le_one K r)).trans_lt hz
  have hexp_r : Padic.exp ((r : K) * z) = u ^ r := by
    simpa only [padicQPow_natCast, PadicInt.coe_natCast, map_natCast] using
      (padicQPow_eq_exp_mul_degLog hu (r : ℤ_[p])).symm
  rw [← hexp_r, Padic.norm_exp_sub_one_eq hrz, norm_mul, hznorm]

/-- Exact norm $\lVert [r]_{\rho, q} \rVert = \lVert r \rVert$ for $r \ge 1$ when
$\lVert \rho - 1 \rVert, \lVert q - 1 \rVert < \mathrm{expRadius}(p)$. -/
theorem norm_rhoQInt_eq {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) {r : ℕ} (hr : 1 ≤ r) :
    ‖QAnalogue.rhoQInt ρ q r‖ = ‖(r : K)‖ := by
  have hρ1 : ‖ρ‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  by_cases hρq : ρ = q
  · subst hρq; rw [QAnalogue.rhoQInt_self, norm_mul, norm_pow, hρ1, one_pow, mul_one]
  · have hρ0 : ρ ≠ 0 := norm_ne_zero_iff.mp (by rw [hρ1]; exact one_ne_zero)
    have hu : ‖q / ρ - 1‖ < Padic.expRadius p := norm_div_sub_one_lt hρ hq
    have hsub0 : q / ρ - 1 ≠ 0 := sub_ne_zero.mpr (by rwa [ne_eq, div_eq_one_iff_eq hρ0, eq_comm])
    have hn : ‖qInt (q / ρ) r‖ = ‖(r : K)‖ := by
      have hnorm := congrArg norm (qInt_mul_sub_one (q / ρ) r)
      rw [norm_mul, norm_pow_sub_one_eq_of_norm_sub_one_lt hu r] at hnorm
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hsub0) hnorm
    rw [QAnalogue.rhoQInt_eq_pow_mul_qInt hρ0 q hr, norm_mul, norm_pow, hρ1, one_pow, one_mul, hn]

/-- Exact prime-power norm $\lVert [p^N]_{\rho, q} \rVert = p^{-N}$. -/
theorem norm_rhoQInt_pow_prime {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    ‖QAnalogue.rhoQInt ρ q (p ^ N)‖ = (p : ℝ) ^ (-(N : ℤ)) := by
  rw [norm_rhoQInt_eq hρ hq (Nat.one_le_pow N p hp.out.pos),
    TauCeti.norm_natCast_eq_norm_padic (p := p), Nat.cast_pow, norm_pow, Padic.norm_p,
    inv_pow, ← zpow_natCast, ← zpow_neg]

theorem rhoQInt_pow_prime_ne_zero {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) : QAnalogue.rhoQInt ρ q (p ^ N) ≠ 0 :=
  norm_ne_zero_iff.mp <| by
    rw [norm_rhoQInt_pow_prime hρ hq N]
    exact (zpow_pos (mod_cast hp.out.pos) _).ne'

/-- Exact difference norm $\lVert \rho^{p^N} - q^{p^N} \rVert = \lVert \rho - q \rVert p^{-N}$. -/
theorem norm_pow_prime_sub_pow_prime {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    ‖ρ ^ (p ^ N) - q ^ (p ^ N)‖ = ‖ρ - q‖ * (p : ℝ) ^ (-(N : ℤ)) := by
  rw [← QAnalogue.sub_mul_rhoQInt, norm_mul, norm_rhoQInt_pow_prime hρ hq N]

/-- Continuous $p$-adic $(\rho, q)$-bracket $[x]_{\rho, q} = \rho^{x - 1} [x]_{q / \rho} \in
C(\mathbb{Z}_p, K)$ extending $n \mapsto [n]_{\rho, q}$. -/
noncomputable def padicRhoQBracket (ρ q : K) (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  (padicQPow p ρ (hρ.trans Padic.expRadius_lt_one)).comp ⟨fun x ↦ x - 1, by fun_prop⟩ *
    padicQBracket p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one)

theorem padicRhoQBracket_apply {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (x : ℤ_[p]) :
    padicRhoQBracket ρ q hρ hq x =
      padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (x - 1) *
        padicQBracket p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x := by
  rw [padicRhoQBracket]; rfl

@[simp, grind =]
theorem padicRhoQBracket_natCast {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    padicRhoQBracket ρ q hρ hq (n : ℤ_[p]) = QAnalogue.rhoQInt ρ q n := by
  have hρ0 : ρ ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  rw [padicRhoQBracket_apply, padicQBracket_natCast]
  cases n with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ_[p]) - 1 = (m : ℤ_[p]) by push_cast; ring, padicQPow_natCast,
      QAnalogue.rhoQInt_eq_pow_mul_qInt hρ0 q (Nat.succ_pos m), Nat.succ_sub_one]

@[simp, grind =]
theorem padicRhoQBracket_zero {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : padicRhoQBracket ρ q hρ hq 0 = 0 := by
  simpa using padicRhoQBracket_natCast hρ hq 0

@[simp, grind =]
theorem padicRhoQBracket_one_right {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : padicRhoQBracket ρ q hρ hq 1 = 1 := by
  simpa using padicRhoQBracket_natCast hρ hq 1

/-- Telescoping law $(\rho - q) [x]_{\rho, q} = \rho^x - q^x$ for all $x \in \mathbb{Z}_p$. -/
theorem sub_mul_padicRhoQBracket {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (x : ℤ_[p]) :
    (ρ - q) * padicRhoQBracket ρ q hρ hq x =
      padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) x -
        padicQPow p q (hq.trans Padic.expRadius_lt_one) x :=
  congrFun (PadicInt.denseRange_natCast.equalizer
    (continuous_const.mul (padicRhoQBracket ρ q hρ hq).continuous)
    ((padicQPow p ρ (hρ.trans Padic.expRadius_lt_one)).continuous.sub
      (padicQPow p q (hq.trans Padic.expRadius_lt_one)).continuous)
    (funext fun n ↦ by
      dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
      rw [padicRhoQBracket_natCast, padicQPow_natCast, padicQPow_natCast,
        QAnalogue.sub_mul_rhoQInt])) x

/-- Symmetry $[x]_{\rho, q} = [x]_{q, \rho}$ for all $x \in \mathbb{Z}_p$. -/
theorem padicRhoQBracket_comm {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (x : ℤ_[p]) :
    padicRhoQBracket ρ q hρ hq x = padicRhoQBracket q ρ hq hρ x :=
  congrFun (PadicInt.denseRange_natCast.equalizer (padicRhoQBracket ρ q hρ hq).continuous
    (padicRhoQBracket q ρ hq hρ).continuous (funext fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [padicRhoQBracket_natCast, padicRhoQBracket_natCast, QAnalogue.rhoQInt_comm])) x

/-- Strict $C^1$ regularity of $x \mapsto [x]_{\rho, q}$ on $\mathbb{Z}_p$. -/
theorem contDiffOne_padicRhoQBracket {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) :
    ContDiffOne (fun x : ℤ_[p] ↦ padicRhoQBracket ρ q hρ hq x) := by
  have h1 : ContDiffOne (fun x : ℤ_[p] ↦
      padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (x - 1)) := by
    simpa only [sub_eq_add_neg] using (contDiffOne_padicQPow hρ).comp_add_right (-1)
  have hu : ‖q / ρ - 1‖ < Padic.expRadius p := norm_div_sub_one_lt hρ hq
  have h2 : ContDiffOne (fun x : ℤ_[p] ↦
      padicQBracket p (q / ρ) (hu.trans Padic.expRadius_lt_one) x) := by
    by_cases hu1 : q / ρ = 1
    · have hfn : (fun x : ℤ_[p] ↦ padicQBracket p (q / ρ) (hu.trans Padic.expRadius_lt_one) x) =
          fun x : ℤ_[p] ↦ (x : ℚ_[p]) • (1 : K) := funext fun x ↦ by
        rw [show padicQBracket p (q / ρ) (hu.trans Padic.expRadius_lt_one) x =
            padicQBracket p (1 : K) (by simp) x by simp [hu1],
          padicQBracket_one_left, TauCeti.padicIntAlgebraMap_apply, Algebra.smul_def, mul_one]
      rw [hfn]; exact ContDiffOne.coord_smul (p := p) (1 : K)
    · have h1u : 1 - q / ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
      have hfn : (fun x : ℤ_[p] ↦ padicQBracket p (q / ρ) (hu.trans Padic.expRadius_lt_one) x) =
          fun x : ℤ_[p] ↦ (1 - q / ρ)⁻¹ *
            (1 - padicQPow p (q / ρ) (hu.trans Padic.expRadius_lt_one) x) := funext fun x ↦
        (eq_inv_mul_iff_mul_eq₀ h1u).mpr
          (one_sub_mul_padicQBracket (p := p) (q / ρ) (hu.trans Padic.expRadius_lt_one) x)
      rw [hfn]
      exact (ContDiffOne.const (1 - q / ρ)⁻¹).mul
        ((ContDiffOne.const 1).sub (contDiffOne_padicQPow hu))
  exact h1.mul h2

end PadicExpBridge

/-! ### 2. The $p$-adic $(\rho, q)$-distribution and $(\rho, q)$-Volkenborn integral -/

section RhoQDistribution

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma norm_pow_sub_one_lt_expRadius {u : K}
    (hu : ‖u - 1‖ < Padic.expRadius p) (n : ℕ) : ‖u ^ n - 1‖ < Padic.expRadius p := by
  simpa only [zpow_natCast] using
    (norm_zpow_sub_one_le (hu.trans Padic.expRadius_lt_one) n).trans_lt hu

private noncomputable def rhoQCosetMass (p : ℕ) (ρ q : K) (N : ℕ) (a : ZMod (p ^ N)) : K :=
  (ρ ^ (p ^ N) / QAnalogue.rhoQInt ρ q (p ^ N)) * (q / ρ) ^ a.val

private lemma rhoQCosetMass_compat {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) (a : ZMod (p ^ N)) :
    rhoQCosetMass p ρ q N a =
      ∑ j ∈ Finset.range p,
        rhoQCosetMass p ρ q (N + 1) ((a.val + p ^ N * j : ℕ) : ZMod (p ^ (N + 1))) := by
  have hρ0 : ρ ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  have hden0 : QAnalogue.rhoQInt ρ q (p ^ N) ≠ 0 := rhoQInt_pow_prime_ne_zero hρ hq N
  have hρpN : ‖ρ ^ (p ^ N) - 1‖ < Padic.expRadius p := norm_pow_sub_one_lt_expRadius hρ (p ^ N)
  have hqpN : ‖q ^ (p ^ N) - 1‖ < Padic.expRadius p := norm_pow_sub_one_lt_expRadius hq (p ^ N)
  have hp_ne : QAnalogue.rhoQInt (ρ ^ (p ^ N)) (q ^ (p ^ N)) p ≠ 0 := by
    simpa [pow_one] using rhoQInt_pow_prime_ne_zero (p := p) hρpN hqpN 1
  have halt : ∀ j ∈ Finset.range p,
      ((a.val + p ^ N * j : ℕ) : ZMod (p ^ (N + 1))).val = a.val + p ^ N * j := fun j hj ↦ by
    have ha : a.val < p ^ N := ZMod.val_lt a
    have hjlt : j < p := Finset.mem_range.mp hj
    exact ZMod.val_natCast_of_lt <| by
      calc a.val + p ^ N * j < p ^ N + p ^ N * j := by omega
        _ = p ^ N * (j + 1) := by ring
        _ ≤ p ^ N * p := Nat.mul_le_mul_left _ hjlt
        _ = p ^ (N + 1) := (pow_succ p N).symm
  simp only [rhoQCosetMass]
  rw [Finset.sum_congr rfl fun j hj ↦ by
    rw [halt j hj, pow_add (q / ρ), pow_mul (q / ρ), mul_left_comm]]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    show ∑ j ∈ Finset.range p, ((q / ρ) ^ (p ^ N)) ^ j =
        qInt (q ^ (p ^ N) / ρ ^ (p ^ N)) p by
      simp [qInt_def, div_pow]]
  have hmul_int : QAnalogue.rhoQInt ρ q (p ^ (N + 1)) =
      QAnalogue.rhoQInt ρ q (p ^ N) * QAnalogue.rhoQInt (ρ ^ (p ^ N)) (q ^ (p ^ N)) p := by
    rw [pow_succ, QAnalogue.rhoQInt_mul]
  have hpow_mul : ρ ^ (p ^ (N + 1)) = ρ ^ (p ^ N) * (ρ ^ (p ^ N)) ^ (p - 1) := by
    rw [← pow_mul, ← pow_add, show p ^ N + p ^ N * (p - 1) = p ^ N * (1 + (p - 1)) by ring,
      Nat.add_sub_cancel' hp.out.one_le, pow_succ]
  have hqint :=
    QAnalogue.rhoQInt_eq_pow_mul_qInt (pow_ne_zero (p ^ N) hρ0) (q ^ (p ^ N)) hp.out.pos
  rw [hqint] at hp_ne
  rw [hmul_int, hpow_mul, hqint]
  field_simp [hden0, (mul_ne_zero_iff.mp hp_ne).1, (mul_ne_zero_iff.mp hp_ne).2]

/-- The $p$-adic $(\rho, q)$-distribution $\mu_{\rho, q} : \mathrm{LC}(\mathbb{Z}_p, K) \to K$. -/
noncomputable def rhoQDistribution (ρ q : K) (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : Distribution p K K :=
  Distribution.ofCosetFamily (rhoQCosetMass p ρ q) (rhoQCosetMass_compat hρ hq)

@[simp]
theorem natCosetMass_rhoQDistribution {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a N : ℕ) :
    natCosetMass (rhoQDistribution (p := _) ρ q hρ hq) a N =
      (ρ ^ (p ^ N) / QAnalogue.rhoQInt ρ q (p ^ N)) * (q / ρ) ^ (a % p ^ N) := by
  rw [rhoQDistribution, natCosetMass_ofCosetFamily, rhoQCosetMass, ZMod.val_natCast]

theorem natCosetMass_rhoQDistribution_of_lt {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) {a N : ℕ} (ha : a < p ^ N) :
    natCosetMass (rhoQDistribution (p := _) ρ q hρ hq) a N =
      (ρ ^ (p ^ N) / QAnalogue.rhoQInt ρ q (p ^ N)) * (q / ρ) ^ a := by
  rw [natCosetMass_rhoQDistribution, Nat.mod_eq_of_lt ha]

theorem cosetMass_rhoQDistribution {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) (N : ℕ) :
    cosetMass (rhoQDistribution (p := _) ρ q hρ hq) a N =
      (ρ ^ (p ^ N) / QAnalogue.rhoQInt ρ q (p ^ N)) * (q / ρ) ^ (a.appr N) := by
  rw [rhoQDistribution, cosetMass_ofCosetFamily, rhoQCosetMass, val_toZModPow_eq_appr]

theorem norm_cosetMass_rhoQDistribution {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) (N : ℕ) :
    ‖cosetMass (rhoQDistribution (p := _) ρ q hρ hq) a N‖ = (p : ℝ) ^ N := by
  have hρ1 : ‖ρ‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  have hq1 : ‖q‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (hq.trans Padic.expRadius_lt_one)
  rw [cosetMass_rhoQDistribution, norm_mul, norm_div, norm_pow, hρ1, one_pow,
    norm_pow, norm_div, hq1, hρ1, div_one, one_pow, mul_one, norm_rhoQInt_pow_prime hρ hq N,
    one_div, zpow_neg, zpow_natCast, inv_inv]

/-- Every $(\rho, q)$-distribution $\mu_{\rho, q}$ is unbounded (`¬ IsBoundedDistribution`). -/
theorem not_isBoundedDistribution_rhoQDistribution {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) :
    ¬ IsBoundedDistribution (rhoQDistribution (p := _) ρ q hρ hq) := by
  rw [isBoundedDistribution_iff]
  rintro ⟨M, -, hM⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  have hle := hM 0 N
  rw [Nat.cast_zero, norm_cosetMass_rhoQDistribution] at hle
  exact hN.not_ge hle

end RhoQDistribution

section RhoQVolkenbornDefs

section Defs

variable (p : ℕ) [Fact p.Prime] {K E : Type*} [NormedField K] [NormedAddCommGroup E]
  [NormedSpace K E]

/-- Level-$N$ $(\rho, q)$-Volkenborn partial sum. -/
noncomputable def rhoQVolkenbornSum (ρ q : K) (f : ℤ_[p] → E) (N : ℕ) : E :=
  (ρ ^ (p ^ N) / QAnalogue.rhoQInt ρ q (p ^ N)) •
    ∑ x ∈ Finset.range (p ^ N), ((q / ρ) ^ x) • f (x : ℤ_[p])

/-- Generalized $(\rho, q)$-Volkenborn block sum at scale $d p^N$. -/
noncomputable def rhoQVolkenbornBlockSum (ρ q : K) (d : ℕ) (f : ℤ_[p] → E) (N : ℕ) : E :=
  (ρ ^ (d * p ^ N) / QAnalogue.rhoQInt ρ q (d * p ^ N)) •
    ∑ x ∈ Finset.range (d * p ^ N), ((q / ρ) ^ x) • f (x : ℤ_[p])

/-- Predicate that `f` has $(\rho, q)$-Volkenborn integral `I`. -/
def HasRhoQVolkenbornIntegral (ρ q : K) (f : ℤ_[p] → E) (I : E) : Prop :=
  Tendsto (rhoQVolkenbornSum p ρ q f) atTop (𝓝 I)

/-- Predicate that `f` is $(\rho, q)$-Volkenborn integrable. -/
def RhoQVolkenbornIntegrable (ρ q : K) (f : ℤ_[p] → E) : Prop :=
  ∃ I : E, HasRhoQVolkenbornIntegral p ρ q f I

/-- The $(\rho, q)$-Volkenborn integral $\int_{\mathbb{Z}_p} f(x)\, \mathrm{d}\mu_{\rho, q}(x)$. -/
noncomputable def rhoQVolkenbornIntegral (ρ q : K) (f : ℤ_[p] → E) : E :=
  limUnder atTop (rhoQVolkenbornSum p ρ q f)

end Defs

variable {p : ℕ} [Fact p.Prime] {K E : Type*} [NormedField K] [NormedAddCommGroup E]
  [NormedSpace K E]

theorem rhoQVolkenbornSum_def (ρ q : K) (f : ℤ_[p] → E) (N : ℕ) :
    rhoQVolkenbornSum p ρ q f N =
      (ρ ^ (p ^ N) / QAnalogue.rhoQInt ρ q (p ^ N)) •
        ∑ x ∈ Finset.range (p ^ N), ((q / ρ) ^ x) • f (x : ℤ_[p]) := by
  rw [rhoQVolkenbornSum]

theorem rhoQVolkenbornBlockSum_def (ρ q : K) (d : ℕ) (f : ℤ_[p] → E) (N : ℕ) :
    rhoQVolkenbornBlockSum p ρ q d f N =
      (ρ ^ (d * p ^ N) / QAnalogue.rhoQInt ρ q (d * p ^ N)) •
        ∑ x ∈ Finset.range (d * p ^ N), ((q / ρ) ^ x) • f (x : ℤ_[p]) := by
  rw [rhoQVolkenbornBlockSum]

@[simp, grind =]
theorem rhoQVolkenbornSum_zero (ρ q : K) (f : ℤ_[p] → E) :
    rhoQVolkenbornSum p ρ q f 0 = ρ • f 0 := by simp [rhoQVolkenbornSum_def]

@[simp]
theorem rhoQVolkenbornSum_add (ρ q : K) (f g : ℤ_[p] → E) (N : ℕ) :
    rhoQVolkenbornSum p ρ q (fun x ↦ f x + g x) N =
      rhoQVolkenbornSum p ρ q f N + rhoQVolkenbornSum p ρ q g N := by
  simp [rhoQVolkenbornSum_def, smul_add, Finset.sum_add_distrib]

@[simp]
theorem rhoQVolkenbornSum_smul (ρ q c : K) (f : ℤ_[p] → E) (N : ℕ) :
    rhoQVolkenbornSum p ρ q (fun x ↦ c • f x) N = c • rhoQVolkenbornSum p ρ q f N := by
  simp only [rhoQVolkenbornSum_def, Finset.smul_sum, smul_comm c]

theorem rhoQVolkenbornSum_congr {ρ q : K} {f g : ℤ_[p] → E}
    (h : ∀ n : ℕ, f (n : ℤ_[p]) = g (n : ℤ_[p])) (N : ℕ) :
    rhoQVolkenbornSum p ρ q f N = rhoQVolkenbornSum p ρ q g N :=
  congrArg _ (Finset.sum_congr rfl fun n _ ↦ congrArg _ (h n))

theorem rhoQVolkenbornBlockSum_one (ρ q : K) (f : ℤ_[p] → E) (N : ℕ) :
    rhoQVolkenbornBlockSum p ρ q 1 f N = rhoQVolkenbornSum p ρ q f N := by
  simp [rhoQVolkenbornBlockSum_def, rhoQVolkenbornSum_def]

@[simp, grind =]
theorem hasRhoQVolkenbornIntegral_iff (ρ q : K) (f : ℤ_[p] → E) (I : E) :
    HasRhoQVolkenbornIntegral p ρ q f I ↔ Tendsto (rhoQVolkenbornSum p ρ q f) atTop (𝓝 I) := by
  rw [HasRhoQVolkenbornIntegral]

@[grind =]
theorem rhoQVolkenbornIntegrable_iff (ρ q : K) (f : ℤ_[p] → E) :
    RhoQVolkenbornIntegrable p ρ q f ↔ ∃ I : E, HasRhoQVolkenbornIntegral p ρ q f I := by
  rw [RhoQVolkenbornIntegrable]

theorem rhoQVolkenbornIntegral_def (ρ q : K) (f : ℤ_[p] → E) :
    rhoQVolkenbornIntegral p ρ q f = limUnder atTop (rhoQVolkenbornSum p ρ q f) := by
  rw [rhoQVolkenbornIntegral]

variable {ρ q : K} {f g : ℤ_[p] → E} {I I₁ I₂ : E}

theorem HasRhoQVolkenbornIntegral.unique (h₁ : HasRhoQVolkenbornIntegral p ρ q f I₁)
    (h₂ : HasRhoQVolkenbornIntegral p ρ q f I₂) : I₁ = I₂ :=
  tendsto_nhds_unique ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp h₁)
    ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp h₂)

theorem HasRhoQVolkenbornIntegral.rhoQVolkenbornIntegrable
    (h : HasRhoQVolkenbornIntegral p ρ q f I) : RhoQVolkenbornIntegrable p ρ q f :=
  (rhoQVolkenbornIntegrable_iff _ _ _).mpr ⟨I, h⟩

theorem HasRhoQVolkenbornIntegral.rhoQVolkenbornIntegral_eq
    (h : HasRhoQVolkenbornIntegral p ρ q f I) : rhoQVolkenbornIntegral p ρ q f = I := by
  rw [rhoQVolkenbornIntegral_def]
  exact ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp h).limUnder_eq

theorem RhoQVolkenbornIntegrable.hasRhoQVolkenbornIntegral
    (h : RhoQVolkenbornIntegrable p ρ q f) :
    HasRhoQVolkenbornIntegral p ρ q f (rhoQVolkenbornIntegral p ρ q f) := by
  obtain ⟨_, hI⟩ := (rhoQVolkenbornIntegrable_iff _ _ _).mp h
  rwa [hI.rhoQVolkenbornIntegral_eq]

theorem HasRhoQVolkenbornIntegral.congr (h : HasRhoQVolkenbornIntegral p ρ q f I)
    (hfg : ∀ x, f x = g x) : HasRhoQVolkenbornIntegral p ρ q g I :=
  (hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr <|
    Tendsto.congr (fun N ↦ rhoQVolkenbornSum_congr (fun n ↦ hfg n) N)
      ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp h)

theorem HasRhoQVolkenbornIntegral.add (hf : HasRhoQVolkenbornIntegral p ρ q f I₁)
    (hg : HasRhoQVolkenbornIntegral p ρ q g I₂) :
    HasRhoQVolkenbornIntegral p ρ q (fun x ↦ f x + g x) (I₁ + I₂) :=
  (hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr <|
    Tendsto.congr (fun N ↦ (rhoQVolkenbornSum_add ρ q f g N).symm)
      (Tendsto.add ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp hf)
        ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp hg))

theorem HasRhoQVolkenbornIntegral.smul (c : K) (hf : HasRhoQVolkenbornIntegral p ρ q f I) :
    HasRhoQVolkenbornIntegral p ρ q (fun x ↦ c • f x) (c • I) :=
  (hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr <|
    Tendsto.congr (fun N ↦ (rhoQVolkenbornSum_smul ρ q c f N).symm)
      (Tendsto.const_smul ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp hf) c)

theorem RhoQVolkenbornIntegrable.add (hf : RhoQVolkenbornIntegrable p ρ q f)
    (hg : RhoQVolkenbornIntegrable p ρ q g) : RhoQVolkenbornIntegrable p ρ q (fun x ↦ f x + g x) :=
  (hf.hasRhoQVolkenbornIntegral.add hg.hasRhoQVolkenbornIntegral).rhoQVolkenbornIntegrable

theorem RhoQVolkenbornIntegrable.smul (c : K) (hf : RhoQVolkenbornIntegrable p ρ q f) :
    RhoQVolkenbornIntegrable p ρ q (fun x ↦ c • f x) :=
  (hf.hasRhoQVolkenbornIntegral.smul c).rhoQVolkenbornIntegrable

theorem rhoQVolkenbornIntegral_add (hf : RhoQVolkenbornIntegrable p ρ q f)
    (hg : RhoQVolkenbornIntegrable p ρ q g) :
    rhoQVolkenbornIntegral p ρ q (fun x ↦ f x + g x) =
      rhoQVolkenbornIntegral p ρ q f + rhoQVolkenbornIntegral p ρ q g :=
  (hf.hasRhoQVolkenbornIntegral.add hg.hasRhoQVolkenbornIntegral).rhoQVolkenbornIntegral_eq

theorem rhoQVolkenbornIntegral_smul (c : K) (hf : RhoQVolkenbornIntegrable p ρ q f) :
    rhoQVolkenbornIntegral p ρ q (fun x ↦ c • f x) = c • rhoQVolkenbornIntegral p ρ q f :=
  (hf.hasRhoQVolkenbornIntegral.smul c).rhoQVolkenbornIntegral_eq

end RhoQVolkenbornDefs

end PadicInt

section RhoQVolkenbornCLM

variable {p : ℕ} [Fact p.Prime] {K E F : Type*} [NormedField K] [NormedAddCommGroup E]
  [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] {ρ q : K} {f : ℤ_[p] → E}

theorem ContinuousLinearMap.map_rhoQVolkenbornIntegral (T : E →L[K] F)
    (hf : PadicInt.RhoQVolkenbornIntegrable p ρ q f) :
    T (PadicInt.rhoQVolkenbornIntegral p ρ q f) =
      PadicInt.rhoQVolkenbornIntegral p ρ q (fun x ↦ T (f x)) := by
  have hlim : PadicInt.HasRhoQVolkenbornIntegral p ρ q (fun x ↦ T (f x))
      (T (PadicInt.rhoQVolkenbornIntegral p ρ q f)) :=
    (PadicInt.hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr <|
      Tendsto.congr (fun N ↦ by
        dsimp only [Function.comp_apply]
        simp only [PadicInt.rhoQVolkenbornSum_def, map_smul, map_sum])
        ((T.continuous.tendsto _).comp
          ((PadicInt.hasRhoQVolkenbornIntegral_iff _ _ _ _).mp hf.hasRhoQVolkenbornIntegral))
  exact hlim.rhoQVolkenbornIntegral_eq.symm

end RhoQVolkenbornCLM

namespace PadicInt

/-! ### 3. Algebraic ratio reduction, scaling, and norm bounds -/

section RhoQVolkenbornLaws

variable {p : ℕ} [hp : Fact p.Prime] {K E : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [NormedAddCommGroup E] [NormedSpace K E]

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M Q : ℕ) :
    ∑ k ∈ Finset.range (M * Q), g k =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range Q, g (r + M * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * Q) r]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_quotient_le_of_offDiag {f : ℤ_[p] → K} (hf : ContDiffOne f) {C : ℝ}
    (hC0 : 0 ≤ C) (h : ∀ x y : ℤ_[p], x ≠ y → ‖hf.quotient (x, y)‖ ≤ C) :
    ‖hf.quotient‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC0).mpr fun ⟨x, y⟩ ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    have : (𝓝[≠] x).NeBot := nhdsWithin_compl_singleton_neBot x
    have hconv : Tendsto (fun z : ℤ_[p] ↦ ‖hf.quotient (z, x)‖) (𝓝[≠] x)
        (𝓝 ‖hf.quotient (x, x)‖) :=
      ((hf.quotient.continuous.tendsto (x, x)).comp
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds)).norm
    exact le_of_tendsto hconv (eventually_mem_nhdsWithin.mono fun z hz ↦ h z x hz)
  · exact h x y hxy

@[simp]
theorem rhoQVolkenbornIntegral_const {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (c : E) :
    rhoQVolkenbornIntegral p ρ q (fun _ : ℤ_[p] ↦ c) = ρ • c := by
  refine HasRhoQVolkenbornIntegral.rhoQVolkenbornIntegral_eq <|
    (hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr <| tendsto_const_nhds.congr fun N ↦ ?_
  have hρ0 : ρ ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  have hpN : 1 ≤ p ^ N := Nat.one_le_pow N p hp.out.pos
  have hden0 : QAnalogue.rhoQInt ρ q (p ^ N) ≠ 0 := rhoQInt_pow_prime_ne_zero hρ hq N
  have hqint := QAnalogue.rhoQInt_eq_pow_mul_qInt hρ0 q hpN
  have hpow : ρ ^ (p ^ N) = ρ ^ (p ^ N - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hpN]
  rw [rhoQVolkenbornSum_def, ← Finset.sum_smul, smul_smul]
  congr 1
  rw [show ∑ x ∈ Finset.range (p ^ N), (q / ρ) ^ x = qInt (q / ρ) (p ^ N) from rfl,
    div_mul_eq_mul_div,
    show ρ ^ (p ^ N) * qInt (q / ρ) (p ^ N) =
        (ρ ^ (p ^ N - 1) * qInt (q / ρ) (p ^ N)) * ρ by rw [hpow]; ring,
    ← hqint, mul_div_cancel_left₀ _ hden0]

@[simp]
theorem rhoQVolkenbornIntegral_locallyConstant {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (ψ : LocallyConstant ℤ_[p] K) :
    rhoQVolkenbornIntegral p ρ q (ψ : ℤ_[p] → K) = rhoQDistribution (p := _) ρ q hρ hq ψ := by
  obtain ⟨N₀, hN₀⟩ := PaperLib.LocallyConstant.exists_level_toZModPow_eq ψ
  refine HasRhoQVolkenbornIntegral.rhoQVolkenbornIntegral_eq <|
    (hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hψN : ∀ x y : ℤ_[p], toZModPow N x = toZModPow N y → ψ x = ψ y := fun x y hxy ↦ hN₀ x y <| by
    rw [← cast_toZModPow N₀ N hN, hxy, cast_toZModPow N₀ N hN]
  rw [rhoQDistribution, Distribution.ofCosetFamily_eq_sum (rhoQCosetMass p ρ q)
      (rhoQCosetMass_compat hρ hq) hψN, rhoQVolkenbornSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [rhoQCosetMass, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr), smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
theorem rhoQVolkenbornIntegral_one_one (f : ℤ_[p] → E) :
    rhoQVolkenbornIntegral p (1 : K) (1 : K) f =
      @volkenbornIntegral p _ E _ (NormedSpace.restrictScalars ℚ_[p] K E) f := by
  let _ : NormedSpace ℚ_[p] E := NormedSpace.restrictScalars ℚ_[p] K E
  let _ : IsScalarTower ℚ_[p] K E := IsScalarTower.restrictScalars ℚ_[p] K E
  rw [rhoQVolkenbornIntegral_def, volkenbornIntegral_def]
  congr 1; funext N
  rw [rhoQVolkenbornSum_def, volkenbornSum_def, one_pow, div_one, QAnalogue.rhoQInt_one_left,
    qInt_one_left, one_div, Nat.cast_pow,
    ← algebraMap_smul K ((p : ℚ_[p]) ^ N)⁻¹]
  simp

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma contDiffOne_smul_fun [NormedSpace ℚ_[p] E] [IsScalarTower ℚ_[p] K E]
    {g : ℤ_[p] → K} (hg : ContDiffOne g) {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    ContDiffOne (fun x : ℤ_[p] ↦ g x • f x) := by
  refine contDiffOne_iff.mpr ⟨⟨fun z ↦ hg.quotient z • f z.1 + g z.2 • hf.quotient z,
    (hg.quotient.continuous.smul (hf.continuous.comp continuous_fst)).add
      ((hg.continuous.comp continuous_snd).smul hf.quotient.continuous)⟩, fun x y hxy ↦ ?_⟩
  dsimp only [ContinuousMap.coe_mk]
  have h1 : g x • f x - g y • f y = (g x - g y) • f x + g y • (f x - f y) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
  have hcomm : ∀ (c : ℚ_[p]) (a : K) (v : E), c • (a • v) = a • (c • v) := fun c a v ↦ by
    rw [← smul_assoc, Algebra.smul_def, mul_comm, mul_smul, algebraMap_smul]
  rw [h1, smul_add, ← smul_assoc, hcomm, ← hg.quotient_of_ne hxy, ← hf.quotient_of_ne hxy]

section ContDiffOneIntegrable

variable [NormedSpace ℚ_[p] E] [IsScalarTower ℚ_[p] K E]

private lemma rhoQVolkenbornBlockSum_eq_volkenborn {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) {d : ℕ} (hd : 1 ≤ d) (f : ℤ_[p] → E) (N : ℕ) :
    rhoQVolkenbornBlockSum p ρ q d f N =
      (ρ * (((d * p ^ N : ℕ) : ℚ_[p])⁻¹ •
          ∑ x ∈ Finset.range (d * p ^ N),
            padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one)
              (x : ℤ_[p]))⁻¹) •
        (((d * p ^ N : ℕ) : ℚ_[p])⁻¹ •
          ∑ x ∈ Finset.range (d * p ^ N),
            padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one)
              (x : ℤ_[p]) • f (x : ℤ_[p])) := by
  have hρ0 : ρ ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  have hdN_pos : 1 ≤ d * p ^ N := Nat.mul_pos hd (pow_pos hp.out.pos N)
  have hdN_ne : ((d * p ^ N : ℕ) : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    exact Nat.cast_ne_zero.mpr (by omega)
  have hqint := QAnalogue.rhoQInt_eq_pow_mul_qInt hρ0 q hdN_pos
  have hden_ne : QAnalogue.rhoQInt ρ q (d * p ^ N) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_rhoQInt_eq hρ hq hdN_pos, TauCeti.norm_natCast_eq_norm_padic (p := p)]
    exact norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hq_ne : qInt (q / ρ) (d * p ^ N) ≠ 0 := by
    rw [hqint] at hden_ne; exact (mul_ne_zero_iff.mp hden_ne).2
  have hpow : ρ ^ (d * p ^ N) = ρ ^ (d * p ^ N - 1) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel hdN_pos]
  have hsum_q : ∑ x ∈ Finset.range (d * p ^ N),
      padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) (x : ℤ_[p]) =
      qInt (q / ρ) (d * p ^ N) := by simp_rw [padicQPow_natCast]; rfl
  rw [rhoQVolkenbornBlockSum_def]
  nth_rw 2 [← algebraMap_smul K (((d * p ^ N : ℕ) : ℚ_[p])⁻¹)]
  rw [smul_smul]
  congr 1
  · simp only [Algebra.smul_def, map_inv₀, map_natCast, hsum_q]
    rw [hqint, hpow, mul_div_mul_left _ _ (pow_ne_zero _ hρ0)]
    field_simp [hdN_ne, hq_ne]
  · simp_rw [padicQPow_natCast]

variable [IsUltrametricDist E] [CompleteSpace E]

theorem ContDiffOne.tendsto_rhoQVolkenbornBlockSum
    {f : ℤ_[p] → E} (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (rhoQVolkenbornBlockSum p ρ q d f) atTop
      (𝓝 ((ρ * (volkenbornIntegral (fun x : ℤ_[p] ↦
        padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x))⁻¹) •
        volkenbornIntegral (fun x : ℤ_[p] ↦
          padicQPow p (q / ρ)
            ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x • f x))) := by
  have hu := norm_div_sub_one_lt hρ hq
  have hcq := contDiffOne_padicQPow hu
  have hprod : ContDiffOne (fun x : ℤ_[p] ↦
      padicQPow p (q / ρ) (hu.trans Padic.expRadius_lt_one) x • f x) :=
    contDiffOne_smul_fun hcq hf
  have hnum := hprod.tendsto_volkenbornSum_mul (by omega : 0 < d)
  have hden := hcq.tendsto_volkenbornSum_mul (by omega : 0 < d)
  have hcoeff :=
    (tendsto_const_nhds (x := ρ)).mul (hden.inv₀ (volkenbornIntegral_padicQPow_ne_zero hu))
  exact (hcoeff.smul hnum).congr fun N ↦ (rhoQVolkenbornBlockSum_eq_volkenborn hρ hq hd f N).symm

/-- **Existence and ratio formula**: every $f \in C^1(\mathbb{Z}_p, E)$ is
$(\rho, q)$-Volkenborn integrable. -/
theorem ContDiffOne.hasRhoQVolkenbornIntegral
    {f : ℤ_[p] → E} (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) :
    HasRhoQVolkenbornIntegral p ρ q f
      ((ρ * (volkenbornIntegral (fun x : ℤ_[p] ↦
        padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x))⁻¹) •
        volkenbornIntegral (fun x : ℤ_[p] ↦
          padicQPow p (q / ρ)
            ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x • f x)) :=
  (hasRhoQVolkenbornIntegral_iff _ _ _ _).mpr <|
    (ContDiffOne.tendsto_rhoQVolkenbornBlockSum hf hρ hq le_rfl).congr fun N ↦
      rhoQVolkenbornBlockSum_one ρ q f N

theorem ContDiffOne.rhoQVolkenbornIntegrable
    {f : ℤ_[p] → E} (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : RhoQVolkenbornIntegrable p ρ q f :=
  (ContDiffOne.hasRhoQVolkenbornIntegral hf hρ hq).rhoQVolkenbornIntegrable

theorem ContDiffOne.rhoQVolkenbornIntegral_eq
    {f : ℤ_[p] → E} (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) :
    rhoQVolkenbornIntegral p ρ q f =
      (ρ * (volkenbornIntegral (fun x : ℤ_[p] ↦
        padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x))⁻¹) •
        volkenbornIntegral (fun x : ℤ_[p] ↦
          padicQPow p (q / ρ) ((norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one) x • f x) :=
  (ContDiffOne.hasRhoQVolkenbornIntegral hf hρ hq).rhoQVolkenbornIntegral_eq

theorem ContDiffOne.tendsto_rhoQVolkenbornBlockSum_integral
    {f : ℤ_[p] → E} (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (rhoQVolkenbornBlockSum p ρ q d f) atTop (𝓝 (rhoQVolkenbornIntegral p ρ q f)) := by
  rw [ContDiffOne.rhoQVolkenbornIntegral_eq hf hρ hq]
  exact ContDiffOne.tendsto_rhoQVolkenbornBlockSum hf hρ hq hd

/-- Coset ball scaling identity for $f \in C^1(\mathbb{Z}_p, E)$ and $0 \le a < p^n$. -/
theorem ContDiffOne.rhoQVolkenbornIntegral_ballCharFn
    {f : ℤ_[p] → E} (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) {a n : ℕ} (ha : a < p ^ n) :
    rhoQVolkenbornIntegral p ρ q (fun x ↦ ballCharFn p K (a : ℤ_[p]) n x • f x) =
      ((QAnalogue.rhoQInt ρ q (p ^ n))⁻¹ * (q / ρ) ^ a) •
        rhoQVolkenbornIntegral p (ρ ^ (p ^ n)) (q ^ (p ^ n))
          (fun x : ℤ_[p] ↦ f ((a : ℤ_[p]) + (p ^ n : ℕ) * x)) := by
  have hρn : ‖ρ ^ (p ^ n) - 1‖ < Padic.expRadius p := norm_pow_sub_one_lt_expRadius hρ (p ^ n)
  have hqn : ‖q ^ (p ^ n) - 1‖ < Padic.expRadius p := norm_pow_sub_one_lt_expRadius hq (p ^ n)
  have hfc : ContDiffOne (fun x : ℤ_[p] ↦ ballCharFn p K (a : ℤ_[p]) n x • f x) :=
    contDiffOne_smul_fun
      (ContDiffOne.of_isLocallyConstant (ballCharFn p K (a : ℤ_[p]) n).isLocallyConstant) hf
  have hfn : ContDiffOne (fun x : ℤ_[p] ↦ f ((a : ℤ_[p]) + (p ^ n : ℕ) * x)) := by
    simpa only [Nat.cast_pow] using hf.comp_affine (a : ℤ_[p]) ((p : ℤ_[p]) ^ n)
  have hsubseq := ((hasRhoQVolkenbornIntegral_iff _ _ _ _).mp
    (ContDiffOne.rhoQVolkenbornIntegrable hfc hρ hq).hasRhoQVolkenbornIntegral).comp
      (tendsto_add_atTop_nat n)
  have hlim_rhs := (hasRhoQVolkenbornIntegral_iff _ _ _ _).mp <|
    ((ContDiffOne.rhoQVolkenbornIntegrable hfn hρn hqn).hasRhoQVolkenbornIntegral).smul
      ((QAnalogue.rhoQInt ρ q (p ^ n))⁻¹ * (q / ρ) ^ a)
  refine tendsto_nhds_unique hsubseq (hlim_rhs.congr fun m ↦ Eq.symm ?_)
  dsimp only [Function.comp_apply]
  rw [rhoQVolkenbornSum_smul, rhoQVolkenbornSum_def, rhoQVolkenbornSum_def, smul_smul]
  have hp_pow : p ^ (m + n) = p ^ m * p ^ n := pow_add p m n
  have h_mod : ∀ y : ℕ,
      ballCharFn p K (a : ℤ_[p]) n (y : ℤ_[p]) = if y % p ^ n = a then 1 else 0 := fun y ↦ by
    rw [ballCharFn_apply, map_natCast, map_natCast]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [← h, ZMod.natCast_mod]⟩ rfl rfl
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt ha] at hval
  have hsum_split : ∑ y ∈ Finset.range (p ^ (m + n)),
      ((q / ρ) ^ y) • (ballCharFn p K (a : ℤ_[p]) n (y : ℤ_[p]) • f (y : ℤ_[p])) =
      ((q / ρ) ^ a) • ∑ x ∈ Finset.range (p ^ m),
        ((q ^ (p ^ n) / ρ ^ (p ^ n)) ^ x) • f ((a : ℤ_[p]) + (p ^ n : ℕ) * (x : ℤ_[p])) := by
    rw [show Finset.range (p ^ (m + n)) = Finset.range (p ^ n * p ^ m) by rw [hp_pow, mul_comm],
      sum_range_mul_split, Finset.sum_eq_single a]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [h_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ite_eq_left rfl, one_smul,
        pow_add, pow_mul, div_pow q ρ (p ^ n), smul_smul, Nat.cast_add, Nat.cast_mul]
    · intro r hr hne
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [h_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr),
        ite_eq_right hne, zero_smul, smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr ha) hnot
  rw [hsum_split, smul_smul]
  congr 1
  rw [show p ^ (m + n) = p ^ n * p ^ m by rw [hp_pow, mul_comm], QAnalogue.rhoQInt_mul, pow_mul]
  field_simp [rhoQInt_pow_prime_ne_zero hρ hq n, rhoQInt_pow_prime_ne_zero hρn hqn m]

end ContDiffOneIntegrable

private lemma norm_mul_padicQPow_quotient_le {f : ℤ_[p] → K} (hf : ContDiffOne f) {u : K}
    (hu : ‖u - 1‖ < Padic.expRadius p) {L C : ℝ} (hL0 : 0 ≤ L)
    (hf_bd : ∀ x : ℤ_[p], ‖f x‖ ≤ C) (hLip : ∀ x y : ℤ_[p], ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ‖(contDiffOne_padicQPow hu |>.mul hf).quotient‖ ≤ max L (‖u - 1‖ * C) := by
  let h := fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x * f x
  let hc := (contDiffOne_padicQPow hu).mul hf
  refine norm_quotient_le_of_offDiag hc (le_max_of_le_left hL0) fun x y hxy ↦ ?_
  rw [hc.quotient_of_ne hxy, Algebra.smul_def, map_inv₀, norm_mul, norm_inv, norm_algebraMap',
    PadicInt.norm_coe]
  have hsplit : h x - h y =
      padicQPow p u (hu.trans Padic.expRadius_lt_one) x * (f x - f y) +
        (padicQPow p u (hu.trans Padic.expRadius_lt_one) x -
          padicQPow p u (hu.trans Padic.expRadius_lt_one) y) * f y := by dsimp only [h]; ring
  have ht1 : ‖padicQPow p u (hu.trans Padic.expRadius_lt_one) x * (f x - f y)‖ ≤
      ‖x - y‖ * max L (‖u - 1‖ * C) := by
    rw [norm_mul, norm_padicQPow_eq_one (hu.trans Padic.expRadius_lt_one), one_mul, mul_comm]
    exact (hLip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have ht2 : ‖(padicQPow p u (hu.trans Padic.expRadius_lt_one) x -
      padicQPow p u (hu.trans Padic.expRadius_lt_one) y) * f y‖ ≤
      ‖x - y‖ * max L (‖u - 1‖ * C) := by
    rw [norm_mul, norm_padicQPow_sub_eq hu x y, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (hf_bd y) (norm_nonneg _)).trans (le_max_right _ _))
      (norm_nonneg _)
  change ‖((x - y : ℤ_[p]) : ℚ_[p])‖⁻¹ * ‖h x - h y‖ ≤ _
  rw [hsplit]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).mpr
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht1 ht2))

/-- Global norm bound `‖rhoQVolkenbornIntegral p ρ q f‖ ≤ p * ‖ContDiffOne.toPadicLipschitz hf‖`.
-/
theorem ContDiffOne.norm_rhoQVolkenbornIntegral_le {f : ℤ_[p] → K} (hf : ContDiffOne f)
    {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p) (hq : ‖q - 1‖ < Padic.expRadius p) :
    ‖rhoQVolkenbornIntegral p ρ q f‖ ≤ (p : ℝ) * ‖ContDiffOne.toPadicLipschitz hf‖ := by
  have hu := norm_div_sub_one_lt hρ hq
  have hh := (contDiffOne_padicQPow hu).mul hf
  rw [ContDiffOne.rhoQVolkenbornIntegral_eq hf hρ hq, smul_eq_mul, norm_mul, norm_mul,
    norm_eq_one_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one), one_mul, norm_inv,
    norm_volkenbornIntegral_padicQPow hu, inv_one, one_mul]
  have h1 : 1 ≤ (p : ℝ) := mod_cast hp.out.one_le
  have h0 : ‖padicQPow p (q / ρ) (hu.trans Padic.expRadius_lt_one) 0 * f 0‖ ≤
      (p : ℝ) * ‖ContDiffOne.toPadicLipschitz hf‖ := by
    rw [padicQPow_zero, one_mul]
    exact ((ContDiffOne.toPadicLipschitz hf).norm_coe_le_norm 0).trans
      (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hq_bd := norm_mul_padicQPow_quotient_le hf hu (norm_nonneg _)
    (fun x ↦ (ContDiffOne.toPadicLipschitz hf).norm_coe_le_norm x)
    (fun x y ↦ (ContDiffOne.toPadicLipschitz hf).norm_sub_le_norm_mul x y)
  have hmax : max ‖ContDiffOne.toPadicLipschitz hf‖
        (‖q / ρ - 1‖ * ‖ContDiffOne.toPadicLipschitz hf‖) =
      ‖ContDiffOne.toPadicLipschitz hf‖ :=
    max_eq_left (mul_le_of_le_one_left (norm_nonneg _) (hu.trans Padic.expRadius_lt_one).le)
  rw [hmax] at hq_bd
  exact hh.norm_volkenbornIntegral_le.trans
    (max_le h0 (mul_le_mul_of_nonneg_left hq_bd (by positivity)))

/-- Sharp coset-rescaled norm bound for `n ≥ 1`:
`‖rhoQVolkenbornIntegral p (ρ ^ (p ^ n)) (q ^ (p ^ n)) (fun x ↦ f (a + p ^ n * x))‖ ≤
‖ContDiffOne.toPadicLipschitz hf‖`. -/
theorem ContDiffOne.norm_rhoQVolkenbornIntegral_comp_add_pow_le {f : ℤ_[p] → K}
    (hf : ContDiffOne f) {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    ‖rhoQVolkenbornIntegral p (ρ ^ (p ^ n)) (q ^ (p ^ n))
      (fun x : ℤ_[p] ↦ f (a + (p ^ n : ℕ) * x))‖ ≤ ‖ContDiffOne.toPadicLipschitz hf‖ := by
  have hρn : ‖ρ ^ (p ^ n) - 1‖ < Padic.expRadius p := norm_pow_sub_one_lt_expRadius hρ (p ^ n)
  have hqn : ‖q ^ (p ^ n) - 1‖ < Padic.expRadius p := norm_pow_sub_one_lt_expRadius hq (p ^ n)
  have hun : ‖q ^ (p ^ n) / ρ ^ (p ^ n) - 1‖ < Padic.expRadius p := norm_div_sub_one_lt hρn hqn
  let g : ℤ_[p] → K := fun x ↦ f (a + (p ^ n : ℕ) * x)
  have hg_c1 : ContDiffOne g := by
    dsimp only [g]; simpa only [Nat.cast_pow] using hf.comp_affine a ((p : ℤ_[p]) ^ n)
  have hh_c1 := (contDiffOne_padicQPow hun).mul hg_c1
  rw [ContDiffOne.rhoQVolkenbornIntegral_eq hg_c1 hρn hqn, smul_eq_mul, norm_mul, norm_mul,
    norm_eq_one_of_norm_sub_one_lt_one (hρn.trans Padic.expRadius_lt_one), one_mul, norm_inv,
    norm_volkenbornIntegral_padicQPow hun, inv_one, one_mul]
  have hh0 : ‖padicQPow p (q ^ (p ^ n) / ρ ^ (p ^ n)) (hun.trans Padic.expRadius_lt_one) 0 * g 0‖ ≤
      ‖ContDiffOne.toPadicLipschitz hf‖ := by
    rw [padicQPow_zero, one_mul]; exact (ContDiffOne.toPadicLipschitz hf).norm_coe_le_norm _
  have hp_le : (p : ℝ) ^ (-(n : ℤ)) ≤ (p : ℝ)⁻¹ :=
    zpow_neg_one (p : ℝ) ▸ zpow_le_zpow_right₀ (mod_cast hp.out.one_lt.le) (by omega)
  have hq_bd := norm_mul_padicQPow_quotient_le hg_c1 hun
    (L := (p : ℝ)⁻¹ * ‖ContDiffOne.toPadicLipschitz hf‖)
    (mul_nonneg (inv_nonneg.mpr (by positivity))
      (norm_nonneg (ContDiffOne.toPadicLipschitz hf)))
    (fun x ↦ (ContDiffOne.toPadicLipschitz hf).norm_coe_le_norm _) fun x y ↦ by
      have hgdiff := (ContDiffOne.toPadicLipschitz hf).norm_sub_le_norm_mul
        (a + (p ^ n : ℕ) * x) (a + (p ^ n : ℕ) * y)
      rw [show (a + (p ^ n : ℕ) * x) - (a + (p ^ n : ℕ) * y) = ((p : ℤ_[p]) ^ n) * (x - y) by
        push_cast; ring, norm_mul, PadicInt.norm_p_pow] at hgdiff
      exact hgdiff.trans <| calc
        ‖ContDiffOne.toPadicLipschitz hf‖ * ((p : ℝ) ^ (-(n : ℤ)) * ‖x - y‖)
          ≤ ‖ContDiffOne.toPadicLipschitz hf‖ * ((p : ℝ)⁻¹ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (norm_nonneg (x - y)))
              (norm_nonneg (ContDiffOne.toPadicLipschitz hf))
        _ = (p : ℝ)⁻¹ * ‖ContDiffOne.toPadicLipschitz hf‖ * ‖x - y‖ := by ring
  have hun_le : ‖q ^ (p ^ n) / ρ ^ (p ^ n) - 1‖ ≤ (p : ℝ)⁻¹ := by
    have hu_base : ‖q / ρ - 1‖ < 1 := (norm_div_sub_one_lt hρ hq).trans Padic.expRadius_lt_one
    rw [← div_pow, norm_pow_sub_one_eq_of_norm_sub_one_lt (norm_div_sub_one_lt hρ hq) (p ^ n),
      TauCeti.norm_natCast_eq_norm_padic (p := p), Nat.cast_pow, norm_pow, Padic.norm_p,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) hu_base.le).trans hp_le
  have hmax : max ((p : ℝ)⁻¹ * ‖ContDiffOne.toPadicLipschitz hf‖)
      (‖q ^ (p ^ n) / ρ ^ (p ^ n) - 1‖ * ‖ContDiffOne.toPadicLipschitz hf‖) ≤
      (p : ℝ)⁻¹ * ‖ContDiffOne.toPadicLipschitz hf‖ :=
    max_le le_rfl (mul_le_mul_of_nonneg_right hun_le (norm_nonneg _))
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hΦ_le : (p : ℝ) * ‖hh_c1.quotient‖ ≤ ‖ContDiffOne.toPadicLipschitz hf‖ :=
    (mul_le_mul_of_nonneg_left (hq_bd.trans hmax) (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul])
  exact hh_c1.norm_volkenbornIntegral_le.trans (max_le hh0 hΦ_le)

end RhoQVolkenbornLaws

/-! ### 4. Carlitz $(\rho, q)$-Bernoulli numbers $\beta_{0:a}(\rho, q)$ and Mahler recurrence -/

section CarlitzAndMahler

section RatioDefs

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- Normalized ratio $L(v) = \int_{\mathbb{Z}_p} v^x\, \mathrm{d}x$. -/
noncomputable def padicExpAvgRatio (v : K) : K :=
  @ite K (v = 1) (Classical.propDecidable (v = 1)) 1 (Padic.degLog (1 : K) (v - 1) / (v - 1))

theorem padicExpAvgRatio_def (v : K) :
    padicExpAvgRatio v =
      @ite K (v = 1) (Classical.propDecidable (v = 1)) 1
        (Padic.degLog (1 : K) (v - 1) / (v - 1)) := by
  rw [padicExpAvgRatio]

@[simp, grind =]
theorem padicExpAvgRatio_one : padicExpAvgRatio (1 : K) = 1 := by
  classical
  simp [padicExpAvgRatio_def]

theorem padicExpAvgRatio_of_ne_one {v : K} (hv : v ≠ 1) :
    padicExpAvgRatio v = Padic.degLog (1 : K) (v - 1) / (v - 1) := by
  classical
  simp [padicExpAvgRatio_def, hv]

end RatioDefs

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

theorem volkenbornIntegral_padicQPow_eq_padicExpAvgRatio {u : K}
    (hu : ‖u - 1‖ < Padic.expRadius p) :
    volkenbornIntegral (fun x : ℤ_[p] ↦ padicQPow p u (hu.trans Padic.expRadius_lt_one) x) =
      padicExpAvgRatio u :=
  volkenbornIntegral_padicQPow_eq hu

theorem norm_padicExpAvgRatio_eq_one {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    ‖padicExpAvgRatio u‖ = 1 := by
  rw [← volkenbornIntegral_padicQPow_eq_padicExpAvgRatio (p := p) hu]
  exact norm_volkenbornIntegral_padicQPow hu

/-- Carlitz $(\rho, q)$-Bernoulli number
$\beta_{0:a}(\rho, q) = \int_{\mathbb{Z}_p} \rho^{a x}\, \mathrm{d}\mu_{\rho, q}(x)$. -/
noncomputable def rhoQBernoulliZero (ρ q : K) (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (_hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) : K :=
  rhoQVolkenbornIntegral p ρ q
    (fun x : ℤ_[p] ↦ padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a * x))

omit [IsUltrametricDist K] in
theorem rhoQBernoulliZero_def (ρ q : K) (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) :
    rhoQBernoulliZero ρ q hρ hq a = rhoQVolkenbornIntegral p ρ q
      (fun x : ℤ_[p] ↦ padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a * x)) := by
  rw [rhoQBernoulliZero]

private lemma norm_padicQPow_sub_one_mul_sub_one_lt {ρ q : K}
    (hρ : ‖ρ - 1‖ < Padic.expRadius p) (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) :
    ‖padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q - 1‖ < Padic.expRadius p := by
  have hzρ : ‖Padic.degLog (1 : K) (ρ - 1)‖ < Padic.expRadius p := norm_degLog_one_sub_lt hρ
  have hzq : ‖Padic.degLog (1 : K) (q - 1)‖ < Padic.expRadius p := norm_degLog_one_sub_lt hq
  have ha1 : ‖algebraMap ℚ_[p] K ((a - 1 : ℤ_[p]) : ℚ_[p]) * Padic.degLog (1 : K) (ρ - 1)‖ <
      Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padic_coe_le_one _)).trans_lt hzρ
  have hcomb : ‖algebraMap ℚ_[p] K ((a - 1 : ℤ_[p]) : ℚ_[p]) * Padic.degLog (1 : K) (ρ - 1) +
      Padic.degLog (1 : K) (q - 1)‖ < Padic.expRadius p :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha1 hzq)
  have hq_exp : q = Padic.exp (Padic.degLog (1 : K) (q - 1)) := by
    simpa only [padicQPow_one_right, PadicInt.coe_one, map_one, one_mul] using
      padicQPow_eq_exp_mul_degLog hq 1
  rw [padicQPow_eq_exp_mul_degLog hρ (a - 1), hq_exp, ← Padic.exp_add ha1 hzq,
    Padic.norm_exp_sub_one_eq hcomb]
  exact hcomb

private lemma degLog_inv_eq_neg {u : K} (hu : ‖u - 1‖ < Padic.expRadius p) :
    Padic.degLog (1 : K) (u⁻¹ - 1) = -Padic.degLog (1 : K) (u - 1) := by
  have hu0 : u ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hu.trans Padic.expRadius_lt_one)
  have hu' : ‖u⁻¹ - 1‖ < Padic.expRadius p := by
    rwa [norm_inv_sub_one_eq (hu.trans Padic.expRadius_lt_one)]
  have h1 := norm_degLog_one_sub_lt hu
  have h2 := norm_degLog_one_sub_lt hu'
  have hsum : ‖Padic.degLog (1 : K) (u⁻¹ - 1) + Padic.degLog (1 : K) (u - 1)‖ < Padic.expRadius p :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h1)
  have hexp_u : Padic.exp (Padic.degLog (1 : K) (u - 1)) = u := by
    simpa only [padicQPow_one_right, PadicInt.coe_one, map_one, one_mul] using
      (padicQPow_eq_exp_mul_degLog hu 1).symm
  have hexp_u' : Padic.exp (Padic.degLog (1 : K) (u⁻¹ - 1)) = u⁻¹ := by
    simpa only [padicQPow_one_right, PadicInt.coe_one, map_one, one_mul] using
      (padicQPow_eq_exp_mul_degLog hu' 1).symm
  have hprod : Padic.exp (Padic.degLog (1 : K) (u⁻¹ - 1) + Padic.degLog (1 : K) (u - 1)) = 1 := by
    rw [Padic.exp_add h2 h1, hexp_u', hexp_u, inv_mul_cancel₀ hu0]
  have h0 : ‖Padic.degLog (1 : K) (u⁻¹ - 1) + Padic.degLog (1 : K) (u - 1)‖ = 0 := by
    rw [← Padic.norm_exp_sub_one_eq hsum, hprod, sub_self, norm_zero]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h0)

/-- Closed-form ratio formula $\beta_{0:a}(\rho, q) = \rho \, L(\rho^{a-1} q) / L(q / \rho)$. -/
theorem rhoQBernoulliZero_eq {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) :
    rhoQBernoulliZero ρ q hρ hq a =
      ρ * (padicExpAvgRatio (padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q) /
        padicExpAvgRatio (q / ρ)) := by
  have hu := norm_div_sub_one_lt hρ hq
  have hua := norm_padicQPow_sub_one_mul_sub_one_lt hρ hq a
  let u_a := padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q
  have hc_a : ContDiffOne (fun x : ℤ_[p] ↦
      padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a * x)) := by
    have hz : ‖algebraMap ℚ_[p] K (a : ℚ_[p]) * Padic.degLog (1 : K) (ρ - 1)‖ <
        Padic.expRadius p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padic_coe_le_one a)).trans_lt
        (norm_degLog_one_sub_lt hρ)
    have heq : (fun x : ℤ_[p] ↦ padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a * x)) =
        fun x : ℤ_[p] ↦ Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) *
          (algebraMap ℚ_[p] K (a : ℚ_[p]) * Padic.degLog (1 : K) (ρ - 1))) := funext fun x ↦ by
      rw [padicQPow_eq_exp_mul_degLog hρ (a * x), PadicInt.coe_mul, map_mul,
        mul_comm (algebraMap ℚ_[p] K (a : ℚ_[p])), mul_assoc]
    exact heq ▸ contDiffOne_exp_mul_right hz
  have hprod : (fun x : ℤ_[p] ↦
      padicQPow p (q / ρ) (hu.trans Padic.expRadius_lt_one) x *
        padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a * x)) =
      fun x : ℤ_[p] ↦ padicQPow p u_a (hua.trans Padic.expRadius_lt_one) x := by
    refine PadicInt.denseRange_natCast.equalizer
      ((padicQPow p (q / ρ) _).continuous.mul hc_a.continuous)
      (padicQPow p u_a _).continuous (funext fun n ↦ ?_)
    dsimp only [Function.comp_apply, u_a]
    have hpow_a : padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a * (n : ℤ_[p])) =
        (padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) a) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, padicQPow_add, ih, pow_succ]
    have hρ0 : ρ ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
    have ha_sub : padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) =
        padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) a * ρ⁻¹ := by
      rw [show a - 1 = a + -1 from sub_eq_add_neg a 1, padicQPow_add, padicQPow_neg,
        padicQPow_one_right]
    rw [padicQPow_natCast, padicQPow_natCast, hpow_a, ← mul_pow,
      show (q / ρ) * padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) a =
        padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q by
      rw [ha_sub]; field_simp [hρ0]]
  rw [rhoQBernoulliZero_def, ContDiffOne.rhoQVolkenbornIntegral_eq hc_a hρ hq, smul_eq_mul]
  simp_rw [smul_eq_mul]
  rw [hprod, volkenbornIntegral_padicQPow_eq_padicExpAvgRatio hua,
    volkenbornIntegral_padicQPow_eq_padicExpAvgRatio hu]
  ring

@[simp]
theorem rhoQBernoulliZero_zero {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) : rhoQBernoulliZero ρ q hρ hq 0 = ρ := by
  have hne : padicExpAvgRatio (q / ρ) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [norm_padicExpAvgRatio_eq_one (p := p) (norm_div_sub_one_lt hρ hq)]; exact one_ne_zero
  rw [rhoQBernoulliZero_eq, zero_sub, padicQPow_neg, padicQPow_one_right, inv_mul_eq_div,
    div_self hne, mul_one]

/-- Explicit logarithm formula when $\rho \ne q$ and $u_a = \rho^{a-1} q \ne 1$. -/
theorem rhoQBernoulliZero_eq_div {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (hρq : ρ ≠ q) {a : ℤ_[p]}
    (hua : padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q ≠ 1) :
    rhoQBernoulliZero ρ q hρ hq a =
      ((ρ - q) / (padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q - 1)) *
        (Padic.degLog (1 : K) (padicQPow p ρ (hρ.trans Padic.expRadius_lt_one) (a - 1) * q - 1) /
          Padic.degLog (1 : K) (ρ / q - 1)) := by
  have hρ0 : ρ ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one)
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one (hq.trans Padic.expRadius_lt_one)
  have hu := norm_div_sub_one_lt hρ hq
  have hu1 : q / ρ ≠ 1 := fun h ↦ hρq (div_eq_one_iff_eq hρ0 |>.mp h).symm
  have hq1 : ρ / q ≠ 1 := fun h ↦ hρq ((div_eq_one_iff_eq hq0).mp h)
  have hinv_u : (q / ρ)⁻¹ = ρ / q := inv_div q ρ
  have hdeg_neg : Padic.degLog (1 : K) (q / ρ - 1) = -Padic.degLog (1 : K) (ρ / q - 1) := by
    rw [← neg_eq_iff_eq_neg, ← hinv_u, degLog_inv_eq_neg hu]
  have hdeg_ne : Padic.degLog (1 : K) (ρ / q - 1) ≠ 0 :=
    Padic.degLog_ne_zero (sub_ne_zero.mpr hq1) (by simpa using norm_div_sub_one_lt hq hρ)
  rw [rhoQBernoulliZero_eq, padicExpAvgRatio_of_ne_one hua,
    padicExpAvgRatio_of_ne_one hu1, hdeg_neg]
  field_simp [hρ0, hq0, sub_ne_zero.mpr hρq, sub_ne_zero.mpr hua, hdeg_ne]
  ring

theorem norm_rhoQBernoulliZero_eq_one {ρ q : K} (hρ : ‖ρ - 1‖ < Padic.expRadius p)
    (hq : ‖q - 1‖ < Padic.expRadius p) (a : ℤ_[p]) :
    ‖rhoQBernoulliZero ρ q hρ hq a‖ = 1 := by
  rw [rhoQBernoulliZero_eq, norm_mul, norm_div,
    norm_eq_one_of_norm_sub_one_lt_one (hρ.trans Padic.expRadius_lt_one),
    norm_padicExpAvgRatio_eq_one (p := p) (norm_padicQPow_sub_one_mul_sub_one_lt hρ hq a),
    norm_padicExpAvgRatio_eq_one (p := p) (norm_div_sub_one_lt hρ hq), div_one, one_mul]

/-- Pointwise derivative at $0$ of the $(k+1)$-th Mahler function:
`HasPadicDerivAt (fun x ↦ (mahler (k + 1) x : ℚ_[p])) ((-1) ^ k / (k + 1)) 0`. -/
theorem hasPadicDerivAt_mahler_zero (k : ℕ) :
    HasPadicDerivAt (fun x : ℤ_[p] ↦ ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]))
      ((-1 : ℚ_[p]) ^ k / (k + 1 : ℚ_[p])) 0 := by
  have hk_ne : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hcont : Tendsto (fun x : ℤ_[p] ↦
      ((k + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler k (x - 1) : ℤ_[p]) : ℚ_[p])) (𝓝[≠] 0)
      (𝓝 (((k + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler k (-1 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Tendsto.const_mul _ ?_)
    have hc : Continuous (fun x : ℤ_[p] ↦ ((mahler k (x - 1) : ℤ_[p]) : ℚ_[p])) :=
      PadicInt.isEmbedding_coe_ringHom.continuous.comp
        ((mahler k).continuous.comp (continuous_id.sub continuous_const))
    simpa only [zero_sub] using hc.continuousAt (x := (0 : ℤ_[p])).tendsto
  rw [mahler_neg_one, show ((k + 1 : ℕ) : ℚ_[p])⁻¹ * ((((-1 : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p])) =
      (-1 : ℚ_[p]) ^ k / (k + 1 : ℚ_[p]) by push_cast; ring] at hcont
  rw [hasPadicDerivAt_iff]
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hx_coe : (x : ℚ_[p]) ≠ 0 := by simpa using hx
  have hmul : ((k + 1 : ℕ) : ℚ_[p]) * ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) =
      (x : ℚ_[p]) * ((mahler k (x - 1) : ℤ_[p]) : ℚ_[p]) := by
    have h := congrArg (Coe.ringHom (p := p)) (mul_mahler_succ k x)
    simp only [map_mul, map_natCast] at h
    change ((k + 1 : ℕ) : ℚ_[p]) * ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) =
      (x : ℚ_[p]) * ((mahler k (x - 1) : ℤ_[p]) : ℚ_[p]) at h
    exact h
  have hm0 : ((mahler (k + 1) (0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0 := by rw [mahler_apply]; simp
  have h_sub : ((x - 0 : ℤ_[p]) : ℚ_[p])⁻¹ •
      (((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) - ((mahler (k + 1) 0 : ℤ_[p]) : ℚ_[p])) =
      ((k + 1 : ℕ) : ℚ_[p])⁻¹ * ((mahler k (x - 1) : ℤ_[p]) : ℚ_[p]) := by
    rw [smul_eq_mul, sub_zero, hm0, sub_zero,
      show ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) =
        ((k + 1 : ℕ) : ℚ_[p])⁻¹ * ((x : ℚ_[p]) * ((mahler k (x - 1) : ℤ_[p]) : ℚ_[p])) from
      (eq_inv_mul_iff_mul_eq₀ hk_ne).mpr hmul]
    field_simp [hx_coe, hk_ne]
  exact h_sub.symm

/-- Exact recurrence for $b_m = \int_{\mathbb{Z}_p} \binom{y}{m} u^y\, \mathrm{d}y$:
$(u - 1) b_{m + 1} + u b_m = (-1)^m / (m + 1)$ for all $m \in \mathbb{N}$. -/
theorem volkenbornIntegral_mahler_padicQPow_recurrence {u : K}
    (hu : ‖u - 1‖ < Padic.expRadius p) (m : ℕ) :
    (u - 1) * volkenbornIntegral (fun y : ℤ_[p] ↦
        algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p]) *
          padicQPow p u (hu.trans Padic.expRadius_lt_one) y) +
      u * volkenbornIntegral (fun y : ℤ_[p] ↦
        algebraMap ℚ_[p] K ((mahler m y : ℤ_[p]) : ℚ_[p]) *
          padicQPow p u (hu.trans Padic.expRadius_lt_one) y) =
      (-1 : K) ^ m / ((m + 1 : ℕ) : K) := by
  have hm_c1 : ContDiffOne (fun y : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p])) := by
    simpa only [Algebra.smul_def, mul_one] using
      ContDiffOne.mahler_smul_one (p := p) (A := K) (m + 1)
  have hprod : ContDiffOne (fun y : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p]) *
        padicQPow p u (hu.trans Padic.expRadius_lt_one) y) :=
    hm_c1.mul (contDiffOne_padicQPow hu)
  have hshift := hprod.volkenbornIntegral_shift_sub
  have hderiv_m : HasPadicDerivAt
      (fun y : ℤ_[p] ↦ algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p]))
      ((-1 : K) ^ m / ((m + 1 : ℕ) : K)) 0 := by
    have hq := hasPadicDerivAt_mahler_zero (p := p) m
    rw [hasPadicDerivAt_iff] at hq ⊢
    have hmap := (continuous_algebraMap ℚ_[p] K).continuousAt.tendsto.comp hq
    change Tendsto (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] K (((x - 0 : ℤ_[p]) : ℚ_[p])⁻¹ •
      (((mahler (m + 1) x : ℤ_[p]) : ℚ_[p]) - ((mahler (m + 1) 0 : ℤ_[p]) : ℚ_[p]))))
      (𝓝[≠] 0) (𝓝 (algebraMap ℚ_[p] K ((-1 : ℚ_[p]) ^ m / (m + 1 : ℚ_[p])))) at hmap
    simp only [smul_eq_mul, map_mul, map_sub, map_div₀, map_pow, map_neg, map_one,
      map_add, map_natCast] at hmap
    simpa only [smul_eq_mul, Algebra.smul_def, Nat.cast_add, Nat.cast_one] using hmap
  have hderiv_prod := (hderiv_m.mul ((contDiffOne_padicQPow hu).hasPadicDerivAt 0)).padicDeriv
  change padicDeriv (fun y : ℤ_[p] ↦
    algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p]) *
      padicQPow p u (hu.trans Padic.expRadius_lt_one) y) 0 = _ at hderiv_prod
  have hm0 : algebraMap ℚ_[p] K ((mahler (m + 1) (0 : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0 := by
    rw [mahler_apply]; simp
  rw [hm0, padicQPow_zero, mul_one, zero_mul, add_zero] at hderiv_prod
  rw [hderiv_prod] at hshift
  have hadd_fn : (fun y : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((mahler (m + 1) (y + 1) : ℤ_[p]) : ℚ_[p]) *
        padicQPow p u (hu.trans Padic.expRadius_lt_one) (y + 1)) =
      fun y : ℤ_[p] ↦
        u * (algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p]) *
          padicQPow p u (hu.trans Padic.expRadius_lt_one) y) +
        u * (algebraMap ℚ_[p] K ((mahler m y : ℤ_[p]) : ℚ_[p]) *
          padicQPow p u (hu.trans Padic.expRadius_lt_one) y) := funext fun y ↦ by
    have hpas : mahler (m + 1) (y + 1) = mahler (m + 1) y + mahler m y := by
      rw [mahler_apply, mahler_apply, mahler_apply, Ring.choose_succ_succ, add_comm]
    rw [hpas, PadicInt.coe_add, map_add, padicQPow_add, padicQPow_one_right]; ring
  have hm0_c1 : ContDiffOne (fun y : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((mahler m y : ℤ_[p]) : ℚ_[p])) := by
    simpa only [Algebra.smul_def, mul_one] using ContDiffOne.mahler_smul_one (p := p) (A := K) m
  have hprod0 : ContDiffOne (fun y : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((mahler m y : ℤ_[p]) : ℚ_[p]) *
        padicQPow p u (hu.trans Padic.expRadius_lt_one) y) :=
    hm0_c1.mul (contDiffOne_padicQPow hu)
  let T : K →L[ℚ_[p]] K := ContinuousLinearMap.mulLeftRight ℚ_[p] K u 1
  let g₁ : ℤ_[p] → K := fun y ↦
    u * (algebraMap ℚ_[p] K ((mahler (m + 1) y : ℤ_[p]) : ℚ_[p]) *
      padicQPow p u (hu.trans Padic.expRadius_lt_one) y)
  let g₀ : ℤ_[p] → K := fun y ↦
    u * (algebraMap ℚ_[p] K ((mahler m y : ℤ_[p]) : ℚ_[p]) *
      padicQPow p u (hu.trans Padic.expRadius_lt_one) y)
  have hg₁_int : VolkenbornIntegrable g₁ :=
    (hprod.volkenbornIntegrable.map T).congr fun _ ↦ by simp [T, g₁]
  have hg₀_int : VolkenbornIntegrable g₀ :=
    (hprod0.volkenbornIntegrable.map T).congr fun _ ↦ by simp [T, g₀]
  have h1 := (T.map_volkenbornIntegral hprod.volkenbornIntegrable).symm
  have h2 := (T.map_volkenbornIntegral hprod0.volkenbornIntegrable).symm
  simp only [T, ContinuousLinearMap.mulLeftRight_apply, mul_one] at h1 h2
  rw [hadd_fn, volkenbornIntegral_add hg₁_int hg₀_int, h1, h2] at hshift
  linear_combination hshift

end CarlitzAndMahler

/-! ### 5. Nontrivial $3$-adic witnesses on $\mathbb{Q}_3$ and $\mathbb{C}_3$ -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_four_sub_one_lt_expRadius_three {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[3] K] : ‖(4 : K) - 1‖ < Padic.expRadius 3 := by
  rw [show (4 : K) - 1 = (3 : ℕ) by norm_num, TauCeti.norm_natCast_eq_norm_padic (p := 3),
    Padic.norm_p]
  exact Padic.inv_lt_expRadius (by decide)

private lemma norm_seven_sub_one_lt_expRadius_three {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[3] K] : ‖(7 : K) - 1‖ < Padic.expRadius 3 := by
  have h7 : (7 : K) - 1 = algebraMap ℚ_[3] K (((3 : ℕ) : ℚ_[3]) * ((2 : ℤ) : ℚ_[3])) := by
    rw [← map_ofNat (algebraMap ℚ_[3] K) 7, ← map_one (algebraMap ℚ_[3] K), ← map_sub]
    congr 1
    norm_num
  rw [h7, norm_algebraMap', norm_mul, Padic.norm_p]
  have h2 : ‖((2 : ℤ) : ℚ_[3])‖ = 1 :=
    PadicInt.isUnit_iff.mp (PadicInt.isUnit_two (by decide))
  rw [h2, mul_one]
  exact Padic.inv_lt_expRadius (by decide)

/-- Positive nontrivial witness on `ℚ_[3]` with `ρ = 4` and `q = 7`:
`mu_{4, 7}` is unbounded (`‖cosetMass μ 0 N‖ = 3 ^ N`), `I_{4, 7}(1) = 4`, and
`β_{0:1}(4, 7) = (-1/2) * (degLog 1 6 / degLog 1 (-3/7))` with norm `1`. -/
theorem rhoQVolkenborn_witness_padic_three :
    ∃ (h4 : ‖(4 : ℚ_[3]) - 1‖ < Padic.expRadius 3)
      (h7 : ‖(7 : ℚ_[3]) - 1‖ < Padic.expRadius 3),
      rhoQDistribution (p := 3) (4 : ℚ_[3]) 7 h4 h7 ≠ 0 ∧
        ¬ IsBoundedDistribution (rhoQDistribution (p := 3) (4 : ℚ_[3]) 7 h4 h7) ∧
        rhoQVolkenbornIntegral 3 (4 : ℚ_[3]) 7 (fun _ ↦ (1 : ℚ_[3])) = 4 ∧
        rhoQBernoulliZero (p := 3) (4 : ℚ_[3]) 7 h4 h7 0 = 4 ∧
        ‖rhoQBernoulliZero (p := 3) (4 : ℚ_[3]) 7 h4 h7 1‖ = 1 := by
  refine ⟨norm_four_sub_one_lt_expRadius_three, norm_seven_sub_one_lt_expRadius_three,
    fun h ↦ ?_, not_isBoundedDistribution_rhoQDistribution _ _,
    by rw [rhoQVolkenbornIntegral_const norm_four_sub_one_lt_expRadius_three
      norm_seven_sub_one_lt_expRadius_three]; simp,
    rhoQBernoulliZero_zero _ _, norm_rhoQBernoulliZero_eq_one _ _ 1⟩
  have h0 := congrArg (fun μ ↦ cosetMass μ (0 : ℤ_[3]) 0) h
  rw [cosetMass_rhoQDistribution] at h0
  simp at h0

/-- Positive nontrivial witness on `ℂ_[3]` with `ρ = 4` and `q = 7`. -/
theorem rhoQVolkenborn_witness_padicComplex_three :
    ∃ (h4 : ‖(4 : ℂ_[3]) - 1‖ < Padic.expRadius 3)
      (h7 : ‖(7 : ℂ_[3]) - 1‖ < Padic.expRadius 3),
      rhoQDistribution (p := 3) (4 : ℂ_[3]) 7 h4 h7 ≠ 0 ∧
        ¬ IsBoundedDistribution (rhoQDistribution (p := 3) (4 : ℂ_[3]) 7 h4 h7) ∧
        rhoQBernoulliZero (p := 3) (4 : ℂ_[3]) 7 h4 h7 0 = 4 ∧
        ‖rhoQBernoulliZero (p := 3) (4 : ℂ_[3]) 7 h4 h7 1‖ = 1 := by
  refine ⟨norm_four_sub_one_lt_expRadius_three, norm_seven_sub_one_lt_expRadius_three,
    fun h ↦ ?_, not_isBoundedDistribution_rhoQDistribution _ _,
    rhoQBernoulliZero_zero _ _, norm_rhoQBernoulliZero_eq_one _ _ 1⟩
  have h0 := congrArg (fun μ ↦ cosetMass μ (0 : ℤ_[3]) 0) h
  rw [cosetMass_rhoQDistribution] at h0
  simp at h0

end Witnesses

end PadicInt

end PaperLib
