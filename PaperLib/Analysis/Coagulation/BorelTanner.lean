module

public import PaperLib.Analysis.Coagulation.SpatialLocal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Global Borel--Tanner Solution for Spatially Constant Initial Depletion Rate

This module proves the explicit Borel--Tanner closed-form solution for the spatial multiplicative
Smoluchowski equation when the initial sitewise depletion rate $p(x) \equiv \bar{p} \ge 0$ is
spatially constant, together with the explicit second-moment law $M_2(t) = M_1(0) / (1 - \bar{p} t)$
on $[0, t_{\mathrm{gel}})$ and blow-up at $t_{\mathrm{gel}} = 1 / \bar{p}$ when $\bar{p} > 0$.

## Main declarations

* `Coagulation.borelTannerSol`: explicit Borel--Tanner cluster density formula.
* `Coagulation.spatialRecSeq_eq_borelTannerSol`: agreement of `Coagulation.spatialRecSeq` with
  `Coagulation.borelTannerSol` for spatially constant initial depletion rate.
* `Coagulation.borelTannerSol_isSpatialCoagSol`: classical solution status on
  $[0, t_{\mathrm{gel}})$, uniform moment convergence, uniform first- and second-moment control
  on compact subintervals, exact $M_2(t) = M_1(0) / (1 - \bar{p} t)$, and blow-up as
  $t \uparrow 1 / \bar{p}$.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section BorelTanner

variable {S : Type*}

/-- The explicit Borel--Tanner cluster density formula
$\lambda_0(1, x) \frac{k^{k - 2}}{k!} (\bar{p} t)^{k - 1} e^{-k \bar{p} t}$ for spatially
constant initial depletion rate $p(x) \equiv \bar{p}$. -/
@[expose] public noncomputable def borelTannerSol
    (lam0 : ℕ+ → S → ℝ) (pbar t : ℝ) (k : ℕ+) (x : S) : ℝ :=
  lam0 1 x * ((((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
    (pbar * t) ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * pbar * t))

public theorem borelTannerSol_def (lam0 : ℕ+ → S → ℝ) (pbar t : ℝ) (k : ℕ+) (x : S) :
    borelTannerSol lam0 pbar t k x =
      lam0 1 x * ((((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
        (pbar * t) ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * pbar * t)) := rfl

public theorem borelTannerSol_apply (lam0 : ℕ+ → S → ℝ) (pbar t : ℝ) (k : ℕ+) (x : S) :
    borelTannerSol lam0 pbar t k x =
      lam0 1 x * ((((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
        (pbar * t) ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * pbar * t)) := rfl

/-- **Explicit Borel--Tanner representation.** When the initial depletion rate
$p(x) = \bar{p}$ is spatially constant, the recursive sequence `spatialRecSeq G lam0`
equals `borelTannerSol lam0 pbar` for all $k \ge 1$, $x \in S$, and $t \ge 0$. -/
public theorem spatialRecSeq_eq_borelTannerSol {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 pbar : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) (hp_const : ∀ x, spatialRecDepletion G lam0 x = pbar)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ+) (x : S) :
    spatialRecSeq G lam0 t k x = borelTannerSol lam0 pbar t k x := by
  have hpkg := spatialRecSeq_inductive_package hG h0 hmono hM10
  suffices H : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ+, (k : ℕ) = n →
      ∀ t ≥ 0, ∀ x, spatialRecSeq G lam0 t k x = borelTannerSol lam0 pbar t k x from
    H (k : ℕ) k.pos k rfl t ht x
  intro n
  refine Nat.strong_induction_on n fun n ih hn k hk t ht x ↦ ?_
  subst hk
  rcases eq_or_lt_of_le hn with hk1_nat | hk2_nat
  · have hk1 : k = 1 := PNat.coe_inj.1 hk1_nat.symm
    subst hk1
    rw [spatialRecSeq_one, hp_const x, borelTannerSol_def]
    simp [mul_comm t pbar, mul_comm]
  · have hk2 : 2 ≤ k := hk2_nat
    have hk2n : 2 ≤ (k : ℕ) := hk2
    have hgain (s : ℝ) (hs : 0 ≤ s) :
        spatialCoagGain G (spatialRecSeq G lam0) s k x =
          lam0 1 x * pbar ^ ((k : ℕ) - 1) * s ^ ((k : ℕ) - 2) *
            Real.exp (-((k : ℕ) : ℝ) * pbar * s) *
            (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) /
              (((k : ℕ) : ℝ) * (((k : ℕ) - 2).factorial : ℝ))) := by
      have hge := spatialCoagGain_summable_and_eq hG (k := k)
        (fun j hj y ↦ (hpkg (j : ℕ) j.pos j rfl).1 s hs y)
        (fun j hj ↦ ((hpkg (j : ℕ) j.pos j rfl).2.2.2.1 s hs).1) x
      have hgain_s : spatialCoagGain G (spatialRecSeq G lam0) s k x =
          ∑ j ∈ Finset.Ico (1 : ℕ+) k,
            (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
              spatialRecSeq G lam0 s j x *
              ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y := by
        simpa [spatialCoagGain_def] using hge.2
      rw [hgain_s]
      have hterm (j : ℕ+) (hj : j ∈ Finset.Ico (1 : ℕ+) k) :
          (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) * (((k - j : ℕ+) : ℕ) : ℝ)) *
              spatialRecSeq G lam0 s j x *
              ∑' y : S, G x y * spatialRecSeq G lam0 s (k - j) y =
            (lam0 1 x * pbar ^ ((k : ℕ) - 1) * s ^ ((k : ℕ) - 2) *
                Real.exp (-((k : ℕ) : ℝ) * pbar * s) / ((k : ℕ) : ℝ)) *
              ((((j : ℕ) : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
                ((((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ ((k : ℕ) - (j : ℕ) - 1) /
                  (((k : ℕ) - (j : ℕ)).factorial : ℝ))) := by
        rw [Finset.mem_Ico] at hj
        have hkj_lt := pnat_sub_lt hj.2
        have hj_eq := ih (j : ℕ) hj.2 j.pos j rfl s hs x
        have hkj_eq (y : S) := ih ((k - j : ℕ+) : ℕ) hkj_lt (k - j).pos (k - j) rfl s hs y
        rw [hj_eq]; simp_rw [hkj_eq, borelTannerSol_def]
        set Ckj : ℝ :=
          ((((k - j : ℕ+) : ℕ) : ℝ) ^ (((k - j : ℕ+) : ℕ) - 2) /
            (((k - j : ℕ+) : ℕ).factorial : ℝ)) *
            (pbar * s) ^ (((k - j : ℕ+) : ℕ) - 1) *
            Real.exp (-(((k - j : ℕ+) : ℕ) : ℝ) * pbar * s)
        have hGy_sum : Summable fun y : S ↦ G x y * lam0 1 y :=
          (hM10.summable.mul_left B).of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y) (h0 1 y))
            (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (h0 1 y))
        have hy_sum : (∑' y : S, G x y * (lam0 1 y * Ckj)) = pbar * Ckj := by
          calc (∑' y : S, G x y * (lam0 1 y * Ckj))
              = ∑' y : S, (G x y * lam0 1 y) * Ckj := tsum_congr fun y ↦ by ring
            _ = (∑' y : S, G x y * lam0 1 y) * Ckj := hGy_sum.tsum_mul_right Ckj
            _ = spatialRecDepletion G lam0 x * Ckj := by rw [← spatialRecDepletion_def]
            _ = pbar * Ckj := by rw [hp_const x]
        rw [hy_sum]
        have hkj_nat : ((k - j : ℕ+) : ℕ) = (k : ℕ) - (j : ℕ) := by
          rw [PNat.sub_coe, ite_eq_left hj.2]
        have hj1 : 1 ≤ (j : ℕ) := j.pos
        have hjlt : (j : ℕ) < (k : ℕ) := hj.2
        have hcast : (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) = ((k : ℕ) : ℝ) - ((j : ℕ) : ℝ) :=
          Nat.cast_sub hjlt.le
        have hj_pow : ((j : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ ((j : ℕ) - 2) =
            ((j : ℕ) : ℝ) ^ (j : ℕ) := by
          rcases eq_or_lt_of_le hj1 with h1 | h2
          · simp [← h1]
          · rw [← pow_add, show 2 + ((j : ℕ) - 2) = (j : ℕ) by omega]
        have hkj_pow : (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) *
              (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) ^ ((k : ℕ) - (j : ℕ) - 2) =
            (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ ((k : ℕ) - (j : ℕ) - 1) := by
          rcases eq_or_lt_of_le (by omega : 1 ≤ (k : ℕ) - (j : ℕ)) with h1 | h2
          · rw [← hcast, ← h1]; simp
          · rw [← hcast, mul_comm, ← pow_succ,
              show (k : ℕ) - (j : ℕ) - 2 + 1 = (k : ℕ) - (j : ℕ) - 1 by omega]
        have hps_pow : (pbar * s) ^ ((j : ℕ) - 1) * (pbar * s) ^ ((k : ℕ) - (j : ℕ) - 1) * pbar =
            pbar ^ ((k : ℕ) - 1) * s ^ ((k : ℕ) - 2) := by
          rw [← pow_add, show ((j : ℕ) - 1) + ((k : ℕ) - (j : ℕ) - 1) = (k : ℕ) - 2 by omega,
            mul_pow]
          have hp_pow : pbar ^ ((k : ℕ) - 2) * pbar = pbar ^ ((k : ℕ) - 1) := by
            rw [← pow_succ, show (k : ℕ) - 2 + 1 = (k : ℕ) - 1 by omega]
          calc pbar ^ ((k : ℕ) - 2) * s ^ ((k : ℕ) - 2) * pbar
              = (pbar ^ ((k : ℕ) - 2) * pbar) * s ^ ((k : ℕ) - 2) := by ring
            _ = pbar ^ ((k : ℕ) - 1) * s ^ ((k : ℕ) - 2) := by rw [hp_pow]
        have hexp_mul : Real.exp (-((j : ℕ) : ℝ) * pbar * s) *
              Real.exp (-(((k : ℕ) - (j : ℕ) : ℕ) : ℝ) * pbar * s) =
            Real.exp (-((k : ℕ) : ℝ) * pbar * s) := by
          rw [← Real.exp_add]; congr 1; rw [hcast]; ring
        simp only [Ckj, hkj_nat]
        calc (((j : ℕ) : ℝ) / ((k : ℕ) : ℝ)) * (((j : ℕ) : ℝ) *
                (((k : ℕ) - (j : ℕ) : ℕ) : ℝ)) *
              (lam0 1 x * ((((j : ℕ) : ℝ) ^ ((j : ℕ) - 2) / ((j : ℕ).factorial : ℝ)) *
                (pbar * s) ^ ((j : ℕ) - 1) * Real.exp (-((j : ℕ) : ℝ) * pbar * s))) *
              (pbar * ((((k : ℕ) - (j : ℕ) : ℕ) : ℝ) ^ ((k : ℕ) - (j : ℕ) - 2) /
                (((k : ℕ) - (j : ℕ)).factorial : ℝ) *
                (pbar * s) ^ ((k : ℕ) - (j : ℕ) - 1) *
                Real.exp (-(((k : ℕ) - (j : ℕ) : ℕ) : ℝ) * pbar * s)))
            = (lam0 1 x *
                ((pbar * s) ^ ((j : ℕ) - 1) * (pbar * s) ^ ((k : ℕ) - (j : ℕ) - 1) * pbar) *
                (Real.exp (-((j : ℕ) : ℝ) * pbar * s) *
                  Real.exp (-(((k : ℕ) - (j : ℕ) : ℕ) : ℝ) * pbar * s)) / ((k : ℕ) : ℝ)) *
              (((((j : ℕ) : ℝ) ^ 2 * ((j : ℕ) : ℝ) ^ ((j : ℕ) - 2)) / ((j : ℕ).factorial : ℝ)) *
                (((((k : ℕ) - (j : ℕ) : ℕ) : ℝ) *
                  (((k : ℕ) - (j : ℕ) : ℕ) : ℝ) ^ ((k : ℕ) - (j : ℕ) - 2)) /
                  (((k : ℕ) - (j : ℕ)).factorial : ℝ))) := by ring
          _ = _ := by rw [hps_pow, hexp_mul, hj_pow, hkj_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_Ico_pnat_eq_nat k (fun j ↦ ((j : ℝ) ^ j / (j.factorial : ℝ)) *
          ((((k : ℕ) : ℝ) - (j : ℝ)) ^ ((k : ℕ) - j - 1) / (((k : ℕ) - j).factorial : ℝ))),
        cayley_tree_conv hk2n]
      ring
    rw [spatialRecSeq_of_two_le hk2 x, hmono k x hk2, mul_zero, zero_add, hp_const x]
    have hint_eq : (∫ s in (0 : ℝ)..t,
        Real.exp (-((k : ℕ) : ℝ) * (t - s) * pbar) *
          spatialCoagGain G (spatialRecSeq G lam0) s k x) =
        ∫ s in (0 : ℝ)..t,
          (lam0 1 x * Real.exp (-((k : ℕ) : ℝ) * t * pbar) * pbar ^ ((k : ℕ) - 1) *
            (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) /
              (((k : ℕ) : ℝ) * (((k : ℕ) - 2).factorial : ℝ)))) * s ^ ((k : ℕ) - 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs
      rw [hgain s hs.1]
      have hexp : Real.exp (-((k : ℕ) : ℝ) * (t - s) * pbar) *
          Real.exp (-((k : ℕ) : ℝ) * pbar * s) = Real.exp (-((k : ℕ) : ℝ) * t * pbar) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-((k : ℕ) : ℝ) * (t - s) * pbar) *
            (lam0 1 x * pbar ^ ((k : ℕ) - 1) * s ^ ((k : ℕ) - 2) *
              Real.exp (-((k : ℕ) : ℝ) * pbar * s) *
              (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) /
                (((k : ℕ) : ℝ) * (((k : ℕ) - 2).factorial : ℝ))))
          = lam0 1 x * (Real.exp (-((k : ℕ) : ℝ) * (t - s) * pbar) *
              Real.exp (-((k : ℕ) : ℝ) * pbar * s)) * pbar ^ ((k : ℕ) - 1) *
              (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) /
                (((k : ℕ) : ℝ) * (((k : ℕ) - 2).factorial : ℝ))) * s ^ ((k : ℕ) - 2) := by ring
        _ = _ := by rw [hexp]
    rw [hint_eq, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
      show (k : ℕ) - 2 + 1 = (k : ℕ) - 1 by omega, borelTannerSol_def]
    have hfac : ((k : ℕ).factorial : ℝ) =
        ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (((k : ℕ) - 2).factorial : ℝ) := by
      have h1 : (k : ℕ).factorial = (k : ℕ) * ((k : ℕ) - 1).factorial :=
        Nat.mul_factorial_pred (by omega) |>.symm
      have h2 : ((k : ℕ) - 1).factorial = ((k : ℕ) - 1) * ((k : ℕ) - 2).factorial :=
        Nat.mul_factorial_pred (by omega) |>.symm
      rw [h1, h2]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ (k : ℕ)), Nat.cast_one]; ring
    have hkm1_cast : (((k : ℕ) - 1 : ℕ) : ℝ) = ((k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ (k : ℕ)), Nat.cast_one]
    have hkm2_cast : (((k : ℕ) - 2 : ℕ) : ℝ) + 1 = ((k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ (k : ℕ)), Nat.cast_two]; ring
    have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    have hkm1_ne : ((k : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk2n
      linarith
    have hfac2_ne : (((k : ℕ) - 2).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    rw [hkm2_cast, hfac, mul_pow, mul_right_comm (-((k : ℕ) : ℝ)) t pbar]
    field_simp

private noncomputable def treeCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ))

private noncomputable def sizeTwoCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k : ℝ) ^ k / (k.factorial : ℝ))

private noncomputable def treeSeries (z : ℝ) : ℝ :=
  ∑' k : ℕ, treeCoeff k * z ^ k

private noncomputable def sizeTwoSeries (z : ℝ) : ℝ :=
  ∑' k : ℕ, sizeTwoCoeff k * z ^ k

private lemma sizeTwoCoeff_nonneg (k : ℕ) : 0 ≤ sizeTwoCoeff k := by
  dsimp [sizeTwoCoeff]; split_ifs <;> positivity

private lemma treeCoeff_nonneg (k : ℕ) : 0 ≤ treeCoeff k := by
  dsimp [treeCoeff]; split_ifs <;> positivity

private lemma sizeTwoCoeff_le_exp_pow (k : ℕ) : sizeTwoCoeff k ≤ (Real.exp 1) ^ k := by
  dsimp [sizeTwoCoeff]
  split_ifs
  · positivity
  · calc (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
          Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]

private lemma treeCoeff_le_sizeTwoCoeff (k : ℕ) : treeCoeff k ≤ sizeTwoCoeff k := by
  dsimp [treeCoeff, sizeTwoCoeff]
  split_ifs with hk0
  · exact le_rfl
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    gcongr; exact Nat.sub_le k 1

private lemma summable_sizeTwo_norm {z : ℝ} (hz : |z| < (Real.exp 1)⁻¹) :
    Summable fun k : ℕ ↦ ‖sizeTwoCoeff k * z ^ k‖ := by
  have hr0 : 0 ≤ Real.exp 1 * |z| := by positivity
  have hr1 : Real.exp 1 * |z| < 1 := by
    calc Real.exp 1 * |z| < Real.exp 1 * (Real.exp 1)⁻¹ :=
          mul_lt_mul_of_pos_left hz (Real.exp_pos 1)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
  refine (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sizeTwoCoeff_nonneg k), abs_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (sizeTwoCoeff_le_exp_pow k) (by positivity)

private lemma summable_tree_norm {z : ℝ} (hz : |z| < (Real.exp 1)⁻¹) :
    Summable fun k : ℕ ↦ ‖treeCoeff k * z ^ k‖ :=
  (summable_sizeTwo_norm hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (treeCoeff_nonneg k), abs_of_nonneg (sizeTwoCoeff_nonneg k)]
    exact mul_le_mul_of_nonneg_right (treeCoeff_le_sizeTwoCoeff k) (by positivity)

private lemma treeSeries_mul_sizeTwoSeries {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < (Real.exp 1)⁻¹) :
    treeSeries z * sizeTwoSeries z = sizeTwoSeries z - treeSeries z := by
  have hza : |z| < (Real.exp 1)⁻¹ := by rwa [abs_of_nonneg hz0]
  have h1 := summable_tree_norm hza
  have h2 := summable_sizeTwo_norm hza
  rw [treeSeries, sizeTwoSeries, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2]
  have hsub_eq : (∑' k : ℕ, (sizeTwoCoeff k - treeCoeff k) * z ^ k) =
      (∑' k : ℕ, sizeTwoCoeff k * z ^ k) - ∑' k : ℕ, treeCoeff k * z ^ k := by
    rw [← (h2.of_norm).tsum_sub h1.of_norm]
    exact tsum_congr fun k ↦ by ring
  rw [← hsub_eq]
  have hsum_k (k : ℕ) :
      ∑ ij ∈ Finset.range (k + 1),
          (treeCoeff ij * z ^ ij) * (sizeTwoCoeff (k - ij) * z ^ (k - ij)) =
        (sizeTwoCoeff k - treeCoeff k) * z ^ k := by
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have : k = 0 := by omega
      subst this; simp [treeCoeff, sizeTwoCoeff]
    · simp [treeCoeff, sizeTwoCoeff, Finset.sum_range_succ]
    · have hk_ge2 : 2 ≤ k := hk2
      have hsplit :
          ∑ ij ∈ Finset.range (k + 1),
              (treeCoeff ij * z ^ ij) * (sizeTwoCoeff (k - ij) * z ^ (k - ij)) =
            ∑ ij ∈ Finset.Ico 1 k,
              (treeCoeff ij * z ^ ij) * (sizeTwoCoeff (k - ij) * z ^ (k - ij)) := by
        rw [Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ k + 1),
          ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k) (by omega : k ≤ k + 1)]
        simp [treeCoeff, sizeTwoCoeff]
      rw [hsplit]
      have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 k) :
          (treeCoeff j * z ^ j) * (sizeTwoCoeff (k - j) * z ^ (k - j)) =
            ((j : ℝ) ^ (j - 1) / (j.factorial : ℝ)) *
              (((k - j : ℝ) ^ (k - j)) / ((k - j).factorial : ℝ)) * z ^ k := by
        rw [Finset.mem_Ico] at hj
        have hj0 : j ≠ 0 := by omega
        have hkj0 : k - j ≠ 0 := by omega
        have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hj.2.le
        simp only [treeCoeff, sizeTwoCoeff, hj0, hkj0, ↓reduceIte, hcast]
        calc ((j : ℝ) ^ (j - 1) / (j.factorial : ℝ) * z ^ j) *
              (((k : ℝ) - (j : ℝ)) ^ (k - j) / ((k - j).factorial : ℝ) * z ^ (k - j))
            = ((j : ℝ) ^ (j - 1) / (j.factorial : ℝ)) *
                (((k : ℝ) - (j : ℝ)) ^ (k - j) / ((k - j).factorial : ℝ)) *
                (z ^ j * z ^ (k - j)) := by ring
          _ = _ := by rw [← pow_add, show j + (k - j) = k by omega]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, cayley_tree_conv_symm hk_ge2]
      have hk0 : k ≠ 0 := by omega
      simp only [sizeTwoCoeff, treeCoeff, hk0, ↓reduceIte]
      have hpow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
        calc (k : ℝ) ^ k = (k : ℝ) ^ (1 + (k - 1)) := by congr 1; omega
          _ = (k : ℝ) * (k : ℝ) ^ (k - 1) := by rw [pow_add, pow_one]
      rw [hpow]; ring
  exact tsum_congr hsum_k

private lemma treeSeries_hasSumUniformlyOn_deriv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < (Real.exp 1)⁻¹) :
    HasSumUniformlyOn (fun (k : ℕ) (z : ℝ) ↦ (k : ℝ) * treeCoeff k * z ^ (k - 1))
      (fun z ↦ ∑' k : ℕ, (k : ℝ) * treeCoeff k * z ^ (k - 1)) (Icc 0 r) := by
  have hre : Real.exp 1 * r < 1 := by
    calc Real.exp 1 * r < Real.exp 1 * (Real.exp 1)⁻¹ :=
          mul_lt_mul_of_pos_left hr1 (Real.exp_pos 1)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
  let maj : ℕ → ℝ := fun k ↦ if k = 0 then 0 else Real.exp 1 * (Real.exp 1 * r) ^ (k - 1)
  have hmaj_sum : Summable maj := by
    have h0 : Summable fun k : ℕ ↦ Real.exp 1 * (Real.exp 1 * r) ^ k :=
      (summable_geometric_of_lt_one (by positivity) hre).mul_left (Real.exp 1)
    have h1 : Summable fun k : ℕ ↦ maj (k + 1) := by
      simpa [maj] using h0
    exact (summable_nat_add_iff 1).1 h1
  refine HasSumUniformlyOn.of_norm_le_summable (s := Icc 0 r) hmaj_sum fun k z hz ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [maj]
  · have hk_eq : (k : ℝ) * treeCoeff k = sizeTwoCoeff k := by
      simp only [treeCoeff, sizeTwoCoeff, hk0, ↓reduceIte]
      have hpow : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
        calc (k : ℝ) ^ k = (k : ℝ) ^ (1 + (k - 1)) := by congr 1; omega
          _ = (k : ℝ) * (k : ℝ) ^ (k - 1) := by rw [pow_add, pow_one]
      rw [hpow]; ring
    rw [hk_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sizeTwoCoeff_nonneg k), abs_pow,
      abs_of_nonneg hz.1]
    have hcoeff : sizeTwoCoeff k ≤ Real.exp 1 * (Real.exp 1) ^ (k - 1) := by
      refine (sizeTwoCoeff_le_exp_pow k).trans_eq ?_
      calc (Real.exp 1) ^ k = (Real.exp 1) ^ (1 + (k - 1)) := by congr 1; omega
        _ = Real.exp 1 * (Real.exp 1) ^ (k - 1) := by rw [pow_add, pow_one]
    calc sizeTwoCoeff k * z ^ (k - 1)
        ≤ Real.exp 1 * (Real.exp 1) ^ (k - 1) * r ^ (k - 1) :=
          mul_le_mul hcoeff (pow_le_pow_left₀ hz.1 hz.2 _)
            (pow_nonneg hz.1 _) (by positivity)
      _ = maj k := by
          dsimp only [maj]; simp only [hk0, ↓reduceIte]; rw [mul_assoc, ← mul_pow]

private lemma treeSeries_continuousOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < (Real.exp 1)⁻¹) :
    ContinuousOn treeSeries (Icc 0 r) := by
  have hu : HasSumUniformlyOn (fun k z ↦ treeCoeff k * z ^ k) treeSeries (Icc 0 r) := by
    refine HasSumUniformlyOn.of_norm_le_summable (s := Icc 0 r)
      (summable_tree_norm (z := r) (by rwa [abs_of_nonneg hr0])) fun k z hz ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (treeCoeff_nonneg k), abs_pow, abs_pow, abs_of_nonneg hz.1,
      abs_of_nonneg hr0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 _) (treeCoeff_nonneg k)
  exact hu.tendstoUniformlyOn.continuousOn (.of_forall fun F ↦
    continuousOn_finsetSum F fun k _ ↦ Continuous.continuousOn (by fun_prop))

private lemma treeSeries_hasDerivAt {z : ℝ} (hz0 : 0 < z) (hz1 : z < (Real.exp 1)⁻¹) :
    HasDerivAt treeSeries (z⁻¹ * sizeTwoSeries z) z := by
  set r : ℝ := (z + (Real.exp 1)⁻¹) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [Real.exp_pos 1]
  have hzr : z < r := by dsimp [r]; linarith
  have hr1 : r < (Real.exp 1)⁻¹ := by dsimp [r]; linarith
  have hder := hasDerivWithinAt_Icc_of_tendstoUniformlyOn (a := 0) (b := r) ⟨hz0.le, hzr.le⟩
    (treeSeries_hasSumUniformlyOn_deriv hr0 hr1).tendstoUniformlyOn
    (Eventually.of_forall fun F t _ ↦
      ((HasDerivAt.fun_sum fun (k : ℕ) _ ↦
        (hasDerivAt_pow k t).const_mul (treeCoeff k)).hasDerivWithinAt).congr_deriv
        (Finset.sum_congr rfl fun k _ ↦ by ring))
    fun t ht ↦ (summable_tree_norm (z := t)
      (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hr1)).of_norm.hasSum
  have hder_at := hder.hasDerivAt (Icc_mem_nhds hz0 hzr)
  refine hder_at.congr_deriv ?_
  have hs2 := (summable_sizeTwo_norm (z := z) (by rw [abs_of_nonneg hz0.le]; exact hz1)).of_norm
  rw [sizeTwoSeries, ← hs2.tsum_mul_left z⁻¹]
  refine tsum_congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [treeCoeff, sizeTwoCoeff]
  · simp only [treeCoeff, sizeTwoCoeff, hk0, ↓reduceIte]
    have hpow_k : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      calc (k : ℝ) ^ k = (k : ℝ) ^ (1 + (k - 1)) := by congr 1; omega
        _ = (k : ℝ) * (k : ℝ) ^ (k - 1) := by rw [pow_add, pow_one]
    have hpow_z : z ^ k = z * z ^ (k - 1) := by
      calc z ^ k = z ^ (1 + (k - 1)) := by congr 1; omega
        _ = z * z ^ (k - 1) := by rw [pow_add, pow_one]
    rw [hpow_k, hpow_z]
    have hz_ne : z ≠ 0 := hz0.ne'
    field_simp

private lemma treeSeries_functional_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < (Real.exp 1)⁻¹) :
    treeSeries z * Real.exp (-treeSeries z) = z := by
  rcases hz0.eq_or_lt with rfl | hz_pos
  · have hz_fn : (fun k : ℕ ↦ treeCoeff k * (0 : ℝ) ^ k) = fun _ ↦ 0 :=
      funext fun k ↦ by cases k <;> simp [treeCoeff]
    have hz_zero : treeSeries 0 = 0 := by rw [treeSeries, hz_fn, tsum_zero]
    simp [hz_zero]
  · let H : ℝ → ℝ := fun w ↦ w⁻¹ * treeSeries w * Real.exp (-treeSeries w)
    have hH_deriv : ∀ w ∈ Ioo 0 (Real.exp 1)⁻¹, HasDerivAt H 0 w := fun w hw ↦ by
      have hw_ne : w ≠ 0 := hw.1.ne'
      have hT := treeSeries_hasDerivAt hw.1 hw.2
      have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw_ne
      have h1 := hinv.mul hT
      have hexp := hT.neg.exp
      refine (h1.mul hexp).congr_deriv ?_
      have hmul_eq := treeSeries_mul_sizeTwoSeries hw.1.le hw.2
      calc (-(w ^ 2)⁻¹ * treeSeries w + w⁻¹ * (w⁻¹ * sizeTwoSeries w)) * Real.exp (-treeSeries w) +
            w⁻¹ * treeSeries w * (Real.exp (-treeSeries w) * -(w⁻¹ * sizeTwoSeries w))
          = (w ^ 2)⁻¹ * (sizeTwoSeries w - treeSeries w - treeSeries w * sizeTwoSeries w) *
              Real.exp (-treeSeries w) := by ring
        _ = 0 := by rw [hmul_eq]; ring
    have hH_const : ∀ x ∈ Ioo 0 (Real.exp 1)⁻¹, ∀ y ∈ Ioo 0 (Real.exp 1)⁻¹, H x = H y :=
      fun x hx y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun w hw ↦ (hH_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hH_deriv w hw).deriv) hx hy
    have hH_lim : Tendsto H (𝓝[>] 0) (𝓝 1) := by
      set r : ℝ := (Real.exp 1)⁻¹ / 2
      have hr0 : 0 < r := by dsimp [r]; positivity
      have hr1 : r < (Real.exp 1)⁻¹ := by dsimp [r]; linarith [inv_pos.2 (Real.exp_pos 1)]
      have hshift : Summable fun k : ℕ ↦ treeCoeff (k + 2) * r ^ (k + 2) :=
        (summable_nat_add_iff 2).2
          ((summable_tree_norm (z := r) (by rwa [abs_of_nonneg hr0.le])).of_norm)
      have hrest_maj : Summable fun k : ℕ ↦ (r ^ 2)⁻¹ * (treeCoeff (k + 2) * r ^ (k + 2)) :=
        hshift.mul_left (r ^ 2)⁻¹
      let C : ℝ := ∑' k : ℕ, (r ^ 2)⁻¹ * (treeCoeff (k + 2) * r ^ (k + 2))
      have hinv_T : Tendsto (fun w : ℝ ↦ w⁻¹ * treeSeries w) (𝓝[>] 0) (𝓝 1) := by
        have hdiff : ∀ᶠ w in 𝓝[>] (0 : ℝ), ‖w⁻¹ * treeSeries w - 1‖ ≤ C * w := by
          filter_upwards [Ioo_mem_nhdsGT hr0] with w hw
          have hw_abs : |w| < (Real.exp 1)⁻¹ := by
            rw [abs_of_nonneg hw.1.le]; exact hw.2.trans hr1
          have hw_sum := (summable_tree_norm hw_abs).of_norm
          have hsplit := (hw_sum.sum_add_tsum_nat_add 2).symm
          rw [← treeSeries, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
          have h0 : treeCoeff 0 * w ^ 0 = 0 := by simp [treeCoeff]
          have h1 : treeCoeff 1 * w ^ 1 = w := by simp [treeCoeff]
          rw [h0, h1, zero_add] at hsplit
          have hmaj_pt (k : ℕ) : treeCoeff (k + 2) * w ^ k ≤
              (r ^ 2)⁻¹ * (treeCoeff (k + 2) * r ^ (k + 2)) := by
            calc treeCoeff (k + 2) * w ^ k
                ≤ treeCoeff (k + 2) * r ^ k :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1.le hw.2.le k)
                    (treeCoeff_nonneg _)
              _ = (r ^ 2)⁻¹ * (treeCoeff (k + 2) * r ^ (k + 2)) := by
                  have hr_ne : r ≠ 0 := hr0.ne'
                  field_simp; ring
          have hrem_sum : Summable fun k : ℕ ↦ treeCoeff (k + 2) * w ^ k :=
            hrest_maj.of_nonneg_of_le
              (fun k ↦ mul_nonneg (treeCoeff_nonneg _) (pow_nonneg hw.1.le k)) hmaj_pt
          have hpow2 (k : ℕ) : treeCoeff (k + 2) * w ^ (k + 2) =
              w ^ 2 * (treeCoeff (k + 2) * w ^ k) := by rw [pow_add]; ring
          have heq_w : w⁻¹ * treeSeries w - 1 = w * ∑' k : ℕ, treeCoeff (k + 2) * w ^ k := by
            rw [hsplit]; simp_rw [hpow2, hrem_sum.tsum_mul_left]
            have hw_ne : w ≠ 0 := hw.1.ne'; field_simp; ring
          rw [heq_w, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1.le,
            abs_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg (treeCoeff_nonneg _)
              (pow_nonneg hw.1.le k))]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hrem_sum.tsum_le_tsum hmaj_pt hrest_maj) hw.1.le
        have hid_lim : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        have hlim0 : Tendsto (fun w : ℝ ↦ C * w) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := C)).mul hid_lim
        exact tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hdiff hlim0)
      have hT_lim : Tendsto treeSeries (𝓝[>] 0) (𝓝 0) := by
        have hid : ∀ᶠ w in 𝓝[>] (0 : ℝ), w * (w⁻¹ * treeSeries w) = treeSeries w := by
          filter_upwards [self_mem_nhdsWithin] with w hw
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hw), one_mul]
        have hid_lim : Tendsto (fun w : ℝ ↦ w) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        have hmul_lim : Tendsto (fun w : ℝ ↦ w * (w⁻¹ * treeSeries w)) (𝓝[>] 0) (𝓝 (0 * 1)) :=
          hid_lim.mul hinv_T
        rw [zero_mul] at hmul_lim
        exact hmul_lim.congr' hid
      have hexp_lim : Tendsto (fun w : ℝ ↦ Real.exp (-treeSeries w)) (𝓝[>] 0) (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto (-0 : ℝ)).comp hT_lim.neg
        simpa [Function.comp_def] using h
      simpa [H] using hinv_T.mul hexp_lim
    have hHz_eq : H z = 1 := by
      have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), H w = H z := by
        filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 (Real.exp_pos 1))] with w hw
        exact hH_const w hw z ⟨hz_pos, hz1⟩
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hH_lim
    calc treeSeries z * Real.exp (-treeSeries z)
        = z * H z := by dsimp [H]; field_simp [hz_pos.ne']
      _ = z := by rw [hHz_eq, mul_one]

private lemma treeSeries_lt_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < (Real.exp 1)⁻¹) :
    treeSeries z < 1 := by
  by_contra hle
  push Not at hle
  have hz_fn : (fun k : ℕ ↦ treeCoeff k * (0 : ℝ) ^ k) = fun _ ↦ 0 :=
    funext fun k ↦ by cases k <;> simp [treeCoeff]
  have hz_zero : treeSeries 0 = 0 := by rw [treeSeries, hz_fn, tsum_zero]
  have hmem : (1 : ℝ) ∈ Icc (treeSeries 0) (treeSeries z) := ⟨by linarith, hle⟩
  obtain ⟨z₁, hz₁, hTz₁⟩ := intermediate_value_Icc hz0 (treeSeries_continuousOn hz0 hz1) hmem
  have hz₁_lt : z₁ < (Real.exp 1)⁻¹ := hz₁.2.trans_lt hz1
  have hfe := treeSeries_functional_eq hz₁.1 hz₁_lt
  rw [hTz₁, one_mul, Real.exp_neg] at hfe
  linarith [hz₁.2]

private lemma treeSeries_mul_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    treeSeries (u * Real.exp (-u)) = u ∧ sizeTwoSeries (u * Real.exp (-u)) = u / (1 - u) := by
  set z : ℝ := u * Real.exp (-u)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < (Real.exp 1)⁻¹ := by
    have hlt : u < Real.exp (u - 1) := by simpa using Real.add_one_lt_exp (sub_lt_zero.2 hu1).ne
    have hmul : z < Real.exp (u - 1) * Real.exp (-u) :=
      mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
    rwa [← Real.exp_add, show u - 1 + -u = -1 by ring, Real.exp_neg] at hmul
  have hstrict : StrictMonoOn (fun w : ℝ ↦ w * Real.exp (-w)) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Continuous.continuousOn (by fun_prop))
      fun w hw ↦ ?_
    rw [interior_Icc] at hw
    have hd : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x)) ((1 - w) * Real.exp (-w)) w := by
      have h := (hasDerivAt_id w).mul (hasDerivAt_neg w).exp
      refine h.congr_deriv ?_; simp; ring
    rw [hd.deriv]
    exact mul_pos (sub_pos.2 hw.2) (Real.exp_pos _)
  have hTz0 : 0 ≤ treeSeries z :=
    tsum_nonneg fun k ↦ mul_nonneg (treeCoeff_nonneg k) (pow_nonneg hz0 k)
  have hTz1 : treeSeries z < 1 := treeSeries_lt_one hz0 hz1
  have hT_eq : treeSeries z = u :=
    hstrict.injOn ⟨hTz0, hTz1.le⟩ ⟨hu0, hu1.le⟩ (treeSeries_functional_eq hz0 hz1)
  have hmul_eq := treeSeries_mul_sizeTwoSeries hz0 hz1
  rw [hT_eq] at hmul_eq
  have h1u : 1 - u ≠ 0 := (sub_pos.2 hu1).ne'
  refine ⟨hT_eq, ?_⟩
  have hlin : sizeTwoSeries z * (1 - u) = u := by linarith
  exact eq_div_of_mul_eq h1u hlin

private lemma borelTanner_sizeTwo_sum {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (Summable fun k : ℕ+ ↦
      ((k : ℕ) : ℝ) ^ 2 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
        u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u)) ∧
    (∑' k : ℕ+,
      ((k : ℕ) : ℝ) ^ 2 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
        u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u)) = (1 - u)⁻¹ := by
  have heq (k : ℕ+) :
      ((k : ℕ) : ℝ) ^ 2 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
          u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u) =
        sizeTwoCoeff (k : ℕ) * u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u) := by
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    have hk0 : (k : ℕ) ≠ 0 := k.ne_zero
    have hpow : ((k : ℕ) : ℝ) ^ 2 * ((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) = ((k : ℕ) : ℝ) ^ (k : ℕ) := by
      rcases eq_or_lt_of_le hk1 with h1 | h2
      · simp [← h1]
      · rw [← pow_add, show 2 + ((k : ℕ) - 2) = (k : ℕ) by omega]
    simp only [sizeTwoCoeff, hk0, ↓reduceIte]
    calc ((k : ℕ) : ℝ) ^ 2 * (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
          u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u)
        = ((((k : ℕ) : ℝ) ^ 2 * ((k : ℕ) : ℝ) ^ ((k : ℕ) - 2)) / ((k : ℕ).factorial : ℝ)) *
            u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u) := by ring
      _ = _ := by rw [hpow]
  simp_rw [heq]
  rcases hu0.eq_or_lt with rfl | hu_pos
  · have hsingle (k : ℕ+) : sizeTwoCoeff (k : ℕ) * (0 : ℝ) ^ ((k : ℕ) - 1) *
        Real.exp (-((k : ℕ) : ℝ) * 0) = if k = 1 then 1 else 0 := by
      rcases eq_or_ne k 1 with rfl | hk1
      · simp [sizeTwoCoeff]
      · have hk2 : 2 ≤ (k : ℕ) := by
          obtain ⟨n, hn⟩ := k; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hk1 (Subtype.ext h); omega
        simp [hk1, zero_pow (by omega : (k : ℕ) - 1 ≠ 0)]
    simp_rw [hsingle]
    exact ⟨summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp_all, by simp⟩
  · set z : ℝ := u * Real.exp (-u)
    have hza : |z| < (Real.exp 1)⁻¹ := by
      have hz0 : 0 ≤ z := by dsimp [z]; positivity
      have hlt : u < Real.exp (u - 1) := by simpa using Real.add_one_lt_exp (sub_lt_zero.2 hu1).ne
      have hmul : z < Real.exp (u - 1) * Real.exp (-u) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      rw [← Real.exp_add, show u - 1 + -u = -1 by ring, Real.exp_neg] at hmul
      rwa [abs_of_nonneg hz0]
    have hsum_nat := (summable_sizeTwo_norm hza).of_norm
    have hterm_pnat (k : ℕ+) :
        sizeTwoCoeff (k : ℕ) * u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u) =
          u⁻¹ * (sizeTwoCoeff (k : ℕ) * z ^ (k : ℕ)) := by
      have hk1 : 1 ≤ (k : ℕ) := k.pos
      have hpow_u : u ^ (k : ℕ) = u * u ^ ((k : ℕ) - 1) := by
        calc u ^ (k : ℕ) = u ^ (1 + ((k : ℕ) - 1)) := by congr 1; omega
          _ = u * u ^ ((k : ℕ) - 1) := by rw [pow_add, pow_one]
      have hexp_k : (Real.exp (-u)) ^ (k : ℕ) = Real.exp (-((k : ℕ) : ℝ) * u) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      dsimp [z]; rw [mul_pow, hpow_u, hexp_k]
      have hu_ne : u ≠ 0 := hu_pos.ne'
      field_simp
    have hsum_pnat_raw : Summable fun k : ℕ+ ↦ sizeTwoCoeff (k : ℕ) * z ^ (k : ℕ) :=
      hsum_nat.comp_injective PNat.coe_injective
    have hsum_pnat : Summable fun k : ℕ+ ↦ u⁻¹ * (sizeTwoCoeff (k : ℕ) * z ^ (k : ℕ)) :=
      hsum_pnat_raw.mul_left u⁻¹
    refine ⟨hsum_pnat.congr fun k ↦ (hterm_pnat k).symm, ?_⟩
    simp_rw [hterm_pnat, hsum_pnat_raw.tsum_mul_left u⁻¹]
    have hnat_eq : (∑' k : ℕ+, sizeTwoCoeff (k : ℕ) * z ^ (k : ℕ)) = sizeTwoSeries z := by
      have heq_pnat : (∑' k : ℕ+, sizeTwoCoeff (k : ℕ) * z ^ (k : ℕ)) =
          ∑' k : ℕ, (if k = 0 then 0 else sizeTwoCoeff k * z ^ k) := by
        let e : ℕ+ ≃ ↑{n : ℕ | 0 < n} :=
          ⟨fun k ↦ ⟨k.1, k.pos⟩, fun k ↦ ⟨k.1, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have h_bij : ∑' k : ℕ+, sizeTwoCoeff (k : ℕ) * z ^ (k : ℕ) =
            ∑' k : ↑{n : ℕ | 0 < n}, sizeTwoCoeff k.1 * z ^ k.1 :=
          (Equiv.tsum_eq e (fun k : ↑{n : ℕ | 0 < n} ↦ sizeTwoCoeff k.1 * z ^ k.1)).symm
        rw [h_bij, tsum_subtype {n : ℕ | 0 < n} fun k ↦ sizeTwoCoeff k * z ^ k]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : k = 0 <;> simp [Set.indicator, hk, Nat.pos_iff_ne_zero]
      rw [heq_pnat, sizeTwoSeries]
      refine tsum_congr fun k ↦ ?_
      by_cases hk : k = 0 <;> simp [hk, sizeTwoCoeff]
    rw [hnat_eq, (treeSeries_mul_exp_neg hu0 hu1).2]
    have hu_ne : u ≠ 0 := hu_pos.ne'
    field_simp

/-- **Global Borel--Tanner solution and explicit gelation.** Suppose $\lambda_0$ is monodisperse
with finite nonnegative global mass $M_1(0)$, $0 \le G \le B$, and the initial depletion rate
$p(x) = \bar{p} \ge 0$ is constant in $x \in S$. Writing $t_{\mathrm{gel}} = 1/\bar{p}$ if
$\bar{p} > 0$ and $\infty$ if $\bar{p} = 0$:
1. `borelTannerSol lam0 pbar` is a classical solution of the spatial Smoluchowski equation on
   $[0, t_{\mathrm{gel}})$ satisfying uniform moment convergence for every $m \in \mathbb{N}$ and
   uniform first- and second-moment control on every compact subinterval
   $[0, T_0] \subset [0, t_{\mathrm{gel}})$;
2. $M_2(t) = M_1(0) / (1 - \bar{p} t)$ for all $t \in [0, t_{\mathrm{gel}})$;
3. if $\bar{p} > 0$ and $M_1(0) > 0$, then $M_2(t) \to \infty$ as $t \uparrow 1/\bar{p}$. -/
public theorem borelTannerSol_isSpatialCoagSol {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} {M10 pbar : ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hmono : ∀ i x, 2 ≤ i → lam0 i x = 0)
    (hM10 : HasSum (lam0 1) M10) (hp0 : 0 ≤ pbar)
    (hp_const : ∀ x, spatialRecDepletion G lam0 x = pbar) :
    let tGel : ℝ≥0∞ := if 0 < pbar then ENNReal.ofReal pbar⁻¹ else ⊤
    (∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ ≤ tGel →
      IsSpatialCoagSol G (borelTannerSol lam0 pbar) T₁) ∧
    (∀ T₀ : ℝ, 0 ≤ T₀ → ENNReal.ofReal T₀ < tGel →
      (∀ m : ℕ, HasSumUniformlyOn (fun x t ↦ localMoment (borelTannerSol lam0 pbar) m x t)
        (fun t ↦ globalMoment (borelTannerSol lam0 pbar) m t) (Icc 0 T₀)) ∧
      HasUniformFirstMomentControl G (borelTannerSol lam0 pbar) T₀ ∧
      HasUniformSecondMomentControl G (borelTannerSol lam0 pbar) T₀) ∧
    (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tGel →
      globalMoment (borelTannerSol lam0 pbar) 2 t = M10 / (1 - pbar * t)) ∧
    (0 < pbar → 0 < M10 →
      Tendsto (fun t ↦ globalMoment (borelTannerSol lam0 pbar) 2 t) (𝓝[<] pbar⁻¹) atTop) := by
  intro tGel
  have hM0 : 0 ≤ M10 := hM10.nonneg fun x ↦ h0 1 x
  have hpkg_T (T₀ : ℝ) (hT₀0 : 0 ≤ T₀) (hT₀ : ENNReal.ofReal T₀ < tGel) :
      (∀ m : ℕ, HasSumUniformlyOn (fun x t ↦ localMoment (spatialRecSeq G lam0) m x t)
        (fun t ↦ globalMoment (spatialRecSeq G lam0) m t) (Icc 0 T₀)) ∧
      (IsSpatialCoagSol G (spatialRecSeq G lam0) T₀) ∧
      (HasUniformFirstMomentControl G (spatialRecSeq G lam0) T₀) ∧
      (HasUniformSecondMomentControl G (spatialRecSeq G lam0) T₀) := by
    rcases hp0.eq_or_lt with rfl | hp_pos
    · refine spatialRecSeq_sol_of_majorant hG h0 hmono hM10 hT₀0
        (a := fun k ↦ if k = 1 then M10 else 0) (fun k ↦ by split_ifs <;> positivity)
        (fun m ↦ summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp_all)
        fun t ht k ↦ ?_
      have heq : (fun x : S ↦ spatialRecSeq G lam0 t k x) =
          fun x ↦ borelTannerSol lam0 0 t k x :=
        funext fun x ↦ spatialRecSeq_eq_borelTannerSol hG h0 hmono hM10 hp_const ht.1 k x
      rw [heq]
      rcases eq_or_ne k 1 with rfl | hk1
      · simp [borelTannerSol_def, hM10.tsum_eq]
      · have hk2 : 2 ≤ (k : ℕ) := by
          obtain ⟨n, hn⟩ := k; change 2 ≤ n; have : n ≠ 1 := fun h ↦ hk1 (Subtype.ext h); omega
        simp [borelTannerSol_def, zero_pow (by omega : (k : ℕ) - 1 ≠ 0), hk1]
    · have htGel_eq : tGel = ENNReal.ofReal pbar⁻¹ := by simp [tGel, hp_pos]
      have hT₀_lt : T₀ < pbar⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hp_pos)).1
        (htGel_eq ▸ hT₀)
      set u₀ : ℝ := pbar * T₀
      have hu₀0 : 0 ≤ u₀ := mul_nonneg hp0 hT₀0
      have hu₀1 : u₀ < 1 := by
        dsimp [u₀]; calc pbar * T₀ < pbar * pbar⁻¹ := mul_lt_mul_of_pos_left hT₀_lt hp_pos
          _ = 1 := mul_inv_cancel₀ hp_pos.ne'
      set r : ℝ := Real.exp 1 * u₀ * Real.exp (-u₀)
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      have hr1 : r < 1 := by
        have hlt : u₀ < Real.exp (u₀ - 1) := by
          simpa using Real.add_one_lt_exp (sub_lt_zero.2 hu₀1).ne
        have hmul : u₀ * Real.exp (-u₀) < Real.exp (u₀ - 1) * Real.exp (-u₀) :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
        rw [← Real.exp_add, show u₀ - 1 + -u₀ = -1 by ring] at hmul
        calc r = Real.exp 1 * (u₀ * Real.exp (-u₀)) := by dsimp [r]; ring
          _ < Real.exp 1 * Real.exp (-1) := mul_lt_mul_of_pos_left hmul (Real.exp_pos 1)
          _ = 1 := by rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos 1).ne']
      have hmono_w : MonotoneOn (fun w : ℝ ↦ w * Real.exp (-w)) (Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (Continuous.continuousOn (by fun_prop))
          (fun w _ ↦ ((hasDerivAt_id w).mul
            (hasDerivAt_neg w).exp).differentiableAt.differentiableWithinAt) fun w hw ↦ ?_
        rw [interior_Icc] at hw
        have hd : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x)) ((1 - w) * Real.exp (-w)) w := by
          have h := (hasDerivAt_id w).mul (hasDerivAt_neg w).exp
          refine h.congr_deriv ?_; simp; ring
        rw [hd.deriv]; exact mul_nonneg (sub_nonneg.2 hw.2.le) (Real.exp_pos _).le
      refine spatialRecSeq_sol_of_majorant hG h0 hmono hM10 hT₀0
        (a := fun k ↦ M10 * Real.exp 1 * r ^ ((k : ℕ) - 1))
        (fun k ↦ by positivity)
        (fun m ↦ by simpa [mul_left_comm, mul_assoc] using
          (summable_pnat_pow_mul_geom hr0 hr1 m).mul_left (M10 * Real.exp 1))
        fun t ht k ↦ ?_
      have heq : (fun x : S ↦ spatialRecSeq G lam0 t k x) =
          fun x ↦ borelTannerSol lam0 pbar t k x :=
        funext fun x ↦ spatialRecSeq_eq_borelTannerSol hG h0 hmono hM10 hp_const ht.1 k x
      rw [heq]
      simp_rw [borelTannerSol_def]
      rw [hM10.summable.tsum_mul_right, hM10.tsum_eq]
      set u : ℝ := pbar * t
      have hu0 : 0 ≤ u := mul_nonneg hp0 ht.1
      have hu_le : u ≤ u₀ := mul_le_mul_of_nonneg_left ht.2 hp0
      have hwu : u * Real.exp (-u) ≤ u₀ * Real.exp (-u₀) :=
        hmono_w ⟨hu0, hu_le.trans hu₀1.le⟩ ⟨hu₀0, hu₀1.le⟩ hu_le
      have hk_exp := cayley_coeff_le_exp k
      have hexp_pow : Real.exp (k : ℕ) = Real.exp 1 * (Real.exp 1) ^ ((k : ℕ) - 1) := by
        have hk1 : 1 ≤ (k : ℕ) := k.pos
        conv_lhs => rw [show (k : ℕ) = 1 + ((k : ℕ) - 1) by omega]
        rw [Nat.cast_add, Nat.cast_one, Real.exp_add,
          show (((k : ℕ) - 1 : ℕ) : ℝ) = (((k : ℕ) - 1 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      have hexp_k : Real.exp (-((k : ℕ) : ℝ) * u) =
          Real.exp (-u) * (Real.exp (-u)) ^ ((k : ℕ) - 1) := by
        have hk1 : 1 ≤ (k : ℕ) := k.pos
        have h1 : -((k : ℕ) : ℝ) * u = -u + (((k : ℕ) - 1 : ℕ) : ℝ) * (-u) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        rw [h1, Real.exp_add, Real.exp_nat_mul]
      have hfactor : u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u) ≤
          (u₀ * Real.exp (-u₀)) ^ ((k : ℕ) - 1) := by
        rw [hexp_k, ← mul_assoc, mul_comm (u ^ ((k : ℕ) - 1)) (Real.exp (-u)), mul_assoc,
          ← mul_pow]
        exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg hu0 (Real.exp_pos _).le) _)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 hu0))).trans
          (pow_le_pow_left₀ (mul_nonneg hu0 (Real.exp_pos _).le) hwu _)
      calc M10 * ((((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
              u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * pbar * t))
          = M10 * ((((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
              u ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * u)) := by
            dsimp [u]; rw [mul_assoc (-((k : ℕ) : ℝ)) pbar t]
        _ ≤ M10 * (Real.exp (k : ℕ) * (u₀ * Real.exp (-u₀)) ^ ((k : ℕ) - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hM0
            rw [mul_assoc]
            exact mul_le_mul hk_exp hfactor (mul_nonneg (pow_nonneg hu0 _) (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = M10 * Real.exp 1 * r ^ ((k : ℕ) - 1) := by
            rw [hexp_pow]; dsimp [r]; rw [mul_pow]; ring
  have hcongr (t : ℝ) (ht : 0 ≤ t) (k : ℕ+) (x : S) :
      borelTannerSol lam0 pbar t k x = spatialRecSeq G lam0 t k x :=
    (spatialRecSeq_eq_borelTannerSol hG h0 hmono hM10 hp_const ht k x).symm
  have hsol_on : ∀ T₁ : ℝ, 0 < T₁ → ENNReal.ofReal T₁ ≤ tGel →
      IsSpatialCoagSol G (borelTannerSol lam0 pbar) T₁ := by
    intro T₁ hT₁ hT₁_gel
    have hT₀_pkg (t : ℝ) (ht : t ∈ Ico 0 T₁) := by
      set T₀ := (t + T₁) / 2
      have hT₀0 : 0 ≤ T₀ := by dsimp [T₀]; linarith [ht.1, hT₁]
      have hT₀_lt : T₀ < T₁ := by dsimp [T₀]; linarith [ht.2]
      have hT₀_gel : ENNReal.ofReal T₀ < tGel :=
        (ENNReal.ofReal_lt_ofReal_iff hT₁).2 hT₀_lt |>.trans_le hT₁_gel
      exact hpkg_T T₀ hT₀0 hT₀_gel
    refine ⟨fun t ht i x ↦ ?_, fun t ht i x ↦ ?_, fun t ht x y ↦ ?_, fun t ht x ↦ ?_,
      fun t ht i x ↦ ?_⟩
    · rw [hcongr t ht.1]
      exact (hT₀_pkg t ht).2.1.1 t ⟨ht.1, by linarith [ht.2]⟩ i x
    · have hs := (hT₀_pkg t ht).2.1.2.1 t ⟨ht.1, by linarith [ht.2]⟩ i x
      exact hs.congr fun y ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [hcongr t ht.1]
    · have hs := (hT₀_pkg t ht).2.1.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ x y
      exact hs.congr fun j ↦ by rw [hcongr t ht.1]
    · have hs := (hT₀_pkg t ht).2.1.2.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ x
      refine hs.congr fun y ↦ tsum_congr fun j ↦ by rw [hcongr t ht.1]
    · set T₀ := (t + T₁) / 2
      have hdt := (hT₀_pkg t ht).2.1.2.2.2.2 t ⟨ht.1, by linarith [ht.2]⟩ i x
      have h_ev : (fun s ↦ borelTannerSol lam0 pbar s i x) =ᶠ[𝓝[Ico 0 T₁] t]
          fun s ↦ spatialRecSeq G lam0 s i x := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hcongr s hs.1 i x
      have h_sub : Ico 0 T₀ ∈ 𝓝[Ico 0 T₁] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ico 0 T₁)
          (Iio_mem_nhds (by dsimp [T₀]; linarith [ht.2]))) fun s hs ↦ ⟨hs.1.1, hs.2⟩
      have hdt' := (hdt.mono_of_mem_nhdsWithin h_sub).congr_of_eventuallyEq h_ev (hcongr t ht.1 i x)
      refine hdt'.congr_deriv ?_
      rw [spatialCoagRHS_def, spatialCoagRHS_def, spatialCoagGain_def, spatialCoagGain_def,
        spatialCoagLoss_def, spatialCoagLoss_def]
      congr 1
      · refine tsum_congr fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcongr t ht.1, hcongr t ht.1]
      · rw [hcongr t ht.1]; congr 1; refine tsum_congr fun y ↦ tsum_congr fun j ↦ ?_
        rw [hcongr t ht.1]
  have hctrl_on : ∀ T₀ : ℝ, 0 ≤ T₀ → ENNReal.ofReal T₀ < tGel →
      (∀ m : ℕ, HasSumUniformlyOn (fun x t ↦ localMoment (borelTannerSol lam0 pbar) m x t)
        (fun t ↦ globalMoment (borelTannerSol lam0 pbar) m t) (Icc 0 T₀)) ∧
      HasUniformFirstMomentControl G (borelTannerSol lam0 pbar) T₀ ∧
      HasUniformSecondMomentControl G (borelTannerSol lam0 pbar) T₀ := by
    intro T₀ hT₀0 hT₀
    have hp := hpkg_T T₀ hT₀0 hT₀
    have heq_loc (m : ℕ) (x : S) (t : ℝ) (ht : 0 ≤ t) :
        localMoment (borelTannerSol lam0 pbar) m x t =
          localMoment (spatialRecSeq G lam0) m x t := by
      rw [localMoment_def, localMoment_def]; exact tsum_congr fun k ↦ by rw [hcongr t ht]
    have heq_glob (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
        globalMoment (borelTannerSol lam0 pbar) m t =
          globalMoment (spatialRecSeq G lam0) m t := by
      rw [globalMoment_def, globalMoment_def]; exact tsum_congr fun x ↦ heq_loc m x t ht
    refine ⟨fun m ↦ ?_, ⟨fun t ht x ↦ ?_, fun x T hT ↦ ?_, fun x ↦ ?_⟩,
      ⟨fun t ht ↦ ?_, fun T hT ↦ ?_, fun x ↦ ?_⟩⟩
    · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
      exact (hp.1 m).tendstoUniformlyOn.congr (Eventually.of_forall fun F t ht ↦
        Finset.sum_congr rfl fun x _ ↦ (heq_loc m x t ht.1).symm)
        |>.congr_right fun t ht ↦ (heq_glob m t ht.1).symm
    · have h1 := hp.2.2.1.1 t ht x
      simpa only [localMomentENN_def, hcongr t ht.1] using h1
    · obtain ⟨C, hC⟩ := hp.2.2.1.2.1 x T hT
      refine ⟨C, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [heq_loc 2 x t ht.1]
      exact hC ⟨t, ht, rfl⟩
    · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
      exact (hp.2.2.1.2.2 x).tendstoUniformlyOn.congr
        (Eventually.of_forall fun F t ht ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [heq_loc 2 x t ht.1, heq_loc 1 y t ht.1])
        |>.congr_right fun t ht ↦ tsum_congr fun y ↦ by
          rw [heq_loc 2 x t ht.1, heq_loc 1 y t ht.1]
    · have h1 := hp.2.2.2.1 t ht
      simpa only [globalMomentENN_def, localMomentENN_def, hcongr t ht.1] using h1
    · obtain ⟨C, hC⟩ := hp.2.2.2.2.1 T hT
      refine ⟨C, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [heq_glob 2 t ht.1]
      exact hC ⟨t, ht, rfl⟩
    · rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
      exact (hp.2.2.2.2.2 x).tendstoUniformlyOn.congr
        (Eventually.of_forall fun F t ht ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [heq_loc 2 x t ht.1, heq_loc 2 y t ht.1])
        |>.congr_right fun t ht ↦ tsum_congr fun y ↦ by
          rw [heq_loc 2 x t ht.1, heq_loc 2 y t ht.1]
  have hm2_eq : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tGel →
      globalMoment (borelTannerSol lam0 pbar) 2 t = M10 / (1 - pbar * t) := by
    intro t ht ht_gel
    have hu0 : 0 ≤ pbar * t := mul_nonneg hp0 ht
    have hu1 : pbar * t < 1 := by
      rcases hp0.eq_or_lt with rfl | hp_pos
      · norm_num
      · have htGel_eq : tGel = ENNReal.ofReal pbar⁻¹ := by simp [tGel, hp_pos]
        have ht_lt' : t < pbar⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hp_pos)).1
          (htGel_eq ▸ ht_gel)
        calc pbar * t < pbar * pbar⁻¹ := mul_lt_mul_of_pos_left ht_lt' hp_pos
          _ = 1 := mul_inv_cancel₀ hp_pos.ne'
    obtain ⟨hsum_u, htsum_u⟩ := borelTanner_sizeTwo_sum hu0 hu1
    have hloc (x : S) : localMoment (borelTannerSol lam0 pbar) 2 x t =
        lam0 1 x * (1 - pbar * t)⁻¹ := by
      rw [localMoment_def]
      have heq_k (k : ℕ+) : ((k : ℕ) : ℝ) ^ 2 * borelTannerSol lam0 pbar t k x =
          lam0 1 x * (((k : ℕ) : ℝ) ^ 2 *
            (((k : ℕ) : ℝ) ^ ((k : ℕ) - 2) / ((k : ℕ).factorial : ℝ)) *
            (pbar * t) ^ ((k : ℕ) - 1) * Real.exp (-((k : ℕ) : ℝ) * (pbar * t))) := by
        rw [borelTannerSol_def, ← mul_assoc (-((k : ℕ) : ℝ)) pbar t]; ring
      simp_rw [heq_k, hsum_u.tsum_mul_left, htsum_u]
    rw [globalMoment_def]
    simp_rw [hloc, hM10.summable.tsum_mul_right, hM10.tsum_eq, div_eq_mul_inv]
  refine ⟨hsol_on, hctrl_on, hm2_eq, fun hp_pos hM_pos ↦ ?_⟩
  have hev : ∀ᶠ t in 𝓝[<] pbar⁻¹,
      globalMoment (borelTannerSol lam0 pbar) 2 t = M10 * (1 - pbar * t)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT (inv_pos.2 hp_pos)] with t ht
    rw [hm2_eq t ht.1.le (by
      simp only [tGel, hp_pos, ↓reduceIte, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hp_pos)]
      exact ht.2), div_eq_mul_inv]
  have hlim_den : Tendsto (fun t : ℝ ↦ 1 - pbar * t) (𝓝[<] pbar⁻¹) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousWithinAt (fun t : ℝ ↦ 1 - pbar * t) (Iio pbar⁻¹) pbar⁻¹ :=
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - pbar * t) pbar⁻¹).continuousWithinAt
      simpa [mul_inv_cancel₀ hp_pos.ne'] using hc.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hlt : pbar * t < 1 := by
        calc pbar * t < pbar * pbar⁻¹ := mul_lt_mul_of_pos_left ht hp_pos
          _ = 1 := mul_inv_cancel₀ hp_pos.ne'
      exact sub_pos.2 hlt
  exact ((tendsto_inv_nhdsGT_zero.comp hlim_den).const_mul_atTop hM_pos).congr'
    (hev.mono fun _ h ↦ h.symm)

end BorelTanner

end Coagulation
