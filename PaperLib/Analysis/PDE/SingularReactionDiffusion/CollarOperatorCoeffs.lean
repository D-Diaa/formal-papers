/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarCalculus
public import PaperLib.Analysis.PDE.SingularReactionDiffusion.OuterAsymptoticSeries

import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Curvilinear Collar Operator Coefficients, Decay Rate, and Cauchy Bounds

Defines the curvilinear reaction-diffusion operator coefficients in inward normal--arclength
coordinates $(\rho, \theta)$, proves the exact curvilinear operator pullback identity, and
establishes uniform real-analytic Cauchy factorial bounds for the coefficients, boundary decay
rate $\mu(\theta) = \sqrt{b(X(\theta), Y(\theta))}$, and normal Taylor coefficients:

1. **Collar operator coefficients and decay rate**: `collarDecayRate`, `safeCollarJacobian`,
   `collarB`, `collarC1`, `collarC2`, `collarC3`, and `collarTaylorCoeff`.
2. **Smoothness, $L$-periodicity, operator pullback, and Cauchy bounds**:
   `reactionDiffusionOp2D_comp_collar`, `exists_collarCoeff_factorial_bound`,
   `contDiff_collarTaylorCoeff`, `periodic_collarTaylorCoeff`, `iteratedDeriv_collarTaylorCoeff`,
   `abs_iteratedDeriv_collarTaylorCoeff_le`, and `collarTaylorCoeff_collarB_zero`.

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

/-! ### 0. Internal Factorial, Combinatorial, and Cauchy Calculus Helpers -/

private lemma nat_le_top_enat_bl (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma contDiff_iteratedDeriv_bl (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) := by
  induction k generalizing g with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ k ih => simpa [iteratedDeriv_succ'] using ih hg.deriv'

private lemma iteratedDeriv_add_order (p d : ℕ) (g : ℝ → ℝ) (θ : ℝ) :
    iteratedDeriv p (iteratedDeriv d g) θ = iteratedDeriv (p + d) g θ := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

private lemma iteratedDeriv_sum_bl {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) (p : ℕ) (θ : ℝ) :
    iteratedDeriv p (fun t ↦ ∑ i ∈ s, F i t) θ = ∑ i ∈ s, iteratedDeriv p (F i) θ :=
  iteratedDeriv_fun_sum fun i hi ↦ ((hF i hi).contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p)

private lemma iteratedDeriv_zero_fun_le {B : ℝ} (hB : 0 ≤ B) (p : ℕ) (θ : ℝ) :
    |iteratedDeriv p (fun _ : ℝ ↦ (0 : ℝ)) θ| ≤ B := by
  rcases p with _ | p <;> simpa [iteratedDeriv_const] using hB

private lemma choose_le_two_pow_bl (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.choose_le_two_pow n k

private lemma add_factorial_le_two_pow_mul_bl (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ (2 : ℝ) ^ (a + b) * (a.factorial : ℝ) * (b.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hle : (a + b).factorial ≤ 2 ^ (a + b) * a.factorial * b.factorial := by
    rw [← h]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  exact_mod_cast hle

private lemma choose_mul_factorial_shifted_le_bl {n m : ℕ} (hm : m ≤ n) (N : ℕ) :
    n.choose m * m.factorial * (n - m + N).factorial ≤ (n + N).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N (n - m))
  have h2 := Nat.choose_mul_factorial_mul_factorial hm
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N n)
  rw [Nat.add_sub_cancel_right] at h1 h3
  calc n.choose m * m.factorial * (n - m + N).factorial
      = (n - m + N).choose N * N.factorial *
          (n.choose m * m.factorial * (n - m).factorial) := by rw [← h1]; ring
    _ ≤ (n + N).choose N * N.factorial * n.factorial := by
        rw [h2]; exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.choose_le_choose N (by omega)))
    _ = (n + N).factorial := h3

private lemma sum_half_pow_le_bl (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 2 : ℝ)) ^ i ≤ 2 := by
  have hid : (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, ((1 / 2 : ℝ)) ^ i =
      1 - ((1 / 2 : ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  linarith [show 0 ≤ ((1 / 2 : ℝ)) ^ m by positivity]

private lemma abs_iteratedDeriv_mul_le_shifted {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {Cφ γφ Cψ Bψ : ℝ} (hCφ : 0 ≤ Cφ) (hγφ : 0 ≤ γφ) (hCψ : 0 ≤ Cψ) (hBψ : 0 ≤ Bψ)
    (hγB : 2 * γφ ≤ Bψ) (N p : ℕ) {θ : ℝ}
    (hφ_bd : ∀ r ≤ p, |iteratedDeriv r φ θ| ≤ Cφ * γφ ^ r * (r.factorial : ℝ))
    (hψ_bd : ∀ r ≤ p, |iteratedDeriv r ψ θ| ≤ Cψ * Bψ ^ r * ((r + N).factorial : ℝ)) :
    |iteratedDeriv p (fun s ↦ φ s * ψ s) θ| ≤
      2 * Cφ * Cψ * Bψ ^ p * ((p + N).factorial : ℝ) := by
  rw [iteratedDeriv_fun_mul ((hφ.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))
    ((hψ.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))]
  let M_c : ℝ := Cφ * Cψ * Bψ ^ p * ((p + N).factorial : ℝ)
  have hterm : ∀ r ∈ Finset.range (p + 1),
      |(p.choose r : ℝ) * iteratedDeriv r φ θ * iteratedDeriv (p - r) ψ θ| ≤
        M_c * ((1 / 2 : ℝ)) ^ r := fun r hr ↦ by
    have hle : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have hpow : γφ ^ r * Bψ ^ (p - r) ≤ ((1 / 2 : ℝ)) ^ r * Bψ ^ p :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγφ (show γφ ≤ (1 / 2 : ℝ) * Bψ by linarith) r)
        (pow_nonneg hBψ _)).trans_eq (by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle])
    have hfac : (p.choose r : ℝ) * (r.factorial : ℝ) * ((p - r + N).factorial : ℝ) ≤
        ((p + N).factorial : ℝ) := by exact_mod_cast choose_mul_factorial_shifted_le_bl hle N
    have hmul := mul_le_mul (hφ_bd r hle) (hψ_bd (p - r) (Nat.sub_le p r)) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hCφ (pow_nonneg hγφ _)) (Nat.cast_nonneg _))
    have h1 : (p.choose r : ℝ) * |iteratedDeriv r φ θ| * |iteratedDeriv (p - r) ψ θ| ≤
        (Cφ * Cψ) * (γφ ^ r * Bψ ^ (p - r)) *
          ((p.choose r : ℝ) * (r.factorial : ℝ) * ((p - r + N).factorial : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (p.choose r))
      rw [← mul_assoc] at h2
      exact h2.trans_eq (by ring)
    exact h1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCφ hCψ))
      hfac (by positivity) (by positivity)).trans_eq (by dsimp [M_c]; ring)
  calc |∑ r ∈ Finset.range (p + 1),
          (p.choose r : ℝ) * iteratedDeriv r φ θ * iteratedDeriv (p - r) ψ θ|
      ≤ ∑ r ∈ Finset.range (p + 1), M_c * ((1 / 2 : ℝ)) ^ r :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ M_c * 2 := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          (sum_half_pow_le_bl (p + 1)) (by positivity)
    _ = 2 * Cφ * Cψ * Bψ ^ p * ((p + N).factorial : ℝ) := by dsimp [M_c]; ring

private lemma abs_iteratedDeriv_pow_succ_le {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {Ch γh : ℝ} (hCh : 0 ≤ Ch) (hγh : 0 ≤ γh) {θ : ℝ}
    (hh_bd : ∀ r : ℕ, |iteratedDeriv r h θ| ≤ Ch * γh ^ r * (r.factorial : ℝ))
    (m p : ℕ) :
    |iteratedDeriv p (fun s ↦ h s ^ (m + 1)) θ| ≤
      (2 * Ch) ^ (m + 1) * (2 * γh) ^ p * (p.factorial : ℝ) := by
  induction m generalizing p with
  | zero =>
      simp only [Nat.zero_add, pow_one]
      exact (hh_bd p).trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
        (pow_le_pow_left₀ hγh (by linarith) p) (by positivity) (by positivity))
        (Nat.cast_nonneg _))
  | succ m ih =>
      rw [show (fun s ↦ h s ^ (m + 1 + 1)) = fun s ↦ h s * h s ^ (m + 1) from
        funext fun s ↦ pow_succ' (h s) (m + 1)]
      simpa only [Nat.add_zero, pow_succ' (2 * Ch) (m + 1), mul_assoc] using
        abs_iteratedDeriv_mul_le_shifted hh (hh.pow (m + 1)) hCh hγh
          (pow_nonneg (by positivity) (m + 1)) (by positivity) le_rfl 0 p
          (fun r _ ↦ hh_bd r)
          (fun r _ ↦ by simpa only [Nat.add_zero] using ih r)

private lemma abs_iteratedDeriv_pow_le {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {Ch γh : ℝ} (hCh : 1 ≤ Ch) (hγh : 0 ≤ γh) {θ : ℝ}
    (hh_bd : ∀ r : ℕ, |iteratedDeriv r h θ| ≤ Ch * γh ^ r * (r.factorial : ℝ))
    (k p : ℕ) :
    |iteratedDeriv p (fun s ↦ h s ^ k) θ| ≤
      (2 * Ch) ^ k * (2 * γh) ^ p * (p.factorial : ℝ) := by
  rcases k with _ | m
  · rcases p with _ | p
    · simp
    · simp only [pow_zero, iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte, abs_zero]
      positivity
  · exact abs_iteratedDeriv_pow_succ_le hh (by linarith) hγh hh_bd m p

private lemma comp_1d_cauchy_bound (g f : ℝ → ℝ) {θ : ℝ} {q : ℕ}
    (hg : ContDiffAt ℝ q g (f θ)) (hf : ContDiffAt ℝ q f θ)
    {Cg Ag Cf Bf : ℝ} (hCg : 0 ≤ Cg) (hAg : 0 ≤ Ag) (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf)
    (hg_bd : ∀ l ≤ q, |iteratedDeriv l g (f θ)| ≤ Cg * Ag ^ l * (l.factorial : ℝ))
    (hf_bd : ∀ s, 1 ≤ s → s ≤ q → |iteratedDeriv s f θ| ≤ Cf * Bf ^ s * (s.factorial : ℝ)) :
    |iteratedDeriv q (g ∘ f) θ| ≤
      Cg * (Ag * Cf * Bf + 2 * Bf) ^ q * (q.factorial : ℝ) := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa only [Nat.add_zero] using norm_iteratedFDeriv_comp_le_factorial (N := 0) hg hf
    hCg hAg hCf hBf
    (fun l hl ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hg_bd l hl)
    (fun s hs1 hs2 ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hf_bd s hs1 hs2)

private lemma norm_iteratedFDeriv_le_of_partials_bl {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ) (s : ℕ) {pt : ℝ × ℝ}
    (hbd : ∀ j ∈ Finset.range (s + 1),
      |planarIteratedPartial j (s - j) g pt.1 pt.2| ≤ C * γ ^ s * (s.factorial : ℝ)) :
    ‖iteratedFDeriv ℝ s g pt‖ ≤ C * (4 * γ) ^ s * (s.factorial : ℝ) := by
  have hs2 : ((s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s))
  calc ‖iteratedFDeriv ℝ s g pt‖
      ≤ (2 : ℝ) ^ s * ∑ j ∈ Finset.range (s + 1),
          |planarIteratedPartial j (s - j) g pt.1 pt.2| :=
        norm_iteratedFDeriv_le_sum_planarIteratedPartial hg s pt
    _ ≤ (2 : ℝ) ^ s * (((s + 1 : ℕ) : ℝ) * (C * γ ^ s * (s.factorial : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hbd
    _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ s * (C * γ ^ s * (s.factorial : ℝ))) := by gcongr
    _ = C * (4 * γ) ^ s * (s.factorial : ℝ) := by
        rw [show (4 * γ) = 2 * 2 * γ by ring, mul_pow, mul_pow]; ring

private lemma iteratedDeriv_snd_planarIteratedPartial_fst {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (m q : ℕ) (x y : ℝ) :
    iteratedDeriv q (fun s ↦ planarIteratedPartial m 0 u x s) y =
      planarIteratedPartial m q u x y := by
  have hv := contDiff_planarIteratedPartial hu m 0
  have haux : ∀ r x' y',
      planarIteratedPartial 0 r (fun p ↦ planarIteratedPartial m 0 u p.1 p.2) x' y' =
        planarIteratedPartial m r u x' y' := fun r ↦ by
    induction r with
    | zero => intro x' y'; simp
    | succ r ih =>
        intro x' y'
        rw [planarIteratedPartial_succ_right hv 0 r x' y',
          show (fun p : ℝ × ℝ ↦ planarIteratedPartial 0 r
            (fun z ↦ planarIteratedPartial m 0 u z.1 z.2) p.1 p.2) =
            fun p ↦ planarIteratedPartial m r u p.1 p.2 from funext fun p ↦ ih p.1 p.2,
          ← planarIteratedPartial_succ_right hu m r x' y']
  rw [show iteratedDeriv q (fun s ↦ planarIteratedPartial m 0 u x s) y =
      planarIteratedPartial 0 q (fun p ↦ planarIteratedPartial m 0 u p.1 p.2) x y by
    simp [planarIteratedPartial_def], haux q x y]


/-! ### 1. Collar Operator Coefficients, Boundary Decay Rate, and Analytic Cauchy Bounds -/

section CollarOperatorCoefficients

/-- Smooth positive boundary-layer decay rate
$\mu(\theta) = \sqrt{b_{\mathrm{safe}}(X(\theta), Y(\theta))}$. -/
def collarDecayRate (cb : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (outerSafeReaction cb b (X θ, Y θ))

/-- Pointwise evaluation formula for `collarDecayRate`. -/
lemma collarDecayRate_apply (cb : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (θ : ℝ) :
    collarDecayRate cb b X Y θ = Real.sqrt (outerSafeReaction cb b (X θ, Y θ)) := by rfl

/-- Globally smooth positive modification of `collarJacobian X Y`, equal to $J(\rho, \theta)$
wherever $J(\rho, \theta) \ge 3 / 8$ and bounded below by $1 / 4$ on $\mathbb{R}^2$. -/
def safeCollarJacobian (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  outerSafeReaction (1 / 2) (fun q ↦ collarJacobian X Y q.1 q.2) p

/-- Pointwise evaluation formula for `safeCollarJacobian`. -/
lemma safeCollarJacobian_apply (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    safeCollarJacobian X Y p =
      outerSafeReaction (1 / 2) (fun q ↦ collarJacobian X Y q.1 q.2) p := by rfl

/-- Reaction coefficient pulled back to collar coordinates:
$\tilde{b}(\rho, \theta) = b(\psi(\rho, \theta))$. -/
def collarB (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  b (boundaryCollarMap2D X Y p)

/-- Pointwise evaluation formula for `collarB`. -/
lemma collarB_apply (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    collarB b X Y p = b (boundaryCollarMap2D X Y p) := by rfl

/-- Normal first-order curvilinear coefficient
$c_1(\rho, \theta) = \kappa(\theta) J_{\mathrm{safe}}(\rho, \theta)^{-1}$. -/
def collarC1 (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  collarCurvature X Y p.2 * (safeCollarJacobian X Y p)⁻¹

/-- Pointwise evaluation formula for `collarC1`. -/
lemma collarC1_apply (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    collarC1 X Y p = collarCurvature X Y p.2 * (safeCollarJacobian X Y p)⁻¹ := by rfl

/-- Tangential second-order curvilinear coefficient
$c_2(\rho, \theta) = -J_{\mathrm{safe}}(\rho, \theta)^{-2}$. -/
def collarC2 (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -((safeCollarJacobian X Y p)⁻¹ ^ 2)

/-- Pointwise evaluation formula for `collarC2`. -/
lemma collarC2_apply (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    collarC2 X Y p = -((safeCollarJacobian X Y p)⁻¹ ^ 2) := by rfl

/-- Tangential first-order curvilinear coefficient
$c_3(\rho, \theta) = -\rho \kappa'(\theta) J_{\mathrm{safe}}(\rho, \theta)^{-3}$. -/
def collarC3 (X Y : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -p.1 * deriv (collarCurvature X Y) p.2 * (safeCollarJacobian X Y p)⁻¹ ^ 3

/-- Pointwise evaluation formula for `collarC3`. -/
lemma collarC3_apply (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    collarC3 X Y p =
      -p.1 * deriv (collarCurvature X Y) p.2 * (safeCollarJacobian X Y p)⁻¹ ^ 3 := by rfl

/-- Normal Taylor coefficient $A_n(\theta) = \frac{1}{n!} (\partial_\rho^n A)(0, \theta)$ at
$\rho = 0$. -/
def collarTaylorCoeff (A : ℝ × ℝ → ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  ((n.factorial : ℝ))⁻¹ * planarIteratedPartial n 0 A 0 θ

/-- Pointwise evaluation formula for `collarTaylorCoeff`. -/
lemma collarTaylorCoeff_apply (A : ℝ × ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    collarTaylorCoeff A n θ = ((n.factorial : ℝ))⁻¹ * planarIteratedPartial n 0 A 0 θ := by rfl

/-- Zeroth normal Taylor coefficient evaluates to the boundary trace $A(0, \theta)$. -/
@[simp]
lemma collarTaylorCoeff_zero (A : ℝ × ℝ → ℝ) (θ : ℝ) :
    collarTaylorCoeff A 0 θ = A (0, θ) := by simp [collarTaylorCoeff_apply]

/-- Strict positivity $0 < \mu(\theta)$ of `collarDecayRate` when $c_b > 0$. -/
theorem collarDecayRate_pos {cb : ℝ} (hcb : 0 < cb) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (θ : ℝ) :
    0 < collarDecayRate cb b X Y θ :=
  Real.sqrt_pos.mpr (outerSafeReaction_pos hcb b (X θ, Y θ))

/-- Global $C^\infty$ smoothness of `collarDecayRate` when $c_b > 0$. -/
theorem contDiff_collarDecayRate {cb : ℝ} (hcb : 0 < cb) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (collarDecayRate cb b X Y) := by
  rw [funext (collarDecayRate_apply cb b X Y), contDiff_iff_contDiffAt]
  intro θ
  exact (((contDiff_outerSafeReaction cb hb).comp (hX.prodMk hY)).contDiffAt (x := θ)).sqrt
    (outerSafeReaction_pos hcb b (X θ, Y θ)).ne'

/-- $L$-periodicity of `collarDecayRate` for $L$-periodic boundary curves $(X, Y)$. -/
theorem periodic_collarDecayRate (cb : ℝ) (b : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) :
    Function.Periodic (collarDecayRate cb b X Y) L :=
  fun θ ↦ by simp [collarDecayRate_apply, hX θ, hY θ]

private lemma mod_period_Ico_bl {L : ℝ} (hL : 0 < L) (θ : ℝ) :
    θ - ((⌊θ / L⌋ : ℤ) : ℝ) * L ∈ Ico 0 L :=
  ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (θ / L))],
    by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (θ / L))]⟩

private lemma collar_point_mem_closure {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ρ₀) (θ : ℝ) :
    boundaryCollarMap2D X Y (ρ, θ) ∈ closure Ω := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  let k : ℤ := ⌊θ / L⌋
  let θ' : ℝ := θ - (k : ℝ) * L
  have hθ' : θ' ∈ Ico 0 L := mod_period_Ico_bl hchart.1 θ
  have hper : Function.Periodic (fun t ↦ boundaryCollarMap2D X Y (ρ, t)) L := fun t ↦
    boundaryCollarMap2D_periodic_snd hchart.2.2.2.2.2.2.2.1 hchart.2.2.2.2.2.2.2.2.1 ρ t
  have hψ_eq : boundaryCollarMap2D X Y (ρ, θ) = boundaryCollarMap2D X Y (ρ, θ') := by
    simpa [θ', sub_eq_add_neg, neg_mul] using (hper.int_mul (-k) θ).symm
  rw [hψ_eq]
  rcases eq_or_lt_of_le hρ.1 with rfl | hpos
  · rw [show boundaryCollarMap2D X Y (0, θ') = (X θ', Y θ') by simp [boundaryCollarMap2D_def]]
    exact frontier_subset_closure (hchart.2.2.2.2.2.2.2.2.2.2.2.1 ▸ ⟨θ', hθ', rfl⟩)
  · exact subset_closure (hchart.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨(ρ, θ'), ⟨⟨hpos, hρ.2⟩, hθ'⟩, rfl⟩)

private lemma boundary_point_mem_closure_bl {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (θ : ℝ) :
    (X θ, Y θ) ∈ closure Ω := by
  have hρ₀ := (isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1).2.1
  simpa [boundaryCollarMap2D_def] using collar_point_mem_closure hcol ⟨le_rfl, hρ₀.le⟩ θ

/-- Along an analytic collar curve of $\Omega$, `collarDecayRate` agrees with
$\sqrt{b(X(\theta), Y(\theta))}$. -/
theorem collarDecayRate_eq_sqrt {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (θ : ℝ) :
    collarDecayRate cb b X Y θ = Real.sqrt (b (X θ, Y θ)) := by
  have hlo := reaction_le_on_closure hb hb_lo (boundary_point_mem_closure_bl hcol θ)
  rw [collarDecayRate_apply, outerSafeReaction_eq_of_le hcb (by linarith)]

/-- Along an analytic collar curve of $\Omega$, $\mu(\theta)^2 = b(X(\theta), Y(\theta))$. -/
theorem collarDecayRate_sq_eq {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (θ : ℝ) :
    (collarDecayRate cb b X Y θ) ^ 2 = b (X θ, Y θ) := by
  have hlo := reaction_le_on_closure hb hb_lo (boundary_point_mem_closure_bl hcol θ)
  rw [collarDecayRate_eq_sqrt hcol hb hcb hb_lo θ, Real.sq_sqrt (by linarith)]

/-- Uniform lower bound $\sqrt{c_b} \le \mu(\theta)$ along an analytic collar curve of $\Omega$. -/
theorem sqrt_le_collarDecayRate {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (θ : ℝ) :
    Real.sqrt cb ≤ collarDecayRate cb b X Y θ := by
  rw [collarDecayRate_eq_sqrt hcol hb hcb hb_lo θ]
  exact Real.sqrt_le_sqrt (reaction_le_on_closure hb hb_lo (boundary_point_mem_closure_bl hcol θ))

/-- Global strict positivity $0 < J_{\mathrm{safe}}(\rho, \theta)$ on $\mathbb{R}^2$. -/
theorem safeCollarJacobian_pos (X Y : ℝ → ℝ) (p : ℝ × ℝ) :
    0 < safeCollarJacobian X Y p :=
  outerSafeReaction_pos (by norm_num : (0 : ℝ) < 1 / 2) _ p

private lemma safeCollarJacobian_eq_of_le_bl {X Y : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 3 / 8 ≤ collarJacobian X Y p.1 p.2) :
    safeCollarJacobian X Y p = collarJacobian X Y p.1 p.2 :=
  outerSafeReaction_eq_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)

/-- On $[-\rho_0, \rho_0] \times \mathbb{R}$, `safeCollarJacobian` coincides with
`collarJacobian`. -/
theorem safeCollarJacobian_eq_on_collar {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {ρ : ℝ} (hρ : ρ ∈ Icc (-ρ₀) ρ₀) (θ : ℝ) :
    safeCollarJacobian X Y (ρ, θ) = collarJacobian X Y ρ θ :=
  safeCollarJacobian_eq_of_le_bl (p := (ρ, θ))
    (by linarith [((isAnalyticCollarExtension2D_iff.mp hcol).2.2.1 ρ hρ θ).1])

private lemma collarCurvature_eq_deriv {X Y : ℝ → ℝ} :
    collarCurvature X Y =
      fun θ ↦ deriv X θ * deriv (deriv Y) θ - deriv Y θ * deriv (deriv X) θ := by
  ext θ; simp [collarCurvature_def, iteratedDeriv_succ']

private lemma contDiff_collarCurvature_bl {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (collarCurvature X Y) := by
  rw [collarCurvature_eq_deriv]
  exact (hX.deriv'.mul hY.deriv'.deriv').sub (hY.deriv'.mul hX.deriv'.deriv')

private lemma contDiff_collarJacobian_uncurried {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ collarJacobian X Y q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ collarJacobian X Y q.1 q.2) =
    fun q : ℝ × ℝ ↦ 1 - q.1 * collarCurvature X Y q.2 from
    funext fun q ↦ collarJacobian_def X Y q.1 q.2]
  exact contDiff_const.sub
    (contDiff_fst.mul ((contDiff_collarCurvature_bl hX hY).comp contDiff_snd))

/-- Global $C^\infty$ smoothness of `safeCollarJacobian`. -/
theorem contDiff_safeCollarJacobian {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (safeCollarJacobian X Y) :=
  contDiff_outerSafeReaction (1 / 2) (contDiff_collarJacobian_uncurried hX hY)

/-- Global $C^\infty$ smoothness of `collarB`. -/
theorem contDiff_collarB {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (collarB b X Y) :=
  hb.comp (contDiff_boundaryCollarMap2D hX hY)

/-- Global $C^\infty$ smoothness of `collarC1`. -/
theorem contDiff_collarC1 {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (collarC1 X Y) := by
  rw [funext (collarC1_apply X Y)]
  exact ((contDiff_collarCurvature_bl hX hY).comp contDiff_snd).mul
    ((contDiff_safeCollarJacobian hX hY).inv fun p ↦ (safeCollarJacobian_pos X Y p).ne')

/-- Global $C^\infty$ smoothness of `collarC2`. -/
theorem contDiff_collarC2 {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (collarC2 X Y) := by
  rw [funext (collarC2_apply X Y)]
  exact (((contDiff_safeCollarJacobian hX hY).inv
    fun p ↦ (safeCollarJacobian_pos X Y p).ne').pow 2).neg

/-- Global $C^\infty$ smoothness of `collarC3`. -/
theorem contDiff_collarC3 {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (collarC3 X Y) := by
  rw [funext (collarC3_apply X Y)]
  exact (contDiff_fst.neg.mul ((contDiff_collarCurvature_bl hX hY).deriv'.comp contDiff_snd)).mul
    (((contDiff_safeCollarJacobian hX hY).inv
      fun p ↦ (safeCollarJacobian_pos X Y p).ne').pow 3)

private lemma periodic_collarCurvature_bl {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) :
    Function.Periodic (collarCurvature X Y) L := fun θ ↦ by
  simp [collarCurvature_def, hX.deriv θ, hY.deriv θ, (hX.iteratedDeriv 2) θ,
    (hY.iteratedDeriv 2) θ]

private lemma safeCollarJacobian_periodic_snd {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    safeCollarJacobian X Y (ρ, θ + L) = safeCollarJacobian X Y (ρ, θ) := by
  have hJ : collarJacobian X Y ρ (θ + L) = collarJacobian X Y ρ θ := by
    rw [collarJacobian_def, collarJacobian_def, periodic_collarCurvature_bl hX hY θ]
  simp only [safeCollarJacobian_apply, outerSafeReaction_apply, hJ]

/-- $L$-periodicity of `collarB` in $\theta$. -/
theorem collarB_periodic_snd (b : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    collarB b X Y (ρ, θ + L) = collarB b X Y (ρ, θ) := by
  rw [collarB_apply, boundaryCollarMap2D_periodic_snd hX hY ρ θ, collarB_apply]

/-- $L$-periodicity of `collarC1` in $\theta$. -/
theorem collarC1_periodic_snd {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    collarC1 X Y (ρ, θ + L) = collarC1 X Y (ρ, θ) := by
  simp only [collarC1_apply, safeCollarJacobian_periodic_snd hX hY ρ θ,
    periodic_collarCurvature_bl hX hY θ]

/-- $L$-periodicity of `collarC2` in $\theta$. -/
theorem collarC2_periodic_snd {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    collarC2 X Y (ρ, θ + L) = collarC2 X Y (ρ, θ) := by
  simp only [collarC2_apply, safeCollarJacobian_periodic_snd hX hY ρ θ]

/-- $L$-periodicity of `collarC3` in $\theta$. -/
theorem collarC3_periodic_snd {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ρ θ : ℝ) :
    collarC3 X Y (ρ, θ + L) = collarC3 X Y (ρ, θ) := by
  simp only [collarC3_apply, safeCollarJacobian_periodic_snd hX hY ρ θ,
    (periodic_collarCurvature_bl hX hY).deriv θ]

/-- **Curvilinear reaction-diffusion operator identity** on $[-\rho_0, \rho_0] \times \mathbb{R}$:
for any $v \in C^\infty(\mathbb{R}^2)$, $(-\varepsilon^2 \Delta v + b v)(\psi(\rho, \theta))$
expands in terms of `collarB`, `collarC1`, `collarC2`, and `collarC3`. -/
theorem reactionDiffusionOp2D_comp_collar {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) (ε : ℝ) (b : ℝ × ℝ → ℝ)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) {ρ : ℝ} (hρ : ρ ∈ Icc (-ρ₀) ρ₀) (θ : ℝ) :
    reactionDiffusionOp2D ε b v (boundaryCollarMap2D X Y (ρ, θ)) =
      -ε ^ 2 * planarIteratedPartial 2 0 (v ∘ boundaryCollarMap2D X Y) ρ θ +
        collarB b X Y (ρ, θ) * (v ∘ boundaryCollarMap2D X Y) (ρ, θ) +
        ε ^ 2 * collarC1 X Y (ρ, θ) * planarPartialX (v ∘ boundaryCollarMap2D X Y) ρ θ +
        ε ^ 2 * collarC2 X Y (ρ, θ) *
          planarIteratedPartial 0 2 (v ∘ boundaryCollarMap2D X Y) ρ θ +
        ε ^ 2 * collarC3 X Y (ρ, θ) * planarPartialY (v ∘ boundaryCollarMap2D X Y) ρ θ := by
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hJ_lo : 1 / 2 ≤ collarJacobian X Y ρ θ := (hcol'.2.2.1 ρ hρ θ).1
  rw [reactionDiffusionOp2D_def, collar_laplacian_eq
    (hchart.2.2.2.2.1.of_le (by simp)) (hchart.2.2.2.2.2.1.of_le (by simp))
    hchart.2.2.2.2.2.2.2.2.2.1 (hv.of_le (by simp)) (by linarith)]
  simp only [collarB_apply, collarC1_apply, collarC2_apply, collarC3_apply,
    safeCollarJacobian_eq_on_collar hcol hρ θ, Function.comp_apply]
  ring

private lemma exists_strip_periodic_fderiv_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {L ρ₁ : ℝ} (hL : 0 < L) (hρ₁ : 0 ≤ ρ₁) {A : ℝ × ℝ → F}
    (hA_per : ∀ ρ θ : ℝ, A (ρ, θ + L) = A (ρ, θ))
    (hA_an : ∀ p ∈ Icc 0 ρ₁ ×ˢ Icc 0 L, AnalyticAt ℝ A p) :
    ∃ C > 0, ∃ γ > 0, ∀ s : ℕ, ∀ ρ ∈ Icc 0 ρ₁, ∀ θ : ℝ,
      ‖iteratedFDeriv ℝ s A (ρ, θ)‖ ≤ C * γ ^ s * (s.factorial : ℝ) := by
  let K : Set (ℝ × ℝ) := Icc 0 ρ₁ ×ˢ Icc 0 L
  choose r hr C₀ hC₀ B₀ hB₀ hbd using fun p : K ↦
    _root_.TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hA_an p.1 p.2)
  obtain ⟨t, ht⟩ := (isCompact_Icc.prod isCompact_Icc).elim_finite_subcover
    (fun p : K ↦ ball p.1 (r p)) (fun _ ↦ isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, hρ₁⟩, ⟨le_rfl, hL.le⟩⟩
  have ht_ne : t.Nonempty := by rcases mem_iUnion₂.mp (ht h0_mem) with ⟨i, hi, _⟩; exact ⟨i, hi⟩
  let C : ℝ := t.sup' ht_ne (fun i ↦ C₀ i + 1); let γ : ℝ := t.sup' ht_ne B₀
  have hC_pos : 0 < C := by
    rcases ht_ne with ⟨i, hi⟩
    exact lt_of_lt_of_le (by linarith [hC₀ i]) (Finset.le_sup' (fun j ↦ C₀ j + 1) hi)
  have hγ_pos : 0 < γ := by
    rcases ht_ne with ⟨i, hi⟩
    exact lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (hB₀ i)) (Finset.le_sup' B₀ hi)
  refine ⟨C, hC_pos, γ, hγ_pos, fun s ρ hρ θ ↦ ?_⟩
  let k : ℤ := ⌊θ / L⌋; let θ' : ℝ := θ - (k : ℝ) * L
  have hshift_fn : (fun p : ℝ × ℝ ↦ A (p - (0, (k : ℝ) * L))) = A := funext fun p ↦ by
    have hp_per : Function.Periodic (fun u ↦ A (p.1, u)) L := fun u ↦ hA_per p.1 u
    have hsub : p - (0, (k : ℝ) * L) = (p.1, p.2 + (-k : ℤ) * L) := by
      ext <;> simp [sub_eq_add_neg, neg_mul]
    rw [hsub]; exact hp_per.int_mul (-k) p.2
  have heq_fd : iteratedFDeriv ℝ s A (ρ, θ) = iteratedFDeriv ℝ s A (ρ, θ') := by
    have hc := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := A) s (0, (k : ℝ) * L) (ρ, θ)
    rw [hshift_fn] at hc; simpa [θ', sub_zero] using hc
  rw [heq_fd]
  have hpt'_mem : (ρ, θ') ∈ Icc 0 ρ₁ ×ˢ Icc 0 L :=
    ⟨hρ, Ico_subset_Icc_self (mod_period_Ico_bl hL θ)⟩
  rcases mem_iUnion₂.mp (ht hpt'_mem) with ⟨i, hi, hb⟩
  have hCi : C₀ i ≤ C :=
    (by linarith : C₀ i ≤ C₀ i + 1).trans (Finset.le_sup' (fun j ↦ C₀ j + 1) hi)
  have hBi : B₀ i ≤ γ := Finset.le_sup' B₀ hi
  have := hC₀ i; have : 0 ≤ B₀ i := by linarith [hB₀ i]
  exact (hbd i s (ρ, θ') hb).trans (by gcongr)

private lemma abs_iteratedDeriv_inv_pos_le (l : ℕ) {y c : ℝ} (hc : 0 < c) (hy : c ≤ y) :
    |iteratedDeriv l (fun t : ℝ ↦ t⁻¹) y| ≤ c⁻¹ * (c⁻¹) ^ l * (l.factorial : ℝ) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hc hy
  have heq : ∀ {z : ℝ}, z ≠ 0 →
      iteratedDeriv l (fun t : ℝ ↦ t⁻¹) z = (-1 : ℝ) ^ l * (l.factorial : ℝ) * (z⁻¹) ^ (l + 1) := by
    induction l with
    | zero => intro z _; simp
    | succ l ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv l (fun t : ℝ ↦ t⁻¹) =ᶠ[𝓝 z]
            fun w : ℝ ↦ (-1 : ℝ) ^ l * (l.factorial : ℝ) * (w⁻¹) ^ (l + 1) :=
          Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ hw ↦ ih hw
        have hd := ((hasDerivAt_inv hz).fun_pow (l + 1)).const_mul
          ((-1 : ℝ) ^ l * (l.factorial : ℝ))
        rw [hev.deriv_eq, hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ), inv_pow,
          Nat.add_sub_cancel]
        ring
  rw [heq hy_pos.ne', abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_pow, abs_inv, abs_of_pos hy_pos, pow_succ']
  have hi := inv_anti₀ hc hy
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hi (pow_le_pow_left₀ (by positivity) hi l)
    (by positivity) (by positivity)) (Nat.cast_nonneg _)).trans_eq (by ring)

private def sqrtDerivCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => sqrtDerivCoeff k * (1 / 2 - (k : ℝ))

private lemma abs_sqrtDerivCoeff_le (k : ℕ) : |sqrtDerivCoeff k| ≤ (k.factorial : ℝ) := by
  induction k with
  | zero => simp [sqrtDerivCoeff]
  | succ k ih =>
      rw [sqrtDerivCoeff, abs_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
      exact mul_le_mul ih (by rw [abs_le]; push_cast; constructor <;> linarith)
        (abs_nonneg _) (Nat.cast_nonneg _)

private lemma abs_iteratedDeriv_sqrt_le (k : ℕ) {y : ℝ} (hy : 0 < y) :
    |iteratedDeriv k Real.sqrt y| ≤ Real.sqrt y * (y⁻¹) ^ k * (k.factorial : ℝ) := by
  have heq : ∀ {z : ℝ}, 0 < z →
      iteratedDeriv k Real.sqrt z = sqrtDerivCoeff k * Real.sqrt z * (z⁻¹) ^ k := by
    induction k with
    | zero => intro z _; simp [sqrtDerivCoeff]
    | succ k ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv k Real.sqrt =ᶠ[𝓝 z]
            fun w : ℝ ↦ sqrtDerivCoeff k * Real.sqrt w * (w⁻¹) ^ k :=
          Filter.eventually_of_mem (isOpen_lt continuous_const continuous_id |>.mem_nhds hz)
            fun _ hw ↦ ih hw
        rw [hev.deriv_eq]
        have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := Real.hasDerivAt_sqrt hz.ne'
        have hinv : HasDerivAt (fun w : ℝ ↦ (w⁻¹) ^ k) (-(k : ℝ) * (z⁻¹) ^ (k + 1)) z := by
          rcases k with _ | m
          · simpa using hasDerivAt_const z (1 : ℝ)
          · refine ((hasDerivAt_inv hz.ne').fun_pow (m + 1)).congr_deriv ?_
            rw [inv_pow]; push_cast; ring
        rw [((hsq.const_mul (sqrtDerivCoeff k)).fun_mul hinv).deriv, sqrtDerivCoeff]
        have hsz : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
        have h1 : 1 / (2 * Real.sqrt z) = (1 / 2 : ℝ) * Real.sqrt z * z⁻¹ := by
          field_simp [hsz, hz.ne']; linarith [Real.sq_sqrt hz.le]
        rw [h1, pow_succ' (z⁻¹) k]; ring
  rw [heq hy, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hy),
    abs_of_pos (pow_pos (inv_pos.mpr hy) k)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_sqrtDerivCoeff_le k)
    (Real.sqrt_nonneg y)) (by positivity)).trans_eq (by ring)

private lemma le_sup_cauchy {n : ℕ} [NeZero n] (C γ : Fin n → ℝ)
    (hC : ∀ i, 0 < C i) (hγ : ∀ i, 0 < γ i) (i : Fin n) {k : ℕ} {v : ℝ}
    (hv : v ≤ C i * γ i ^ k * (k.factorial : ℝ)) :
    v ≤ Finset.univ.sup' Finset.univ_nonempty C *
      (Finset.univ.sup' Finset.univ_nonempty γ) ^ k * (k.factorial : ℝ) := by
  have hCi := Finset.le_sup' C (Finset.mem_univ i)
  have hγi := Finset.le_sup' γ (Finset.mem_univ i)
  have hCsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty C := (hC i).le.trans hCi
  have _hγsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty γ := (hγ i).le.trans hγi
  exact hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hCi (pow_le_pow_left₀ (hγ i).le hγi k) (pow_nonneg (hγ i).le k) hCsup)
    (Nat.cast_nonneg _))

/-- **Uniform Cauchy factorial bounds** on $[0, 2\rho_0/3] \times \mathbb{R}$ for `collarB`,
`collarC1`, `collarC2`, `collarC3` and on $\mathbb{R}$ for `collarDecayRate` and
`(2 * collarDecayRate)⁻¹`. -/
theorem exists_collarCoeff_factorial_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ C0 > 0, ∃ γ0 > 0,
      (∀ α₁ α₂ : ℕ, ∀ ρ ∈ Icc 0 (2 * ρ₀ / 3), ∀ θ : ℝ,
        |planarIteratedPartial α₁ α₂ (collarB b X Y) ρ θ| ≤
          C0 * γ0 ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) ∧
        |planarIteratedPartial α₁ α₂ (collarC1 X Y) ρ θ| ≤
          C0 * γ0 ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) ∧
        |planarIteratedPartial α₁ α₂ (collarC2 X Y) ρ θ| ≤
          C0 * γ0 ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) ∧
        |planarIteratedPartial α₁ α₂ (collarC3 X Y) ρ θ| ≤
          C0 * γ0 ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ)) ∧
      (∀ q : ℕ, ∀ θ : ℝ,
        |iteratedDeriv q (collarDecayRate cb b X Y) θ| ≤
          C0 * γ0 ^ q * (q.factorial : ℝ) ∧
        |iteratedDeriv q (fun s ↦ (2 * collarDecayRate cb b X Y s)⁻¹) θ| ≤
          C0 * γ0 ^ q * (q.factorial : ℝ)) := by
  have hcol' := isAnalyticCollarExtension2D_iff.mp hcol
  have hchart := isBoundaryCollarChart2D_iff.mp hcol'.1
  have hL := hchart.1; have hρ₀ := hchart.2.1
  have hX_an := hchart.2.2.1; have hY_an := hchart.2.2.2.1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  have hX_per := hchart.2.2.2.2.2.2.2.1; have hY_per := hchart.2.2.2.2.2.2.2.2.1
  rcases hbf with ⟨_, _, _, _, Cb, hCb, γb, hγb, _, _, hb_cd, _, _, hb_bd, _⟩
  let ρ₁ : ℝ := 2 * ρ₀ / 3; have hρ₁_nn : 0 ≤ ρ₁ := by dsimp [ρ₁]; positivity
  have hκ_an : AnalyticOnNhd ℝ (collarCurvature X Y) univ := by
    rw [collarCurvature_eq_deriv]
    exact (hX_an.deriv.mul hY_an.deriv.deriv).sub (hY_an.deriv.mul hX_an.deriv.deriv)
  have hJ_an : ∀ p : ℝ × ℝ, AnalyticAt ℝ (fun q : ℝ × ℝ ↦ collarJacobian X Y q.1 q.2) p :=
    fun p ↦ by
      rw [show (fun q : ℝ × ℝ ↦ collarJacobian X Y q.1 q.2) =
          fun q ↦ 1 - q.1 * collarCurvature X Y q.2 from funext fun q ↦ collarJacobian_def _ _ _ _]
      exact analyticAt_const.sub (analyticAt_fst.mul ((hκ_an p.2 (mem_univ _)).comp analyticAt_snd))
  have hJinv_an : ∀ p ∈ Icc 0 ρ₁ ×ˢ Icc 0 L,
      AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (safeCollarJacobian X Y q)⁻¹) p := fun p hp ↦ by
    have hJ_lo := (hcol'.2.2.1 p.1 ⟨by linarith [hp.1.1],
      by dsimp [ρ₁] at hp; linarith [hp.1.2]⟩ p.2).1
    have hopen : IsOpen {q : ℝ × ℝ | 3 / 8 < collarJacobian X Y q.1 q.2} :=
      isOpen_lt continuous_const (contDiff_collarJacobian_uncurried hX_cd hY_cd).continuous
    have hev : (fun q : ℝ × ℝ ↦ (collarJacobian X Y q.1 q.2)⁻¹) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ ↦ (safeCollarJacobian X Y q)⁻¹ :=
      Filter.eventually_of_mem (hopen.mem_nhds (show 3 / 8 < _ by linarith)) fun q hq ↦
        congrArg Inv.inv (safeCollarJacobian_eq_of_le_bl (le_of_lt hq)).symm
    exact ((hJ_an p).inv (by linarith)).congr hev
  obtain ⟨CC1, hCC1, γC1, hγC1, hC1_fd⟩ := exists_strip_periodic_fderiv_bound hL hρ₁_nn
    (collarC1_periodic_snd hX_per hY_per) fun p hp ↦ by
      rw [funext (collarC1_apply X Y)]
      exact ((hκ_an p.2 (mem_univ _)).comp analyticAt_snd).mul (hJinv_an p hp)
  obtain ⟨CC2, hCC2, γC2, hγC2, hC2_fd⟩ := exists_strip_periodic_fderiv_bound hL hρ₁_nn
    (collarC2_periodic_snd hX_per hY_per) fun p hp ↦ by
      rw [funext (collarC2_apply X Y)]; exact ((hJinv_an p hp).pow 2).neg
  obtain ⟨CC3, hCC3, γC3, hγC3, hC3_fd⟩ := exists_strip_periodic_fderiv_bound hL hρ₁_nn
    (collarC3_periodic_snd hX_per hY_per) fun p hp ↦ by
      rw [funext (collarC3_apply X Y)]
      exact (analyticAt_fst.neg.mul ((hκ_an.deriv p.2 (mem_univ _)).comp analyticAt_snd)).mul
        ((hJinv_an p hp).pow 3)
  obtain ⟨Cψ, hCψ, γψ, hγψ, hψ_fd⟩ := exists_strip_periodic_fderiv_bound hL hρ₁_nn
    (boundaryCollarMap2D_periodic_snd hX_per hY_per) fun p _ ↦ by
      rw [show boundaryCollarMap2D X Y =
          fun q : ℝ × ℝ ↦ (X q.2 - q.1 * deriv Y q.2, Y q.2 + q.1 * deriv X q.2) from
        funext fun q ↦ boundaryCollarMap2D_def X Y q.1 q.2]
      exact (((hX_an p.2 (mem_univ _)).comp analyticAt_snd).sub
        (analyticAt_fst.mul ((hY_an.deriv p.2 (mem_univ _)).comp analyticAt_snd))).prod
        (((hY_an p.2 (mem_univ _)).comp analyticAt_snd).add
          (analyticAt_fst.mul ((hX_an.deriv p.2 (mem_univ _)).comp analyticAt_snd)))
  let CB : ℝ := Cb; let γB : ℝ := (4 * γb) * Cψ * γψ + 2 * γψ
  have hB_cd := contDiff_collarB hb_cd hX_cd hY_cd
  have hψ_cd := contDiff_boundaryCollarMap2D hX_cd hY_cd
  have hB_bd : ∀ α₁ α₂, ∀ ρ ∈ Icc 0 ρ₁, ∀ θ,
      |planarIteratedPartial α₁ α₂ (collarB b X Y) ρ θ| ≤
        CB * γB ^ (α₁ + α₂) * ((α₁ + α₂).factorial : ℝ) := fun α₁ α₂ ρ hρ θ ↦ by
    let m : ℕ := α₁ + α₂
    have hpt_cl := collar_point_mem_closure hcol ⟨hρ.1, by dsimp [ρ₁] at hρ; linarith [hρ.2]⟩ θ
    have hb_fd : ∀ l ≤ m, ‖iteratedFDeriv ℝ l b (boundaryCollarMap2D X Y (ρ, θ))‖ ≤
        Cb * (4 * γb) ^ l * ((l + 0).factorial : ℝ) := fun l _ ↦ by
      simpa only [Nat.add_zero] using norm_iteratedFDeriv_le_of_partials_bl hb_cd hCb.le hγb.le l
        fun j hj ↦ by
          have hjs : j + (l - j) = l :=
            Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          simpa only [hjs] using abs_planarIteratedPartial_le_on_closure hb_cd
            (fun q hq ↦ hb_bd j (l - j) q hq) hpt_cl
    have hfd_le := norm_iteratedFDeriv_comp_le_factorial
      ((hb_cd.contDiffAt (x := boundaryCollarMap2D X Y (ρ, θ))).of_le (nat_le_top_enat_bl m))
      ((hψ_cd.contDiffAt (x := (ρ, θ))).of_le (nat_le_top_enat_bl m))
      hCb.le (by positivity) hCψ.le hγψ.le hb_fd (fun s _ _ ↦ hψ_fd s ρ hρ θ)
    simp only [Nat.add_zero] at hfd_le
    exact (abs_planarIteratedPartial_le_norm_iteratedFDeriv hB_cd α₁ α₂ ρ θ).trans hfd_le
  let g_tr : ℝ → ℝ := fun s ↦ collarB b X Y (0, s)
  have hg_tr_cd : ContDiff ℝ (⊤ : ℕ∞) g_tr :=
    hB_cd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hg_tr_bd : ∀ s θ, |iteratedDeriv s g_tr θ| ≤ CB * γB ^ s * (s.factorial : ℝ) := fun s θ ↦ by
    rw [show iteratedDeriv s g_tr θ = planarIteratedPartial 0 s (collarB b X Y) 0 θ by
      simp [planarIteratedPartial_def, g_tr]]
    simpa using hB_bd 0 s 0 ⟨le_rfl, hρ₁_nn⟩ θ
  let Cμ : ℝ := Real.sqrt Cb; let γμ : ℝ := cb⁻¹ * CB * γB + 2 * γB
  have hμ_bd : ∀ q θ, |iteratedDeriv q (collarDecayRate cb b X Y) θ| ≤
      Cμ * γμ ^ q * (q.factorial : ℝ) := fun q θ ↦ by
    have hpt_cl := boundary_point_mem_closure_bl hcol θ
    have hg_lo : cb ≤ g_tr θ := by
      simpa [g_tr, collarB_apply, boundaryCollarMap2D_def] using
        reaction_le_on_closure hb_cd hb_lo hpt_cl
    have hg_hi : g_tr θ ≤ Cb := by
      have habs : |b (X θ, Y θ)| ≤ Cb := by
        simpa using abs_planarIteratedPartial_le_on_closure hb_cd
          (fun pt hpt ↦ hb_bd 0 0 pt hpt) hpt_cl
      have heq0 : g_tr θ = b (X θ, Y θ) := by simp [g_tr, collarB_apply, boundaryCollarMap2D_def]
      linarith [(abs_le.mp habs).2]
    have hg_pos : 0 < g_tr θ := lt_of_lt_of_le hcb hg_lo
    rw [show collarDecayRate cb b X Y = Real.sqrt ∘ g_tr from funext fun s ↦ by
      rw [Function.comp_apply, collarDecayRate_eq_sqrt hcol hb_cd hcb hb_lo s]
      simp [g_tr, collarB_apply, boundaryCollarMap2D_def]]
    exact comp_1d_cauchy_bound Real.sqrt g_tr
      ((contDiffAt_id.sqrt hg_pos.ne').of_le (nat_le_top_enat_bl q))
      ((hg_tr_cd.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl q))
      (by positivity) (by positivity) hCb.le (by positivity)
      (fun l _ ↦ (abs_iteratedDeriv_sqrt_le l hg_pos).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul (Real.sqrt_le_sqrt hg_hi)
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ hcb hg_lo) l)
          (by positivity) (by positivity)) (Nat.cast_nonneg _))
      (fun s _ _ ↦ hg_tr_bd s θ)
  let Ch : ℝ := (2 * Real.sqrt cb)⁻¹; let γh : ℝ := (Real.sqrt cb)⁻¹ * Cμ * γμ + 2 * γμ
  have hμ_cd := contDiff_collarDecayRate hcb hb_cd hX_cd hY_cd
  have hh_bd : ∀ q θ, |iteratedDeriv q (fun s ↦ (2 * collarDecayRate cb b X Y s)⁻¹) θ| ≤
      Ch * γh ^ q * (q.factorial : ℝ) := fun q θ ↦ by
    have hμ_lo := sqrt_le_collarDecayRate hcol hb_cd hcb hb_lo θ
    have hscb_pos : 0 < Real.sqrt cb := Real.sqrt_pos.mpr hcb
    have hμ_pos : 0 < collarDecayRate cb b X Y θ := lt_of_lt_of_le hscb_pos hμ_lo
    rw [show (fun s ↦ (2 * collarDecayRate cb b X Y s)⁻¹) =
        fun s ↦ 2⁻¹ * ((fun y : ℝ ↦ y⁻¹) ∘ collarDecayRate cb b X Y) s from
        funext fun s ↦ by rw [mul_inv, Function.comp_apply],
      iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have h1 := comp_1d_cauchy_bound (fun y : ℝ ↦ y⁻¹) (collarDecayRate cb b X Y)
      (contDiffAt_inv ℝ hμ_pos.ne') ((hμ_cd.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl q))
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun l _ ↦ abs_iteratedDeriv_inv_pos_le l hscb_pos hμ_lo) (fun s _ _ ↦ hμ_bd s θ)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by dsimp [Ch]; rw [mul_inv]; ring)
  let C_vec : Fin 6 → ℝ := ![CB, CC1, CC2, CC3, Cμ, Ch]
  let γ_vec : Fin 6 → ℝ := ![γB, γC1, γC2, γC3, γμ, γh]
  have hCv : ∀ i, 0 < C_vec i := fun i ↦ by fin_cases i <;> dsimp [C_vec, CB, Cμ, Ch] <;> positivity
  have hγv : ∀ i, 0 < γ_vec i := fun i ↦ by
    fin_cases i <;> dsimp [γ_vec, γB, γμ, γh, CB, Cμ] <;> positivity
  refine ⟨Finset.univ.sup' Finset.univ_nonempty C_vec,
    lt_of_lt_of_le (hCv 0) (Finset.le_sup' C_vec (Finset.mem_univ 0)),
    Finset.univ.sup' Finset.univ_nonempty γ_vec,
    lt_of_lt_of_le (hγv 0) (Finset.le_sup' γ_vec (Finset.mem_univ 0)),
    ⟨fun α₁ α₂ ρ hρ θ ↦ ?_, fun q θ ↦ ?_⟩⟩
  · exact ⟨le_sup_cauchy C_vec γ_vec hCv hγv 0 (hB_bd α₁ α₂ ρ hρ θ),
      le_sup_cauchy C_vec γ_vec hCv hγv 1
        ((abs_planarIteratedPartial_le_norm_iteratedFDeriv
          (contDiff_collarC1 hX_cd hY_cd) α₁ α₂ ρ θ).trans (hC1_fd (α₁ + α₂) ρ hρ θ)),
      le_sup_cauchy C_vec γ_vec hCv hγv 2
        ((abs_planarIteratedPartial_le_norm_iteratedFDeriv
          (contDiff_collarC2 hX_cd hY_cd) α₁ α₂ ρ θ).trans (hC2_fd (α₁ + α₂) ρ hρ θ)),
      le_sup_cauchy C_vec γ_vec hCv hγv 3
        ((abs_planarIteratedPartial_le_norm_iteratedFDeriv
          (contDiff_collarC3 hX_cd hY_cd) α₁ α₂ ρ θ).trans (hC3_fd (α₁ + α₂) ρ hρ θ))⟩
  · exact ⟨le_sup_cauchy C_vec γ_vec hCv hγv 4 (hμ_bd q θ),
      le_sup_cauchy C_vec γ_vec hCv hγv 5 (hh_bd q θ)⟩

/-- Global $C^\infty$ smoothness of `collarTaylorCoeff A n` for smooth $A$. -/
theorem contDiff_collarTaylorCoeff {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (collarTaylorCoeff A n) := by
  rw [show collarTaylorCoeff A n = fun θ ↦ ((n.factorial : ℝ))⁻¹ *
      (fun p : ℝ × ℝ ↦ planarIteratedPartial n 0 A p.1 p.2) (0, θ) from
    funext (collarTaylorCoeff_apply A n)]
  exact contDiff_const.mul ((contDiff_planarIteratedPartial hA n 0).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))

/-- $L$-periodicity of `collarTaylorCoeff A n` when $A$ is $L$-periodic in $\theta$. -/
theorem periodic_collarTaylorCoeff {A : ℝ × ℝ → ℝ} {L : ℝ}
    (hA : ∀ ρ θ : ℝ, A (ρ, θ + L) = A (ρ, θ)) (n : ℕ) :
    Function.Periodic (collarTaylorCoeff A n) L := fun θ ↦ by
  rw [collarTaylorCoeff_apply, collarTaylorCoeff_apply,
    planarIteratedPartial_periodic_snd hA n 0 0 θ]

/-- Exact derivative formula $\partial_\theta^q A_n(\theta) = \frac{1}{n!}
(\partial_\rho^n \partial_\theta^q A)(0, \theta)$ for smooth $A$. -/
theorem iteratedDeriv_collarTaylorCoeff {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (n q : ℕ) (θ : ℝ) :
    iteratedDeriv q (collarTaylorCoeff A n) θ =
      ((n.factorial : ℝ))⁻¹ * planarIteratedPartial n q A 0 θ := by
  rw [funext (collarTaylorCoeff_apply A n), iteratedDeriv_const_mul_field,
    iteratedDeriv_snd_planarIteratedPartial_fst hA n q 0 θ]

/-- Cauchy derivative bound $|\partial_\theta^q A_n(\theta)| \le C_0 (2 \gamma_0)^n
(2 \gamma_0)^q q!$ deduced from planar Cauchy bounds on $A$ at $\rho = 0$. -/
theorem abs_iteratedDeriv_collarTaylorCoeff_le {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {C0 γ0 : ℝ} (hC0 : 0 ≤ C0) (hγ0 : 0 ≤ γ0) (n q : ℕ) {θ : ℝ}
    (hbd : |planarIteratedPartial n q A 0 θ| ≤
      C0 * γ0 ^ (n + q) * ((n + q).factorial : ℝ)) :
    |iteratedDeriv q (collarTaylorCoeff A n) θ| ≤
      C0 * (2 * γ0) ^ n * (2 * γ0) ^ q * (q.factorial : ℝ) := by
  rw [iteratedDeriv_collarTaylorCoeff hA n q θ, abs_mul,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n)))]
  have hfac_eq : ((n.factorial : ℝ))⁻¹ * ((n + q).factorial : ℝ) =
      ((n + q).choose n : ℝ) * (q.factorial : ℝ) := by
    have h : (n + q).choose n * n.factorial * q.factorial = (n + q).factorial := by
      have h' := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n q)
      rwa [Nat.add_sub_cancel_left] at h'
    have h' : ((n + q).choose n : ℝ) * (q.factorial : ℝ) * (n.factorial : ℝ) =
        ((n + q).factorial : ℝ) := by exact_mod_cast (by linarith : _ = (n + q).factorial)
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn_ne]; linarith
  calc ((n.factorial : ℝ))⁻¹ * |planarIteratedPartial n q A 0 θ|
      ≤ ((n.factorial : ℝ))⁻¹ * (C0 * γ0 ^ (n + q) * ((n + q).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = C0 * γ0 ^ (n + q) * (((n + q).choose n : ℝ) * (q.factorial : ℝ)) := by
        rw [← hfac_eq]; ring
    _ ≤ C0 * γ0 ^ (n + q) * ((2 : ℝ) ^ (n + q) * (q.factorial : ℝ)) := by
        gcongr; exact choose_le_two_pow_bl _ _
    _ = C0 * (2 * γ0) ^ n * (2 * γ0) ^ q * (q.factorial : ℝ) := by
        rw [pow_add γ0 n q, pow_add (2 : ℝ) n q, mul_pow, mul_pow]; ring

/-- Zeroth normal Taylor coefficient of `collarB` equals $\mu(\theta)^2$. -/
theorem collarTaylorCoeff_collarB_zero {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (θ : ℝ) :
    collarTaylorCoeff (collarB b X Y) 0 θ = (collarDecayRate cb b X Y θ) ^ 2 := by
  rw [collarTaylorCoeff_zero, collarB_apply, collarDecayRate_sq_eq hcol hb hcb hb_lo θ]
  simp [boundaryCollarMap2D_def]

end CollarOperatorCoefficients

end PaperLib.SingularReactionDiffusion

end
