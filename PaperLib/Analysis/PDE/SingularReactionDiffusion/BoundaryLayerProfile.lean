/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.CollarOperatorCoeffs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Vishik--Lyusternik Boundary-Layer Profiles, ODE Cancellation, and Coefficient Majorants

Constructs the Vishik--Lyusternik stretched boundary-layer asymptotic expansion
$u_{\mathrm{BL}, M}(\rho, \theta) = \sum_{j = 0}^{2 M + 1} \varepsilon^j
U_j(\rho / \varepsilon, \theta)$ with $U_j(\hat{\rho}, \theta) = P_j(\hat{\rho}, \theta)
e^{-\mu(\theta) \hat{\rho}}$ on an extended real-analytic inward boundary collar chart
$(L, \rho_0, X, Y, \chi)$, verifies smoothness, $L$-periodicity, boundary trace matching,
order-by-order ODE cancellation, and establishes shifted factorial majorant bounds for
$c_{j, l}(\theta)$:

1. **Divided-power recurrence and profiles**: `bdyLayerCoeff`, `bdyLayerForceCoeff`,
   `bdyLayerPoly`, `bdyLayerTerm`, `bdyLayerSeries`, `bdyLayerSeries_zero_fst`, and
   `bdyLayerTerm_ode_eq`.
2. **Shifted factorial majorant bounds**: `exists_bdyLayerCoeff_factorial_bound`.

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

/-! ### 2. Divided-Power Profile Recurrence and Order-by-Order PDE Cancellation -/

section DividedPowerRecurrence

private def shiftDividedPower (s K : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if s ≤ m ∧ m - s ≤ K then ((m.factorial / (m - s).factorial : ℕ) : ℝ) * a (m - s) else 0

private def bdyLayerForceTerm1 (cb : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    (n K : ℕ) (ck : ℕ → ℝ → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  (-collarTaylorCoeff (collarB b X Y) n θ) * shiftDividedPower n K (fun l ↦ ck l θ) m +
    (-collarTaylorCoeff (collarC1 X Y) (n - 1) θ) *
      shiftDividedPower (n - 1) K (fun l ↦ ck (l + 1) θ) m +
    (collarTaylorCoeff (collarC1 X Y) (n - 1) θ * collarDecayRate cb b X Y θ) *
      shiftDividedPower (n - 1) K (fun l ↦ ck l θ) m

private def bdyLayerForceTerm2 (cb : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    (n K : ℕ) (ck : ℕ → ℝ → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  let μ := collarDecayRate cb b X Y
  let c3 := collarTaylorCoeff (collarC3 X Y) (n - 2) θ
  let c2 := collarTaylorCoeff (collarC2 X Y) (n - 2) θ
  (-c3) * shiftDividedPower (n - 2) K (fun l ↦ iteratedDeriv 1 (ck l) θ) m +
    (c3 * deriv μ θ) * shiftDividedPower (n - 1) K (fun l ↦ ck l θ) m +
    (-c2) * shiftDividedPower (n - 2) K (fun l ↦ iteratedDeriv 2 (ck l) θ) m +
    (2 * c2 * deriv μ θ) * shiftDividedPower (n - 1) K (fun l ↦ iteratedDeriv 1 (ck l) θ) m +
    (-(c2 * (deriv μ θ) ^ 2)) * shiftDividedPower n K (fun l ↦ ck l θ) m +
    (c2 * iteratedDeriv 2 μ θ) * shiftDividedPower (n - 1) K (fun l ↦ ck l θ) m

private def bdyLayerForceAux (cb : ℝ) (b : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    (j : ℕ) (prev : ∀ k < j, ℕ → ℝ → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 j).attach,
    bdyLayerForceTerm1 cb b X Y n.1 (2 * (j - n.1))
      (prev (j - n.1) (by have := Finset.mem_Icc.mp n.2; omega)) m θ) +
  (∑ n ∈ (Finset.Icc 2 j).attach,
    bdyLayerForceTerm2 cb b X Y n.1 (2 * (j - n.1))
      (prev (j - n.1) (by have := Finset.mem_Icc.mp n.2; omega)) m θ)

/-- Divided-power boundary-layer polynomial coefficient $c_{j, l}(\theta)$ defined by strong
recursion on the asymptotic order $j \in \mathbb{N}$. -/
def bdyLayerCoeff (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j : ℕ) : ℕ → ℝ → ℝ :=
  Nat.lt_wfRel.wf.fix (fun j prev l θ ↦
    if l = 0 then
      if Even j then -outerTerm cb b f (j / 2) (X θ, Y θ) else 0
    else if l ≤ 2 * j then
      ∑ m ∈ Finset.Ico (l - 1) (2 * j),
        bdyLayerForceAux cb b X Y j prev m θ *
          ((2 * collarDecayRate cb b X Y θ)⁻¹) ^ (m + 2 - l)
    else 0) j

/-- Divided-power forcing coefficient $q_{j, m}(\theta)$ representing the coefficient of
$\frac{\hat{\rho}^m}{m!} e^{-\mu(\theta) \hat{\rho}}$ in the lower-order perturbation sum at
order $\varepsilon^j$. -/
def bdyLayerForceCoeff (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j m : ℕ) (θ : ℝ) : ℝ :=
  bdyLayerForceAux cb b X Y j (fun k _ ↦ bdyLayerCoeff cb b f X Y k) m θ

/-- Polynomial profile $P_j(\hat{\rho}, \theta) = \sum_{l = 0}^{2 j} c_{j, l}(\theta)
\frac{\hat{\rho}^l}{l!}$. -/
def bdyLayerPoly (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ l ∈ Finset.range (2 * j + 1),
    bdyLayerCoeff cb b f X Y j l p.2 * (p.1 ^ l / (l.factorial : ℝ))

/-- Pointwise evaluation formula for `bdyLayerPoly`. -/
lemma bdyLayerPoly_apply (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j : ℕ)
    (p : ℝ × ℝ) :
    bdyLayerPoly cb b f X Y j p = ∑ l ∈ Finset.range (2 * j + 1),
      bdyLayerCoeff cb b f X Y j l p.2 * (p.1 ^ l / (l.factorial : ℝ)) := by rfl

/-- Stretched $j$-th boundary-layer profile
$U_j(\hat{\rho}, \theta) = P_j(\hat{\rho}, \theta) e^{-\mu(\theta) \hat{\rho}}$. -/
def bdyLayerTerm (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  bdyLayerPoly cb b f X Y j p * Real.exp (-collarDecayRate cb b X Y p.2 * p.1)

/-- Pointwise evaluation formula for `bdyLayerTerm`. -/
lemma bdyLayerTerm_apply (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j : ℕ)
    (p : ℝ × ℝ) :
    bdyLayerTerm cb b f X Y j p =
      bdyLayerPoly cb b f X Y j p * Real.exp (-collarDecayRate cb b X Y p.2 * p.1) := by rfl

/-- Truncated $M$-th stretched boundary-layer asymptotic series
$u_{\mathrm{BL}, M}(\rho, \theta) = \sum_{j = 0}^{2 M + 1} \varepsilon^j
U_j(\rho / \varepsilon, \theta)$. -/
def bdyLayerSeries (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (ε : ℝ) (M : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * M + 2), ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)

/-- Pointwise evaluation formula for `bdyLayerSeries`. -/
lemma bdyLayerSeries_apply (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (ε : ℝ) (M : ℕ)
    (p : ℝ × ℝ) :
    bdyLayerSeries cb b f X Y ε M p =
      ∑ j ∈ Finset.range (2 * M + 2), ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2) := by rfl

/-- Boundary value $c_{j, 0}(\theta)$ matches $-w_{j/2}(X(\theta), Y(\theta))$ for even $j$ and
$0$ for odd $j$. -/
theorem bdyLayerCoeff_zero_right (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j : ℕ) (θ : ℝ) :
    bdyLayerCoeff cb b f X Y j 0 θ =
      if Even j then -outerTerm cb b f (j / 2) (X θ, Y θ) else 0 := by
  rw [bdyLayerCoeff, WellFounded.fix_eq]; simp

/-- Recurrence formula for $c_{j, l}(\theta)$ when $1 \le l \le 2 j$. -/
theorem bdyLayerCoeff_pos_eq (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) {j l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ 2 * j) (θ : ℝ) :
    bdyLayerCoeff cb b f X Y j l θ =
      ∑ m ∈ Finset.Ico (l - 1) (2 * j),
        bdyLayerForceCoeff cb b f X Y j m θ *
          ((2 * collarDecayRate cb b X Y θ)⁻¹) ^ (m + 2 - l) := by
  have hl0 : l ≠ 0 := by omega
  rw [bdyLayerCoeff, WellFounded.fix_eq]; simp only [hl0, ↓reduceIte, hl2]; rfl

/-- Vanishing of $c_{j, l}(\theta)$ for $l > 2 j$. -/
theorem bdyLayerCoeff_eq_zero_of_gt (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) {j l : ℕ}
    (hl : 2 * j < l) (θ : ℝ) : bdyLayerCoeff cb b f X Y j l θ = 0 := by
  have hl0 : l ≠ 0 := by omega
  have hle : ¬ l ≤ 2 * j := by omega
  rw [bdyLayerCoeff, WellFounded.fix_eq]; simp [hl0, hle]

private lemma bdyLayerForceCoeff_eq_terms (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (j m : ℕ)
    (θ : ℝ) :
    bdyLayerForceCoeff cb b f X Y j m θ =
      (∑ n ∈ Finset.Icc 1 j,
        bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (bdyLayerCoeff cb b f X Y (j - n)) m θ) +
      (∑ n ∈ Finset.Icc 2 j,
        bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (bdyLayerCoeff cb b f X Y (j - n)) m θ) := by
  dsimp only [bdyLayerForceCoeff, bdyLayerForceAux]
  rw [Finset.sum_attach (Finset.Icc 1 j) (fun n ↦
      bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (bdyLayerCoeff cb b f X Y (j - n)) m θ),
    Finset.sum_attach (Finset.Icc 2 j) (fun n ↦
      bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (bdyLayerCoeff cb b f X Y (j - n)) m θ)]

private lemma contDiff_shiftDividedPower {s K m : ℕ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (g l)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ ↦ shiftDividedPower s K (fun l ↦ g l θ) m) := by
  by_cases h : s ≤ m ∧ m - s ≤ K
  · simp only [shiftDividedPower, h, and_self, ↓reduceIte]; exact contDiff_const.mul (hg (m - s))
  · simp only [shiftDividedPower, h, ↓reduceIte]; exact contDiff_const

private lemma contDiff_bdyLayerForceTerm1 {cb : ℝ} (hcb : 0 < cb) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (n K m : ℕ) {ck : ℕ → ℝ → ℝ}
    (hck : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ck l)) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerForceTerm1 cb b X Y n K ck m) := by
  have hcB := contDiff_collarTaylorCoeff (contDiff_collarB hb hX hY) n
  have hc1 := contDiff_collarTaylorCoeff (contDiff_collarC1 hX hY) (n - 1)
  have hμ := contDiff_collarDecayRate hcb hb hX hY
  exact ((hcB.neg.mul (contDiff_shiftDividedPower hck)).add
    (hc1.neg.mul (contDiff_shiftDividedPower fun r ↦ hck (r + 1)))).add
    ((hc1.mul hμ).mul (contDiff_shiftDividedPower hck))

private lemma contDiff_bdyLayerForceTerm2 {cb : ℝ} (hcb : 0 < cb) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {X Y : ℝ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (n K m : ℕ) {ck : ℕ → ℝ → ℝ}
    (hck : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ck l)) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerForceTerm2 cb b X Y n K ck m) := by
  have hμ := contDiff_collarDecayRate hcb hb hX hY
  have hc3 := contDiff_collarTaylorCoeff (contDiff_collarC3 hX hY) (n - 2)
  have hc2 := contDiff_collarTaylorCoeff (contDiff_collarC2 hX hY) (n - 2)
  have hdμ : ContDiff ℝ (⊤ : ℕ∞) (deriv (collarDecayRate cb b X Y)) := hμ.deriv'
  have hd2μ := contDiff_iteratedDeriv_bl 2 hμ
  have hsd1 : ∀ s, ContDiff ℝ (⊤ : ℕ∞)
      (fun θ ↦ shiftDividedPower s K (fun l ↦ iteratedDeriv 1 (ck l) θ) m) := fun s ↦
    contDiff_shiftDividedPower (s := s) (K := K) (m := m) fun r ↦
      contDiff_iteratedDeriv_bl 1 (hck r)
  have hsd2 := contDiff_shiftDividedPower (s := n - 2) (K := K) (m := m) fun r ↦
    contDiff_iteratedDeriv_bl 2 (hck r)
  exact (((((hc3.neg.mul (hsd1 (n - 2))).add
    ((hc3.mul hdμ).mul (contDiff_shiftDividedPower hck))).add
    (hc2.neg.mul hsd2)).add (((contDiff_const.mul hc2).mul hdμ).mul (hsd1 (n - 1)))).add
    ((hc2.mul (hdμ.pow 2)).neg.mul (contDiff_shiftDividedPower hck))).add
    ((hc2.mul hd2μ).mul (contDiff_shiftDividedPower hck))

/-- Global $C^\infty$ smoothness of `bdyLayerCoeff`. -/
theorem contDiff_bdyLayerCoeff {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (j l : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerCoeff cb b f X Y j l) := by
  revert l
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro l
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ ↦ (2 * collarDecayRate cb b X Y θ)⁻¹) :=
      (contDiff_const.mul (contDiff_collarDecayRate hcb hb hX hY)).inv
        fun θ ↦ by linarith [collarDecayRate_pos hcb b X Y θ]
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [funext (bdyLayerCoeff_zero_right cb b f X Y j)]
      by_cases he : Even j
      · simp only [he, ↓reduceIte]; exact (contDiff_outerTerm_boundary_trace hcb hb hf hX hY _).neg
      · simp only [he, ↓reduceIte]; exact contDiff_const
    · by_cases hl2 : l ≤ 2 * j
      · rw [funext (bdyLayerCoeff_pos_eq cb b f X Y (by omega) hl2)]
        refine ContDiff.sum fun m _ ↦ ContDiff.mul ?_ (hh_cd.pow (m + 2 - l))
        rw [funext (bdyLayerForceCoeff_eq_terms cb b f X Y j m)]
        refine (ContDiff.sum fun n hn ↦ ?_).add (ContDiff.sum fun n hn ↦ ?_)
        · exact contDiff_bdyLayerForceTerm1 hcb hb hX hY n _ m
            (ih _ (by have := Finset.mem_Icc.mp hn; omega))
        · exact contDiff_bdyLayerForceTerm2 hcb hb hX hY n _ m
            (ih _ (by have := Finset.mem_Icc.mp hn; omega))
      · rw [funext (bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega))]; exact contDiff_const

private lemma contDiff_bdyLayerForceCoeff {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (j m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerForceCoeff cb b f X Y j m) := by
  rw [funext (bdyLayerForceCoeff_eq_terms cb b f X Y j m)]
  exact (ContDiff.sum fun n _ ↦ contDiff_bdyLayerForceTerm1 hcb hb hX hY n _ m
      (contDiff_bdyLayerCoeff hcb hb hf hX hY (j - n))).add
    (ContDiff.sum fun n _ ↦ contDiff_bdyLayerForceTerm2 hcb hb hX hY n _ m
      (contDiff_bdyLayerCoeff hcb hb hf hX hY (j - n)))

/-- $L$-periodicity of `bdyLayerCoeff` for $L$-periodic $(X, Y)$. -/
theorem periodic_bdyLayerCoeff (cb : ℝ) (b f : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (j l : ℕ) :
    Function.Periodic (bdyLayerCoeff cb b f X Y j l) L := by
  revert l
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro l θ
    have hμ_p := periodic_collarDecayRate cb b hX hY
    rcases eq_or_ne l 0 with rfl | hl0
    · simp only [bdyLayerCoeff_zero_right, periodic_outerTerm_boundary_trace cb b f hX hY _ θ]
    · by_cases hl2 : l ≤ 2 * j
      · rw [bdyLayerCoeff_pos_eq cb b f X Y (by omega) hl2 (θ + L),
          bdyLayerCoeff_pos_eq cb b f X Y (by omega) hl2 θ]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hμ_p θ, bdyLayerForceCoeff_eq_terms cb b f X Y j m (θ + L),
          bdyLayerForceCoeff_eq_terms cb b f X Y j m θ]
        congr 1
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn ↦ ?_)
          (Finset.sum_congr rfl fun n hn ↦ ?_)
        · have hk : j - n < j := by have := Finset.mem_Icc.mp hn; omega
          have hcp : ∀ r, bdyLayerCoeff cb b f X Y (j - n) r (θ + L) =
              bdyLayerCoeff cb b f X Y (j - n) r θ := fun r ↦ ih _ hk r θ
          dsimp only [bdyLayerForceTerm1, shiftDividedPower]
          rw [periodic_collarTaylorCoeff (collarB_periodic_snd b hX hY) n θ,
            periodic_collarTaylorCoeff (collarC1_periodic_snd hX hY) (n - 1) θ, hμ_p θ]
          split_ifs <;> simp only [hcp, mul_zero, add_zero, zero_add]
        · have hk : j - n < j := by have := Finset.mem_Icc.mp hn; omega
          have hcp : ∀ r, Function.Periodic (bdyLayerCoeff cb b f X Y (j - n) r) L := ih _ hk
          dsimp only [bdyLayerForceTerm2, shiftDividedPower]
          rw [periodic_collarTaylorCoeff (collarC3_periodic_snd hX hY) (n - 2) θ,
            periodic_collarTaylorCoeff (collarC2_periodic_snd hX hY) (n - 2) θ,
            hμ_p.deriv θ, (hμ_p.iteratedDeriv 2) θ]
          split_ifs <;>
            simp only [fun r ↦ hcp r θ, fun r ↦ (hcp r).iteratedDeriv 1 θ,
              fun r ↦ (hcp r).iteratedDeriv 2 θ, mul_zero, add_zero, zero_add]
      · rw [bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega),
          bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega)]

/-- Global $C^\infty$ smoothness of `bdyLayerPoly`. -/
theorem contDiff_bdyLayerPoly {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerPoly cb b f X Y j) := by
  rw [funext (bdyLayerPoly_apply cb b f X Y j)]
  exact ContDiff.sum fun l _ ↦
    ((contDiff_bdyLayerCoeff hcb hb hf hX hY j l).comp contDiff_snd).mul
      ((contDiff_fst.pow l).div_const (l.factorial : ℝ))

/-- Global $C^\infty$ smoothness of `bdyLayerTerm`. -/
theorem contDiff_bdyLayerTerm {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerTerm cb b f X Y j) := by
  rw [funext (bdyLayerTerm_apply cb b f X Y j)]
  exact (contDiff_bdyLayerPoly hcb hb hf hX hY j).mul
    ((((contDiff_collarDecayRate hcb hb hX hY).comp contDiff_snd).neg.mul contDiff_fst).exp)

/-- Global $C^\infty$ smoothness of `bdyLayerSeries`. -/
theorem contDiff_bdyLayerSeries {cb : ℝ} (hcb : 0 < cb) {b f : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hf : ContDiff ℝ (⊤ : ℕ∞) f) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (ε : ℝ) (M : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (bdyLayerSeries cb b f X Y ε M) := by
  rw [funext (bdyLayerSeries_apply cb b f X Y ε M)]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_bdyLayerTerm hcb hb hf hX hY j).comp
    ((contDiff_fst.div_const ε).prodMk contDiff_snd))

/-- $L$-periodicity of `bdyLayerTerm` in $\theta$. -/
theorem bdyLayerTerm_periodic_snd (cb : ℝ) (b f : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (j : ℕ) (ρ_hat θ : ℝ) :
    bdyLayerTerm cb b f X Y j (ρ_hat, θ + L) = bdyLayerTerm cb b f X Y j (ρ_hat, θ) := by
  simp only [bdyLayerTerm_apply, bdyLayerPoly_apply, periodic_bdyLayerCoeff cb b f hX hY j _ θ,
    periodic_collarDecayRate cb b hX hY θ]

/-- $L$-periodicity of `bdyLayerSeries` in $\theta$. -/
theorem bdyLayerSeries_periodic_snd (cb : ℝ) (b f : ℝ × ℝ → ℝ) {L : ℝ} {X Y : ℝ → ℝ}
    (hX : Function.Periodic X L) (hY : Function.Periodic Y L) (ε : ℝ) (M : ℕ) (ρ θ : ℝ) :
    bdyLayerSeries cb b f X Y ε M (ρ, θ + L) = bdyLayerSeries cb b f X Y ε M (ρ, θ) := by
  simp only [bdyLayerSeries_apply, bdyLayerTerm_periodic_snd cb b f hX hY _ _ θ]

/-- Boundary trace identity $u_{\mathrm{BL}, M}(0, \theta) = -w_M(X(\theta), Y(\theta))$. -/
@[simp]
theorem bdyLayerSeries_zero_fst (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ) (ε : ℝ) (M : ℕ)
    (θ : ℝ) :
    bdyLayerSeries cb b f X Y ε M (0, θ) = -outerSeries cb b f ε M (X θ, Y θ) := by
  have hterm0 : ∀ j : ℕ, bdyLayerTerm cb b f X Y j (0, θ) = bdyLayerCoeff cb b f X Y j 0 θ :=
    fun j ↦ by simp [bdyLayerTerm_apply, bdyLayerPoly_apply, Finset.sum_range_succ']
  rw [bdyLayerSeries_apply, outerSeries_apply]
  simp_rw [zero_div, hterm0, bdyLayerCoeff_zero_right]
  induction M with
  | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : Even 0 := ⟨0, rfl⟩; have h1 : ¬ Even 1 := Nat.not_even_one
      simp [h0, h1]
  | succ M ih =>
      have h2 : 2 * (M + 1) + 2 = (2 * M + 2) + 2 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (n := M + 1)]
      have he : Even (2 * M + 2) := ⟨M + 1, by omega⟩
      have ho : ¬ Even (2 * M + 2 + 1) := by rintro ⟨k, hk⟩; omega
      have hdiv : (2 * M + 2) / 2 = M + 1 := by omega
      simp only [he, ho, ↓reduceIte, hdiv, mul_zero, add_zero]
      rw [show 2 * (M + 1) = 2 * M + 2 by omega]; ring

private lemma sum_shiftDividedPower_eq {s K N : ℕ} (hN : K + s < N) (a : ℕ → ℝ) (x : ℝ) :
    ∑ m ∈ Finset.range N, shiftDividedPower s K a m * (x ^ m / (m.factorial : ℝ)) =
      x ^ s * ∑ l ∈ Finset.range (K + 1), a l * (x ^ l / (l.factorial : ℝ)) := by
  have hlhs : ∑ m ∈ Finset.range N, shiftDividedPower s K a m * (x ^ m / (m.factorial : ℝ)) =
      ∑ m ∈ (Finset.range N).filter (fun m ↦ s ≤ m ∧ m - s ≤ K),
        (((m.factorial / (m - s).factorial : ℕ) : ℝ) * a (m - s)) *
          (x ^ m / (m.factorial : ℝ)) := by simp [shiftDividedPower, ite_mul, Finset.sum_filter]
  rw [hlhs, Finset.mul_sum]
  refine (Finset.sum_nbij' (fun l ↦ l + s) (fun m ↦ m - s)
    (fun l hl ↦ by simp only [Finset.mem_range, Finset.mem_filter] at hl ⊢; omega)
    (fun m hm ↦ by simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢; omega)
    (fun _ _ ↦ by omega)
    (fun m hm ↦ by simp only [Finset.mem_filter] at hm; omega)
    (fun l _ ↦ ?_)).symm
  rw [Nat.add_sub_cancel]
  have hdvd : l.factorial ∣ (l + s).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right l s)
  have hmul : (((l + s).factorial / l.factorial : ℕ) : ℝ) * (l.factorial : ℝ) =
      ((l + s).factorial : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hl_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : ((l + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hinv : (((l + s).factorial / l.factorial : ℕ) : ℝ) * (((l + s).factorial : ℝ))⁻¹ =
      ((l.factorial : ℝ))⁻¹ := by
    field_simp [hl_ne, hm_ne]; linarith
  rw [pow_add x l s]
  calc x ^ s * (a l * (x ^ l / (l.factorial : ℝ)))
      = a l * (x ^ l * x ^ s) * ((l.factorial : ℝ))⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = a l * (x ^ l * x ^ s) *
          ((((l + s).factorial / l.factorial : ℕ) : ℝ) * (((l + s).factorial : ℝ))⁻¹) := by
        rw [hinv]
    _ = (((l + s).factorial / l.factorial : ℕ) : ℝ) * a l *
          (x ^ l * x ^ s / ((l + s).factorial : ℝ)) := by rw [div_eq_mul_inv]; ring

private lemma dividedPower_partialX {μ : ℝ → ℝ} (D : ℕ) (a : ℕ → ℝ → ℝ)
    (haD : ∀ θ, a (D + 1) θ = 0) (x θ : ℝ) :
    planarPartialX (fun p : ℝ × ℝ ↦
        (∑ l ∈ Finset.range (D + 1), a l p.2 * (p.1 ^ l / (l.factorial : ℝ))) *
          Real.exp (-μ p.2 * p.1)) x θ =
      (∑ r ∈ Finset.range (D + 1), (a (r + 1) θ - μ θ * a r θ) * (x ^ r / (r.factorial : ℝ))) *
        Real.exp (-μ θ * x) := by
  rw [planarPartialX_def]
  have hpoly : HasDerivAt
      (fun r ↦ ∑ l ∈ Finset.range (D + 1), a l θ * (r ^ l / (l.factorial : ℝ)))
      (∑ k ∈ Finset.range (D + 1), a (k + 1) θ * (x ^ k / (k.factorial : ℝ))) x := by
    rw [show (fun r ↦ ∑ l ∈ Finset.range (D + 1), a l θ * (r ^ l / (l.factorial : ℝ))) =
        fun r ↦ (∑ k ∈ Finset.range D,
          a (k + 1) θ * (r ^ (k + 1) / ((k + 1).factorial : ℝ))) + a 0 θ from
      funext fun r ↦ by simp [Finset.sum_range_succ']]
    have hsum : HasDerivAt (fun r ↦ ∑ k ∈ Finset.range D,
          a (k + 1) θ * (r ^ (k + 1) / ((k + 1).factorial : ℝ)))
        (∑ k ∈ Finset.range D, a (k + 1) θ * (x ^ k / (k.factorial : ℝ))) x :=
      HasDerivAt.fun_sum fun k _ ↦ by
        refine (((hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)).const_mul
          (a (k + 1) θ)).congr_deriv ?_
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ hk1]
    refine (hsum.add_const (a 0 θ)).congr_deriv ?_
    rw [Finset.sum_range_succ, haD θ, zero_mul, add_zero]
  have hexp : HasDerivAt (fun r ↦ Real.exp (-μ θ * r)) (-μ θ * Real.exp (-μ θ * x)) x :=
    (((hasDerivAt_id' x).const_mul (-μ θ)).exp).congr_deriv (by ring)
  rw [(hpoly.fun_mul hexp).deriv]
  have hsub : (∑ k ∈ Finset.range (D + 1),
        (a (k + 1) θ - μ θ * a k θ) * (x ^ k / (k.factorial : ℝ))) =
      (∑ k ∈ Finset.range (D + 1), a (k + 1) θ * (x ^ k / (k.factorial : ℝ))) -
        μ θ * ∑ k ∈ Finset.range (D + 1), a k θ * (x ^ k / (k.factorial : ℝ)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hsub]; ring

private lemma exp_mul_deriv_theta {μ Q : ℝ → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (x θ : ℝ) :
    deriv (fun s ↦ Q s * Real.exp (-μ s * x)) θ =
      (deriv Q θ - deriv μ θ * x * Q θ) * Real.exp (-μ θ * x) := by
  have hdQ := (hQ.differentiable (by decide) θ).hasDerivAt
  have hdμ := (hμ.differentiable (by decide) θ).hasDerivAt
  rw [(hdQ.fun_mul (hdμ.fun_neg.mul_const x).exp).deriv]; ring

private lemma dividedPower_partials_theta {μ : ℝ → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    (D : ℕ) {a : ℕ → ℝ → ℝ} (ha : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (a l)) (x θ : ℝ) :
    let P := fun s ↦ ∑ l ∈ Finset.range (D + 1), a l s * (x ^ l / (l.factorial : ℝ))
    let dP := fun s ↦ ∑ l ∈ Finset.range (D + 1),
      iteratedDeriv 1 (a l) s * (x ^ l / (l.factorial : ℝ))
    let d2P := fun s ↦ ∑ l ∈ Finset.range (D + 1),
      iteratedDeriv 2 (a l) s * (x ^ l / (l.factorial : ℝ))
    let V := fun p : ℝ × ℝ ↦
      (∑ l ∈ Finset.range (D + 1), a l p.2 * (p.1 ^ l / (l.factorial : ℝ))) *
        Real.exp (-μ p.2 * p.1)
    planarPartialY V x θ = (dP θ - deriv μ θ * x * P θ) * Real.exp (-μ θ * x) ∧
    planarIteratedPartial 0 2 V x θ =
      (d2P θ - 2 * deriv μ θ * x * dP θ + (deriv μ θ) ^ 2 * x ^ 2 * P θ -
        iteratedDeriv 2 μ θ * x * P θ) * Real.exp (-μ θ * x) := by
  intro P dP d2P V
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞) P := ContDiff.sum fun l _ ↦ (ha l).mul contDiff_const
  have hdP_eq : deriv P = dP := funext fun s ↦
    (HasDerivAt.fun_sum fun l _ ↦
      (((ha l).differentiable (by decide) s).hasDerivAt.mul_const _).congr_deriv
        (by rw [iteratedDeriv_one])).deriv
  have hdP_cd : ContDiff ℝ (⊤ : ℕ∞) dP := hdP_eq ▸ hP_cd.deriv'
  have hd2P_eq : deriv dP = d2P := funext fun s ↦
    (HasDerivAt.fun_sum fun l _ ↦
      (((contDiff_iteratedDeriv_bl 1 (ha l)).differentiable (by decide) s).hasDerivAt.mul_const
        (x ^ l / (l.factorial : ℝ))).congr_deriv (by
          rw [iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one])).deriv
  have h1 : ∀ s, deriv (fun t ↦ V (x, t)) s =
      (dP s - deriv μ s * x * P s) * Real.exp (-μ s * x) := fun s ↦ by
    simpa only [hdP_eq] using exp_mul_deriv_theta hμ hP_cd x s
  refine ⟨by rw [planarPartialY_def, h1 θ], ?_⟩
  rw [planarIteratedPartial_def, iteratedDeriv_zero, iteratedDeriv_succ', iteratedDeriv_one,
    funext h1]
  let Q₁ : ℝ → ℝ := fun s ↦ dP s - deriv μ s * x * P s
  have hQ₁_cd : ContDiff ℝ (⊤ : ℕ∞) Q₁ :=
    hdP_cd.sub ((hμ.deriv'.mul contDiff_const).mul hP_cd)
  have hdQ₁ : deriv Q₁ θ = d2P θ - iteratedDeriv 2 μ θ * x * P θ - deriv μ θ * x * dP θ := by
    have hd1 : HasDerivAt dP (d2P θ) θ := hd2P_eq ▸ (hdP_cd.differentiable (by decide) θ).hasDerivAt
    have hd2 : HasDerivAt (deriv μ) (iteratedDeriv 2 μ θ) θ := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      have hdμ : ContDiff ℝ (⊤ : ℕ∞) (deriv μ) := hμ.deriv'
      exact (hdμ.differentiable (by decide) θ).hasDerivAt
    have hd3 : HasDerivAt P (dP θ) θ := hdP_eq ▸ (hP_cd.differentiable (by decide) θ).hasDerivAt
    exact ((hd1.sub ((hd2.mul_const x).fun_mul hd3)).congr_deriv (by ring)).deriv
  rw [exp_mul_deriv_theta hμ hQ₁_cd x θ, hdQ₁]; dsimp only [Q₁]; ring

private lemma bdyLayerCoeff_ode_step (cb : ℝ) (b f : ℝ × ℝ → ℝ) (X Y : ℝ → ℝ)
    {j r : ℕ} (hr : r < 2 * j) {θ : ℝ} (hμ_ne : collarDecayRate cb b X Y θ ≠ 0) :
    2 * collarDecayRate cb b X Y θ * bdyLayerCoeff cb b f X Y j (r + 1) θ -
        bdyLayerCoeff cb b f X Y j (r + 2) θ =
      bdyLayerForceCoeff cb b f X Y j r θ := by
  let μ := collarDecayRate cb b X Y θ; let q := bdyLayerForceCoeff cb b f X Y j
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ_ne
  rw [bdyLayerCoeff_pos_eq cb b f X Y (by omega) (by omega) θ, Nat.add_sub_cancel,
    Finset.mul_sum, Finset.sum_eq_sum_Ico_succ_bot hr]
  have h0 : 2 * μ * (q r θ * (2 * μ)⁻¹ ^ (r + 2 - (r + 1))) = q r θ := by
    rw [show r + 2 - (r + 1) = 1 by omega, pow_one, mul_comm (q r θ), ← mul_assoc,
      mul_inv_cancel₀ h2μ, one_mul]
  have htail : ∑ m ∈ Finset.Ico (r + 1) (2 * j),
        2 * μ * (q m θ * (2 * μ)⁻¹ ^ (m + 2 - (r + 1))) =
      bdyLayerCoeff cb b f X Y j (r + 2) θ := by
    have hcongr : ∑ m ∈ Finset.Ico (r + 1) (2 * j),
          2 * μ * (q m θ * (2 * μ)⁻¹ ^ (m + 2 - (r + 1))) =
        ∑ m ∈ Finset.Ico (r + 1) (2 * j), q m θ * (2 * μ)⁻¹ ^ (m + 2 - (r + 2)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm1 : r + 1 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [show m + 2 - (r + 1) = (m + 2 - (r + 2)) + 1 by omega, pow_succ]
        calc 2 * μ * (q m θ * ((2 * μ)⁻¹ ^ (m + 2 - (r + 2)) * (2 * μ)⁻¹))
            = (2 * μ * (2 * μ)⁻¹) * (q m θ * (2 * μ)⁻¹ ^ (m + 2 - (r + 2))) := by ring
          _ = q m θ * (2 * μ)⁻¹ ^ (m + 2 - (r + 2)) := by rw [mul_inv_cancel₀ h2μ, one_mul]
    rw [hcongr]
    by_cases hr2 : r + 2 ≤ 2 * j
    · rw [bdyLayerCoeff_pos_eq cb b f X Y (by omega) hr2 θ]; rfl
    · rw [bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega) θ,
        Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  linarith

/-- **Exact order-by-order boundary-layer ODE cancellation**: for every $j \in \mathbb{N}$ and
$(\hat{\rho}, \theta) \in \mathbb{R}^2$, $-\partial_{\hat{\rho}}^2 U_j + \tilde{b}_0(\theta) U_j$
plus the $\varepsilon^j$-grouped formal Taylor perturbations of $U_0, \dots, U_{j - 1}$ vanishes
identically. -/
theorem bdyLayerTerm_ode_eq {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) (j : ℕ) (ρ_hat θ : ℝ) :
    -planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y j) ρ_hat θ +
      collarTaylorCoeff (collarB b X Y) 0 θ * bdyLayerTerm cb b f X Y j (ρ_hat, θ) +
      (∑ n ∈ Finset.Icc 1 j,
        collarTaylorCoeff (collarB b X Y) n θ * ρ_hat ^ n *
          bdyLayerTerm cb b f X Y (j - n) (ρ_hat, θ)) +
      (∑ n ∈ Finset.Icc 1 j,
        collarTaylorCoeff (collarC1 X Y) (n - 1) θ * ρ_hat ^ (n - 1) *
          planarPartialX (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) +
      (∑ n ∈ Finset.Icc 2 j,
        collarTaylorCoeff (collarC2 X Y) (n - 2) θ * ρ_hat ^ (n - 2) *
          planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) +
      (∑ n ∈ Finset.Icc 2 j,
        collarTaylorCoeff (collarC3 X Y) (n - 2) θ * ρ_hat ^ (n - 2) *
          planarPartialY (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) = 0 := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  rcases hbf with ⟨_, _, _, _, _, _, _, _, _, _, hb_cd, hf_cd, _, _, _⟩
  let c := bdyLayerCoeff cb b f X Y; let μ := collarDecayRate cb b X Y
  let E : ℝ := Real.exp (-μ θ * ρ_hat); have hμ_cd := contDiff_collarDecayRate hcb hb_cd hX_cd hY_cd
  let a₁ : ℕ → ℝ → ℝ := fun r s ↦ c j (r + 1) s - μ s * c j r s
  have hc_hi1 : ∀ s, c j (2 * j + 1) s = 0 := bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega)
  have hc_hi2 : ∀ s, c j (2 * j + 2) s = 0 := bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega)
  have ha₁_hi : ∀ s, a₁ (2 * j + 1) s = 0 := fun s ↦ by dsimp [a₁]; rw [hc_hi2 s, hc_hi1 s]; ring
  have hU1 : (fun p : ℝ × ℝ ↦ planarIteratedPartial 1 0 (bdyLayerTerm cb b f X Y j) p.1 p.2) =
      fun p : ℝ × ℝ ↦ (∑ r ∈ Finset.range (2 * j + 1), a₁ r p.2 * (p.1 ^ r / (r.factorial : ℝ))) *
        Real.exp (-μ p.2 * p.1) := funext fun p ↦ by
    rw [planarIteratedPartial_one_zero]; exact dividedPower_partialX (2 * j) (c j) hc_hi1 p.1 p.2
  have hU2 : planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y j) ρ_hat θ =
      (∑ r ∈ Finset.range (2 * j + 1),
        (a₁ (r + 1) θ - μ θ * a₁ r θ) * (ρ_hat ^ r / (r.factorial : ℝ))) * E := by
    rw [planarIteratedPartial_succ_left (contDiff_bdyLayerTerm hcb hb_cd hf_cd hX_cd hY_cd j)
      1 0 ρ_hat θ, hU1]
    exact dividedPower_partialX (2 * j) a₁ ha₁_hi ρ_hat θ
  have hlead : -planarIteratedPartial 2 0 (bdyLayerTerm cb b f X Y j) ρ_hat θ +
        collarTaylorCoeff (collarB b X Y) 0 θ * bdyLayerTerm cb b f X Y j (ρ_hat, θ) =
      (∑ m ∈ Finset.range (2 * j),
        bdyLayerForceCoeff cb b f X Y j m θ * (ρ_hat ^ m / (m.factorial : ℝ))) * E := by
    rw [hU2, collarTaylorCoeff_collarB_zero hcol hb_cd hcb hb_lo θ, bdyLayerTerm_apply,
      bdyLayerPoly_apply]
    dsimp only
    have hsum_eq : ∑ r ∈ Finset.range (2 * j + 1),
          (2 * μ θ * c j (r + 1) θ - c j (r + 2) θ) * (ρ_hat ^ r / (r.factorial : ℝ)) =
        -(∑ r ∈ Finset.range (2 * j + 1),
            (a₁ (r + 1) θ - μ θ * a₁ r θ) * (ρ_hat ^ r / (r.factorial : ℝ))) +
          (μ θ) ^ 2 * ∑ r ∈ Finset.range (2 * j + 1),
            c j r θ * (ρ_hat ^ r / (r.factorial : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp [a₁]; ring
    have hcomb : -((∑ r ∈ Finset.range (2 * j + 1),
          (a₁ (r + 1) θ - μ θ * a₁ r θ) * (ρ_hat ^ r / (r.factorial : ℝ))) * E) +
        (μ θ) ^ 2 * ((∑ l ∈ Finset.range (2 * j + 1),
          c j l θ * (ρ_hat ^ l / (l.factorial : ℝ))) * E) =
        (∑ r ∈ Finset.range (2 * j + 1),
          (2 * μ θ * c j (r + 1) θ - c j (r + 2) θ) *
            (ρ_hat ^ r / (r.factorial : ℝ))) * E := by rw [hsum_eq]; ring
    rw [hcomb, Finset.sum_range_succ, hc_hi1 θ, hc_hi2 θ]
    simp only [mul_zero, sub_self, zero_mul, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ congrArg (· * (ρ_hat ^ m / (m.factorial : ℝ)))
      (bdyLayerCoeff_ode_step cb b f X Y (Finset.mem_range.mp hm)
        (collarDecayRate_pos hcb b X Y θ).ne')
  have hsh : ∀ {s K : ℕ}, K + s < 2 * j → ∀ (w : ℝ) (a : ℕ → ℝ),
      ∑ m ∈ Finset.range (2 * j),
        (w * shiftDividedPower s K a m) * (ρ_hat ^ m / (m.factorial : ℝ)) =
      w * ρ_hat ^ s * ∑ l ∈ Finset.range (K + 1), a l * (ρ_hat ^ l / (l.factorial : ℝ)) := by
    intro s K hKs w a; simp_rw [mul_assoc w]
    rw [← Finset.mul_sum, sum_shiftDividedPower_eq hKs a ρ_hat, ← mul_assoc]
  have hforce : (∑ m ∈ Finset.range (2 * j),
        bdyLayerForceCoeff cb b f X Y j m θ * (ρ_hat ^ m / (m.factorial : ℝ))) * E =
      -((∑ n ∈ Finset.Icc 1 j,
          collarTaylorCoeff (collarB b X Y) n θ * ρ_hat ^ n *
            bdyLayerTerm cb b f X Y (j - n) (ρ_hat, θ)) +
        (∑ n ∈ Finset.Icc 1 j,
          collarTaylorCoeff (collarC1 X Y) (n - 1) θ * ρ_hat ^ (n - 1) *
            planarPartialX (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) +
        (∑ n ∈ Finset.Icc 2 j,
          collarTaylorCoeff (collarC2 X Y) (n - 2) θ * ρ_hat ^ (n - 2) *
            planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) +
        (∑ n ∈ Finset.Icc 2 j,
          collarTaylorCoeff (collarC3 X Y) (n - 2) θ * ρ_hat ^ (n - 2) *
            planarPartialY (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ)) := by
    simp_rw [bdyLayerForceCoeff_eq_terms cb b f X Y j _ θ, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [add_mul, Finset.sum_comm (s := Finset.range (2 * j)) (t := Finset.Icc 1 j),
      Finset.sum_comm (s := Finset.range (2 * j)) (t := Finset.Icc 2 j)]
    have hsum1 : (∑ n ∈ Finset.Icc 1 j, ∑ m ∈ Finset.range (2 * j),
          bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (c (j - n)) m θ *
            (ρ_hat ^ m / (m.factorial : ℝ))) * E =
        -(∑ n ∈ Finset.Icc 1 j, collarTaylorCoeff (collarB b X Y) n θ * ρ_hat ^ n *
            bdyLayerTerm cb b f X Y (j - n) (ρ_hat, θ)) -
          (∑ n ∈ Finset.Icc 1 j, collarTaylorCoeff (collarC1 X Y) (n - 1) θ * ρ_hat ^ (n - 1) *
            planarPartialX (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp hn
      simp only [bdyLayerForceTerm1, add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsh (by omega), hsh (by omega), hsh (by omega)]
      have hpx := dividedPower_partialX (μ := μ) (2 * (j - n)) (c (j - n))
        (bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega)) ρ_hat θ
      have hV : bdyLayerTerm cb b f X Y (j - n) = fun p : ℝ × ℝ ↦
          (∑ l ∈ Finset.range (2 * (j - n) + 1), c (j - n) l p.2 * (p.1 ^ l / (l.factorial : ℝ))) *
            Real.exp (-μ p.2 * p.1) := rfl
      have hpx_sub : (∑ r ∈ Finset.range (2 * (j - n) + 1),
          (c (j - n) (r + 1) θ - μ θ * c (j - n) r θ) * (ρ_hat ^ r / (r.factorial : ℝ))) =
          (∑ r ∈ Finset.range (2 * (j - n) + 1),
            c (j - n) (r + 1) θ * (ρ_hat ^ r / (r.factorial : ℝ))) -
          μ θ * (∑ r ∈ Finset.range (2 * (j - n) + 1),
            c (j - n) r θ * (ρ_hat ^ r / (r.factorial : ℝ))) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [hV, hpx, hpx_sub]; dsimp only [μ, E]; ring
    have hsum2 : (∑ n ∈ Finset.Icc 2 j, ∑ m ∈ Finset.range (2 * j),
          bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (c (j - n)) m θ *
            (ρ_hat ^ m / (m.factorial : ℝ))) * E =
        -(∑ n ∈ Finset.Icc 2 j, collarTaylorCoeff (collarC2 X Y) (n - 2) θ * ρ_hat ^ (n - 2) *
            planarIteratedPartial 0 2 (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) -
          (∑ n ∈ Finset.Icc 2 j, collarTaylorCoeff (collarC3 X Y) (n - 2) θ * ρ_hat ^ (n - 2) *
            planarPartialY (bdyLayerTerm cb b f X Y (j - n)) ρ_hat θ) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := Finset.mem_Icc.mp hn
      simp only [bdyLayerForceTerm2, add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsh (by omega), hsh (by omega), hsh (by omega), hsh (by omega), hsh (by omega),
        hsh (by omega)]
      obtain ⟨hpy, hpy2⟩ := dividedPower_partials_theta hμ_cd (2 * (j - n))
        (contDiff_bdyLayerCoeff hcb hb_cd hf_cd hX_cd hY_cd (j - n)) ρ_hat θ
      have hV : bdyLayerTerm cb b f X Y (j - n) = fun p : ℝ × ℝ ↦
          (∑ l ∈ Finset.range (2 * (j - n) + 1), c (j - n) l p.2 * (p.1 ^ l / (l.factorial : ℝ))) *
            Real.exp (-μ p.2 * p.1) := rfl
      rw [hV, hpy, hpy2, show ρ_hat ^ (n - 1) = ρ_hat ^ (n - 2) * ρ_hat from by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega],
        show ρ_hat ^ n = ρ_hat ^ (n - 2) * ρ_hat ^ 2 from by
          rw [← pow_add, show n - 2 + 2 = n by omega]]
      dsimp [E]; ring
    rw [hsum1, hsum2]; ring
  linarith [hlead, hforce]

end DividedPowerRecurrence

/-! ### 4. Shifted Factorial Majorant Bounds for `bdyLayerCoeff` -/

section MajorantBounds

private lemma descFactorial_mul_factorial_le {r B : ℕ} (hr : r ≤ 2 * B) (s A : ℕ) :
    (((r + s).factorial / r.factorial : ℕ) : ℝ) * ((A + B).factorial : ℝ) ≤
      (2 : ℝ) ^ s * ((A + B + s).factorial : ℝ) := by
  exact_mod_cast (show ((r + s).factorial / r.factorial) * (A + B).factorial ≤
      2 ^ s * (A + B + s).factorial by
    induction s with
    | zero => simp [Nat.div_self (Nat.factorial_pos r)]
    | succ s ih =>
        have hdvd : r.factorial ∣ (r + s).factorial :=
          Nat.factorial_dvd_factorial (Nat.le_add_right r s)
        have hdiv : (r + (s + 1)).factorial / r.factorial =
            (r + s + 1) * ((r + s).factorial / r.factorial) := by
          rw [show r + (s + 1) = (r + s) + 1 by omega, Nat.factorial_succ,
            Nat.mul_div_assoc _ hdvd]
        calc ((r + (s + 1)).factorial / r.factorial) * (A + B).factorial
            = (r + s + 1) * (((r + s).factorial / r.factorial) * (A + B).factorial) := by
              rw [hdiv, Nat.mul_assoc]
          _ ≤ (2 * (A + B + s + 1)) * (2 ^ s * (A + B + s).factorial) :=
              Nat.mul_le_mul (by omega) ih
          _ = 2 ^ (s + 1) * (A + B + (s + 1)).factorial := by
              rw [show A + B + (s + 1) = (A + B + s) + 1 by omega, Nat.factorial_succ, pow_succ]
              ring)

private lemma abs_iteratedDeriv_forceSubterm_le {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w)
    {ck : ℕ → ℝ → ℝ} (hck_cd : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ck l))
    {Cw γc Ca R1 R2 R3 : ℝ} (hCw : 0 ≤ Cw) (hγc : 0 ≤ γc) (hCa : 0 ≤ Ca) (hR1 : 0 ≤ R1)
    (hR2_1 : 1 ≤ R2) (hγR2 : 2 * γc ≤ R2) (hR3_pos : 0 < R3) (hR3_1 : R3 ≤ 1)
    {j n d s δ : ℕ} (_hn : n ≤ j) (_hd : d ≤ 2) (hds : d + s ≤ n) (m p : ℕ) {θ : ℝ}
    (hw_bd : ∀ r, |iteratedDeriv r w θ| ≤ Cw * γc ^ n * γc ^ r * (r.factorial : ℝ))
    (hck_bd : ∀ l r, |iteratedDeriv r (ck l) θ| ≤
      Ca * R1 ^ (j - n) * R2 ^ r * R3 ^ l * (((j - n) + r).factorial : ℝ)) :
    |iteratedDeriv p (fun t ↦ w t *
        shiftDividedPower s (2 * (j - n)) (fun l ↦ iteratedDeriv d (ck (l + δ)) t) m) θ| ≤
      2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * (2 * γc * R3⁻¹) ^ n *
        R2 ^ p * R3 ^ m * ((j + p).factorial : ℝ) := by
  by_cases hs : s ≤ m ∧ m - s ≤ 2 * (j - n)
  · let r₀ := m - s; let D_fac : ℝ := ((m.factorial / r₀.factorial : ℕ) : ℝ)
    let ψ : ℝ → ℝ := iteratedDeriv d (ck (r₀ + δ))
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_iteratedDeriv_bl d (hck_cd (r₀ + δ))
    have heq : (fun t ↦ w t *
          shiftDividedPower s (2 * (j - n)) (fun l ↦ iteratedDeriv d (ck (l + δ)) t) m) =
        fun t ↦ D_fac * (w t * ψ t) := funext fun t ↦ by
      simp only [shiftDividedPower, hs, and_self, ↓reduceIte, r₀, D_fac, ψ]; ring
    rw [heq, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hψ_bd : ∀ r ≤ p, |iteratedDeriv r ψ θ| ≤
        (Ca * R1 ^ (j - n) * R2 ^ 2 * R3 ^ r₀) * R2 ^ r *
          ((r + (j - n + d)).factorial : ℝ) := fun r _ ↦ by
      rw [iteratedDeriv_add_order r d]
      have hR2d : R2 ^ (r + d) ≤ R2 ^ 2 * R2 ^ r := by
        rw [pow_add, mul_comm (R2 ^ r)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR2_1 _hd) (by positivity)
      have hR3d : R3 ^ (r₀ + δ) ≤ R3 ^ r₀ := by
        rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hR3_pos.le hR3_1)
      calc |iteratedDeriv (r + d) (ck (r₀ + δ)) θ|
          ≤ Ca * R1 ^ (j - n) * R2 ^ (r + d) * R3 ^ (r₀ + δ) *
              (((j - n) + (r + d)).factorial : ℝ) := hck_bd (r₀ + δ) (r + d)
        _ ≤ Ca * R1 ^ (j - n) * (R2 ^ 2 * R2 ^ r) * R3 ^ r₀ *
              ((r + (j - n + d)).factorial : ℝ) := by
            rw [show (j - n) + (r + d) = r + (j - n + d) by omega]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hR2d
              (mul_nonneg hCa (pow_nonneg hR1 _))) hR3d (by positivity) (by positivity))
              (Nat.cast_nonneg _)
        _ = (Ca * R1 ^ (j - n) * R2 ^ 2 * R3 ^ r₀) * R2 ^ r *
              ((r + (j - n + d)).factorial : ℝ) := by ring
    have hprod := abs_iteratedDeriv_mul_le_shifted hw_cd hψ_cd
      (mul_nonneg hCw (pow_nonneg hγc n)) hγc
      (mul_nonneg (mul_nonneg (mul_nonneg hCa (pow_nonneg hR1 _)) (by positivity))
        (pow_nonneg hR3_pos.le _)) (by linarith) hγR2 (j - n + d) p (fun r _ ↦ hw_bd r) hψ_bd
    have hcomb : D_fac * ((p + (j - n + d)).factorial : ℝ) ≤
        (2 : ℝ) ^ s * ((j + p).factorial : ℝ) := by
      have hm_eq : m = r₀ + s := (Nat.sub_add_cancel hs.1).symm
      have hd1 := descFactorial_mul_factorial_le hs.2 s (p + d)
      rw [← hm_eq, show p + d + (j - n) = p + (j - n + d) by omega] at hd1
      exact hd1.trans <| mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by positivity)
    have hR3s : (2 : ℝ) ^ s * R3 ^ r₀ ≤ (2 * R3⁻¹) ^ n * R3 ^ m := by
      have hm_eq : m = r₀ + s := (Nat.sub_add_cancel hs.1).symm
      have h2R3_1 : 1 ≤ 2 * R3⁻¹ := by have := one_le_inv₀ hR3_pos |>.mpr hR3_1; linarith
      calc (2 : ℝ) ^ s * R3 ^ r₀
          = (2 * R3⁻¹) ^ s * R3 ^ (r₀ + s) := by
            rw [mul_pow, pow_add]
            have : (R3⁻¹) ^ s * R3 ^ s = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hR3_pos.ne', one_pow]
            linear_combination (2 : ℝ) ^ s * R3 ^ r₀ * this.symm
        _ ≤ (2 * R3⁻¹) ^ n * R3 ^ m := by
            rw [← hm_eq]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2R3_1 (by omega))
              (pow_nonneg hR3_pos.le m)
    calc D_fac * |iteratedDeriv p (fun t ↦ w t * ψ t) θ|
        ≤ D_fac * (2 * (Cw * γc ^ n) * (Ca * R1 ^ (j - n) * R2 ^ 2 * R3 ^ r₀) *
            R2 ^ p * ((p + (j - n + d)).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = (2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * γc ^ n * R2 ^ p) * R3 ^ r₀ *
            (D_fac * ((p + (j - n + d)).factorial : ℝ)) := by ring
      _ ≤ (2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * γc ^ n * R2 ^ p) * R3 ^ r₀ *
            ((2 : ℝ) ^ s * ((j + p).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * R2 ^ p * ((j + p).factorial : ℝ)) *
            γc ^ n * ((2 : ℝ) ^ s * R3 ^ r₀) := by ring
      _ ≤ (2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * R2 ^ p * ((j + p).factorial : ℝ)) *
            γc ^ n * ((2 * R3⁻¹) ^ n * R3 ^ m) := mul_le_mul_of_nonneg_left hR3s (by positivity)
      _ = 2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * (2 * γc * R3⁻¹) ^ n *
            R2 ^ p * R3 ^ m * ((j + p).factorial : ℝ) := by
          rw [show 2 * γc * R3⁻¹ = γc * (2 * R3⁻¹) by ring, mul_pow]; ring
  · have hzero : (fun t ↦ w t *
        shiftDividedPower s (2 * (j - n)) (fun l ↦ iteratedDeriv d (ck (l + δ)) t) m) =
        fun _ ↦ 0 := funext fun t ↦ by
      rw [shiftDividedPower, ite_eq_right_iff.mpr fun h ↦ (hs h).elim, mul_zero]
    rw [hzero]; exact iteratedDeriv_zero_fun_le (by positivity) p θ

private lemma sum_ratio_pow_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1) (j : ℕ) :
    ∑ n ∈ Finset.Icc 1 j, r ^ n ≤ 2 * r := by
  induction j with
  | zero => simp; linarith
  | succ j _ =>
      have hr_half : r ≤ 1 / 2 := by linarith
      have hid : ∑ n ∈ Finset.range (j + 1), r ^ (n + 1) ≤ 2 * r := by
        simp_rw [pow_succ']
        rw [← Finset.mul_sum]
        have hgeom : (1 / 2 : ℝ) * ∑ n ∈ Finset.range (j + 1), r ^ n ≤ 1 := by
          have hle : ∑ n ∈ Finset.range (j + 1), r ^ n ≤
              ∑ n ∈ Finset.range (j + 1), ((1 / 2 : ℝ)) ^ n :=
            Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ hr0 hr_half n
          linarith [sum_half_pow_le_bl (j + 1)]
        have _hsum_nn : 0 ≤ ∑ n ∈ Finset.range (j + 1), r ^ n :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
        nlinarith
      have hbij : ∑ n ∈ Finset.Icc 1 (j + 1), r ^ n =
          ∑ n ∈ Finset.range (j + 1), r ^ (n + 1) :=
        Finset.sum_nbij' (fun n ↦ n - 1) (fun n ↦ n + 1)
          (fun n hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
          (fun n hn ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
          (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega)
          (fun _ _ ↦ by omega) (fun n hn ↦ by
            simp only [Finset.mem_Icc] at hn; rw [Nat.sub_add_cancel hn.1])
      rw [hbij]; exact hid

private lemma iteratedDeriv_add3_le {u v w : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    {p : ℕ} {θ Au Av Aw : ℝ}
    (h1 : |iteratedDeriv p u θ| ≤ Au) (h2 : |iteratedDeriv p v θ| ≤ Av)
    (h3 : |iteratedDeriv p w θ| ≤ Aw) :
    |iteratedDeriv p (fun t ↦ u t + v t + w t) θ| ≤ Au + Av + Aw := by
  have hadd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      |iteratedDeriv p (fun t ↦ f t + g t) θ| ≤ |iteratedDeriv p f θ| + |iteratedDeriv p g θ| :=
    fun hf hg ↦ by
      rw [iteratedDeriv_fun_add ((hf.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))
        ((hg.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))]
      exact abs_add_le _ _
  linarith [hadd (hu.add hv) hw, hadd hu hv]

private lemma abs_iteratedDeriv_forceSubterm_prod_le {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {C0 Cφ Cw γ0 γc : ℝ}
    (hC0 : 0 ≤ C0) (hCφ0 : 0 ≤ Cφ) (hCw : 2 * Cφ * C0 ≤ Cw) (hγ0 : 0 ≤ γ0)
    (hγc : 8 * γ0 ≤ γc) (hγc1 : 1 ≤ γc) {k n : ℕ} (hkn : k ≤ n) {θ : ℝ}
    (hφ_bd : ∀ r, |iteratedDeriv r φ θ| ≤ Cφ * (4 * γ0) ^ r * (r.factorial : ℝ))
    (hψ_bd : ∀ r, |iteratedDeriv r ψ θ| ≤ C0 * γc ^ k * γc ^ r * (r.factorial : ℝ)) :
    ∀ r, |iteratedDeriv r (fun s ↦ φ s * ψ s) θ| ≤
      Cw * γc ^ n * γc ^ r * (r.factorial : ℝ) := by
  intro r
  have h := abs_iteratedDeriv_mul_le_shifted hφ hψ hCφ0 (by positivity)
    (Cψ := C0 * γc ^ k) (Bψ := γc) (by positivity) (by positivity)
    (by linarith) 0 r (fun s _ ↦ hφ_bd s)
    (fun s _ ↦ by simpa only [Nat.add_zero] using hψ_bd s)
  simp only [Nat.add_zero] at h
  refine h.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (Nat.cast_nonneg _)
  calc 2 * Cφ * (C0 * γc ^ k) = (2 * Cφ * C0) * γc ^ k := by ring
    _ ≤ Cw * γc ^ n := mul_le_mul hCw (pow_le_pow_right₀ hγc1 hkn) (by positivity)
        (by have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCφ0) hC0; linarith)

private lemma exists_bdyLayerCoeff_majorant_aux {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Ca > 0, ∃ R1 > 0, ∃ R2 > 0, ∃ R3 > 0, R3 ≤ 1 / 4 ∧
      ∀ j l q : ℕ, ∀ θ : ℝ,
        |iteratedDeriv q (bdyLayerCoeff cb b f X Y j l) θ| ≤
          Ca * R1 ^ j * R2 ^ q * R3 ^ l * ((j + q).factorial : ℝ) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hρ₀ := hchart.2.1; have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  rcases hbf with
    ⟨Cf, hCf, γf, hγf, Cb, hCb, γb, hγb, cb', hcb', hb_cd, hf_cd, hf_bd, hb_bd, hb_lo'⟩
  have hbf' : IsAnalyticReactionDiffusion2D Ω b f :=
    ⟨Cf, hCf, γf, hγf, Cb, hCb, γb, hγb, cb', hcb', hb_cd, hf_cd, hf_bd, hb_bd, hb_lo'⟩
  obtain ⟨C0_raw, _, γ0_raw, hγ0_raw, hcol_bd, hμh_bd⟩ :=
    exists_collarCoeff_factorial_bound hcol hbf' hcb hb_lo
  obtain ⟨Ctr, hCtr, Atr, hAtr, Btr, hBtr, htr_bd⟩ :=
    exists_outerTerm_boundary_trace_bound hcol hbf' hcb hb_lo
  let C0 : ℝ := max C0_raw 1; let γ0 : ℝ := max γ0_raw 1
  have hC0_1 : 1 ≤ C0 := le_max_right _ _; have hγ0_1 : 1 ≤ γ0 := le_max_right _ _
  have hC0_pos : 0 < C0 := by linarith
  have hγ0_pos : 0 < γ0 := by linarith
  have hC0_sq : 1 ≤ C0 ^ 2 * γ0 ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC0_1) (one_le_pow₀ hγ0_1)
  have hup : ∀ {v : ℝ} {k : ℕ}, v ≤ C0_raw * γ0_raw ^ k * (k.factorial : ℝ) →
      v ≤ C0 * γ0 ^ k * (k.factorial : ℝ) := fun {v k} hv ↦
    hv.trans <| mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ hγ0_raw.le (le_max_left _ _) k) (by positivity) hC0_pos.le)
      (Nat.cast_nonneg _)
  have hρ0_mem : (0 : ℝ) ∈ Icc 0 (2 * ρ₀ / 3) := ⟨le_rfl, by positivity⟩
  let μ := collarDecayRate cb b X Y; let h_inv := fun s ↦ (2 * μ s)⁻¹
  have hμ_cd := contDiff_collarDecayRate hcb hb_cd hX_cd hY_cd
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h_inv :=
    (contDiff_const.mul hμ_cd).inv fun θ ↦ by linarith [collarDecayRate_pos hcb b X Y θ]
  have hμ_bd : ∀ r θ, |iteratedDeriv r μ θ| ≤ C0 * γ0 ^ r * (r.factorial : ℝ) :=
    fun r θ ↦ hup (hμh_bd r θ).1
  have hh_bd : ∀ r θ, |iteratedDeriv r h_inv θ| ≤ C0 * γ0 ^ r * (r.factorial : ℝ) :=
    fun r θ ↦ hup (hμh_bd r θ).2
  let γc : ℝ := 8 * γ0; let Cw : ℝ := 32 * C0 ^ 3 * γ0 ^ 2
  have hγc_1 : 1 ≤ γc := by dsimp [γc]; linarith
  have hCw_nn : 0 ≤ Cw := by positivity
  have hT_bd : ∀ {A : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) A →
      (∀ n r θ, |planarIteratedPartial n r A 0 θ| ≤
        C0_raw * γ0_raw ^ (n + r) * ((n + r).factorial : ℝ)) →
      ∀ k r θ, |iteratedDeriv r (collarTaylorCoeff A k) θ| ≤
        C0 * γc ^ k * γc ^ r * (r.factorial : ℝ) := fun hA_cd hA k r θ ↦
    (abs_iteratedDeriv_collarTaylorCoeff_le hA_cd hC0_pos.le hγ0_pos.le k r
      (hup (hA k r θ))).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp [γc]; linarith) k) hC0_pos.le)
          (pow_le_pow_left₀ (by positivity) (by dsimp [γc]; linarith) r) (by positivity)
          (by positivity)) (Nat.cast_nonneg _)
  have hB_t := hT_bd (contDiff_collarB hb_cd hX_cd hY_cd) fun n r θ ↦ (hcol_bd n r 0 hρ0_mem θ).1
  have hC1_t := hT_bd (contDiff_collarC1 hX_cd hY_cd) fun n r θ ↦ (hcol_bd n r 0 hρ0_mem θ).2.1
  have hC2_t := hT_bd (contDiff_collarC2 hX_cd hY_cd) fun n r θ ↦ (hcol_bd n r 0 hρ0_mem θ).2.2.1
  have hC3_t := hT_bd (contDiff_collarC3 hX_cd hY_cd) fun n r θ ↦ (hcol_bd n r 0 hρ0_mem θ).2.2.2
  have hdμ_bd : ∀ r θ, |iteratedDeriv r (deriv μ) θ| ≤
      (2 * C0 * γ0) * (2 * γ0) ^ r * (r.factorial : ℝ) := fun r θ ↦ by
    rw [← iteratedDeriv_one (f := μ), iteratedDeriv_add_order r 1]
    exact (hμ_bd (r + 1) θ).trans <| (mul_le_mul_of_nonneg_left
      (by simpa using add_factorial_le_two_pow_mul_bl r 1) (by positivity)).trans_eq
      (by rw [pow_succ γ0, pow_succ (2 : ℝ), mul_pow]; ring)
  have hd2μ_bd : ∀ r θ, |iteratedDeriv r (iteratedDeriv 2 μ) θ| ≤
      (8 * C0 * γ0 ^ 2) * (4 * γ0) ^ r * (r.factorial : ℝ) := fun r θ ↦ by
    rw [iteratedDeriv_add_order r 2]
    exact (hμ_bd (r + 2) θ).trans <| (mul_le_mul_of_nonneg_left
      (by simpa [Nat.factorial] using add_factorial_le_two_pow_mul_bl r 2)
      (by positivity)).trans <| by
      rw [pow_add γ0 r 2, pow_add (2 : ℝ) r 2]
      have hpow : (2 : ℝ) ^ r ≤ (4 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      calc C0 * (γ0 ^ r * γ0 ^ 2) * ((2 : ℝ) ^ r * 2 ^ 2 * (r.factorial : ℝ) * 2)
          = (8 * C0 * γ0 ^ 2) * (2 : ℝ) ^ r * γ0 ^ r * (r.factorial : ℝ) := by ring
        _ ≤ (8 * C0 * γ0 ^ 2) * (4 : ℝ) ^ r * γ0 ^ r * (r.factorial : ℝ) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * C0 * γ0 ^ 2) * (4 * γ0) ^ r * (r.factorial : ℝ) := by rw [mul_pow]; ring
  have hdμ_sq_bd : ∀ r θ, |iteratedDeriv r (fun s ↦ (deriv μ s) ^ 2) θ| ≤
      (16 * C0 ^ 2 * γ0 ^ 2) * (4 * γ0) ^ r * (r.factorial : ℝ) := fun r θ ↦
    (abs_iteratedDeriv_pow_succ_le hμ_cd.deriv' (by positivity)
      (by positivity) (fun s ↦ hdμ_bd s θ) 1 r).trans_eq (by ring)
  have hw_mul : ∀ {φ ψ : ℝ → ℝ} (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
      {Cφ : ℝ} (_hCφ0 : 0 ≤ Cφ) (_hCφ : 2 * Cφ * C0 ≤ Cw) {k n : ℕ} (_hkn : k ≤ n) {θ : ℝ},
      (∀ r, |iteratedDeriv r φ θ| ≤ Cφ * (4 * γ0) ^ r * (r.factorial : ℝ)) →
      (∀ r, |iteratedDeriv r ψ θ| ≤ C0 * γc ^ k * γc ^ r * (r.factorial : ℝ)) →
      ∀ r, |iteratedDeriv r (fun s ↦ φ s * ψ s) θ| ≤
        Cw * γc ^ n * γc ^ r * (r.factorial : ℝ) :=
    fun {φ ψ} hφ hψ {Cφ} hCφ0 hCφ {k n} hkn {θ} hφ_b hψ_b r ↦
      abs_iteratedDeriv_forceSubterm_prod_le hφ hψ hC0_pos.le hCφ0 hCφ hγ0_pos.le
        (by dsimp [γc]; linarith) hγc_1 hkn hφ_b hψ_b r
  let R3 : ℝ := (4 * C0)⁻¹
  have hR3_pos : 0 < R3 := by positivity
  have hR3_quarter : R3 ≤ 1 / 4 := by
    dsimp [R3]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hR3_1 : R3 ≤ 1 := hR3_quarter.trans (by norm_num)
  let R2 : ℝ := max (max (4 * γ0) (2 * γc)) (max Btr 1)
  have hR2_1 : 1 ≤ R2 := (le_max_right Btr 1).trans (le_max_right _ _)
  have hR2_pos : 0 < R2 := by linarith
  have h2γc_R2 : 2 * γc ≤ R2 := (le_max_right _ _).trans (le_max_left _ _)
  have hBtr_R2 : Btr ≤ R2 := (le_max_left _ _).trans (le_max_right _ _)
  let Ca : ℝ := max Ctr 1
  have hCa_pos : 0 < Ca := lt_of_lt_of_le hCtr (le_max_left _ _)
  let Kn : ℝ := 2 * γc * R3⁻¹
  have _hKn_pos : 0 < Kn := by positivity
  let R1 : ℝ := max (max Atr 1) (max (2 * Kn) (288 * C0 * R3⁻¹ * Cw * R2 ^ 2 * Kn))
  have hR1_1 : 1 ≤ R1 := (le_max_right Atr 1).trans (le_max_left _ _)
  have hR1_pos : 0 < R1 := by linarith
  have hAtr_R1 : Atr ≤ R1 := (le_max_left Atr 1).trans (le_max_left _ _)
  have h2Kn_R1 : 2 * Kn ≤ R1 := (le_max_left _ _).trans (le_max_right _ _)
  have hbig_R1 : 288 * C0 * R3⁻¹ * Cw * R2 ^ 2 * Kn ≤ R1 :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Ca, hCa_pos, R1, hR1_pos, R2, hR2_pos, R3, hR3_pos, hR3_quarter, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro l q θ
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [funext (bdyLayerCoeff_zero_right cb b f X Y j)]
      by_cases he : Even j
      · simp only [he, ↓reduceIte, pow_zero, mul_one]
        rw [show (fun t ↦ -outerTerm cb b f (j / 2) (X t, Y t)) =
            fun t ↦ (-1 : ℝ) * outerTerm cb b f (j / 2) (X t, Y t) from funext fun _ ↦ by ring,
          iteratedDeriv_const_mul_field, abs_mul, abs_neg, abs_one, one_mul]
        have hj2 : 2 * (j / 2) = j := by rcases he with ⟨k, rfl⟩; omega
        refine (htr_bd (j / 2) q θ).trans ?_
        rw [hj2, Nat.add_comm q j]
        have hA : Atr ^ (j / 2) ≤ R1 ^ j := (pow_le_pow_left₀ hAtr.le hAtr_R1 (j / 2)).trans
          (pow_le_pow_right₀ hR1_1 (Nat.div_le_self j 2))
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (le_max_left _ _) hA
          (by positivity) hCa_pos.le) (pow_le_pow_left₀ hBtr.le hBtr_R2 q)
          (by positivity) (by positivity)) (Nat.cast_nonneg _)
      · simp only [he, ↓reduceIte]; exact iteratedDeriv_zero_fun_le (by positivity) q θ
    · by_cases hl2 : l ≤ 2 * j
      · have hforce_bd : ∀ m p : ℕ, |iteratedDeriv p (bdyLayerForceCoeff cb b f X Y j m) θ| ≤
            (36 * Cw * R2 ^ 2 * Kn * R1⁻¹) * Ca * R1 ^ j * R2 ^ p * R3 ^ m *
              ((j + p).factorial : ℝ) := fun m p ↦ by
          let M_sub := fun n : ℕ ↦ 2 * Cw * R2 ^ 2 * Ca * R1 ^ (j - n) * Kn ^ n *
            R2 ^ p * R3 ^ m * ((j + p).factorial : ℝ)
          let c := bdyLayerCoeff cb b f X Y
          have hc_all_cd := contDiff_bdyLayerCoeff hcb hb_cd hf_cd hX_cd hY_cd
          have hC0_Cw : C0 ≤ Cw := by
            have : C0 ≤ C0 * (C0 ^ 2 * γ0 ^ 2) := le_mul_of_one_le_right hC0_pos.le hC0_sq
            dsimp [Cw]; linarith
          have hw_neg : ∀ {g : ℝ → ℝ} {k n : ℕ}, k ≤ n →
              (∀ r, |iteratedDeriv r g θ| ≤ C0 * γc ^ k * γc ^ r * (r.factorial : ℝ)) →
              ∀ r, |iteratedDeriv r (fun s ↦ -g s) θ| ≤
                Cw * γc ^ n * γc ^ r * (r.factorial : ℝ) := fun {g k n} hkn hg r ↦ by
            rw [show (fun s ↦ -g s) = fun s ↦ (-1 : ℝ) * g s from funext fun _ ↦ by ring,
              iteratedDeriv_const_mul_field, abs_mul, abs_neg, abs_one, one_mul]
            exact (hg r).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul hC0_Cw (pow_le_pow_right₀ hγc_1 hkn) (by positivity) hCw_nn)
              (by positivity)) (Nat.cast_nonneg _)
          have hsub_app : ∀ {w : ℝ → ℝ} (_hw : ContDiff ℝ (⊤ : ℕ∞) w) {n d s δ : ℕ}
              (_hn1 : 1 ≤ n) (_hnj : n ≤ j) (_hd : d ≤ 2) (_hds : d + s ≤ n)
              (_hwb : ∀ r, |iteratedDeriv r w θ| ≤ Cw * γc ^ n * γc ^ r * (r.factorial : ℝ)),
              |iteratedDeriv p (fun t ↦ w t * shiftDividedPower s (2 * (j - n))
                (fun r ↦ iteratedDeriv d (c (j - n) (r + δ)) t) m) θ| ≤ M_sub n :=
            fun {w} hw {n d s δ} hn1 hnj hd hds hwb ↦
              abs_iteratedDeriv_forceSubterm_le hw (hc_all_cd (j - n))
                hCw_nn (by positivity) hCa_pos.le hR1_pos.le hR2_1 h2γc_R2 hR3_pos hR3_1
                hnj hd hds m p hwb (fun r s' ↦ ih (j - n) (by omega) r s' θ)
          have hT1_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
              (bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (c (j - n)) m) := fun n ↦
            contDiff_bdyLayerForceTerm1 hcb hb_cd hX_cd hY_cd n _ m (hc_all_cd _)
          have hT2_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞)
              (bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (c (j - n)) m) := fun n ↦
            contDiff_bdyLayerForceTerm2 hcb hb_cd hX_cd hY_cd n _ m (hc_all_cd _)
          have hT1_bd : ∀ n ∈ Finset.Icc 1 j,
              |iteratedDeriv p (bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (c (j - n)) m) θ| ≤
                3 * M_sub n := fun n hn ↦ by
            obtain ⟨hn1, hnj⟩ := Finset.mem_Icc.mp hn
            have hcB := contDiff_collarTaylorCoeff (contDiff_collarB hb_cd hX_cd hY_cd) n
            have hc1 := contDiff_collarTaylorCoeff (contDiff_collarC1 hX_cd hY_cd) (n - 1)
            have ht1 := hsub_app (d := 0) (s := n) (δ := 0) hcB.neg hn1 hnj (by omega) (by omega)
              (hw_neg le_rfl fun r ↦ hB_t n r θ)
            have ht2 := hsub_app (d := 0) (s := n - 1) (δ := 1) hc1.neg hn1 hnj (by omega)
              (by omega) (hw_neg (Nat.sub_le n 1) fun r ↦ hC1_t (n - 1) r θ)
            have h2C0 : 2 * C0 * C0 ≤ Cw := by
              have : C0 ^ 2 ≤ C0 ^ 2 * (C0 * γ0 ^ 2) :=
                le_mul_of_one_le_right (by positivity)
                  (one_le_mul_of_one_le_of_one_le hC0_1 (one_le_pow₀ hγ0_1))
              dsimp [Cw]; linarith
            have ht3 := hsub_app (d := 0) (s := n - 1) (δ := 0) (hc1.mul hμ_cd) hn1 hnj (by omega)
              (by omega) fun r ↦ by
                rw [show (fun s ↦ collarTaylorCoeff (collarC1 X Y) (n - 1) s * μ s) =
                  fun s ↦ μ s * collarTaylorCoeff (collarC1 X Y) (n - 1) s from
                  funext fun _ ↦ mul_comm _ _]
                exact hw_mul hμ_cd hc1 hC0_pos.le h2C0 (Nat.sub_le n 1)
                  (fun s ↦ (hμ_bd s θ).trans <| mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0_pos.le
                      (by linarith : γ0 ≤ 4 * γ0) s) hC0_pos.le) (Nat.cast_nonneg _))
                  (fun s ↦ hC1_t (n - 1) s θ) r
            simp only [iteratedDeriv_zero, Nat.add_zero] at ht1 ht2 ht3
            have hsum1 := iteratedDeriv_add3_le
              (hcB.neg.mul (contDiff_shiftDividedPower fun r ↦ hc_all_cd _ r))
              (hc1.neg.mul (contDiff_shiftDividedPower fun r ↦ hc_all_cd _ (r + 1)))
              ((hc1.mul hμ_cd).mul (contDiff_shiftDividedPower fun r ↦ hc_all_cd _ r))
              ht1 ht2 ht3
            exact hsum1.trans (by linarith)
          have hT2_bd : ∀ n ∈ Finset.Icc 2 j,
              |iteratedDeriv p (bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (c (j - n)) m) θ| ≤
                6 * M_sub n := fun n hn ↦ by
            obtain ⟨hn2, hnj⟩ := Finset.mem_Icc.mp hn; have hn1 : 1 ≤ n := by omega
            have hc3 := contDiff_collarTaylorCoeff (contDiff_collarC3 hX_cd hY_cd) (n - 2)
            have hc2 := contDiff_collarTaylorCoeff (contDiff_collarC2 hX_cd hY_cd) (n - 2)
            have hdμ : ContDiff ℝ (⊤ : ℕ∞) (deriv μ) := hμ_cd.deriv'
            have hd2μ := contDiff_iteratedDeriv_bl 2 hμ_cd
            have h24 : ∀ s, (2 * γ0) ^ s ≤ (4 * γ0) ^ s :=
              fun s ↦ pow_le_pow_left₀ (by positivity) (by linarith) s
            have hCw_dμ : 2 * (2 * C0 * γ0) * C0 ≤ Cw := by
              have : C0 ^ 2 * γ0 ≤ C0 ^ 2 * γ0 * (C0 * γ0) :=
                le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hC0_1 hγ0_1)
              dsimp [Cw]; linarith
            have hCw_2dμ : 2 * (4 * C0 * γ0) * C0 ≤ Cw := by
              have : C0 ^ 2 * γ0 ≤ C0 ^ 2 * γ0 * (C0 * γ0) :=
                le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hC0_1 hγ0_1)
              dsimp [Cw]; linarith
            have hCw_d2μ : 2 * (8 * C0 * γ0 ^ 2) * C0 ≤ Cw := by
              have : C0 ^ 2 * γ0 ^ 2 ≤ C0 ^ 2 * γ0 ^ 2 * C0 :=
                le_mul_of_one_le_right (by positivity) hC0_1
              dsimp [Cw]; linarith
            have hb1 := hsub_app (d := 1) (s := n - 2) (δ := 0) hc3.neg hn1 hnj (by omega)
              (by omega) (hw_neg (Nat.sub_le n 2) fun r ↦ hC3_t (n - 2) r θ)
            have hb2 := hsub_app (d := 0) (s := n - 1) (δ := 0) (hc3.mul hdμ) hn1 hnj (by omega)
              (by omega) fun r ↦ by
                rw [show (fun s ↦ collarTaylorCoeff (collarC3 X Y) (n - 2) s * deriv μ s) =
                  fun s ↦ deriv μ s * collarTaylorCoeff (collarC3 X Y) (n - 2) s from
                  funext fun _ ↦ mul_comm _ _]
                exact hw_mul hdμ hc3 (by positivity) hCw_dμ (Nat.sub_le n 2)
                  (fun s ↦ (hdμ_bd s θ).trans <| mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (h24 s) (by positivity)) (Nat.cast_nonneg _))
                  (fun s ↦ hC3_t (n - 2) s θ) r
            have hb3 := hsub_app (d := 2) (s := n - 2) (δ := 0) hc2.neg hn1 hnj (by omega)
              (by omega) (hw_neg (Nat.sub_le n 2) fun r ↦ hC2_t (n - 2) r θ)
            have hb4 := hsub_app (d := 1) (s := n - 1) (δ := 0) ((contDiff_const.mul hc2).mul hdμ)
              hn1 hnj (by omega) (by omega) fun r ↦ by
                rw [show (fun s ↦ 2 * collarTaylorCoeff (collarC2 X Y) (n - 2) s * deriv μ s) =
                  fun s ↦ (2 * deriv μ s) * collarTaylorCoeff (collarC2 X Y) (n - 2) s from
                  funext fun _ ↦ by ring]
                exact hw_mul (contDiff_const.mul hdμ) hc2 (Cφ := 4 * C0 * γ0) (by positivity)
                  hCw_2dμ (Nat.sub_le n 2) (fun s ↦ by
                    rw [iteratedDeriv_const_mul_field, abs_mul,
                      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                    exact (mul_le_mul_of_nonneg_left ((hdμ_bd s θ).trans <|
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h24 s)
                        (by positivity)) (Nat.cast_nonneg _)) (by norm_num)).trans_eq (by ring))
                  (fun s ↦ hC2_t (n - 2) s θ) r
            have hb5 := hsub_app (d := 0) (s := n) (δ := 0) (hc2.mul (hdμ.pow 2)).neg hn1 hnj
              (by omega) (by omega) fun r ↦ by
                rw [show (fun s ↦
                      -(collarTaylorCoeff (collarC2 X Y) (n - 2) s * (deriv μ s) ^ 2)) =
                    fun s ↦ (-(deriv μ s) ^ 2) * collarTaylorCoeff (collarC2 X Y) (n - 2) s from
                    funext fun _ ↦ by ring]
                exact hw_mul (hdμ.pow 2).neg hc2 (Cφ := 16 * C0 ^ 2 * γ0 ^ 2) (by positivity)
                  (by dsimp [Cw]; linarith) (Nat.sub_le n 2) (fun s ↦ by
                    rw [show (fun u ↦ -(deriv μ u) ^ 2) = fun u ↦ (-1 : ℝ) * (deriv μ u) ^ 2 from
                      funext fun _ ↦ by ring, iteratedDeriv_const_mul_field, abs_mul, abs_neg,
                      abs_one, one_mul]
                    exact hdμ_sq_bd s θ) (fun s ↦ hC2_t (n - 2) s θ) r
            have hb6 := hsub_app (d := 0) (s := n - 1) (δ := 0) (hc2.mul hd2μ) hn1 hnj (by omega)
              (by omega) fun r ↦ by
                rw [show (fun s ↦
                      collarTaylorCoeff (collarC2 X Y) (n - 2) s * iteratedDeriv 2 μ s) =
                    fun s ↦ iteratedDeriv 2 μ s * collarTaylorCoeff (collarC2 X Y) (n - 2) s from
                    funext fun _ ↦ mul_comm _ _]
                exact hw_mul hd2μ hc2 (by positivity) hCw_d2μ (Nat.sub_le n 2)
                  (fun s ↦ hd2μ_bd s θ) (fun s ↦ hC2_t (n - 2) s θ) r
            simp only [iteratedDeriv_zero, Nat.add_zero] at hb1 hb2 hb3 hb4 hb5 hb6
            let u1 : ℝ → ℝ := fun t ↦ -collarTaylorCoeff (collarC3 X Y) (n - 2) t *
              shiftDividedPower (n - 2) (2 * (j - n))
                (fun r ↦ iteratedDeriv 1 (c (j - n) r) t) m
            let u2 : ℝ → ℝ := fun t ↦ collarTaylorCoeff (collarC3 X Y) (n - 2) t * deriv μ t *
              shiftDividedPower (n - 1) (2 * (j - n)) (fun r ↦ c (j - n) r t) m
            let u3 : ℝ → ℝ := fun t ↦ -collarTaylorCoeff (collarC2 X Y) (n - 2) t *
              shiftDividedPower (n - 2) (2 * (j - n))
                (fun r ↦ iteratedDeriv 2 (c (j - n) r) t) m
            let u4 : ℝ → ℝ := fun t ↦
              2 * collarTaylorCoeff (collarC2 X Y) (n - 2) t * deriv μ t *
                shiftDividedPower (n - 1) (2 * (j - n))
                  (fun r ↦ iteratedDeriv 1 (c (j - n) r) t) m
            let u5 : ℝ → ℝ := fun t ↦
              -(collarTaylorCoeff (collarC2 X Y) (n - 2) t * deriv μ t ^ 2) *
                shiftDividedPower n (2 * (j - n)) (fun r ↦ c (j - n) r t) m
            let u6 : ℝ → ℝ := fun t ↦
              collarTaylorCoeff (collarC2 X Y) (n - 2) t *
                iteratedDeriv 2 (collarDecayRate cb b X Y) t *
                shiftDividedPower (n - 1) (2 * (j - n)) (fun r ↦ c (j - n) r t) m
            have f1 : ContDiff ℝ (⊤ : ℕ∞) u1 := hc3.neg.mul
              (contDiff_shiftDividedPower (s := n - 2) (K := 2 * (j - n)) (m := m)
                fun r ↦ contDiff_iteratedDeriv_bl 1 (hc_all_cd (j - n) r))
            have f2 : ContDiff ℝ (⊤ : ℕ∞) u2 := (hc3.mul hdμ).mul
              (contDiff_shiftDividedPower (s := n - 1) (K := 2 * (j - n)) (m := m)
                fun r ↦ hc_all_cd (j - n) r)
            have f3 : ContDiff ℝ (⊤ : ℕ∞) u3 := hc2.neg.mul
              (contDiff_shiftDividedPower (s := n - 2) (K := 2 * (j - n)) (m := m)
                fun r ↦ contDiff_iteratedDeriv_bl 2 (hc_all_cd (j - n) r))
            have f4 : ContDiff ℝ (⊤ : ℕ∞) u4 := ((contDiff_const.mul hc2).mul hdμ).mul
              (contDiff_shiftDividedPower (s := n - 1) (K := 2 * (j - n)) (m := m)
                fun r ↦ contDiff_iteratedDeriv_bl 1 (hc_all_cd (j - n) r))
            have f5 : ContDiff ℝ (⊤ : ℕ∞) u5 := (hc2.mul (hdμ.pow 2)).neg.mul
              (contDiff_shiftDividedPower (s := n) (K := 2 * (j - n)) (m := m)
                fun r ↦ hc_all_cd (j - n) r)
            have f6 : ContDiff ℝ (⊤ : ℕ∞) u6 := (hc2.mul hd2μ).mul
              (contDiff_shiftDividedPower (s := n - 1) (K := 2 * (j - n)) (m := m)
                fun r ↦ hc_all_cd (j - n) r)
            have hA := iteratedDeriv_add3_le f1 f2 f3 hb1 hb2 hb3
            have hB := iteratedDeriv_add3_le f4 f5 f6 hb4 hb5 hb6
            have hfun := iteratedDeriv_fun_add
              ((((f1.add f2).add f3).contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))
              ((((f4.add f5).add f6).contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))
            have hsplit : bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (c (j - n)) m =
                fun t ↦ (u1 t + u2 t + u3 t) + (u4 t + u5 t + u6 t) :=
              funext fun _ ↦ by dsimp [bdyLayerForceTerm2, u1, u2, u3, u4, u5, u6]; ring
            rw [hsplit, hfun]
            exact (abs_add_le _ _).trans ((add_le_add hA hB).trans (by linarith))
          have hfeq : bdyLayerForceCoeff cb b f X Y j m = fun t ↦
              (∑ n ∈ Finset.Icc 1 j, bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (c (j - n)) m t) +
              (∑ n ∈ Finset.Icc 2 j, bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (c (j - n)) m t) :=
            funext fun t ↦ bdyLayerForceCoeff_eq_terms cb b f X Y j m t
          rw [hfeq, iteratedDeriv_fun_add
            (((ContDiff.sum fun n _ ↦ hT1_cd n).contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))
            (((ContDiff.sum fun n _ ↦ hT2_cd n).contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p)),
            iteratedDeriv_sum_bl _ _ (fun n _ ↦ hT1_cd n),
            iteratedDeriv_sum_bl _ _ (fun n _ ↦ hT2_cd n)]
          have hs1 : |∑ n ∈ Finset.Icc 1 j,
                iteratedDeriv p (bdyLayerForceTerm1 cb b X Y n (2 * (j - n)) (c (j - n)) m) θ| ≤
              ∑ n ∈ Finset.Icc 1 j, 3 * M_sub n :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hT1_bd)
          have hs2 : |∑ n ∈ Finset.Icc 2 j,
                iteratedDeriv p (bdyLayerForceTerm2 cb b X Y n (2 * (j - n)) (c (j - n)) m) θ| ≤
              ∑ n ∈ Finset.Icc 1 j, 6 * M_sub n :=
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hT2_bd)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc (by omega) le_rfl) fun n _ _ ↦ by dsimp [M_sub]; positivity)
          let M_base : ℝ :=
            2 * Cw * R2 ^ 2 * Ca * R1 ^ j * R2 ^ p * R3 ^ m * ((j + p).factorial : ℝ)
          have hM_eq : ∀ n ∈ Finset.Icc 1 j, M_sub n = M_base * (Kn * R1⁻¹) ^ n := fun n hn ↦ by
            have hnj : n ≤ j := (Finset.mem_Icc.mp hn).2
            have hpow : R1 ^ (j - n) = R1 ^ j * (R1⁻¹) ^ n := by
              calc R1 ^ (j - n) = (R1 ^ (j - n) * R1 ^ n) * (R1⁻¹) ^ n := by
                    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR1_pos.ne', one_pow, mul_one]
                _ = R1 ^ j * (R1⁻¹) ^ n := by rw [← pow_add, Nat.sub_add_cancel hnj]
            dsimp only [M_sub, M_base, Kn]; rw [hpow]; simp only [mul_pow]; ring
          have hsum_bd : ∑ n ∈ Finset.Icc 1 j, 9 * M_sub n ≤ 9 * M_base * (2 * (Kn * R1⁻¹)) := by
            rw [show ∑ n ∈ Finset.Icc 1 j, 9 * M_sub n =
                (9 * M_base) * ∑ n ∈ Finset.Icc 1 j, (Kn * R1⁻¹) ^ n by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by rw [hM_eq n hn]; ring]
            refine mul_le_mul_of_nonneg_left (sum_ratio_pow_le_two (by positivity) ?_ j)
              (by dsimp [M_base]; positivity)
            rw [show 2 * (Kn * R1⁻¹) = (2 * Kn) * R1⁻¹ by ring]
            exact mul_inv_le_one_of_le₀ h2Kn_R1 hR1_pos.le
          have hcombine : ∑ n ∈ Finset.Icc 1 j, 3 * M_sub n + ∑ n ∈ Finset.Icc 1 j, 6 * M_sub n =
              ∑ n ∈ Finset.Icc 1 j, 9 * M_sub n := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
          exact (abs_add_le _ _).trans <|
            ((add_le_add hs1 hs2).trans_eq hcombine).trans <|
              hsum_bd.trans_eq (by dsimp [M_base]; ring)
        rw [funext (bdyLayerCoeff_pos_eq cb b f X Y (by omega) hl2)]
        have hforce_cd : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (bdyLayerForceCoeff cb b f X Y j m) :=
          contDiff_bdyLayerForceCoeff hcb hb_cd hf_cd hX_cd hY_cd j
        have hsum_cd : ∀ m ∈ Finset.Ico (l - 1) (2 * j), ContDiff ℝ (⊤ : ℕ∞) fun θ' ↦
            bdyLayerForceCoeff cb b f X Y j m θ' * h_inv θ' ^ (m + 2 - l) :=
          fun m _ ↦ (hforce_cd m).mul (hh_cd.pow _)
        rw [iteratedDeriv_sum_bl _ _ hsum_cd q θ]
        let D_f : ℝ := (36 * Cw * R2 ^ 2 * Kn * R1⁻¹) * Ca * R1 ^ j
        let B_tot : ℝ := Ca * R1 ^ j * R2 ^ q * R3 ^ l * ((j + q).factorial : ℝ)
        have hterm_bd : ∀ m ∈ Finset.Ico (l - 1) (2 * j),
            |iteratedDeriv q (fun θ' ↦
              bdyLayerForceCoeff cb b f X Y j m θ' * h_inv θ' ^ (m + 2 - l)) θ| ≤
            B_tot * ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1) := fun m hm ↦ by
          have hm1 : l - 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hl_m2 : l ≤ m + 2 := by omega
          have hpow_h : ∀ r, |iteratedDeriv r (fun s ↦ h_inv s ^ (m + 2 - l)) θ| ≤
              (2 * C0) ^ (m + 2 - l) * (2 * γ0) ^ r * (r.factorial : ℝ) := fun r ↦
            abs_iteratedDeriv_pow_le hh_cd hC0_1 hγ0_pos.le (fun s ↦ hh_bd s θ) (m + 2 - l) r
          have hmul := abs_iteratedDeriv_mul_le_shifted (hh_cd.pow (m + 2 - l)) (hforce_cd m)
            (pow_nonneg (by positivity) _) (by positivity)
            (Cψ := D_f * R3 ^ m) (Bψ := R2) (by dsimp [D_f]; positivity) hR2_pos.le
            (by linarith) j q (fun r _ ↦ hpow_h r)
            (fun r _ ↦ by
              have hb := hforce_bd m r
              rw [Nat.add_comm j r] at hb
              exact hb.trans_eq (by dsimp [D_f]; ring))
          rw [show (fun s ↦ bdyLayerForceCoeff cb b f X Y j m s * h_inv s ^ (m + 2 - l)) =
              fun s ↦ h_inv s ^ (m + 2 - l) * bdyLayerForceCoeff cb b f X Y j m s from
            funext fun _ ↦ mul_comm _ _]
          rw [Nat.add_comm q j] at hmul
          have h2C0R3 : 2 * C0 * R3 = 1 / 2 := by dsimp [R3]; field_simp [hC0_pos.ne']; ring
          have hpow_R3 : (2 * C0) ^ (m + 2 - l) * R3 ^ m =
              ((1 / 2 : ℝ)) ^ (m + 2 - l) * R3 ^ l * R3⁻¹ ^ 2 := by
            have hR3m : R3 ^ m = R3 ^ (m + 2 - l) * R3 ^ l * R3⁻¹ ^ 2 := by
              have hinv2 : R3 ^ 2 * R3⁻¹ ^ 2 = 1 := by
                rw [← mul_pow, mul_inv_cancel₀ hR3_pos.ne', one_pow]
              calc R3 ^ m = (R3 ^ m * R3 ^ 2) * R3⁻¹ ^ 2 := by rw [mul_assoc, hinv2, mul_one]
                _ = R3 ^ (m + 2) * R3⁻¹ ^ 2 := by rw [← pow_add]
                _ = R3 ^ (m + 2 - l + l) * R3⁻¹ ^ 2 := by
                    congr 2; exact (Nat.sub_add_cancel hl_m2).symm
                _ = R3 ^ (m + 2 - l) * R3 ^ l * R3⁻¹ ^ 2 := by rw [pow_add]
            rw [hR3m, show (2 * C0) ^ (m + 2 - l) * (R3 ^ (m + 2 - l) * R3 ^ l * R3⁻¹ ^ 2) =
              (2 * C0 * R3) ^ (m + 2 - l) * R3 ^ l * R3⁻¹ ^ 2 by
                rw [mul_pow (2 * C0) R3]; ring, h2C0R3]
          have hcoef : 2 * (36 * Cw * R2 ^ 2 * Kn * R1⁻¹) * R3⁻¹ ^ 2 ≤ 1 := by
            have hinv3 : R3⁻¹ = 4 * C0 := by dsimp [R3]; rw [inv_inv]
            have hbig2 : 72 * Cw * R2 ^ 2 * Kn * R3⁻¹ ^ 2 ≤ R1 := by
              calc 72 * Cw * R2 ^ 2 * Kn * R3⁻¹ ^ 2
                  = 72 * Cw * R2 ^ 2 * Kn * (4 * C0 * R3⁻¹) := by rw [← hinv3]; ring
                _ ≤ R1 := by linarith [hbig_R1]
            rw [show 2 * (36 * Cw * R2 ^ 2 * Kn * R1⁻¹) * R3⁻¹ ^ 2 =
              (72 * Cw * R2 ^ 2 * Kn * R3⁻¹ ^ 2) * R1⁻¹ by ring]
            exact mul_inv_le_one_of_le₀ hbig2 hR1_pos.le
          have hm2l : m + 2 - l = m - (l - 1) + 1 := by omega
          calc |iteratedDeriv q (fun s ↦
                h_inv s ^ (m + 2 - l) * bdyLayerForceCoeff cb b f X Y j m s) θ|
              ≤ 2 * (2 * C0) ^ (m + 2 - l) * (D_f * R3 ^ m) * R2 ^ q *
                  ((j + q).factorial : ℝ) := hmul
            _ = (2 * (36 * Cw * R2 ^ 2 * Kn * R1⁻¹)) *
                  (Ca * R1 ^ j * R2 ^ q * ((2 * C0) ^ (m + 2 - l) * R3 ^ m) *
                    ((j + q).factorial : ℝ)) := by dsimp only [D_f]; ring
            _ = (2 * (36 * Cw * R2 ^ 2 * Kn * R1⁻¹) * R3⁻¹ ^ 2) *
                  (B_tot * ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1)) := by
                rw [hpow_R3]; dsimp only [B_tot]; rw [← hm2l]; ring
            _ ≤ 1 * (B_tot * ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1)) :=
                mul_le_mul_of_nonneg_right hcoef (by dsimp [B_tot]; positivity)
            _ = B_tot * ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1) := one_mul _
        have hgeom_sum : ∑ m ∈ Finset.Ico (l - 1) (2 * j),
              ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1) ≤ 1 := by
          have hbij : ∑ m ∈ Finset.Ico (l - 1) (2 * j), ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1) =
              ∑ k ∈ Finset.range (2 * j - (l - 1)), (1 / 2 : ℝ) * ((1 / 2 : ℝ)) ^ k :=
            Finset.sum_nbij' (fun m ↦ m - (l - 1)) (fun k ↦ k + (l - 1))
              (fun m hm ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega)
              (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
              (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; omega)
              (fun _ _ ↦ by omega) (fun m _ ↦ by rw [pow_succ', mul_comm])
          rw [hbij, ← Finset.mul_sum]; linarith [sum_half_pow_le_bl (2 * j - (l - 1))]
        calc |∑ m ∈ Finset.Ico (l - 1) (2 * j), iteratedDeriv q (fun θ' ↦
              bdyLayerForceCoeff cb b f X Y j m θ' * h_inv θ' ^ (m + 2 - l)) θ|
            ≤ ∑ m ∈ Finset.Ico (l - 1) (2 * j), |iteratedDeriv q (fun θ' ↦
                  bdyLayerForceCoeff cb b f X Y j m θ' * h_inv θ' ^ (m + 2 - l)) θ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Ico (l - 1) (2 * j), B_tot * ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1) :=
              Finset.sum_le_sum hterm_bd
          _ = B_tot * ∑ m ∈ Finset.Ico (l - 1) (2 * j), ((1 / 2 : ℝ)) ^ (m - (l - 1) + 1) := by
              rw [← Finset.mul_sum]
          _ ≤ B_tot * 1 := mul_le_mul_of_nonneg_left hgeom_sum (by dsimp [B_tot]; positivity)
          _ = Ca * R1 ^ j * R2 ^ q * R3 ^ l * ((j + q).factorial : ℝ) := by dsimp [B_tot]; ring
      · rw [funext (bdyLayerCoeff_eq_zero_of_gt cb b f X Y (by omega))]
        exact iteratedDeriv_zero_fun_le (by positivity) q θ

/-- **Uniform shifted factorial majorant bounds** for `bdyLayerCoeff`: there exist constants
$C_a, R_1, R_2, R_3 > 0$ such that $|\partial_\theta^q c_{j, l}(\theta)| \le
C_a R_1^j R_2^q R_3^l (j + q)!$ for all $j, l, q \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem exists_bdyLayerCoeff_factorial_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) :
    ∃ Ca > 0, ∃ R1 > 0, ∃ R2 > 0, ∃ R3 > 0,
      ∀ j l q : ℕ, ∀ θ : ℝ,
        |iteratedDeriv q (bdyLayerCoeff cb b f X Y j l) θ| ≤
          Ca * R1 ^ j * R2 ^ q * R3 ^ l * ((j + q).factorial : ℝ) := by
  obtain ⟨Ca, hCa, R1, hR1, R2, hR2, R3, hR3, _, hbd⟩ :=
    exists_bdyLayerCoeff_majorant_aux hcol hbf hcb hb_lo
  exact ⟨Ca, hCa, R1, hR1, R2, hR2, R3, hR3, hbd⟩

end MajorantBounds

end PaperLib.SingularReactionDiffusion

end
