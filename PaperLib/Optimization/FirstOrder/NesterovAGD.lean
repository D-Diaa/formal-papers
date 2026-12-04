/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Constant-Momentum Nesterov Accelerated Gradient Descent (AGD)

Unconstrained constant-momentum Nesterov accelerated gradient descent (AGD) on real inner product
and Hilbert spaces for `μ`-strongly convex and `L`-smooth objectives (`0 < μ ≤ L`), reusing the
canonical momentum `TauCeti.scApgMomentum` and estimate-sequence anchor `TauCeti.scApgAnchor`:

- **Algorithmic recursion (`Optimization.nesterovAgdStep`, `Optimization.nesterovAgdState`)**:
  iterates `z_{k + 1} = zHat_k - η • g zHat_k` and
  `zHat_{k + 1} = z_{k + 1} + θ • (z_{k + 1} - z_k)` initialized at `zHat_0 = z_0`, together with
  component projections `Optimization.nesterovAgdZ`, `Optimization.nesterovAgdZHat`, and the lagged
  sequence `Optimization.nesterovAgdPrevZ`.
- **Wang–Boyd–Nesterov Lyapunov convergence**: for `η = 1 / L` and
  `θ = TauCeti.scApgMomentum L μ`, the Lyapunov energy
  `Optimization.nesterovAgdLyapunov` contracts by `1 - 1 / √(L / μ)` at each step, yielding
  `‖z_K - zStar‖ ^ 2 ≤ (L / μ + 1) * (1 - 1 / √(L / μ)) ^ K * ‖z₀ - zStar‖ ^ 2`, its norm form,
  and the explicit logarithmic iteration bound `Optimization.norm_nesterovAgdZ_sub_le_of_iter`
  (as well as `Optimization.nesterovAgdIterBound` and Hilbert minimizer existence).
- **Warm-started inner-AGD finite-sum log-AM-GM telescope**: explicit closed-form upper bounds on
  the total inner AGD iteration count across `T` outer steps whose initial warm-start distance at
  step `t ≥ 1` scales as `ε̃ + c * s (t - 1)` with `∑ s t ^ 3 ≤ B`, derived via
  `(a + b) ^ 3 ≤ 8 * (a ^ 3 + b ^ 3)` and AM-GM on the product inside the logarithm.
- **Non-vacuity and step-size sharpness witnesses**: an anisotropic `EuclideanSpace ℝ (Fin 2)`
  quadratic witness (`μ = 1`, `L = 4`, `θ = 1 / 3 > 0`) with non-terminating iterates, together
  with a closed-form 1D quadratic witness showing exact 1-step convergence at `η = 1 / L` and
  exponential divergence (`2 ^ k` in iterate norm, `4 ^ k` in Lyapunov energy) when `η = 3 / L`.

## Main declarations

- **AGD recursion**: `Optimization.nesterovAgdStep`, `Optimization.nesterovAgdStep_def`,
  `Optimization.nesterovAgdStep_fst`, `Optimization.nesterovAgdStep_snd`,
  `Optimization.nesterovAgdState`, `Optimization.nesterovAgdState_def`,
  `Optimization.nesterovAgdState_zero`, `Optimization.nesterovAgdState_succ`,
  `Optimization.nesterovAgdZ`, `Optimization.nesterovAgdZ_def`,
  `Optimization.nesterovAgdZ_zero`, `Optimization.nesterovAgdZ_succ`,
  `Optimization.nesterovAgdZHat`, `Optimization.nesterovAgdZHat_def`,
  `Optimization.nesterovAgdZHat_zero`, `Optimization.nesterovAgdZHat_succ`,
  `Optimization.nesterovAgdPrevZ`, `Optimization.nesterovAgdPrevZ_def`,
  `Optimization.nesterovAgdPrevZ_zero`, `Optimization.nesterovAgdPrevZ_succ`.
- **Lyapunov convergence & iteration complexity**: `Optimization.nesterovAgdLyapunov`,
  `Optimization.nesterovAgdLyapunov_def`, `Optimization.nesterovAgdLyapunov_self`,
  `Optimization.nesterovAgdIterBound`, `Optimization.nesterovAgdIterBound_def`,
  `Optimization.existsUnique_isMinOn_of_strongConvexOn_univ`,
  `Optimization.nesterovAgdLyapunov_succ_le`, `Optimization.nesterovAgdLyapunov_le_pow_mul`,
  `Optimization.nesterovAgdLyapunov_zero_le`, `Optimization.norm_nesterovAgdZ_sub_sq_le`,
  `Optimization.norm_nesterovAgdZ_sub_le`, `Optimization.norm_nesterovAgdZ_sub_le_of_iter`,
  `Optimization.norm_nesterovAgdZ_sub_le_of_iterBound`.
- **Warm-started log-AM-GM telescope**:
  `Optimization.sum_nesterovAgdIter_warmStart_le`,
  `Optimization.two_mul_sum_nesterovAgdIter_warmStart_le`,
  `Optimization.sum_nesterovAgdIter_warmStart_le_four_thirds`.
- **Non-vacuity & sharpness witnesses**:
  `Optimization.exists_nontrivial_nesterovAgd_euclideanTwo_witness`,
  `Optimization.nesterovAgdZ_half_sq_real_zero_momentum`,
  `Optimization.nesterovAgd_half_sq_real_one_step_exact`,
  `Optimization.nesterovAgd_half_sq_real_diverge_at_three_div_L`.
-/

@[expose] public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Unconstrained constant-momentum Nesterov AGD recursion -/

section Recursion

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Single step of unconstrained constant-momentum Nesterov AGD from `(zPrev, zHat)`:
computes `zNext = zHat - η • g zHat` and extrapolates `zNext + θ • (zNext - zPrev)`. -/
def nesterovAgdStep (g : H → H) (η θ : ℝ) (p : H × H) : H × H :=
  let zNext := p.2 - η • g p.2
  (zNext, zNext + θ • (zNext - p.1))

/-- Defining formula for `Optimization.nesterovAgdStep`. -/
theorem nesterovAgdStep_def (g : H → H) (η θ : ℝ) (p : H × H) :
    nesterovAgdStep g η θ p =
      (p.2 - η • g p.2, (p.2 - η • g p.2) + θ • ((p.2 - η • g p.2) - p.1)) :=
  rfl

/-- First coordinate of `Optimization.nesterovAgdStep`. -/
@[simp, grind =]
theorem nesterovAgdStep_fst (g : H → H) (η θ : ℝ) (p : H × H) :
    (nesterovAgdStep g η θ p).1 = p.2 - η • g p.2 :=
  rfl

/-- Second coordinate of `Optimization.nesterovAgdStep`. -/
@[simp, grind =]
theorem nesterovAgdStep_snd (g : H → H) (η θ : ℝ) (p : H × H) :
    (nesterovAgdStep g η θ p).2 = (p.2 - η • g p.2) + θ • ((p.2 - η • g p.2) - p.1) :=
  rfl

/-- State trajectory `(z_k, zHat_k)` of unconstrained constant-momentum Nesterov AGD initialized
at `zHat_0 = z_0`. -/
def nesterovAgdState (g : H → H) (η θ : ℝ) (z₀ : H) : ℕ → H × H
  | 0 => (z₀, z₀)
  | k + 1 => nesterovAgdStep g η θ (nesterovAgdState g η θ z₀ k)

/-- Zero-step evaluation of `Optimization.nesterovAgdState`. -/
@[simp, grind =]
theorem nesterovAgdState_zero (g : H → H) (η θ : ℝ) (z₀ : H) :
    nesterovAgdState g η θ z₀ 0 = (z₀, z₀) :=
  rfl

/-- Successor evaluation of `Optimization.nesterovAgdState`. -/
@[simp, grind =]
theorem nesterovAgdState_succ (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdState g η θ z₀ (k + 1) = nesterovAgdStep g η θ (nesterovAgdState g η θ z₀ k) :=
  rfl

/-- Recursive characterization of `Optimization.nesterovAgdState`. -/
theorem nesterovAgdState_def (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdState g η θ z₀ k =
      Nat.casesOn k (z₀, z₀) (fun m ↦ nesterovAgdStep g η θ (nesterovAgdState g η θ z₀ m)) := by
  cases k <;> rfl

/-- Primal iterate sequence `z_k` of unconstrained constant-momentum Nesterov AGD. -/
def nesterovAgdZ (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) : H :=
  (nesterovAgdState g η θ z₀ k).1

/-- Defining formula for `Optimization.nesterovAgdZ`. -/
theorem nesterovAgdZ_def (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdZ g η θ z₀ k = (nesterovAgdState g η θ z₀ k).1 :=
  rfl

/-- Extrapolated sequence `zHat_k` of unconstrained constant-momentum Nesterov AGD. -/
def nesterovAgdZHat (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) : H :=
  (nesterovAgdState g η θ z₀ k).2

/-- Defining formula for `Optimization.nesterovAgdZHat`. -/
theorem nesterovAgdZHat_def (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdZHat g η θ z₀ k = (nesterovAgdState g η θ z₀ k).2 :=
  rfl

/-- Initial primal iterate `z_0`. -/
@[simp, grind =]
theorem nesterovAgdZ_zero (g : H → H) (η θ : ℝ) (z₀ : H) :
    nesterovAgdZ g η θ z₀ 0 = z₀ :=
  rfl

/-- Initial extrapolated iterate `zHat_0 = z_0`. -/
@[simp, grind =]
theorem nesterovAgdZHat_zero (g : H → H) (η θ : ℝ) (z₀ : H) :
    nesterovAgdZHat g η θ z₀ 0 = z₀ :=
  rfl

/-- Primal gradient step `z_{k + 1} = zHat_k - η • g zHat_k`. -/
@[simp, grind =]
theorem nesterovAgdZ_succ (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdZ g η θ z₀ (k + 1) =
      nesterovAgdZHat g η θ z₀ k - η • g (nesterovAgdZHat g η θ z₀ k) :=
  rfl

/-- Momentum extrapolation step `zHat_{k + 1} = z_{k + 1} + θ • (z_{k + 1} - z_k)`. -/
@[simp, grind =]
theorem nesterovAgdZHat_succ (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdZHat g η θ z₀ (k + 1) =
      nesterovAgdZ g η θ z₀ (k + 1) +
        θ • (nesterovAgdZ g η θ z₀ (k + 1) - nesterovAgdZ g η θ z₀ k) :=
  rfl

/-- Lagged primal sequence (`0 ↦ z₀`, `k + 1 ↦ z_k`) indexing the AGD anchor uniformly. -/
def nesterovAgdPrevZ (g : H → H) (η θ : ℝ) (z₀ : H) : ℕ → H
  | 0 => z₀
  | k + 1 => nesterovAgdZ g η θ z₀ k

/-- Zero-step evaluation of `Optimization.nesterovAgdPrevZ`. -/
@[simp, grind =]
theorem nesterovAgdPrevZ_zero (g : H → H) (η θ : ℝ) (z₀ : H) :
    nesterovAgdPrevZ g η θ z₀ 0 = z₀ :=
  rfl

/-- Successor evaluation of `Optimization.nesterovAgdPrevZ`. -/
@[simp, grind =]
theorem nesterovAgdPrevZ_succ (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdPrevZ g η θ z₀ (k + 1) = nesterovAgdZ g η θ z₀ k :=
  rfl

/-- Recursive characterization of `Optimization.nesterovAgdPrevZ`. -/
theorem nesterovAgdPrevZ_def (g : H → H) (η θ : ℝ) (z₀ : H) (k : ℕ) :
    nesterovAgdPrevZ g η θ z₀ k =
      Nat.casesOn k z₀ (fun m ↦ nesterovAgdZ g η θ z₀ m) := by
  cases k <;> rfl

end Recursion

/-! ### Lyapunov functional, iteration bound, and Wang–Boyd–Nesterov convergence -/

section LyapunovAndBoundDefs

/-- Logarithmic iteration bound `⌈2 * √κ * log(√(κ + 1) * D / ε)⌉₊` for constant-momentum
Nesterov AGD to achieve `‖z_K - zStar‖ ≤ ε` from initial distance `‖z₀ - zStar‖ ≤ D`. -/
def nesterovAgdIterBound (κ D ε : ℝ) : ℕ :=
  Nat.ceil (2 * Real.sqrt κ * Real.log (Real.sqrt (κ + 1) * D / ε))

/-- Defining formula for `Optimization.nesterovAgdIterBound`. -/
theorem nesterovAgdIterBound_def (κ D ε : ℝ) :
    nesterovAgdIterBound κ D ε =
      Nat.ceil (2 * Real.sqrt κ * Real.log (Real.sqrt (κ + 1) * D / ε)) :=
  rfl

section NormedLyapunov

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Wang–Boyd–Nesterov Lyapunov energy
`(h zCurr - h zStar) + (μ / 2) * ‖TauCeti.scApgAnchor L μ zPrev zCurr - zStar‖ ^ 2`. -/
def nesterovAgdLyapunov (h : H → ℝ) (L μ : ℝ) (zStar zPrev zCurr : H) : ℝ :=
  (h zCurr - h zStar) + μ / 2 * ‖TauCeti.scApgAnchor L μ zPrev zCurr - zStar‖ ^ 2

/-- Defining formula for `Optimization.nesterovAgdLyapunov`. -/
theorem nesterovAgdLyapunov_def (h : H → ℝ) (L μ : ℝ) (zStar zPrev zCurr : H) :
    nesterovAgdLyapunov h L μ zStar zPrev zCurr =
      (h zCurr - h zStar) + μ / 2 * ‖TauCeti.scApgAnchor L μ zPrev zCurr - zStar‖ ^ 2 :=
  rfl

/-- At `zPrev = zCurr`, `Optimization.nesterovAgdLyapunov` reduces to
`(h z - h zStar) + (μ / 2) * ‖z - zStar‖ ^ 2`. -/
@[simp, grind =]
theorem nesterovAgdLyapunov_self (h : H → ℝ) (L μ : ℝ) (zStar z : H) :
    nesterovAgdLyapunov h L μ zStar z z = (h z - h zStar) + μ / 2 * ‖z - zStar‖ ^ 2 := by
  rw [nesterovAgdLyapunov_def, TauCeti.scApgAnchor_self]

private lemma nesterovAgdZHat_anchor_relation (g : H → H) {L μ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (z₀ : H) (k : ℕ) :
    (1 + Real.sqrt (μ / L)) • nesterovAgdZHat g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k =
      nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k +
        Real.sqrt (μ / L) • TauCeti.scApgAnchor L μ
          (nesterovAgdPrevZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k)
          (nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k) := by
  cases k with
  | zero =>
    simp only [nesterovAgdZHat_zero, nesterovAgdZ_zero, nesterovAgdPrevZ_zero,
      TauCeti.scApgAnchor_self]
    module
  | succ m =>
    rw [nesterovAgdZHat_succ, nesterovAgdPrevZ_succ, TauCeti.scApgAnchor_def,
      TauCeti.scApgMomentum_eq_div_sqrt_div hμ.le hL, smul_add, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (div_pos hμ hL)).ne']
    module

end NormedLyapunov

end LyapunovAndBoundDefs

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the global minimizer of a `μ`-strongly convex (`0 < μ`) lower
semicontinuous function on a real Hilbert space. -/
theorem existsUnique_isMinOn_of_strongConvexOn_univ [CompleteSpace H] {h : H →
    ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn univ μ h) (hlsc : LowerSemicontinuous h) :
    ∃! zStar : H, IsMinOn h univ zStar := by
  have hψ : TauCeti.IsProper (0 : H → EReal) := TauCeti.isProper_coe (0 : H → ℝ)
  have hconvψ : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
    exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hset : {x : H | (0 : H → EReal) x ≠ ⊤} = univ := by ext x; simp
  obtain ⟨zStar, ⟨_, hzMin⟩, huniq⟩ :=
    TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (subset_univ _) hψ
      continuous_const.lowerSemicontinuous hconvψ hμ hsc (hlsc.lowerSemicontinuousOn univ)
  have hcomp : TauCeti.compositeObj h (0 : H → EReal) = h :=
    funext (TauCeti.compositeObj_zero_right h)
  rw [hcomp, hset] at hzMin huniq
  exact ⟨zStar, hzMin, fun y hy ↦ huniq y ⟨by simp, hy⟩⟩

private lemma norm_affine_sq_eq (a b : ℝ) (hab : a + b = 1) (x y : H) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  nlinarith [norm_sub_sq_real x y, show a ^ 2 = a - a * b by rw [show b = 1 - a by linarith]; ring,
    show b ^ 2 = b - a * b by rw [show a = 1 - b by linarith]; ring]

private lemma gradStep_sub_le_three_point {h : H → ℝ} {g : H → H} {L μ : ℝ} (hL : 0 < L)
    (hsc : StrongConvexOn univ μ h) (hsm : TauCeti.HasLipschitzGrad L h g) (y u : H) :
    h (y - (1 / L) • g y) - h u ≤
      L * ⟪(y - (1 / L) • g y) - y, u - y⟫ - L / 2 * ‖(y - (1 / L) • g y) - y‖ ^ 2 -
        μ / 2 * ‖u - y‖ ^ 2 := by
  set yNext := y - (1 / L) • g y
  have hdesc := hsm.apply_le_add_inner_add_div_norm_sq y yNext
  have hsc_u := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt y) u
  have hg_eq : g y = L • (y - yNext) := by
    have hdiff : y - yNext = (1 / L) • g y := by dsimp only [yNext]; abel
    rw [hdiff, smul_smul, mul_one_div_cancel hL.ne', one_smul]
  have h1 : ⟪g y, yNext - y⟫ = -L * ‖yNext - y‖ ^ 2 := by
    rw [hg_eq, show y - yNext = -(yNext - y) by abel, smul_neg, inner_neg_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h2 : ⟪g y, u - y⟫ = -L * ⟪yNext - y, u - y⟫ := by
    rw [hg_eq, show y - yNext = -(yNext - y) by abel, smul_neg, inner_neg_left,
      real_inner_smul_left]
    ring
  linarith

private lemma sqrt_div_eq_one_div_sqrt_div {L μ : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) :
    Real.sqrt (μ / L) = 1 / Real.sqrt (L / μ) := by
  rw [Real.sqrt_div hμ, Real.sqrt_div hL, one_div_div]

/-- **Exact one-step geometric Lyapunov contraction for Nesterov AGD:** for `0 < μ ≤ L`,
`μ`-strongly convex `h`, and `L`-Lipschitz gradient `g`, the Lyapunov functional
`Optimization.nesterovAgdLyapunov` with stepsize `1 / L` and momentum `TauCeti.scApgMomentum L μ`
contracts by `1 - 1 / √(L / μ)` at every step. -/
theorem nesterovAgdLyapunov_succ_le {h : H → ℝ} {g : H → H} {L μ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hsc : StrongConvexOn univ μ h) (hsm : TauCeti.HasLipschitzGrad L h g)
    (z₀ zStar : H) (k : ℕ) :
    nesterovAgdLyapunov h L μ zStar
        (nesterovAgdPrevZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ (k + 1))
        (nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ (k + 1)) ≤
      (1 - 1 / Real.sqrt (L / μ)) *
        nesterovAgdLyapunov h L μ zStar
          (nesterovAgdPrevZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k)
          (nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k) := by
  have hL : 0 < L := hμ.trans_le hμL
  set q := Real.sqrt (μ / L)
  have hq_eq : 1 / Real.sqrt (L / μ) = q := (sqrt_div_eq_one_div_sqrt_div hμ.le hL.le).symm
  rw [hq_eq]
  have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hLq2 : L * q ^ 2 = μ := by
    rw [Real.sq_sqrt (div_nonneg hμ.le hL.le)]
    field_simp
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  set θ := TauCeti.scApgMomentum L μ
  set zCurr := nesterovAgdZ g (1 / L) θ z₀ k
  set zHat := nesterovAgdZHat g (1 / L) θ z₀ k
  set zNext := zHat - (1 / L) • g zHat
  set vCurr := TauCeti.scApgAnchor L μ (nesterovAgdPrevZ g (1 / L) θ z₀ k) zCurr
  set vNext := TauCeti.scApgAnchor L μ zCurr zNext
  set pCurr := (1 - q) • vCurr + q • zHat
  have hrel : (1 + q) • zHat = zCurr + q • vCurr :=
    nesterovAgdZHat_anchor_relation g hμ hL z₀ k
  have hinner : (1 - q) * (L * ⟪zNext - zHat, zCurr - zHat⟫) +
      q * (L * ⟪zNext - zHat, zStar - zHat⟫) = -(L * q) * ⟪zNext - zHat, pCurr - zStar⟫ := by
    rw [show (1 - q) * (L * ⟪zNext - zHat, zCurr - zHat⟫) +
          q * (L * ⟪zNext - zHat, zStar - zHat⟫) =
        L * ⟪zNext - zHat, (1 - q) • (zCurr - zHat) + q • (zStar - zHat)⟫ by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring,
      show (1 - q) • (zCurr - zHat) + q • (zStar - zHat) = (-q) • (pCurr - zStar) by
        rw [show zCurr - zHat = (-q) • (vCurr - zHat) by
          rw [show zCurr - zHat = (1 + q) • zHat - q • vCurr - zHat by rw [hrel]; abel]; module]
        dsimp only [pCurr]
        module,
      real_inner_smul_right]
    ring
  have hv_sq : μ / 2 * ‖vNext - zStar‖ ^ 2 =
      μ / 2 * ‖pCurr - zStar‖ ^ 2 + (L * q) * ⟪zNext - zHat, pCurr - zStar⟫ +
        L / 2 * ‖zNext - zHat‖ ^ 2 := by
    rw [show vNext - zStar = (pCurr - zStar) + q⁻¹ • (zNext - zHat) from
        smul_right_injective H hq_ne (by
          dsimp only
          rw [smul_add, smul_inv_smul₀ hq_ne, smul_sub,
            show q • vNext = zNext - (1 - q) • zCurr by
              dsimp only [vNext]
              rw [TauCeti.scApgAnchor_def, smul_add, smul_smul, mul_div_cancel₀ _ hq_ne]
              module,
            show zCurr = (1 + q) • zHat - q • vCurr by rw [hrel]; abel]
          dsimp only [pCurr]
          module),
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), mul_pow,
      real_inner_smul_right, real_inner_comm (zNext - zHat) (pCurr - zStar), ← hLq2]
    field_simp
  have hp_sq : ‖pCurr - zStar‖ ^ 2 ≤ (1 - q) * ‖vCurr - zStar‖ ^ 2 + q * ‖zStar - zHat‖ ^ 2 := by
    rw [show pCurr - zStar = (1 - q) • (vCurr - zStar) + q • (zHat - zStar) by
        dsimp only [pCurr]; module,
      norm_affine_sq_eq (1 - q) q (sub_add_cancel 1 q), norm_sub_rev zHat zStar]
    nlinarith [mul_nonneg h1q hq_pos.le, sq_nonneg ‖(vCurr - zStar) - (zHat - zStar)‖]
  simp only [nesterovAgdLyapunov_def, nesterovAgdPrevZ_succ, nesterovAgdZ_succ]
  change (h zNext - h zStar) + μ / 2 * ‖vNext - zStar‖ ^ 2 ≤
    (1 - q) * ((h zCurr - h zStar) + μ / 2 * ‖vCurr - zStar‖ ^ 2)
  have hnn_cur : 0 ≤ (1 - q) * (μ / 2 * ‖zCurr - zHat‖ ^ 2) := by positivity
  linarith [mul_le_mul_of_nonneg_left (gradStep_sub_le_three_point hL hsc hsm zHat zCurr) h1q,
    mul_le_mul_of_nonneg_left (gradStep_sub_le_three_point hL hsc hsm zHat zStar) hq_pos.le,
    mul_le_mul_of_nonneg_left hp_sq (by positivity : 0 ≤ μ / 2)]

/-- Geometric `k`-step Lyapunov contraction `Φ_k ≤ (1 - 1 / √(L / μ)) ^ k * Φ_0`. -/
theorem nesterovAgdLyapunov_le_pow_mul {h : H → ℝ} {g : H → H} {L μ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hsc : StrongConvexOn univ μ h) (hsm : TauCeti.HasLipschitzGrad L h g)
    (z₀ zStar : H) (k : ℕ) :
    nesterovAgdLyapunov h L μ zStar
        (nesterovAgdPrevZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k)
        (nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ k) ≤
      (1 - 1 / Real.sqrt (L / μ)) ^ k * nesterovAgdLyapunov h L μ zStar z₀ z₀ := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1q : 0 ≤ 1 - 1 / Real.sqrt (L / μ) := by
    rw [← sqrt_div_eq_one_div_sqrt_div hμ.le hL.le]
    exact sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  induction k with
  | zero => simp
  | succ m ih =>
    exact ((nesterovAgdLyapunov_succ_le hμ hμL hsc hsm z₀ zStar m).trans
      (mul_le_mul_of_nonneg_left ih h1q)).trans_eq (by ring)

/-- Initial Lyapunov energy upper bound `Φ_0 ≤ ((L + μ) / 2) * ‖z₀ - zStar‖ ^ 2`. -/
theorem nesterovAgdLyapunov_zero_le {h : H → ℝ} {g : H → H} {L μ : ℝ} {zStar : H}
    (hsm : TauCeti.HasLipschitzGrad L h g) (hmin : IsMinOn h univ zStar) (z₀ : H) :
    nesterovAgdLyapunov h L μ zStar z₀ z₀ ≤ ((L + μ) / 2) * ‖z₀ - zStar‖ ^ 2 := by
  rw [nesterovAgdLyapunov_self]
  linarith [hsm.sub_le_half_mul_norm_sub_sq_of_isMin hmin z₀]

/-- **Wang–Boyd–Nesterov squared distance bound (`lem:AGD`):**
`‖z_K - zStar‖ ^ 2 ≤ (L / μ + 1) * (1 - 1 / √(L / μ)) ^ K * ‖z₀ - zStar‖ ^ 2`. -/
theorem norm_nesterovAgdZ_sub_sq_le {h : H → ℝ} {g : H → H} {L μ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hsc : StrongConvexOn univ μ h) (hsm : TauCeti.HasLipschitzGrad L h g)
    {zStar : H} (hmin : IsMinOn h univ zStar) (z₀ : H) (K : ℕ) :
    ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ^ 2 ≤
      (L / μ + 1) * (1 - 1 / Real.sqrt (L / μ)) ^ K * ‖z₀ - zStar‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1q : 0 ≤ 1 - 1 / Real.sqrt (L / μ) := by
    rw [← sqrt_div_eq_one_div_sqrt_div hμ.le hL.le]
    exact sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  have hqg := hsc.half_mul_norm_sub_sq_le_of_isMin hmin
    (nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K)
  have hlyap := (nesterovAgdLyapunov_le_pow_mul hμ hμL hsc hsm z₀ zStar K).trans
    (mul_le_mul_of_nonneg_left (nesterovAgdLyapunov_zero_le hsm hmin z₀) (pow_nonneg h1q K))
  rw [nesterovAgdLyapunov_def] at hlyap
  have hanchor_nonneg : 0 ≤ μ / 2 * ‖TauCeti.scApgAnchor L μ
      (nesterovAgdPrevZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K)
      (nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K) - zStar‖ ^ 2 := by
    positivity
  have hhalf : μ / 2 * ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ^ 2 ≤
      (1 - 1 / Real.sqrt (L / μ)) ^ K * (((L + μ) / 2) * ‖z₀ - zStar‖ ^ 2) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / μ by positivity)
  have hlhs : (2 / μ) * (μ / 2 *
      ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ^ 2) =
      ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ^ 2 := by
    field_simp [hμ.ne']
  have hrhs : (2 / μ) *
      ((1 - 1 / Real.sqrt (L / μ)) ^ K * (((L + μ) / 2) * ‖z₀ - zStar‖ ^ 2)) =
      (L / μ + 1) * (1 - 1 / Real.sqrt (L / μ)) ^ K * ‖z₀ - zStar‖ ^ 2 := by
    field_simp [hμ.ne']
  linarith

/-- **Norm-form geometric convergence for Nesterov AGD:**
`‖z_K - zStar‖ ≤ √(L / μ + 1) * (1 - 1 / √(L / μ)) ^ (K / 2) * ‖z₀ - zStar‖`. -/
theorem norm_nesterovAgdZ_sub_le {h : H → ℝ} {g : H → H} {L μ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hsc : StrongConvexOn univ μ h) (hsm : TauCeti.HasLipschitzGrad L h g)
    {zStar : H} (hmin : IsMinOn h univ zStar) (z₀ : H) (K : ℕ) :
    ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ≤
      Real.sqrt (L / μ + 1) * (1 - 1 / Real.sqrt (L / μ)) ^ ((K : ℝ) / 2) * ‖z₀ - zStar‖ := by
  have hL : 0 < L := hμ.trans_le hμL
  have h1q : 0 ≤ 1 - 1 / Real.sqrt (L / μ) := by
    rw [← sqrt_div_eq_one_div_sqrt_div hμ.le hL.le]
    exact sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  have hsq := norm_nesterovAgdZ_sub_sq_le hμ hμL hsc hsm hmin z₀ K
  have hrpow_sq : ((1 - 1 / Real.sqrt (L / μ)) ^ ((K : ℝ) / 2)) ^ 2 =
      (1 - 1 / Real.sqrt (L / μ)) ^ K := by
    rw [← Real.rpow_natCast ((1 - 1 / Real.sqrt (L / μ)) ^ ((K : ℝ) / 2)) 2,
      ← Real.rpow_mul h1q, show ((K : ℝ) / 2) * (2 : ℕ) = (K : ℝ) by simp, Real.rpow_natCast]
  have hrhs_nonneg : 0 ≤ Real.sqrt (L / μ + 1) *
      (1 - 1 / Real.sqrt (L / μ)) ^ ((K : ℝ) / 2) * ‖z₀ - zStar‖ := by
    positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow_sq]
  exact hsq

/-- **Logarithmic iteration bound for Nesterov AGD:** if `0 < ε`, `‖z₀ - zStar‖ ≤ D`, and
`Nat.ceil (2 * √(L / μ) * log(√(L / μ + 1) * D / ε)) ≤ K`, then `‖z_K - zStar‖ ≤ ε`. -/
theorem norm_nesterovAgdZ_sub_le_of_iter {h : H → ℝ} {g : H → H} {L μ D ε : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hε : 0 < ε) (hsc : StrongConvexOn univ μ h)
    (hsm : TauCeti.HasLipschitzGrad L h g) {zStar : H} (hmin : IsMinOn h univ zStar)
    {z₀ : H} (hD : ‖z₀ - zStar‖ ≤ D) {K : ℕ}
    (hK : Nat.ceil (2 * Real.sqrt (L / μ) * Real.log (Real.sqrt (L / μ + 1) * D / ε)) ≤ K) :
    ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ≤ ε := by
  have hL : 0 < L := hμ.trans_le hμL
  have hD_nn : 0 ≤ D := (norm_nonneg _).trans hD
  set q := 1 / Real.sqrt (L / μ)
  have hq_pos : 0 < q := one_div_pos.2 (Real.sqrt_pos.2 (div_pos hL hμ))
  have hq_le_one : q ≤ 1 := by
    dsimp only [q]
    rw [← sqrt_div_eq_one_div_sqrt_div hμ.le hL.le]
    exact Real.sqrt_le_one.2 ((div_le_one hL).2 hμL)
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq_le_one
  have hnorm := (norm_nesterovAgdZ_sub_le hμ hμL hsc hsm hmin z₀ K).trans
    (mul_le_mul_of_nonneg_left hD (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1q _)))
  set M := Real.sqrt (L / μ + 1) * D / ε
  by_cases hM : M ≤ 1
  · have hpow_le : (1 - q) ^ ((K : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one h1q (by linarith) (by positivity)
    have hsqrt_D : Real.sqrt (L / μ + 1) * D ≤ ε := by
      rwa [div_le_one hε] at hM
    calc ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖
        ≤ Real.sqrt (L / μ + 1) * (1 - q) ^ ((K : ℝ) / 2) * D := hnorm
      _ ≤ Real.sqrt (L / μ + 1) * 1 * D := by gcongr
      _ = Real.sqrt (L / μ + 1) * D := by ring
      _ ≤ ε := hsqrt_D
  · push Not at hM
    have hM_pos : 0 < M := zero_lt_one.trans hM
    have hD_pos : 0 < D := by
      by_contra hle
      have hD0 : D = 0 := le_antisymm (not_lt.1 hle) hD_nn
      simp only [M, hD0, mul_zero, zero_div] at hM
      linarith
    have hK_real : 2 * Real.sqrt (L / μ) * Real.log M ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hK)
    have hlog_le : Real.log M ≤ q * ((K : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hK_real (by positivity : 0 ≤ q / 2)
      have hlhs : (q / 2) * (2 * Real.sqrt (L / μ) * Real.log M) = Real.log M := by
        dsimp only [q]
        have hsq_pos : 0 < Real.sqrt (L / μ) := Real.sqrt_pos.2 (div_pos hL hμ)
        field_simp [hsq_pos.ne']
      linarith [show (q / 2) * (K : ℝ) = q * ((K : ℝ) / 2) by ring]
    have hexp_bound : (1 - q) ^ ((K : ℝ) / 2) ≤ M⁻¹ := by
      have h1 : (1 - q) ^ ((K : ℝ) / 2) ≤ (Real.exp (-q)) ^ ((K : ℝ) / 2) :=
        Real.rpow_le_rpow h1q (by linarith [Real.add_one_le_exp (-q)]) (by positivity)
      have h2 : (Real.exp (-q)) ^ ((K : ℝ) / 2) = Real.exp (-q * ((K : ℝ) / 2)) :=
        (Real.exp_mul (-q) ((K : ℝ) / 2)).symm
      have h3 : Real.exp (-q * ((K : ℝ) / 2)) ≤ Real.exp (-Real.log M) :=
        Real.exp_le_exp.2 (by linarith)
      rw [h2] at h1
      rw [Real.exp_neg, Real.exp_log hM_pos] at h3
      exact h1.trans h3
    have hsqrt_pos : 0 < Real.sqrt (L / μ + 1) := Real.sqrt_pos.2 (by positivity)
    calc ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖
        ≤ Real.sqrt (L / μ + 1) * (1 - q) ^ ((K : ℝ) / 2) * D := hnorm
      _ ≤ Real.sqrt (L / μ + 1) * M⁻¹ * D := by
          gcongr
      _ = ε := by
          dsimp only [M]
          field_simp [hε.ne', hD_pos.ne', hsqrt_pos.ne']

/-- Iteration-bound formulation of `Optimization.norm_nesterovAgdZ_sub_le_of_iter` using
`Optimization.nesterovAgdIterBound`. -/
theorem norm_nesterovAgdZ_sub_le_of_iterBound {h : H → ℝ} {g : H → H} {L μ D ε : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hε : 0 < ε) (hsc : StrongConvexOn univ μ h)
    (hsm : TauCeti.HasLipschitzGrad L h g) {zStar : H} (hmin : IsMinOn h univ zStar)
    {z₀ : H} (hD : ‖z₀ - zStar‖ ≤ D) {K : ℕ}
    (hK : nesterovAgdIterBound (L / μ) D ε ≤ K) :
    ‖nesterovAgdZ g (1 / L) (TauCeti.scApgMomentum L μ) z₀ K - zStar‖ ≤ ε :=
  norm_nesterovAgdZ_sub_le_of_iter hμ hμL hε hsc hsm hmin hD
    (by rwa [← nesterovAgdIterBound_def])

end Convergence

/-! ### Finite-sum log-AM-GM telescope for warm-started inner AGD loops -/

section WarmStartTelescope

private lemma sqrt_add_one_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (x + 1) ^ 3 = (x + 1) ^ ((3 : ℝ) / 2) := by
  have hx1 : 0 ≤ x + 1 := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((x + 1) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hx1]
  norm_num

/-- **Warm-started inner-AGD finite-sum log-AM-GM telescope (sharp single-loop bound):**
summing the logarithmic inner AGD iteration counts across `T > 0` outer steps whose warm-start
radius is `R ≥ ε̃` at `t = 0` and `ε̃ + c * s (t - 1)` for `t ≥ 1`, with `∑ s t ^ 3 ≤ B`, yields
the explicit closed-form bound with leading factor `2 * √κ₂ / 3`. -/
theorem sum_nesterovAgdIter_warmStart_le {T : ℕ} (hT : 0 < T) {κ₂ εTil c R B : ℝ} (hκ : 1 ≤ κ₂)
    (hε : 0 < εTil) (hc : 0 ≤ c) (hεR : εTil ≤ R) {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t)
    (hB : ∑ t ∈ Finset.range T, s t ^ 3 ≤ B) :
    ∑ t ∈ Finset.range T,
        (Nat.ceil (2 * Real.sqrt κ₂ * Real.log
          (Real.sqrt (κ₂ + 1) * (if t = 0 then R else εTil + c * s (t - 1)) / εTil)) : ℝ) ≤
      (T : ℝ) + (2 * Real.sqrt κ₂ / 3) *
        (3 * Real.log (Real.sqrt (κ₂ + 1) * R / εTil) +
          (T : ℝ) * Real.log (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) +
            8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / ((T : ℝ) * εTil ^ 3))) := by
  have hκ_pos : 0 < κ₂ := zero_lt_one.trans_le hκ
  have hsqrt_k1 : 1 < Real.sqrt (κ₂ + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (κ₂ + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsqrt_k1_pos : 0 < Real.sqrt (κ₂ + 1) := zero_lt_one.trans hsqrt_k1
  have hR_pos : 0 < R := hε.trans_le hεR
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  let arg : ℕ → ℝ := fun t ↦
    Real.sqrt (κ₂ + 1) * (if t = 0 then R else εTil + c * s (t - 1)) / εTil
  have harg_gt_one : ∀ t : ℕ, 1 < arg t := by
    intro t
    dsimp only [arg]
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
      rw [mul_div_assoc]
      exact lt_of_lt_of_le hsqrt_k1
        (le_mul_of_one_le_right hsqrt_k1_pos.le ((one_le_div hε).2 hεR))
    · simp only [ht, ↓reduceIte]
      rw [mul_div_assoc]
      exact lt_of_lt_of_le hsqrt_k1 (le_mul_of_one_le_right hsqrt_k1_pos.le
        ((one_le_div hε).2 (by linarith [mul_nonneg hc (hs (t - 1))])))
  have hterm_nonneg : ∀ t : ℕ, 0 ≤ 2 * Real.sqrt κ₂ * Real.log (arg t) := fun t ↦
    mul_nonneg (by positivity) (Real.log_pos (harg_gt_one t)).le
  have hceil_sum : ∑ t ∈ Finset.range T,
        (Nat.ceil (2 * Real.sqrt κ₂ * Real.log (arg t)) : ℝ) ≤
      (T : ℝ) + ∑ t ∈ Finset.range T, 2 * Real.sqrt κ₂ * Real.log (arg t) := by
    calc ∑ t ∈ Finset.range T, (Nat.ceil (2 * Real.sqrt κ₂ * Real.log (arg t)) : ℝ)
        ≤ ∑ t ∈ Finset.range T, (2 * Real.sqrt κ₂ * Real.log (arg t) + 1) :=
          Finset.sum_le_sum fun t _ ↦ (Nat.ceil_lt_add_one (hterm_nonneg t)).le
      _ = (T : ℝ) + ∑ t ∈ Finset.range T, 2 * Real.sqrt κ₂ * Real.log (arg t) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, add_comm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  have hsplit : ∑ t ∈ Finset.range (m + 1), 2 * Real.sqrt κ₂ * Real.log (arg t) ≤
      2 * Real.sqrt κ₂ * Real.log (arg 0) +
        ∑ j ∈ Finset.range (m + 1), 2 * Real.sqrt κ₂ * Real.log (arg (j + 1)) := by
    rw [Finset.sum_range_succ', add_comm]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ m)) fun j _ _ ↦ hterm_nonneg (j + 1)
    linarith
  have harg0 : arg 0 = Real.sqrt (κ₂ + 1) * R / εTil := by simp [arg]
  let a : ℕ → ℝ := fun j ↦ Real.sqrt (κ₂ + 1) * (εTil + c * s j) / εTil
  have ha_eq : ∀ j : ℕ, arg (j + 1) = a j := fun j ↦ by simp [arg, a]
  let b : ℕ → ℝ := fun j ↦
    8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) + 8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * s j ^ 3 / εTil ^ 3
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j ↦ by
    have h1 : 0 < 8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) := by positivity
    have h2 : 0 ≤ 8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * s j ^ 3 / εTil ^ 3 := by
      have hsj := hs j
      positivity
    linarith
  have ha_cube_le : ∀ j : ℕ, a j ^ 3 ≤ b j := fun j ↦ by
    have ha_split : a j = Real.sqrt (κ₂ + 1) + Real.sqrt (κ₂ + 1) * c * s j / εTil := by
      dsimp only [a]
      field_simp [hε.ne']
    have hu_nn : 0 ≤ Real.sqrt (κ₂ + 1) := hsqrt_k1_pos.le
    have hv_nn : 0 ≤ Real.sqrt (κ₂ + 1) * c * s j / εTil := by
      have hsj := hs j
      positivity
    have hcube : (Real.sqrt (κ₂ + 1) + Real.sqrt (κ₂ + 1) * c * s j / εTil) ^ 3 ≤
        8 * (Real.sqrt (κ₂ + 1) ^ 3 + (Real.sqrt (κ₂ + 1) * c * s j / εTil) ^ 3) := by
      have hpos : 0 ≤ (Real.sqrt (κ₂ + 1) + Real.sqrt (κ₂ + 1) * c * s j / εTil) *
          (7 * (Real.sqrt (κ₂ + 1) - Real.sqrt (κ₂ + 1) * c * s j / εTil) ^ 2 +
            4 * Real.sqrt (κ₂ + 1) * (Real.sqrt (κ₂ + 1) * c * s j / εTil)) := by
        positivity
      linarith
    rw [ha_split]
    refine hcube.trans_eq ?_
    rw [div_pow, mul_pow, mul_pow, sqrt_add_one_cube hκ_pos.le]
    dsimp only [b]
    ring
  let Bbound : ℝ := 8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) +
    8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / (((m + 1 : ℕ) : ℝ) * εTil ^ 3)
  have hB_nn : 0 ≤ B := (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hs j) 3).trans hB
  have hBbound_pos : 0 < Bbound := by
    have h1 : 0 < 8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) := by positivity
    have h2 : 0 ≤ 8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B /
        (((m + 1 : ℕ) : ℝ) * εTil ^ 3) := by positivity
    linarith
  have hamgm : ∑ j ∈ Finset.range (m + 1), Real.log (a j ^ 3) ≤
      ((m + 1 : ℕ) : ℝ) * Real.log Bbound := by
    have hlog_le : ∑ j ∈ Finset.range (m + 1), Real.log (a j ^ 3) ≤
        ∑ j ∈ Finset.range (m + 1), Real.log (b j) :=
      Finset.sum_le_sum fun j _ ↦ Real.log_le_log
        (pow_pos (zero_lt_one.trans (ha_eq j ▸ harg_gt_one (j + 1))) 3) (ha_cube_le j)
    have hprod_eq : ∑ j ∈ Finset.range (m + 1), Real.log (b j) =
        Real.log (∏ j ∈ Finset.range (m + 1), b j) :=
      (Real.log_prod (fun j _ ↦ (hb_pos j).ne')).symm
    have hw_nn : ∀ j ∈ Finset.range (m + 1), (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ))⁻¹ :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _j ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ))⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range (m + 1))
      (fun _ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) b hw_nn hw_sum (fun j _ ↦ (hb_pos j).le)
    have hprod_rpow : (∏ j ∈ Finset.range (m + 1), b j) =
        (∏ j ∈ Finset.range (m + 1), b j ^ (((m + 1 : ℕ) : ℝ))⁻¹) ^ (m + 1) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (b j ^ (((m + 1 : ℕ) : ℝ))⁻¹) (m + 1),
        ← Real.rpow_mul (hb_pos j).le, inv_mul_cancel₀ hT_pos.ne', Real.rpow_one]
    have hsum_b : ∑ j ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ))⁻¹ * b j ≤ Bbound := by
      rw [← Finset.mul_sum]
      have hsum_eq : ∑ j ∈ Finset.range (m + 1), b j =
          ((m + 1 : ℕ) : ℝ) * (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2)) +
            8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) / εTil ^ 3 *
              ∑ j ∈ Finset.range (m + 1), s j ^ 3 := by
        simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hmul_b : ∑ j ∈ Finset.range (m + 1), b j ≤
          ((m + 1 : ℕ) : ℝ) * (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2)) +
            8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) / εTil ^ 3 * B := by
        rw [hsum_eq]
        gcongr
      calc (((m + 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), b j
          ≤ (((m + 1 : ℕ) : ℝ))⁻¹ *
              (((m + 1 : ℕ) : ℝ) * (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2)) +
                8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) / εTil ^ 3 * B) :=
            mul_le_mul_of_nonneg_left hmul_b (inv_nonneg.2 hT_pos.le)
        _ = Bbound := by
            dsimp only [Bbound]
            field_simp [hT_pos.ne']
    have hprod_le : ∏ j ∈ Finset.range (m + 1), b j ≤ Bbound ^ (m + 1) := by
      rw [hprod_rpow]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hb_pos j).le _)
        (ham.trans hsum_b) (m + 1)
    have hlog_prod := (Real.log_le_log (Finset.prod_pos fun j _ ↦ hb_pos j) hprod_le).trans_eq
      (Real.log_pow Bbound (m + 1))
    exact hlog_le.trans (hprod_eq ▸ hlog_prod)
  have hsum_three : ∑ j ∈ Finset.range (m + 1), 2 * Real.sqrt κ₂ * Real.log (arg (j + 1)) =
      (2 * Real.sqrt κ₂ / 3) * ∑ j ∈ Finset.range (m + 1), Real.log (a j ^ 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha_eq j, Real.log_pow]
    push_cast
    ring
  have h0_rewrite : 2 * Real.sqrt κ₂ * Real.log (arg 0) =
      (2 * Real.sqrt κ₂ / 3) * (3 * Real.log (Real.sqrt (κ₂ + 1) * R / εTil)) := by
    rw [harg0]
    ring
  have hcomb : 2 * Real.sqrt κ₂ * Real.log (arg 0) +
      ∑ j ∈ Finset.range (m + 1), 2 * Real.sqrt κ₂ * Real.log (arg (j + 1)) ≤
      (2 * Real.sqrt κ₂ / 3) * (3 * Real.log (Real.sqrt (κ₂ + 1) * R / εTil) +
        ((m + 1 : ℕ) : ℝ) * Real.log Bbound) := by
    rw [h0_rewrite, hsum_three, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  linarith

/-- **Paired two-loop warm-started AGD complexity bound:** multiplying
`Optimization.sum_nesterovAgdIter_warmStart_le` by `2` for simultaneous primal/dual lower-level
AGD loops (`K_t^1 + K_t^2`) yields `2 * T + (4 * √κ₂ / 3) * (...)`. -/
theorem two_mul_sum_nesterovAgdIter_warmStart_le {T : ℕ} (hT : 0 < T) {κ₂ εTil c R B : ℝ}
    (hκ : 1 ≤ κ₂) (hε : 0 < εTil) (hc : 0 ≤ c) (hεR : εTil ≤ R) {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t)
    (hB : ∑ t ∈ Finset.range T, s t ^ 3 ≤ B) :
    2 * ∑ t ∈ Finset.range T,
        (Nat.ceil (2 * Real.sqrt κ₂ * Real.log
          (Real.sqrt (κ₂ + 1) * (if t = 0 then R else εTil + c * s (t - 1)) / εTil)) : ℝ) ≤
      2 * (T : ℝ) + (4 * Real.sqrt κ₂ / 3) *
        (3 * Real.log (Real.sqrt (κ₂ + 1) * R / εTil) +
          (T : ℝ) * Real.log (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) +
            8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / ((T : ℝ) * εTil ^ 3))) := by
  have h1 := mul_le_mul_of_nonneg_left
    (sum_nesterovAgdIter_warmStart_le hT hκ hε hc hεR hs hB) (by norm_num : (0 : ℝ) ≤ 2)
  exact h1.trans_eq (by ring)

/-- Relaxed single-loop warm-started AGD bound with factor `4 * √κ₂ / 3` instead of
`2 * √κ₂ / 3`. -/
theorem sum_nesterovAgdIter_warmStart_le_four_thirds {T : ℕ} (hT : 0 < T) {κ₂ εTil c R B : ℝ}
    (hκ : 1 ≤ κ₂) (hε : 0 < εTil) (hc : 0 ≤ c) (hεR : εTil ≤ R) {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t)
    (hB : ∑ t ∈ Finset.range T, s t ^ 3 ≤ B) :
    ∑ t ∈ Finset.range T,
        (Nat.ceil (2 * Real.sqrt κ₂ * Real.log
          (Real.sqrt (κ₂ + 1) * (if t = 0 then R else εTil + c * s (t - 1)) / εTil)) : ℝ) ≤
      (T : ℝ) + (4 * Real.sqrt κ₂ / 3) *
        (3 * Real.log (Real.sqrt (κ₂ + 1) * R / εTil) +
          (T : ℝ) * Real.log (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) +
            8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / ((T : ℝ) * εTil ^ 3))) := by
  have h1 := sum_nesterovAgdIter_warmStart_le hT hκ hε hc hεR hs hB
  have hsqrt_k1 : 1 < Real.sqrt (κ₂ + 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (κ₂ + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hlog1 : 0 ≤ Real.log (Real.sqrt (κ₂ + 1) * R / εTil) := by
    refine (Real.log_pos ?_).le
    rw [mul_div_assoc]
    exact lt_of_lt_of_le hsqrt_k1
      (le_mul_of_one_le_right (zero_le_one.trans hsqrt_k1.le) ((one_le_div hε).2 hεR))
  have hB_nn : 0 ≤ B := (Finset.sum_nonneg fun t _ ↦ pow_nonneg (hs t) 3).trans hB
  have hlog2 : 0 ≤ Real.log (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) +
      8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / ((T : ℝ) * εTil ^ 3)) := by
    refine (Real.log_pos ?_).le
    have hpow : 1 < (κ₂ + 1) ^ ((3 : ℝ) / 2) := Real.one_lt_rpow (by linarith) (by norm_num)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hrem : 0 ≤ 8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / ((T : ℝ) * εTil ^ 3) := by
      positivity
    linarith
  have hsum_nn : 0 ≤ 3 * Real.log (Real.sqrt (κ₂ + 1) * R / εTil) +
      (T : ℝ) * Real.log (8 * (κ₂ + 1) ^ ((3 : ℝ) / 2) +
        8 * c ^ 3 * (κ₂ + 1) ^ ((3 : ℝ) / 2) * B / ((T : ℝ) * εTil ^ 3)) := by positivity
  have hcoeff : 2 * Real.sqrt κ₂ / 3 ≤ 4 * Real.sqrt κ₂ / 3 := by
    have hk_nn : 0 ≤ Real.sqrt κ₂ := Real.sqrt_nonneg _
    linarith
  linarith [mul_le_mul_of_nonneg_right hcoeff hsum_nn]

end WarmStartTelescope

/-! ### Non-vacuity and step-size sharpness witnesses -/

section Witnesses

/-- **Nontrivial anisotropic 2D witness (`μ = 1`, `L = 4`, `θ = 1 / 3 > 0`):** on
`EuclideanSpace ℝ (Fin 2)`, the quadratic `h z = (1 / 2) * (z 0) ^ 2 + 2 * (z 1) ^ 2` is
`1`-strongly convex and `4`-smooth with minimizer `0`, positive momentum
`TauCeti.scApgMomentum 4 1 = 1 / 3`, non-terminating first iterate from
`z₀ = EuclideanSpace.single 0 1`, and satisfies every convergence guarantee of Nesterov AGD. -/
theorem exists_nontrivial_nesterovAgd_euclideanTwo_witness :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (z₀ : EuclideanSpace ℝ (Fin 2)),
      z₀ ≠ 0 ∧ nesterovAgdZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ 1 ≠ 0 ∧
        0 < TauCeti.scApgMomentum 4 1 ∧ TauCeti.scApgMomentum 4 1 = 1 / 3 ∧
        StrongConvexOn univ 1 h ∧ TauCeti.HasLipschitzGrad 4 h g ∧ IsMinOn h univ 0 ∧
        (∀ k : ℕ, nesterovAgdLyapunov h 4 1 0
            (nesterovAgdPrevZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ (k + 1))
            (nesterovAgdZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ (k + 1)) ≤
          (1 - 1 / Real.sqrt (4 / 1)) * nesterovAgdLyapunov h 4 1 0
            (nesterovAgdPrevZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ k)
            (nesterovAgdZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ k)) ∧
        (∀ K : ℕ,
          ‖nesterovAgdZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ K‖ ^ 2 ≤
            (4 / 1 + 1) * (1 - 1 / Real.sqrt (4 / 1)) ^ K * ‖z₀‖ ^ 2) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2 + (3 / 2 : ℝ) * (z 1) ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z + (3 * z 1) • e₁
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hz₀_norm : ‖z₀‖ = 1 := by simp [z₀]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_norm
  have hm41 : TauCeti.scApgMomentum 4 1 = 1 / 3 := by
    rw [TauCeti.scApgMomentum_def, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_one]
    norm_num
  have hz₁_eq : nesterovAgdZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ 1 = (3 / 4 : ℝ) • z₀ := by
    have he₁_z₀ : z₀ 1 = 0 := by simp [z₀]
    have hgz₀ : g z₀ = z₀ := by
      dsimp only [g]
      rw [he₁_z₀, mul_zero, zero_smul, add_zero]
    rw [nesterovAgdZ_succ, nesterovAgdZHat_zero, hgz₀]
    module
  have hz₁_ne : nesterovAgdZ g (1 / 4) (TauCeti.scApgMomentum 4 1) z₀ 1 ≠ 0 := by
    rw [hz₁_eq, smul_ne_zero_iff]
    exact ⟨by norm_num, hz₀_ne⟩
  have hsc : StrongConvexOn univ 1 h := by
    rw [strongConvexOn_iff_convex]
    have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ h z - 1 / 2 * ‖z‖ ^ 2) =
        fun z ↦ (3 / 2 : ℝ) * (z 1) ^ 2 := by
      ext z
      dsimp only [h]
      ring
    rw [hsub]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]
  have hsm : TauCeti.HasLipschitzGrad 4 h g := by
    refine ⟨by norm_num, fun z ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt z
      have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
      have hsq := ((hp.pow 2).const_mul (3 / 2 : ℝ))
      have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * (w 1) ^ 2)
          (innerSL ℝ ((3 * z 1) • e₁)) z := by
        refine hsq.congr_fderiv ?_
        ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
          innerSL_apply_apply, real_inner_smul_left, e₁, EuclideanSpace.inner_single_left,
          map_one, one_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      have hadd := h1.add h2
      refine hadd.congr_fderiv ?_
      ext v
      simp [g, map_add, id_eq]
    · have hsq_g : ‖g x - g y‖ ^ 2 ≤ 4 ^ 2 * ‖x - y‖ ^ 2 := by
        have hg_sub : g x - g y = (x - y) + (3 * (x 1 - y 1)) • e₁ := by
          dsimp only [g]
          rw [add_sub_add_comm, ← sub_smul, show 3 * x 1 - 3 * y 1 = 3 * (x 1 - y 1) by ring]
        have h0 : (g x - g y) 0 = x 0 - y 0 := by rw [hg_sub]; simp [e₁]
        have h1 : (g x - g y) 1 = 4 * (x 1 - y 1) := by rw [hg_sub]; simp [e₁]; ring
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h0, h1]
        nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow]; exact hsq_g)
  have hmin : IsMinOn h univ 0 := isMinOn_iff.2 fun z _ ↦ by
    dsimp only [h]
    simp only [norm_zero, zero_pow two_ne_zero, zero_div, PiLp.zero_apply, mul_zero, add_zero]
    positivity
  refine ⟨h, g, z₀, hz₀_ne, hz₁_ne, by rw [hm41]; norm_num, hm41, hsc, hsm, hmin,
    fun k ↦ nesterovAgdLyapunov_succ_le zero_lt_one (by norm_num) hsc hsm z₀ 0 k,
    fun K ↦ ?_⟩
  simpa only [sub_zero] using
    norm_nesterovAgdZ_sub_sq_le zero_lt_one (by norm_num) hsc hsm hmin z₀ K

/-- Closed-form iterate trajectory for `h(z) = z ^ 2 / 2` on `ℝ` (`g = id`) with zero momentum
(`θ = 0`) and arbitrary step size `η : ℝ`: `z_k = (1 - η) ^ k * z₀`. -/
theorem nesterovAgdZ_half_sq_real_zero_momentum (η z₀ : ℝ) (k : ℕ) :
    nesterovAgdZ (id : ℝ → ℝ) η 0 z₀ k = (1 - η) ^ k * z₀ ∧
      nesterovAgdZHat (id : ℝ → ℝ) η 0 z₀ k = (1 - η) ^ k * z₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : nesterovAgdZ (id : ℝ → ℝ) η 0 z₀ (m + 1) = (1 - η) ^ (m + 1) * z₀ := by
      rw [nesterovAgdZ_succ, ih.2, id_eq, smul_eq_mul, pow_succ']
      ring
    have h2 : nesterovAgdZHat (id : ℝ → ℝ) η 0 z₀ (m + 1) = (1 - η) ^ (m + 1) * z₀ := by
      rw [nesterovAgdZHat_succ, h1, zero_smul, add_zero]
    exact ⟨h1, h2⟩

/-- Exact one-step convergence of Nesterov AGD on `h(z) = z ^ 2 / 2` (`L = μ = 1`) at
`η = 1 / L`. -/
theorem nesterovAgd_half_sq_real_one_step_exact (z₀ : ℝ) (k : ℕ) :
    nesterovAgdZ (id : ℝ → ℝ) (1 / 1) (TauCeti.scApgMomentum 1 1) z₀ (k + 1) = 0 := by
  rw [TauCeti.scApgMomentum_self, div_one,
    (nesterovAgdZ_half_sq_real_zero_momentum 1 z₀ (k + 1)).1]
  simp

/-- **Step-size sharpness and divergence witness on `ℝ`:** for `h(z) = z ^ 2 / 2` (`L = μ = 1`,
gradient `id`, minimizer `0`, `θ = TauCeti.scApgMomentum 1 1 = 0`), choosing step size `η = 3 / L`
above the stability threshold `2 / L` causes exponential divergence in both iterate norm
(`‖z_k - 0‖ = 2 ^ k`) and Lyapunov energy (`Φ_k = 4 ^ k`) from `z₀ = 1`. -/
theorem nesterovAgd_half_sq_real_diverge_at_three_div_L :
    StrongConvexOn univ (1 : ℝ) (fun z : ℝ ↦ z ^ 2 / 2) ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) (fun z : ℝ ↦ z ^ 2 / 2) id ∧
      IsMinOn (fun z : ℝ ↦ z ^ 2 / 2) univ 0 ∧
      (∀ k : ℕ, ‖nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k - 0‖ =
          (2 : ℝ) ^ k ∧
        nesterovAgdLyapunov (fun z : ℝ ↦ z ^ 2 / 2) 1 1 0
            (nesterovAgdPrevZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k)
            (nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k) =
          (4 : ℝ) ^ k) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖(1 : ℝ) - 0‖ <
          ‖nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k - 0‖) := by
  have heq : (fun z : ℝ ↦ z ^ 2 / 2) = fun z : ℝ ↦ ‖z‖ ^ 2 / 2 := by
    ext z
    simp
  have hsc : StrongConvexOn univ (1 : ℝ) (fun z : ℝ ↦ z ^ 2 / 2) := by
    have h1 := TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1
    convert h1 using 1
    ext z
    simp [div_eq_inv_mul]
  have hsm : TauCeti.HasLipschitzGrad (1 : ℝ) (fun z : ℝ ↦ z ^ 2 / 2) id :=
    heq ▸ TauCeti.hasLipschitzGrad_half_norm_sq
  have hmin : IsMinOn (fun z : ℝ ↦ z ^ 2 / 2) univ 0 := isMinOn_iff.2 fun z _ ↦ by
    norm_num
    positivity
  have hmain : ∀ k : ℕ,
      ‖nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k - 0‖ = (2 : ℝ) ^ k ∧
        nesterovAgdLyapunov (fun z : ℝ ↦ z ^ 2 / 2) 1 1 0
            (nesterovAgdPrevZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k)
            (nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k) =
          (4 : ℝ) ^ k := by
    intro k
    have hz_eq : ∀ m : ℕ,
        nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 m = (-2 : ℝ) ^ m := by
      intro m
      rw [TauCeti.scApgMomentum_self, div_one,
        (nesterovAgdZ_half_sq_real_zero_momentum 3 1 m).1]
      ring
    have hnorm : ‖nesterovAgdZ (id : ℝ → ℝ) (3 / 1) (TauCeti.scApgMomentum 1 1) 1 k - 0‖ =
        (2 : ℝ) ^ k := by
      rw [hz_eq k, sub_zero, Real.norm_eq_abs, abs_pow, show |(-2 : ℝ)| = 2 by norm_num]
    refine ⟨hnorm, ?_⟩
    rw [nesterovAgdLyapunov_def, TauCeti.scApgAnchor_def, div_self one_ne_zero, Real.sqrt_one,
      sub_self, zero_div, zero_smul, add_zero, sub_zero, hz_eq k]
    norm_num
    rw [show ((-2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num,
      show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]
    ring
  refine ⟨hsc, hsm, hmin, hmain, fun k hk ↦ ?_⟩
  rw [(hmain k).1, sub_zero, norm_one]
  exact one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.1 hk)

end Witnesses

end Optimization

end
