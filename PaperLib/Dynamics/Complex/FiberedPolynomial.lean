module

public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.Sets.Compacts

import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Fibered Unicritical Polynomials, Dynamical Green Functions, and Hausdorff Semicontinuity

This module develops Sester's theory of monic and non-monic unicritical fibered polynomials over a
compact topological space `(X, τ)` (O. Sester, *Hyperbolicité des polynômes fibrés*,
Bull. Soc. Math. France 127 (1999), 393–428, §§2.1–2.4): positive scaling conjugacy of
$(x, z) \mapsto (\tau(x), a(x) z^d + b(x))$ to monic depressed form
$(x, z) \mapsto (\tau(x), z^d + c(x))$, uniform escape radii and compactness/invariance of
$\mathbf{K}$, $K_x$, $J_x = \partial K_x$, and $\mathbf{J}$, uniform convergence, harmonicity, and
$O(1 / \|z\|^2)$ pole asymptotics of the fibered dynamical Green function $G(x, z)$, and
Douady–Sester upper/lower Hausdorff semicontinuity of $x \mapsto K_x$ and $x \mapsto J_x$.

## Main declarations

- Maps and iterates: `Dynamics.unicriticalFiberMap`, `Dynamics.unicriticalSkewMap`,
  `Dynamics.unicriticalFiberIter`, `Dynamics.monicFiberMap`, `Dynamics.monicFiberSkewMap`,
  `Dynamics.monicFiberIter`
- Scaling conjugacy: `Dynamics.fiberScalingFactor`, `Dynamics.fiberDepressedParam`,
  `Dynamics.fiberScalingHomeomorph`, `Dynamics.fiberScalingHomeomorph_comp_unicriticalSkewMap`
- Julia sets: `Dynamics.globalFilledJulia`, `Dynamics.fiberFilledJulia`, `Dynamics.fiberJulia`,
  `Dynamics.globalJulia`, `Dynamics.fiberFilledJulia_subset_closedBall`,
  `Dynamics.isCompact_globalFilledJulia`, `Dynamics.isCompact_fiberFilledJulia`,
  `Dynamics.isCompact_fiberJulia`, `Dynamics.isCompact_globalJulia`,
  `Dynamics.preimage_monicFiberMap_fiberFilledJulia`,
  `Dynamics.image_monicFiberMap_fiberFilledJulia`,
  `Dynamics.image_monicFiberSkewMap_globalFilledJulia`
- Green function: `Dynamics.fiberGreenApprox`, `Dynamics.fiberGreen`,
  `Dynamics.tendstoUniformly_fiberGreenApprox`, `Dynamics.continuous_fiberGreen`,
  `Dynamics.fiberGreen_eq_zero_iff`, `Dynamics.fiberGreen_monicFiberMap`,
  `Dynamics.harmonicOnNhd_fiberGreen`, `Dynamics.exists_abs_fiberGreen_sub_log_le`,
  `Dynamics.exists_sSup_abs_fiberGreen_sub_log_le`
- Hausdorff semicontinuity: `Dynamics.IsHausdorffUpper`, `Dynamics.IsHausdorffLower`,
  `Dynamics.nonemptyCompactsAffineImage`, `Dynamics.fiberFilledJuliaNonemptyCompacts`,
  `Dynamics.fiberJuliaNonemptyCompacts`, `Dynamics.isHausdorffUpper_fiberFilledJulia`,
  `Dynamics.isHausdorffLower_fiberJulia`
-/

@[expose] public section

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Set Topology

namespace Dynamics

/-! ### Unicritical and Monic Fibered Polynomials -/

section FiberMaps
variable {X : Type*}

/-- Unicritical fiber polynomial $P_x(z) = a(x) z^d + b(x)$ over $x \in X$. -/
def unicriticalFiberMap (d : ℕ) (a : X → ℝ) (b : X → ℂ) (x : X) (z : ℂ) : ℂ :=
  (a x : ℂ) * z ^ d + b x

lemma unicriticalFiberMap_def (d : ℕ) (a : X → ℝ) (b : X → ℂ) :
    unicriticalFiberMap d a b = fun x z ↦ (a x : ℂ) * z ^ d + b x := rfl

@[simp, grind =] lemma unicriticalFiberMap_apply (d : ℕ) (a : X → ℝ) (b : X → ℂ) (x : X) (z : ℂ) :
    unicriticalFiberMap d a b x z = (a x : ℂ) * z ^ d + b x := rfl

/-- Skew-product map $(x, z) \mapsto (\tau(x), a(x) z^d + b(x))$ on $X \times \mathbb{C}$. -/
def unicriticalSkewMap (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X) (p : X × ℂ) : X × ℂ :=
  (τ p.1, unicriticalFiberMap d a b p.1 p.2)

lemma unicriticalSkewMap_def (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X) :
    unicriticalSkewMap d a b τ = fun p ↦ (τ p.1, unicriticalFiberMap d a b p.1 p.2) := rfl

@[simp, grind =] lemma unicriticalSkewMap_apply (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X)
    (p : X × ℂ) :
    unicriticalSkewMap d a b τ p = (τ p.1, unicriticalFiberMap d a b p.1 p.2) := rfl

/-- Non-autonomous $n$-th fiber iterate $P_x^n(z) = (P_{\tau^{n-1}(x)} \circ \dots \circ P_x)(z)$
of the unicritical fibered polynomial. -/
def unicriticalFiberIter (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X) : ℕ → X → ℂ → ℂ
  | 0, _, z => z
  | n + 1, x, z => unicriticalFiberMap d a b (τ^[n] x) (unicriticalFiberIter d a b τ n x z)

@[simp, grind =] lemma unicriticalFiberIter_zero (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X)
    (x : X) (z : ℂ) : unicriticalFiberIter d a b τ 0 x z = z := rfl

@[simp, grind =] lemma unicriticalFiberIter_succ (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X)
    (n : ℕ) (x : X) (z : ℂ) :
    unicriticalFiberIter d a b τ (n + 1) x z =
      unicriticalFiberMap d a b (τ^[n] x) (unicriticalFiberIter d a b τ n x z) := rfl

lemma unicriticalFiberIter_add (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X) (m n : ℕ) (x : X)
    (z : ℂ) :
    unicriticalFiberIter d a b τ (m + n) x z =
      unicriticalFiberIter d a b τ m (τ^[n] x) (unicriticalFiberIter d a b τ n x z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, unicriticalFiberIter_succ, ih, unicriticalFiberIter_succ,
      ← Function.iterate_add_apply]

/-- The $n$-th iterate of `unicriticalSkewMap` tracks $(\tau^{[n]}(x), P_x^n(z))$. -/
@[simp, grind =] theorem iterate_unicriticalSkewMap (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X)
    (n : ℕ) (x : X) (z : ℂ) :
    (unicriticalSkewMap d a b τ)^[n] (x, z) = (τ^[n] x, unicriticalFiberIter d a b τ n x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, unicriticalSkewMap_apply, Function.iterate_succ_apply',
      unicriticalFiberIter_succ]

/-- Monic depressed unicritical fiber polynomial $P_x(z) = z^d + c(x)$. -/
def monicFiberMap (d : ℕ) (c : X → ℂ) (x : X) (z : ℂ) : ℂ := z ^ d + c x

lemma monicFiberMap_def (d : ℕ) (c : X → ℂ) : monicFiberMap d c = fun x z ↦ z ^ d + c x := rfl

@[simp, grind =] lemma monicFiberMap_apply (d : ℕ) (c : X → ℂ) (x : X) (z : ℂ) :
    monicFiberMap d c x z = z ^ d + c x := rfl

lemma unicriticalFiberMap_one_eq_monicFiberMap (d : ℕ) (c : X → ℂ) (x : X) (z : ℂ) :
    unicriticalFiberMap d (fun _ ↦ 1) c x z = monicFiberMap d c x z := by simp

/-- Monic depressed skew-product map $(x, z) \mapsto (\tau(x), z^d + c(x))$. -/
def monicFiberSkewMap (d : ℕ) (c : X → ℂ) (τ : X → X) (p : X × ℂ) : X × ℂ :=
  (τ p.1, monicFiberMap d c p.1 p.2)

lemma monicFiberSkewMap_def (d : ℕ) (c : X → ℂ) (τ : X → X) :
    monicFiberSkewMap d c τ = fun p ↦ (τ p.1, monicFiberMap d c p.1 p.2) := rfl

@[simp, grind =] lemma monicFiberSkewMap_apply (d : ℕ) (c : X → ℂ) (τ : X → X) (p : X × ℂ) :
    monicFiberSkewMap d c τ p = (τ p.1, monicFiberMap d c p.1 p.2) := rfl

/-- Non-autonomous $n$-th fiber iterate $P_x^n(z) = (P_{\tau^{n-1}(x)} \circ \dots \circ P_x)(z)$
of $z \mapsto z^d + c(x)$. -/
def monicFiberIter (d : ℕ) (c : X → ℂ) (τ : X → X) : ℕ → X → ℂ → ℂ
  | 0, _, z => z
  | n + 1, x, z => monicFiberMap d c (τ^[n] x) (monicFiberIter d c τ n x z)

@[simp, grind =] lemma monicFiberIter_zero (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) (z : ℂ) :
    monicFiberIter d c τ 0 x z = z := rfl

@[simp, grind =] lemma monicFiberIter_succ (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X)
    (z : ℂ) :
    monicFiberIter d c τ (n + 1) x z =
      monicFiberMap d c (τ^[n] x) (monicFiberIter d c τ n x z) := rfl

lemma monicFiberIter_add (d : ℕ) (c : X → ℂ) (τ : X → X) (m n : ℕ) (x : X) (z : ℂ) :
    monicFiberIter d c τ (m + n) x z =
      monicFiberIter d c τ m (τ^[n] x) (monicFiberIter d c τ n x z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, monicFiberIter_succ, ih, monicFiberIter_succ, ← Function.iterate_add_apply]

lemma monicFiberIter_succ' (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X) (z : ℂ) :
    monicFiberIter d c τ (n + 1) x z = monicFiberIter d c τ n (τ x) (monicFiberMap d c x z) := by
  simpa only [Function.iterate_one, monicFiberIter_succ, monicFiberIter_zero,
    Function.iterate_zero_apply] using monicFiberIter_add d c τ n 1 x z

/-- The $n$-th iterate of `monicFiberSkewMap` tracks $(\tau^{[n]}(x), P_x^n(z))$. -/
@[simp, grind =] theorem iterate_monicFiberSkewMap (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ)
    (x : X) (z : ℂ) :
    (monicFiberSkewMap d c τ)^[n] (x, z) = (τ^[n] x, monicFiberIter d c τ n x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, monicFiberSkewMap_apply, Function.iterate_succ_apply',
      monicFiberIter_succ]

lemma surjective_monicFiberMap {d : ℕ} (hd : 1 ≤ d) (c : X → ℂ) (x : X) :
    Function.Surjective (monicFiberMap d c x) := fun w ↦ by
  by_cases h : w - c x = 0
  · refine ⟨0, ?_⟩
    rw [monicFiberMap_apply, zero_pow (by omega), zero_add]; exact (sub_eq_zero.mp h).symm
  · refine ⟨Complex.exp (Complex.log (w - c x) / (d : ℂ)), ?_⟩
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [monicFiberMap_apply, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Complex.exp_log h,
      sub_add_cancel]

lemma surjective_monicFiberIter {d : ℕ} (hd : 1 ≤ d) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X) :
    Function.Surjective (monicFiberIter d c τ n x) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih =>
    intro w; obtain ⟨u, hu⟩ := surjective_monicFiberMap hd c (τ^[n] x) w
    obtain ⟨z, hz⟩ := ih u; exact ⟨z, by rw [monicFiberIter_succ, hz, hu]⟩

lemma analyticAt_monicFiberIter (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X) (z : ℂ) :
    AnalyticAt ℂ (monicFiberIter d c τ n x) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih => exact (ih.pow d).add analyticAt_const

lemma continuous_monicFiberIter [TopologicalSpace X] {d : ℕ} {c : X → ℂ} {τ : X → X}
    (hc : Continuous c) (hτ : Continuous τ) (n : ℕ) :
    Continuous (fun p : X × ℂ ↦ monicFiberIter d c τ n p.1 p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih => exact (ih.pow d).add (hc.comp ((hτ.iterate n).comp continuous_fst))

end FiberMaps

/-! ### Positive Scaling Conjugacy -/

section ScalingConjugacy
variable {X : Type*}

/-- Positive scaling factor
$\lambda(x) = \exp\bigl(\sum_{i=0}^\infty d^{-(i+1)} \log a(\tau^i(x))\bigr)$ conjugating
$a(x) z^d + b(x)$ to its monic depressed form. -/
noncomputable def fiberScalingFactor (d : ℕ) (a : X → ℝ) (τ : X → X) (x : X) : ℝ :=
  Real.exp (∑' i : ℕ, (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x)))

lemma fiberScalingFactor_def (d : ℕ) (a : X → ℝ) (τ : X → X) :
    fiberScalingFactor d a τ =
      fun x ↦ Real.exp (∑' i : ℕ, (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x))) := rfl

/-- `fiberScalingFactor` is strictly positive everywhere. -/
@[simp, grind .] theorem fiberScalingFactor_pos (d : ℕ) (a : X → ℝ) (τ : X → X) (x : X) :
    0 < fiberScalingFactor d a τ x := Real.exp_pos _

@[simp] lemma fiberScalingFactor_ne_zero (d : ℕ) (a : X → ℝ) (τ : X → X) (x : X) :
    fiberScalingFactor d a τ x ≠ 0 := (fiberScalingFactor_pos d a τ x).ne'

/-- Depressed monic parameter $c(x) = \lambda(\tau(x)) b(x)$. -/
noncomputable def fiberDepressedParam (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X) (x : X) : ℂ :=
  (fiberScalingFactor d a τ (τ x) : ℂ) * b x

lemma fiberDepressedParam_def (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X) :
    fiberDepressedParam d a b τ = fun x ↦ (fiberScalingFactor d a τ (τ x) : ℂ) * b x := rfl

@[simp, grind =] lemma fiberDepressedParam_apply (d : ℕ) (a : X → ℝ) (b : X → ℂ) (τ : X → X)
    (x : X) : fiberDepressedParam d a b τ x = (fiberScalingFactor d a τ (τ x) : ℂ) * b x := rfl

/-- Lower bound $1 \le \lambda(x)$ whenever $1 \le a(y)$ for all $y \in X$. -/
theorem one_le_fiberScalingFactor (d : ℕ) {a : X → ℝ} (ha_ge : ∀ y, 1 ≤ a y) (τ : X → X) (x : X) :
    1 ≤ fiberScalingFactor d a τ x :=
  Real.one_le_exp (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (Real.log_nonneg (ha_ge _)))

private lemma inv_nat_lt_one {d : ℕ} (hd : 2 ≤ d) : (d : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))

private lemma summable_one_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun k : ℕ ↦ 1 / (d : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by positivity) (inv_nat_lt_one hd)).congr fun k ↦ by
    rw [one_div, inv_pow]

private lemma summable_one_div_pow_succ {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun i : ℕ ↦ 1 / (d : ℝ) ^ (i + 1)) :=
  ((summable_one_div_pow hd).mul_left (d : ℝ)⁻¹).congr fun i ↦ by
    rw [one_div, one_div, pow_succ', mul_inv]

private lemma tsum_one_div_pow_succ {d : ℕ} (hd : 2 ≤ d) :
    ∑' i : ℕ, (1 / (d : ℝ) ^ (i + 1)) = 1 / ((d : ℝ) - 1) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hfun : (fun i : ℕ ↦ 1 / (d : ℝ) ^ (i + 1)) = fun i ↦ (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ i := by
    ext i; rw [one_div, pow_succ', inv_pow, mul_inv]
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_nat_lt_one hd)]
  field_simp [hd_pos.ne', hd1.ne']

section CompactScaling
variable [TopologicalSpace X] [CompactSpace X]

private lemma exists_bound_abs_log {a : X → ℝ} (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, |Real.log (a x)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (ha_cont.log fun x ↦ (ha_pos x).ne').continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x ↦ by
    simpa [Real.norm_eq_abs] using (hC x (mem_univ x)).trans (le_max_left C 0)⟩

private lemma summable_fiberScalingLogTerm {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) (τ : X → X) (x : X) :
    Summable (fun i : ℕ ↦ (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x))) := by
  obtain ⟨C, _, hC⟩ := exists_bound_abs_log ha_cont ha_pos
  refine Summable.of_norm_bounded ((summable_one_div_pow_succ hd).mul_right C) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-- Continuity of `fiberScalingFactor` on compact `X` ($d \ge 2$, $\tau, a$ continuous, $a > 0$). -/
theorem continuous_fiberScalingFactor {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ} (ha_cont : Continuous a)
    (ha_pos : ∀ x, 0 < a x) {τ : X → X} (hτ : Continuous τ) :
    Continuous (fiberScalingFactor d a τ) := by
  obtain ⟨C, _, hC⟩ := exists_bound_abs_log ha_cont ha_pos
  have hunif := tendstoUniformly_tsum_nat ((summable_one_div_pow_succ hd).mul_right C)
    (f := fun i x ↦ (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x))) fun i x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  have hpart (n : ℕ) : Continuous
      (fun x ↦ ∑ i ∈ Finset.range n, (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x))) := by
    induction n with
    | zero => simpa using continuous_const
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul ((ha_cont.comp (hτ.iterate n)).log fun _ ↦ (ha_pos _).ne'))
  exact Real.continuous_exp.comp (hunif.continuous (Eventually.of_forall hpart).frequently)

/-- Functional equation $\lambda(\tau(x)) a(x) = \lambda(x)^d$ on compact `X`. -/
theorem fiberScalingFactor_shift_mul_eq_pow {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) (τ : X → X) (x : X) :
    fiberScalingFactor d a τ (τ x) * a x = (fiberScalingFactor d a τ x) ^ d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (d : ℝ) * (∑' i : ℕ, (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x))) =
      Real.log (a x) + ∑' i : ℕ, (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] (τ x))) := by
    rw [← tsum_mul_left, ((summable_fiberScalingLogTerm hd ha_cont ha_pos τ x).mul_left
      (d : ℝ)).tsum_eq_zero_add]
    congr 1
    · simp [hd_ne]
    · refine tsum_congr fun i ↦ ?_
      rw [← Function.iterate_succ_apply τ i x, pow_succ', one_div, mul_inv, ← mul_assoc,
        ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul, one_div]
  rw [fiberScalingFactor_def, ← Real.exp_nat_mul, hsplit, Real.exp_add, Real.exp_log (ha_pos x),
    mul_comm]

/-- Upper bound $\lambda(x) \le M^{1 / (d - 1)}$ whenever $0 < a(y) \le M$ on compact `X`. -/
theorem fiberScalingFactor_le_rpow {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ} (ha_cont : Continuous a)
    (ha_pos : ∀ y, 0 < a y) {M : ℝ} (ha_le : ∀ y, a y ≤ M) (τ : X → X) (x : X) :
    fiberScalingFactor d a τ x ≤ M ^ (1 / ((d : ℝ) - 1)) := by
  have hle : ∑' i : ℕ, (1 / (d : ℝ) ^ (i + 1)) * Real.log (a (τ^[i] x)) ≤
      (1 / ((d : ℝ) - 1)) * Real.log M :=
    ((summable_fiberScalingLogTerm hd ha_cont ha_pos τ x).tsum_le_tsum
      (fun _ ↦ mul_le_mul_of_nonneg_left (Real.log_le_log (ha_pos _) (ha_le _)) (by positivity))
      ((summable_one_div_pow_succ hd).mul_right (Real.log M))).trans_eq
      (by rw [tsum_mul_right, tsum_one_div_pow_succ hd])
  rw [fiberScalingFactor_def, Real.rpow_def_of_pos ((ha_pos x).trans_le (ha_le x)), mul_comm]
  exact Real.exp_le_exp.mpr hle

/-- Two-sided scaling bounds $1 \le \lambda(x) \le M^{1/(d-1)}$ under $1 \le a(y) \le M$. -/
theorem fiberScalingFactor_mem_Icc {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ} (ha_cont : Continuous a)
    {M : ℝ} (ha_bounds : ∀ y, 1 ≤ a y ∧ a y ≤ M) (τ : X → X) (x : X) :
    fiberScalingFactor d a τ x ∈ Set.Icc 1 (M ^ (1 / ((d : ℝ) - 1))) :=
  ⟨one_le_fiberScalingFactor d (fun y ↦ (ha_bounds y).1) τ x,
    fiberScalingFactor_le_rpow hd ha_cont (fun y ↦ zero_lt_one.trans_le (ha_bounds y).1)
      (fun y ↦ (ha_bounds y).2) τ x⟩

/-- Continuity of the depressed parameter $c(x) = \lambda(\tau(x)) b(x)$ on compact `X`. -/
theorem continuous_fiberDepressedParam {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ} (ha_cont : Continuous a)
    (ha_pos : ∀ x, 0 < a x) {b : X → ℂ} (hb_cont : Continuous b) {τ : X → X} (hτ : Continuous τ) :
    Continuous (fiberDepressedParam d a b τ) :=
  (Complex.continuous_ofReal.comp
    ((continuous_fiberScalingFactor hd ha_cont ha_pos hτ).comp hτ)).mul hb_cont

/-- Fibered homeomorphism $\Lambda(x, z) = (x, \lambda(x) z)$ of $X \times \mathbb{C}$ conjugating
a non-monic unicritical skew product to its depressed monic form. -/
noncomputable def fiberScalingHomeomorph {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ} (ha_cont : Continuous a)
    (ha_pos : ∀ x, 0 < a x) {τ : X → X} (hτ : Continuous τ) : X × ℂ ≃ₜ X × ℂ where
  toFun p := (p.1, (fiberScalingFactor d a τ p.1 : ℂ) * p.2)
  invFun p := (p.1, (fiberScalingFactor d a τ p.1 : ℂ)⁻¹ * p.2)
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)
  continuous_toFun := continuous_fst.prodMk <| (Complex.continuous_ofReal.comp
    ((continuous_fiberScalingFactor hd ha_cont ha_pos hτ).comp continuous_fst)).mul continuous_snd
  continuous_invFun := continuous_fst.prodMk <| ((Complex.continuous_ofReal.comp
    ((continuous_fiberScalingFactor hd ha_cont ha_pos hτ).comp continuous_fst)).inv₀ fun p ↦
      Complex.ofReal_ne_zero.mpr (fiberScalingFactor_ne_zero d a τ p.1)).mul continuous_snd

@[simp, grind =] lemma fiberScalingHomeomorph_apply {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) {τ : X → X} (hτ : Continuous τ) (p : X × ℂ) :
    fiberScalingHomeomorph hd ha_cont ha_pos hτ p =
      (p.1, (fiberScalingFactor d a τ p.1 : ℂ) * p.2) := rfl

@[simp, grind =] lemma fiberScalingHomeomorph_symm_apply {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) {τ : X → X} (hτ : Continuous τ) (p : X × ℂ) :
    (fiberScalingHomeomorph hd ha_cont ha_pos hτ).symm p =
      (p.1, (fiberScalingFactor d a τ p.1 : ℂ)⁻¹ * p.2) := rfl

/-- Exact conjugacy $\Lambda \circ P = \widehat{P} \circ \Lambda$ between `unicriticalSkewMap` and
`monicFiberSkewMap` with depressed parameter `fiberDepressedParam`. -/
theorem fiberScalingHomeomorph_comp_unicriticalSkewMap {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) (b : X → ℂ) {τ : X → X} (hτ : Continuous τ) :
    fiberScalingHomeomorph hd ha_cont ha_pos hτ ∘ unicriticalSkewMap d a b τ =
      monicFiberSkewMap d (fiberDepressedParam d a b τ) τ ∘
        fiberScalingHomeomorph hd ha_cont ha_pos hτ := by
  ext ⟨x, z⟩
  · rfl
  · simp only [Function.comp_apply, fiberScalingHomeomorph_apply, unicriticalSkewMap_apply,
      unicriticalFiberMap_apply, monicFiberSkewMap_apply, monicFiberMap_apply,
      fiberDepressedParam_apply, mul_add, mul_pow, ← mul_assoc]
    rw [show (fiberScalingFactor d a τ (τ x) : ℂ) * (a x : ℂ) =
      (fiberScalingFactor d a τ x : ℂ) ^ d by
        exact_mod_cast fiberScalingFactor_shift_mul_eq_pow hd ha_cont ha_pos τ x]

/-- Fiber iterate conjugacy $\lambda(\tau^n(x)) P_x^n(z) = \widehat{P}_x^n(\lambda(x) z)$. -/
theorem fiberScalingFactor_mul_unicriticalFiberIter {d : ℕ} (hd : 2 ≤ d) {a : X → ℝ}
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x) (b : X → ℂ) {τ : X → X} (hτ : Continuous τ)
    (n : ℕ) (x : X) (z : ℂ) :
    (fiberScalingFactor d a τ (τ^[n] x) : ℂ) * unicriticalFiberIter d a b τ n x z =
      monicFiberIter d (fiberDepressedParam d a b τ) τ n x
        ((fiberScalingFactor d a τ x : ℂ) * z) := by
  have hsemi : Function.Semiconj (fiberScalingHomeomorph hd ha_cont ha_pos hτ)
      (unicriticalSkewMap d a b τ) (monicFiberSkewMap d (fiberDepressedParam d a b τ) τ) :=
    congr_fun (fiberScalingHomeomorph_comp_unicriticalSkewMap hd ha_cont ha_pos b hτ)
  simpa only [iterate_unicriticalSkewMap, iterate_monicFiberSkewMap,
    fiberScalingHomeomorph_apply] using congr_arg Prod.snd (hsemi.iterate_right n (x, z))

end CompactScaling
end ScalingConjugacy

/-! ### Global and Fibered Filled-in Julia Sets and Julia Sets -/

section FiberedJuliaSets
variable {X : Type*}

/-- Global filled-in Julia set $\mathbf{K} \subseteq X \times \mathbb{C}$ of bounded orbits. -/
def globalFilledJulia (d : ℕ) (c : X → ℂ) (τ : X → X) : Set (X × ℂ) :=
  {p | IsBounded (Set.range (fun n ↦ monicFiberIter d c τ n p.1 p.2))}

lemma globalFilledJulia_def (d : ℕ) (c : X → ℂ) (τ : X → X) :
    globalFilledJulia d c τ =
      {p | IsBounded (Set.range (fun n ↦ monicFiberIter d c τ n p.1 p.2))} := rfl

@[simp, grind =] lemma mem_globalFilledJulia_iff {d : ℕ} {c : X → ℂ} {τ : X → X} {p : X × ℂ} :
    p ∈ globalFilledJulia d c τ ↔
      IsBounded (Set.range (fun n ↦ monicFiberIter d c τ n p.1 p.2)) := Iff.rfl

/-- Fibered filled-in Julia set $K_x = \{z \in \mathbb{C} \mid (x, z) \in \mathbf{K}\}$. -/
def fiberFilledJulia (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) : Set ℂ :=
  {z | (x, z) ∈ globalFilledJulia d c τ}

lemma fiberFilledJulia_def (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) :
    fiberFilledJulia d c τ x = {z | (x, z) ∈ globalFilledJulia d c τ} := rfl

@[simp, grind =] lemma mem_fiberFilledJulia_iff {d : ℕ} {c : X → ℂ} {τ : X → X} {x : X} {z : ℂ} :
    z ∈ fiberFilledJulia d c τ x ↔
      IsBounded (Set.range (fun n ↦ monicFiberIter d c τ n x z)) := Iff.rfl

/-- Fibered Julia set $J_x = \partial K_x$ over $x \in X$. -/
noncomputable def fiberJulia (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) : Set ℂ :=
  frontier (fiberFilledJulia d c τ x)

lemma fiberJulia_def (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) :
    fiberJulia d c τ x = frontier (fiberFilledJulia d c τ x) := rfl

@[simp, grind =] lemma mem_fiberJulia_iff {d : ℕ} {c : X → ℂ} {τ : X → X} {x : X} {z : ℂ} :
    z ∈ fiberJulia d c τ x ↔ z ∈ frontier (fiberFilledJulia d c τ x) := Iff.rfl

/-- Global Julia set $\mathbf{J} = \overline{\bigcup_{x \in X} \{x\} \times J_x}$. -/
noncomputable def globalJulia [TopologicalSpace X] (d : ℕ) (c : X → ℂ) (τ : X → X) : Set (X × ℂ) :=
  closure (⋃ x : X, ({x} : Set X) ×ˢ fiberJulia d c τ x)

lemma globalJulia_def [TopologicalSpace X] (d : ℕ) (c : X → ℂ) (τ : X → X) :
    globalJulia d c τ = closure (⋃ x : X, ({x} : Set X) ×ˢ fiberJulia d c τ x) := rfl

/-- Backward invariance $P_x^{-1}(K_{\tau(x)}) = K_x$. -/
theorem preimage_monicFiberMap_fiberFilledJulia (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) :
    monicFiberMap d c x ⁻¹' fiberFilledJulia d c τ (τ x) = fiberFilledJulia d c τ x := by
  ext z; simp only [mem_preimage, mem_fiberFilledJulia_iff]
  have hrange : Set.range (fun n ↦ monicFiberIter d c τ n x z) =
      insert z (Set.range (fun n ↦ monicFiberIter d c τ n (τ x) (monicFiberMap d c x z))) := by
    ext w; simp only [mem_range, mem_insert_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ match n, hn with
        | 0, hn => Or.inl hn.symm
        | k + 1, hn => Or.inr ⟨k, (monicFiberIter_succ' d c τ k x z).symm.trans hn⟩,
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩)
        fun ⟨k, hk⟩ ↦ ⟨k + 1, (monicFiberIter_succ' d c τ k x z).trans hk⟩⟩
  rw [hrange, isBounded_insert]

/-- Forward invariance $P_x(K_x) = K_{\tau(x)}$ for $d \ge 1$. -/
theorem image_monicFiberMap_fiberFilledJulia {d : ℕ} (hd : 1 ≤ d) (c : X → ℂ) (τ : X → X) (x : X) :
    monicFiberMap d c x '' fiberFilledJulia d c τ x = fiberFilledJulia d c τ (τ x) := by
  conv_lhs => rw [← preimage_monicFiberMap_fiberFilledJulia d c τ x]
  exact Set.image_preimage_eq _ (surjective_monicFiberMap hd c x)

/-- Backward invariance $\widehat{P}^{-1}(\mathbf{K}) = \mathbf{K}$. -/
theorem preimage_monicFiberSkewMap_globalFilledJulia (d : ℕ) (c : X → ℂ) (τ : X → X) :
    monicFiberSkewMap d c τ ⁻¹' globalFilledJulia d c τ = globalFilledJulia d c τ := by
  ext ⟨x, z⟩
  simpa only [mem_preimage, monicFiberSkewMap_apply, fiberFilledJulia_def, mem_ofPred_eq] using
    eq_iff_iff.mp (congr_arg (z ∈ ·) (preimage_monicFiberMap_fiberFilledJulia d c τ x))

/-- Forward invariance $\widehat{P}(\mathbf{K}) = \mathbf{K}$ ($d \ge 1$, $\tau$ surjective). -/
theorem image_monicFiberSkewMap_globalFilledJulia {d : ℕ} (hd : 1 ≤ d) (c : X → ℂ) {τ : X → X}
    (hτ : Function.Surjective τ) :
    monicFiberSkewMap d c τ '' globalFilledJulia d c τ = globalFilledJulia d c τ := by
  conv_lhs => rw [← preimage_monicFiberSkewMap_globalFilledJulia d c τ]
  refine Set.image_preimage_eq _ fun ⟨y, w⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := hτ y; obtain ⟨z, rfl⟩ := surjective_monicFiberMap hd c x w; exact ⟨(x, z), rfl⟩

private lemma norm_sub_le_norm_add (u v : ℂ) : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
  simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le u (-v)

private lemma norm_monicFiberMap_ge_of_gt {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hc : ∀ y, ‖c y‖ ≤ M) {δ : ℝ} (hδ : 0 ≤ δ) (x : X) {z : ℂ} (hz : 1 + M + δ ≤ ‖z‖) :
    1 + M + 2 * δ ≤ ‖monicFiberMap d c x z‖ := by
  have hpow : ‖z‖ ^ 2 ≤ ‖z‖ ^ d := pow_le_pow_right₀ (by linarith) hd
  have htri : ‖z‖ ^ d - ‖c x‖ ≤ ‖z ^ d + c x‖ := by
    simpa only [norm_pow] using norm_sub_le_norm_add (z ^ d) (c x)
  rw [monicFiberMap_apply]; nlinarith [hc x, sq_nonneg (M + δ)]

private lemma norm_monicFiberIter_ge_of_gt {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (τ : X → X) {M : ℝ}
    (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) {δ : ℝ} (hδ : 0 ≤ δ) (x : X) {z : ℂ}
    (hz : 1 + M + δ ≤ ‖z‖) (n : ℕ) :
    1 + M + 2 ^ n * δ ≤ ‖monicFiberIter d c τ n x z‖ := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [monicFiberIter_succ, pow_succ', mul_assoc]
    exact norm_monicFiberMap_ge_of_gt hd hM0 hc (by positivity) (τ^[n] x) ih

/-- Escape criterion under $\|c(y)\| \le M$ ($M \ge 0$, $d \ge 2$):
$z \in K_x \iff \forall n, \|P_x^n(z)\| \le 1 + M$. -/
theorem mem_fiberFilledJulia_iff_forall_norm_le {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X}
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) {x : X} {z : ℂ} :
    z ∈ fiberFilledJulia d c τ x ↔ ∀ n : ℕ, ‖monicFiberIter d c τ n x z‖ ≤ 1 + M := by
  refine ⟨fun hz n ↦ by_contra fun hlt ↦ ?_, fun hle ↦
    (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + M)).subset fun _ ⟨n, hn⟩ ↦ by
      rw [← hn, mem_closedBall, dist_zero_right]; exact hle n⟩
  push Not at hlt
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (mem_fiberFilledJulia_iff.mp hz)
  have hδ : 0 < ‖monicFiberIter d c τ n x z‖ - (1 + M) := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp (tendsto_atTop_add_const_left atTop (1 + M)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hδ))
    (C + 1)).exists
  have hleC : ‖monicFiberIter d c τ (k + n) x z‖ ≤ C := hC _ ⟨k + n, rfl⟩
  rw [monicFiberIter_add] at hleC
  linarith [norm_monicFiberIter_ge_of_gt hd τ hM0 hc hδ.le (τ^[n] x)
    (z := monicFiberIter d c τ n x z) (by linarith) k]

/-- Uniform escape radius: $K_x \subseteq \overline{B}(0, 1 + M)$ under $\|c(y)\| \le M$. -/
theorem fiberFilledJulia_subset_closedBall {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X} {M : ℝ}
    (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) (x : X) :
    fiberFilledJulia d c τ x ⊆ Metric.closedBall 0 (1 + M) := fun _ hz ↦ by
  simpa only [monicFiberIter_zero, mem_closedBall, dist_zero_right] using
    (mem_fiberFilledJulia_iff_forall_norm_le hd hM0 hc).mp hz 0

/-- Every escaping point $z \notin K_x$ has $\|P_x^n(z)\| \to \infty$. -/
theorem tendsto_norm_monicFiberIter_atTop_of_not_mem {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X}
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) {x : X} {z : ℂ}
    (hz : z ∉ fiberFilledJulia d c τ x) :
    Tendsto (fun n : ℕ ↦ ‖monicFiberIter d c τ n x z‖) atTop atTop := by
  rw [mem_fiberFilledJulia_iff_forall_norm_le hd hM0 hc] at hz; push Not at hz
  obtain ⟨N, hN⟩ := hz; rw [← tendsto_add_atTop_iff_nat N]
  refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_atTop_add_const_left atTop (1 + M)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (sub_pos.mpr hN)))
  rw [monicFiberIter_add]
  exact norm_monicFiberIter_ge_of_gt hd τ hM0 hc (sub_pos.mpr hN).le (τ^[N] x)
    (z := monicFiberIter d c τ N x z) (by linarith) k

/-- Nonemptiness of $K_x$ when $d \ge 2$ and $c$ is uniformly bounded. -/
theorem fiberFilledJulia_nonempty_of_bound {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X} {M : ℝ}
    (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) (x : X) : (fiberFilledJulia d c τ x).Nonempty := by
  let K : ℕ → Set ℂ := fun n ↦ {z : ℂ | ‖monicFiberIter d c τ n x z‖ ≤ 1 + M}
  rw [show fiberFilledJulia d c τ x = ⋂ n : ℕ, K n by
    ext z; simp [K, mem_fiberFilledJulia_iff_forall_norm_le hd hM0 hc]]
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K (fun n z hz ↦ ?_)
    (fun n ↦ ?_) ?_ fun n ↦ isClosed_le (continuous_iff_continuousAt.mpr
      fun z ↦ (analyticAt_monicFiberIter d c τ n x z).continuousAt).norm continuous_const
  · by_contra hlt; simp only [K, mem_ofPred_eq, not_le] at hlt hz
    have hgt := norm_monicFiberMap_ge_of_gt hd hM0 hc (sub_pos.mpr hlt).le (τ^[n] x)
      (z := monicFiberIter d c τ n x z) (by linarith)
    rw [← monicFiberIter_succ] at hgt; linarith
  · obtain ⟨z, hz⟩ := surjective_monicFiberIter (by omega : 1 ≤ d) c τ n x 0
    exact ⟨z, by simp [K, hz]; linarith⟩
  · simpa [K, Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) (1 + M)

section CompactJulia
variable [TopologicalSpace X] [CompactSpace X]

private lemma exists_norm_bound_of_continuous {c : X → ℂ} (hc : Continuous c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, ‖c x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x (mem_univ x)).trans (le_max_left M 0)⟩

/-- Nonemptiness of $K_x$ over a compact base `X`. -/
theorem fiberFilledJulia_nonempty {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) : (fiberFilledJulia d c τ x).Nonempty := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  exact fiberFilledJulia_nonempty_of_bound hd hM0 hM x

/-- Closedness of the global filled-in Julia set $\mathbf{K}$. -/
theorem isClosed_globalFilledJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c)
    {τ : X → X} (hτ : Continuous τ) : IsClosed (globalFilledJulia d c τ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  rw [show globalFilledJulia d c τ =
      ⋂ n : ℕ, {p : X × ℂ | ‖monicFiberIter d c τ n p.1 p.2‖ ≤ 1 + M} by
    ext ⟨x, z⟩; simpa [mem_iInter, mem_ofPred_eq] using
      mem_fiberFilledJulia_iff_forall_norm_le hd hM0 hM (τ := τ) (x := x) (z := z)]
  exact isClosed_iInter fun n ↦
    isClosed_le (continuous_monicFiberIter hc hτ n).norm continuous_const

/-- Compactness of the global filled-in Julia set $\mathbf{K}$. -/
theorem isCompact_globalFilledJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c)
    {τ : X → X} (hτ : Continuous τ) : IsCompact (globalFilledJulia d c τ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  exact (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (1 + M))).of_isClosed_subset
    (isClosed_globalFilledJulia hd hc hτ) fun ⟨x, _⟩ hp ↦
    ⟨mem_univ x, fiberFilledJulia_subset_closedBall hd hM0 hM x hp⟩

/-- Compactness of each fibered filled-in Julia set $K_x$. -/
theorem isCompact_fiberFilledJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) : IsCompact (fiberFilledJulia d c τ x) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  refine (isCompact_closedBall (0 : ℂ) (1 + M)).of_isClosed_subset ?_
    (fiberFilledJulia_subset_closedBall hd hM0 hM x)
  rw [show fiberFilledJulia d c τ x =
      ⋂ n : ℕ, {z : ℂ | ‖monicFiberIter d c τ n x z‖ ≤ 1 + M} by
    ext z; simp [mem_fiberFilledJulia_iff_forall_norm_le hd hM0 hM]]
  exact isClosed_iInter fun n ↦ isClosed_le (continuous_iff_continuousAt.mpr
    fun z ↦ (analyticAt_monicFiberIter d c τ n x z).continuousAt).norm continuous_const

/-- Nonemptiness of every fibered Julia set $J_x = \partial K_x$. -/
theorem fiberJulia_nonempty {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) : (fiberJulia d c τ x).Nonempty := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  rw [fiberJulia_def, nonempty_frontier_iff]
  refine ⟨fiberFilledJulia_nonempty hd hc τ x, fun huniv ↦ ?_⟩
  have hmem : ((2 + M : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 + M) :=
    fiberFilledJulia_subset_closedBall hd hM0 hM x (huniv.symm ▸ mem_univ _)
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hmem
  linarith

/-- Compactness of each fibered Julia set $J_x = \partial K_x$. -/
theorem isCompact_fiberJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) : IsCompact (fiberJulia d c τ x) :=
  (isCompact_fiberFilledJulia hd hc τ x).of_isClosed_subset isClosed_frontier
    (frontier_subset_iff_isClosed.mpr (isCompact_fiberFilledJulia hd hc τ x).isClosed)

/-- Compactness of the global Julia set $\mathbf{J}$. -/
theorem isCompact_globalJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) {τ : X → X}
    (hτ : Continuous τ) : IsCompact (globalJulia d c τ) :=
  (isCompact_globalFilledJulia hd hc hτ).of_isClosed_subset isClosed_closure <|
    closure_minimal (fun ⟨x, z⟩ hz ↦ by
      simp only [mem_iUnion, mem_prod, mem_singleton_iff] at hz
      rcases hz with ⟨_, rfl, hzy⟩
      exact frontier_subset_iff_isClosed.mpr (isCompact_fiberFilledJulia hd hc τ x).isClosed hzy)
      (isClosed_globalFilledJulia hd hc hτ)

end CompactJulia
end FiberedJuliaSets

/-! ### Fibered Dynamical Green Function -/

section FiberedGreenFunction
variable {X : Type*}

/-- The $n$-th approximant $g_n(x, z) = d^{-n} \log \max(1, \|P_x^n(z)\|)$. -/
noncomputable def fiberGreenApprox (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X) (z : ℂ) : ℝ :=
  (1 / (d : ℝ) ^ n) * Real.log (max 1 ‖monicFiberIter d c τ n x z‖)

lemma fiberGreenApprox_def (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X) (z : ℂ) :
    fiberGreenApprox d c τ n x z =
      (1 / (d : ℝ) ^ n) * Real.log (max 1 ‖monicFiberIter d c τ n x z‖) := rfl

@[simp, grind =] lemma fiberGreenApprox_zero (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) (z : ℂ) :
    fiberGreenApprox d c τ 0 x z = Real.log (max 1 ‖z‖) := by simp [fiberGreenApprox_def]

lemma fiberGreenApprox_nonneg (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X) (z : ℂ) :
    0 ≤ fiberGreenApprox d c τ n x z :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))

lemma continuous_fiberGreenApprox [TopologicalSpace X] {d : ℕ} {c : X → ℂ} {τ : X → X}
    (hc : Continuous c) (hτ : Continuous τ) (n : ℕ) :
    Continuous (fun p : X × ℂ ↦ fiberGreenApprox d c τ n p.1 p.2) :=
  continuous_const.mul <| (continuous_const.max (continuous_monicFiberIter hc hτ n).norm).log
    fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'

/-- Fibered dynamical Green function
$G(x, z) = \lim_{n \to \infty} d^{-n} \log \max(1, \|P_x^n(z)\|)$. -/
noncomputable def fiberGreen (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) (z : ℂ) : ℝ :=
  limUnder atTop (fun n ↦ fiberGreenApprox d c τ n x z)

lemma fiberGreen_def (d : ℕ) (c : X → ℂ) (τ : X → X) (x : X) (z : ℂ) :
    fiberGreen d c τ x z = limUnder atTop (fun n ↦ fiberGreenApprox d c τ n x z) := rfl

private noncomputable def fiberGreenStep (d : ℕ) (c : X → ℂ) (y : X) (w : ℂ) : ℝ :=
  (1 / (d : ℝ)) * Real.log (max 1 ‖monicFiberMap d c y w‖) - Real.log (max 1 ‖w‖)

private lemma fiberGreenApprox_eq_add_sum (d : ℕ) (c : X → ℂ) (τ : X → X) (n : ℕ) (x : X)
    (z : ℂ) :
    fiberGreenApprox d c τ n x z = Real.log (max 1 ‖z‖) +
      ∑ k ∈ Finset.range n,
        (1 / (d : ℝ) ^ k) * fiberGreenStep d c (τ^[k] x) (monicFiberIter d c τ k x z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    simp only [fiberGreenApprox_def, fiberGreenStep, monicFiberIter_succ, pow_succ]; ring

private lemma abs_fiberGreenStep_le {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hc : ∀ y, ‖c y‖ ≤ M) (y : X) (w : ℂ) : |fiberGreenStep d c y w| ≤ Real.log (2 + M) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have h1w : 1 ≤ max (1 : ℝ) ‖w‖ := le_max_left 1 _
  rw [abs_le]; constructor
  · by_cases hw : ‖w‖ ≤ 2 + M
    · have hlog := Real.log_le_log (zero_lt_one.trans_le h1w) (max_le (by linarith) hw)
      have h0 : 0 ≤ (1 / (d : ℝ)) * Real.log (max 1 ‖monicFiberMap d c y w‖) :=
        mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
      dsimp only [fiberGreenStep]; linarith
    · push Not at hw; have hw1 : 1 ≤ ‖w‖ := by linarith
      have hpow : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw1 hd
      have htri : ‖w‖ ^ d - ‖c y‖ ≤ ‖w ^ d + c y‖ := by
        simpa only [norm_pow] using norm_sub_le_norm_add (w ^ d) (c y)
      have hhalf : (1 / 2 : ℝ) * ‖w‖ ^ d ≤ ‖monicFiberMap d c y w‖ := by
        rw [monicFiberMap_apply]; nlinarith [hc y]
      have hlog := Real.log_le_log (by positivity) (hhalf.trans (le_max_right 1 _))
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv] at hlog
      have hdiv := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
      have hsimp : (1 / (d : ℝ)) * (-Real.log 2 + (d : ℝ) * Real.log ‖w‖) =
          -(1 / (d : ℝ)) * Real.log 2 + Real.log ‖w‖ := by field_simp [hd_pos.ne']
      have hlog2 : (1 / (d : ℝ)) * Real.log 2 ≤ Real.log (2 + M) :=
        (mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) hinv1).trans
          (Real.log_le_log (by norm_num) (by linarith))
      rw [fiberGreenStep, max_eq_right hw1]; linarith
  · have hupper : max 1 ‖monicFiberMap d c y w‖ ≤ (1 + M) * (max 1 ‖w‖) ^ d := by
      have h1 : (1 : ℝ) ≤ (max 1 ‖w‖) ^ d := one_le_pow₀ h1w
      have htri : ‖monicFiberMap d c y w‖ ≤ ‖w‖ ^ d + ‖c y‖ :=
        (norm_add_le _ _).trans (by rw [norm_pow])
      have hpw := pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 _) d
      exact max_le (by nlinarith) (by nlinarith [hc y])
    have hlog : Real.log (max 1 ‖monicFiberMap d c y w‖) ≤
        Real.log (1 + M) + (d : ℝ) * Real.log (max 1 ‖w‖) := by
      rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) hupper
    have hdiv := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have hsimp : (1 / (d : ℝ)) * (Real.log (1 + M) + (d : ℝ) * Real.log (max 1 ‖w‖)) =
        (1 / (d : ℝ)) * Real.log (1 + M) + Real.log (max 1 ‖w‖) := by field_simp [hd_pos.ne']
    have hlog1 : (1 / (d : ℝ)) * Real.log (1 + M) ≤ Real.log (2 + M) :=
      (mul_le_of_le_one_left (Real.log_nonneg (by linarith)) hinv1).trans
        (Real.log_le_log (by linarith) (by linarith))
    dsimp only [fiberGreenStep]; linarith

private lemma summable_fiberGreenStep_series {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (τ : X → X)
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) (x : X) (z : ℂ) :
    Summable (fun k : ℕ ↦
      (1 / (d : ℝ) ^ k) * fiberGreenStep d c (τ^[k] x) (monicFiberIter d c τ k x z)) :=
  Summable.of_norm_bounded ((summable_one_div_pow hd).mul_right (Real.log (2 + M))) fun _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_fiberGreenStep_le hd hM0 hc _ _) (by positivity)

private lemma fiberGreen_eq_log_add_tsum {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X}
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) (x : X) (z : ℂ) :
    fiberGreen d c τ x z = Real.log (max 1 ‖z‖) +
      ∑' k : ℕ, (1 / (d : ℝ) ^ k) * fiberGreenStep d c (τ^[k] x) (monicFiberIter d c τ k x z) := by
  have hlim : Tendsto (fun n : ℕ ↦ fiberGreenApprox d c τ n x z) atTop
      (𝓝 (Real.log (max 1 ‖z‖) + ∑' k : ℕ,
        (1 / (d : ℝ) ^ k) * fiberGreenStep d c (τ^[k] x) (monicFiberIter d c τ k x z))) := by
    simp_rw [fiberGreenApprox_eq_add_sum d c τ _ x z]
    exact tendsto_const_nhds.add
      (summable_fiberGreenStep_series hd τ hM0 hc x z).hasSum.tendsto_sum_nat
  rw [fiberGreen_def]; exact hlim.limUnder_eq

private lemma abs_fiberGreen_sub_log_max_le {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X}
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) {x : X} {z : ℂ} {B : ℝ}
    (hB : ∀ k : ℕ, |fiberGreenStep d c (τ^[k] x) (monicFiberIter d c τ k x z)| ≤ B) :
    |fiberGreen d c τ x z - Real.log (max 1 ‖z‖)| ≤ (∑' k : ℕ, 1 / (d : ℝ) ^ k) * B := by
  have hsum := summable_fiberGreenStep_series hd τ hM0 hc x z
  rw [← Real.norm_eq_abs, fiberGreen_eq_log_add_tsum hd hM0 hc x z, add_sub_cancel_left,
    ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum (fun k ↦ ?_) ((summable_one_div_pow hd).mul_right B))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB k) (by positivity)

/-- Uniform convergence on $X \times \mathbb{C}$ of `fiberGreenApprox` to `fiberGreen`. -/
theorem tendstoUniformly_fiberGreenApprox_of_bound {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {τ : X → X}
    {M : ℝ} (hM0 : 0 ≤ M) (hc : ∀ y, ‖c y‖ ≤ M) :
    TendstoUniformly (fun n (p : X × ℂ) ↦ fiberGreenApprox d c τ n p.1 p.2)
      (fun p : X × ℂ ↦ fiberGreen d c τ p.1 p.2) atTop := by
  have htsum := tendstoUniformly_tsum_nat ((summable_one_div_pow hd).mul_right (Real.log (2 + M)))
    (f := fun k (p : X × ℂ) ↦
      (1 / (d : ℝ) ^ k) * fiberGreenStep d c (τ^[k] p.1) (monicFiberIter d c τ k p.1 p.2))
    fun _ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_fiberGreenStep_le hd hM0 hc _ _) (by positivity)
  rw [Metric.tendstoUniformly_iff] at htsum ⊢
  intro ε hε; filter_upwards [htsum ε hε] with n hn p
  simpa only [fiberGreen_eq_log_add_tsum hd hM0 hc p.1 p.2,
    fiberGreenApprox_eq_add_sum d c τ n p.1 p.2, dist_add_left] using hn p

private lemma abs_fiberGreenStep_le_div_sq {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hc : ∀ y, ‖c y‖ ≤ M) (y : X) {w : ℂ} (hw : max 2 (2 * M + 2) ≤ ‖w‖) :
    |fiberGreenStep d c y w| ≤ 2 * M / ‖w‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hinv1 : 1 / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hw2 : 2 ≤ ‖w‖ := (le_max_left 2 _).trans hw
  have hwM : 2 * M + 2 ≤ ‖w‖ := (le_max_right 2 _).trans hw
  have hw_pos : 0 < ‖w‖ := by linarith
  have hpow_ge : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ (by linarith) hd
  have hwd_pos : 0 < ‖w‖ ^ d := pow_pos hw_pos d
  set t : ℝ := M / ‖w‖ ^ 2
  have ht0 : 0 ≤ t := by positivity
  have ht_half : t ≤ 1 / 2 := by rw [div_le_div_iff₀ (pow_pos hw_pos 2) (by norm_num)]; nlinarith
  have hcy_div : ‖c y‖ / ‖w‖ ^ d ≤ t :=
    (div_le_div_of_nonneg_right (hc y) hwd_pos.le).trans
      (div_le_div_of_nonneg_left hM0 (pow_pos hw_pos 2) hpow_ge)
  have htri_low : ‖w‖ ^ d - ‖c y‖ ≤ ‖w ^ d + c y‖ := by
    simpa only [norm_pow] using norm_sub_le_norm_add (w ^ d) (c y)
  have htri_up : ‖w ^ d + c y‖ ≤ ‖w‖ ^ d + ‖c y‖ := (norm_add_le _ _).trans (by rw [norm_pow])
  have hmap_ge1 : 1 ≤ ‖monicFiberMap d c y w‖ := by rw [monicFiberMap_apply]; nlinarith [hc y]
  have hstep_eq : fiberGreenStep d c y w =
      (1 / (d : ℝ)) * Real.log (‖monicFiberMap d c y w‖ / ‖w‖ ^ d) := by
    rw [fiberGreenStep, max_eq_right hmap_ge1, max_eq_right (by linarith : 1 ≤ ‖w‖),
      Real.log_div (zero_lt_one.trans_le hmap_ge1).ne' hwd_pos.ne', Real.log_pow]
    field_simp [hd_pos.ne']
  have h2t : 2 * t = 2 * M / ‖w‖ ^ 2 := by simp [t, mul_div_assoc]
  rw [hstep_eq, abs_le]; constructor
  · have hlow : 1 - t ≤ ‖monicFiberMap d c y w‖ / ‖w‖ ^ d := by
      have h1 : 1 - ‖c y‖ / ‖w‖ ^ d ≤ ‖w ^ d + c y‖ / ‖w‖ ^ d := by
        rw [one_sub_div hwd_pos.ne']; exact div_le_div_of_nonneg_right htri_low hwd_pos.le
      rw [monicFiberMap_apply]; linarith
    have h1mt : 0 < 1 - t := by linarith
    have hlog_inv : -Real.log (1 - t) ≤ 2 * t := by
      rw [← Real.log_inv]
      have : (1 - t)⁻¹ - 1 ≤ 2 * t := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1mt]; nlinarith
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt)]
    have hmul := mul_le_mul_of_nonneg_left (show -(2 * t) ≤ Real.log (‖monicFiberMap d c y w‖ /
      ‖w‖ ^ d) by linarith [Real.log_le_log h1mt hlow]) (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [mul_neg] at hmul; linarith [mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 * t) hinv1]
  · have hup : ‖monicFiberMap d c y w‖ / ‖w‖ ^ d ≤ 1 + t := by
      have h1 : ‖w ^ d + c y‖ / ‖w‖ ^ d ≤ 1 + ‖c y‖ / ‖w‖ ^ d := by
        rw [one_add_div hwd_pos.ne']; exact div_le_div_of_nonneg_right htri_up hwd_pos.le
      rw [monicFiberMap_apply]; linarith
    have hlog_le : Real.log (‖monicFiberMap d c y w‖ / ‖w‖ ^ d) ≤ t :=
      (Real.log_le_log (div_pos (zero_lt_one.trans_le hmap_ge1) hwd_pos) hup).trans
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    linarith [mul_le_of_le_one_left ht0 hinv1]

section CompactGreen
variable [TopologicalSpace X] [CompactSpace X]

/-- Uniform convergence of `fiberGreenApprox` to `fiberGreen` on $X \times \mathbb{C}$. -/
theorem tendstoUniformly_fiberGreenApprox {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c)
    (τ : X → X) :
    TendstoUniformly (fun n (p : X × ℂ) ↦ fiberGreenApprox d c τ n p.1 p.2)
      (fun p : X × ℂ ↦ fiberGreen d c τ p.1 p.2) atTop := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  exact tendstoUniformly_fiberGreenApprox_of_bound hd hM0 hM

/-- Pointwise convergence $g_n(x, z) \to G(x, z)$ over compact `X`. -/
theorem tendsto_fiberGreenApprox {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ fiberGreenApprox d c τ n x z) atTop (𝓝 (fiberGreen d c τ x z)) :=
  (tendstoUniformly_fiberGreenApprox hd hc τ).tendsto_at (x, z)

/-- Joint continuity of $(x, z) \mapsto G(x, z)$ on $X \times \mathbb{C}$. -/
theorem continuous_fiberGreen {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) {τ : X → X}
    (hτ : Continuous τ) : Continuous (fun p : X × ℂ ↦ fiberGreen d c τ p.1 p.2) :=
  (tendstoUniformly_fiberGreenApprox hd hc τ).continuous
    (Eventually.of_forall fun n ↦ continuous_fiberGreenApprox hc hτ n).frequently

/-- Nonnegativity $0 \le G(x, z)$ of the fibered dynamical Green function. -/
theorem fiberGreen_nonneg {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) (z : ℂ) : 0 ≤ fiberGreen d c τ x z :=
  ge_of_tendsto (tendsto_fiberGreenApprox hd hc τ x z)
    (Eventually.of_forall fun n ↦ fiberGreenApprox_nonneg d c τ n x z)

/-- Functional equation $G(\tau(x), P_x(z)) = d \cdot G(x, z)$. -/
theorem fiberGreen_monicFiberMap {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) (z : ℂ) :
    fiberGreen d c τ (τ x) (monicFiberMap d c x z) = (d : ℝ) * fiberGreen d c τ x z := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift (n : ℕ) : fiberGreenApprox d c τ n (τ x) (monicFiberMap d c x z) =
      (d : ℝ) * fiberGreenApprox d c τ (n + 1) x z := by
    rw [fiberGreenApprox_def, fiberGreenApprox_def, ← monicFiberIter_succ', pow_succ']
    field_simp [hd_ne]
  exact tendsto_nhds_unique (tendsto_fiberGreenApprox hd hc τ (τ x) (monicFiberMap d c x z)) <| by
    simp_rw [hshift]
    exact ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_fiberGreenApprox hd hc τ x z)).const_mul _

/-- Iterated functional equation $G(\tau^k(x), P_x^k(z)) = d^k G(x, z)$. -/
theorem fiberGreen_monicFiberIter {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (k : ℕ) (x : X) (z : ℂ) :
    fiberGreen d c τ (τ^[k] x) (monicFiberIter d c τ k x z) =
      (d : ℝ) ^ k * fiberGreen d c τ x z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', monicFiberIter_succ, fiberGreen_monicFiberMap hd hc τ, ih,
      pow_succ', mul_assoc]

/-- Zero-locus characterization $G(x, z) = 0 \iff z \in K_x$. -/
theorem fiberGreen_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    {x : X} {z : ℂ} : fiberGreen d c τ x z = 0 ↔ z ∈ fiberFilledJulia d c τ x := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  refine ⟨fun h0 ↦ by_contra fun hz ↦ ?_, fun hz ↦ ?_⟩
  · set B₀ : ℝ := (∑' k : ℕ, 1 / (d : ℝ) ^ k) * Real.log (2 + M)
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
      (tendsto_norm_monicFiberIter_atTop_of_not_mem hd hM0 hM hz)
      (max 1 (Real.exp (B₀ + 1)))).exists
    set w : ℂ := monicFiberIter d c τ N x z
    have hdiff := abs_fiberGreen_sub_log_max_le hd hM0 hM (τ := τ) (x := τ^[N] x) (z := w)
      fun _ ↦ abs_fiberGreenStep_le hd hM0 hM _ _
    have hlog : B₀ + 1 ≤ Real.log (max 1 ‖w‖) := (Real.log_exp (B₀ + 1)).symm.le.trans <|
      (Real.log_le_log (Real.exp_pos _) ((le_max_right 1 _).trans hN)).trans
        (Real.log_le_log (zero_lt_one.trans_le ((le_max_left 1 _).trans hN)) (le_max_right 1 _))
    have hposN : 1 ≤ fiberGreen d c τ (τ^[N] x) w := by
      linarith [neg_abs_le (fiberGreen d c τ (τ^[N] x) w - Real.log (max 1 ‖w‖))]
    rw [show w = monicFiberIter d c τ N x z from rfl, fiberGreen_monicFiberIter hd hc τ N x z,
      h0, mul_zero] at hposN; linarith
  · have hzero : Tendsto (fun n : ℕ ↦ (1 / (d : ℝ) ^ n) * Real.log (1 + M)) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_nat_lt_one hd)).mul_const _
    exact tendsto_nhds_unique (tendsto_fiberGreenApprox hd hc τ x z) <|
      squeeze_zero (fun n ↦ fiberGreenApprox_nonneg d c τ n x z) (fun n ↦ mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _))
          (max_le (by linarith) ((mem_fiberFilledJulia_iff_forall_norm_le hd hM0 hM).mp hz n)))
        (by positivity)) hzero

/-- Strict positivity characterization $0 < G(x, z) \iff z \notin K_x$. -/
theorem fiberGreen_pos_iff {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    {x : X} {z : ℂ} : 0 < fiberGreen d c τ x z ↔ z ∉ fiberFilledJulia d c τ x := by
  rw [← fiberGreen_eq_zero_iff hd hc τ]
  exact ⟨fun h ↦ h.ne', fun hne ↦ lt_of_le_of_ne (fiberGreen_nonneg hd hc τ x z) (Ne.symm hne)⟩

/-- Harmonicity of $z \mapsto G(x, z)$ on $\mathbb{C} \setminus K_x$. -/
theorem harmonicOnNhd_fiberGreen {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c) (τ : X → X)
    (x : X) : HarmonicOnNhd (fiberGreen d c τ x) (fiberFilledJulia d c τ x)ᶜ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  intro z₀ hz₀
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
    (tendsto_norm_monicFiberIter_atTop_of_not_mem hd hM0 hM hz₀) (2 + M)).exists
  have hopenN : IsOpen {z : ℂ | 1 + M < ‖monicFiberIter d c τ N x z‖} :=
    isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
      fun z ↦ (analyticAt_monicFiberIter d c τ N x z).continuousAt).norm
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenN z₀ (by dsimp; linarith)
  have hge_ball (n : ℕ) (hn : N ≤ n) {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
      1 + M < ‖monicFiberIter d c τ n x z‖ := by
    have hNz : 1 + M < ‖monicFiberIter d c τ N x z‖ := hr_sub hz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [monicFiberIter_add]
    have hge := norm_monicFiberIter_ge_of_gt hd τ hM0 hM (sub_pos.mpr hNz).le (τ^[N] x)
      (z := monicFiberIter d c τ N x z) (by linarith) k
    linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) (sub_pos.mpr hNz)]
  have hharm_ev : ∀ᶠ n in atTop,
      HarmonicOnNhd (fiberGreenApprox d c τ n x) (Metric.ball z₀ r) := by
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    have hne : monicFiberIter d c τ n x z ≠ 0 := norm_pos_iff.mp (by linarith [hge_ball n hn hz])
    refine (harmonicAt_congr_nhds ?_).mpr
      (((analyticAt_monicFiberIter d c τ n x z).harmonicAt_log_norm hne).const_smul
        (c := (1 / (d : ℝ) ^ n)))
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [fiberGreenApprox_def, max_eq_right (by linarith [hge_ball n hn hw] :
      1 ≤ ‖monicFiberIter d c τ n x w‖)]
  exact (TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball hharm_ev
    (((tendstoUniformly_fiberGreenApprox hd hc τ).comp
      (fun z : ℂ ↦ (x, z))).tendstoLocallyUniformly.tendstoLocallyUniformlyOn))
    z₀ (mem_ball_self hr_pos)

/-- Uniform $O(1 / \|z\|^2)$ logarithmic pole asymptotic: there exist $A, B \in \mathbb{R}$ with
$B > 0$ such that $|G(x, z) - \log \|z\|| \le A / \|z\|^2$ for all $\|z\| \ge B$ and $x \in X$. -/
theorem exists_abs_fiberGreen_sub_log_le {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c)
    (τ : X → X) :
    ∃ A B : ℝ, 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ → ∀ x : X,
      |fiberGreen d c τ x z - Real.log ‖z‖| ≤ A / ‖z‖ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  set B : ℝ := max 2 (2 * M + 2)
  refine ⟨(∑' k : ℕ, 1 / (d : ℝ) ^ k) * (2 * M), B,
    lt_of_lt_of_le (by norm_num) (le_max_left 2 _), fun z hz x ↦ ?_⟩
  have hz2 : 2 ≤ ‖z‖ := (le_max_left 2 _).trans hz
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_gt : 1 + M < ‖z‖ := by linarith [(le_max_right 2 (2 * M + 2)).trans hz]
  have hiter_ge (k : ℕ) : ‖z‖ ≤ ‖monicFiberIter d c τ k x z‖ := by
    have hge := norm_monicFiberIter_ge_of_gt hd τ hM0 hM (sub_nonneg.mpr hz_gt.le) x
      (z := z) (by linarith) k
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hbound := abs_fiberGreen_sub_log_max_le hd hM0 hM (τ := τ) (x := x) (z := z)
    (B := 2 * M / ‖z‖ ^ 2) fun k ↦
      (abs_fiberGreenStep_le_div_sq hd hM0 hM (τ^[k] x) (hz.trans (hiter_ge k))).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hz_pos 2)
          (pow_le_pow_left₀ hz_pos.le (hiter_ge k) 2))
  rw [max_eq_right (by linarith : 1 ≤ ‖z‖)] at hbound
  exact hbound.trans_eq (by ring)

/-- Supremum form of the uniform $O(1 / \|z\|^2)$ logarithmic pole asymptotic on nonempty compact
`X`. -/
theorem exists_sSup_abs_fiberGreen_sub_log_le [Nonempty X] {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ}
    (hc : Continuous c) (τ : X → X) :
    ∃ A B : ℝ, 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ →
      sSup (Set.range fun x : X ↦ |fiberGreen d c τ x z - Real.log ‖z‖|) ≤ A / ‖z‖ ^ 2 := by
  obtain ⟨A, B, hB, hbound⟩ := exists_abs_fiberGreen_sub_log_le hd hc τ
  exact ⟨A, B, hB, fun z hz ↦ csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hbound z hz x⟩

end CompactGreen
end FiberedGreenFunction

/-! ### Douady–Sester Hausdorff Semicontinuity -/

section HausdorffSemicontinuity
variable {X E : Type*}

/-- Upper Hausdorff semicontinuity of $x \mapsto F(x)$: for all $x_0 \in X$ and $\varepsilon > 0$,
eventually `Metric.hausdorffSemidist (F x) (F x₀) < ε` as $x \to x_0$. -/
def IsHausdorffUpper [TopologicalSpace X] [PseudoMetricSpace E]
    (F : X → TopologicalSpace.NonemptyCompacts E) : Prop :=
  ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
    Metric.hausdorffSemidist (F x : Set E) (F x₀ : Set E) < ε

lemma isHausdorffUpper_def [TopologicalSpace X] [PseudoMetricSpace E]
    (F : X → TopologicalSpace.NonemptyCompacts E) :
    IsHausdorffUpper F = ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      Metric.hausdorffSemidist (F x : Set E) (F x₀ : Set E) < ε := rfl

@[simp, grind =] lemma isHausdorffUpper_iff [TopologicalSpace X] [PseudoMetricSpace E]
    {F : X → TopologicalSpace.NonemptyCompacts E} :
    IsHausdorffUpper F ↔ ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      Metric.hausdorffSemidist (F x : Set E) (F x₀ : Set E) < ε := Iff.rfl

/-- Lower Hausdorff semicontinuity of $x \mapsto F(x)$: for all $x_0 \in X$ and $\varepsilon > 0$,
eventually `Metric.hausdorffSemidist (F x₀) (F x) < ε` as $x \to x_0$. -/
def IsHausdorffLower [TopologicalSpace X] [PseudoMetricSpace E]
    (F : X → TopologicalSpace.NonemptyCompacts E) : Prop :=
  ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
    Metric.hausdorffSemidist (F x₀ : Set E) (F x : Set E) < ε

lemma isHausdorffLower_def [TopologicalSpace X] [PseudoMetricSpace E]
    (F : X → TopologicalSpace.NonemptyCompacts E) :
    IsHausdorffLower F = ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      Metric.hausdorffSemidist (F x₀ : Set E) (F x : Set E) < ε := rfl

@[simp, grind =] lemma isHausdorffLower_iff [TopologicalSpace X] [PseudoMetricSpace E]
    {F : X → TopologicalSpace.NonemptyCompacts E} :
    IsHausdorffLower F ↔ ∀ x₀ : X, ∀ ε > 0, ∀ᶠ x in 𝓝 x₀,
      Metric.hausdorffSemidist (F x₀ : Set E) (F x : Set E) < ε := Iff.rfl

lemma isHausdorffUpper_const [TopologicalSpace X] [PseudoMetricSpace E]
    (K : TopologicalSpace.NonemptyCompacts E) : IsHausdorffUpper (fun _ : X ↦ K) :=
  fun _ _ hε ↦ Eventually.of_forall fun _ ↦ by simpa using hε

lemma isHausdorffLower_const [TopologicalSpace X] [PseudoMetricSpace E]
    (K : TopologicalSpace.NonemptyCompacts E) : IsHausdorffLower (fun _ : X ↦ K) :=
  fun _ _ hε ↦ Eventually.of_forall fun _ ↦ by simpa using hε

/-- Image of a family of nonempty compact subsets of $\mathbb{C}$ under $z \mapsto a(x) z + b(x)$.
-/
noncomputable def nonemptyCompactsAffineImage (a b : X → ℂ)
    (F : X → TopologicalSpace.NonemptyCompacts ℂ) (x : X) :
    TopologicalSpace.NonemptyCompacts ℂ where
  carrier := (fun z : ℂ ↦ a x * z + b x) '' (F x : Set ℂ)
  isCompact' := (F x).isCompact.image ((continuous_const.mul continuous_id).add continuous_const)
  nonempty' := (F x).nonempty.image _

@[simp, grind =] lemma coe_nonemptyCompactsAffineImage (a b : X → ℂ)
    (F : X → TopologicalSpace.NonemptyCompacts ℂ) (x : X) :
    (nonemptyCompactsAffineImage a b F x : Set ℂ) =
      (fun z : ℂ ↦ a x * z + b x) '' (F x : Set ℂ) := rfl

private lemma eventually_dist_affine_le [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (K₀ : TopologicalSpace.NonemptyCompacts ℂ)
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 x₀, ∀ z : ℂ, ∀ w ∈ (K₀ : Set ℂ), dist z w < δ →
      dist (a x * z + b x) (a x₀ * w + b x₀) ≤ 3 * ε / 4 := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp K₀.isCompact.isBounded
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_pos : 0 < ‖a x₀‖ + 1 := by positivity
  refine ⟨ε / (4 * (‖a x₀‖ + 1)), by positivity, ?_⟩
  have hlim {f : X → ℂ} (hf : Continuous f) : Tendsto (fun x ↦ ‖f x - f x₀‖) (𝓝 x₀) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((hf.tendsto x₀).sub (tendsto_const_nhds (x := f x₀))).norm
  filter_upwards [ha.continuousAt.norm.eventually (gt_mem_nhds (by linarith : ‖a x₀‖ < ‖a x₀‖ + 1)),
    (hlim ha).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * R))),
    (hlim hb).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with
      x hx1 hx2 hx3 z w hw hzw
  have htri : dist (a x * z + b x) (a x₀ * w + b x₀) ≤
      ‖a x‖ * dist z w + ‖a x - a x₀‖ * ‖w‖ + ‖b x - b x₀‖ := by
    rw [dist_eq_norm, dist_eq_norm,
      show (a x * z + b x) - (a x₀ * w + b x₀) = a x * (z - w) + (a x - a x₀) * w + (b x - b x₀)
        by ring]
    calc ‖a x * (z - w) + (a x - a x₀) * w + (b x - b x₀)‖
        ≤ ‖a x * (z - w) + (a x - a x₀) * w‖ + ‖b x - b x₀‖ := norm_add_le _ _
      _ ≤ ‖a x * (z - w)‖ + ‖(a x - a x₀) * w‖ + ‖b x - b x₀‖ := by gcongr; exact norm_add_le _ _
      _ = ‖a x‖ * ‖z - w‖ + ‖a x - a x₀‖ * ‖w‖ + ‖b x - b x₀‖ := by rw [norm_mul, norm_mul]
  have ht1 : ‖a x‖ * dist z w ≤ ε / 4 :=
    (mul_le_mul hx1.le hzw.le dist_nonneg hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  have hwR : ‖w‖ ≤ R := (hR₀ w hw).trans (le_max_left R₀ 1)
  have ht2 : ‖a x - a x₀‖ * ‖w‖ ≤ ε / 4 :=
    (mul_le_mul hx2.le hwR (norm_nonneg w) (by positivity)).trans_eq (by field_simp [hR_pos.ne'])
  linarith

/-- Upper Hausdorff semicontinuity transfers under continuous affine families. -/
theorem IsHausdorffUpper.affineImage [TopologicalSpace X] {a b : X → ℂ}
    {F : X → TopologicalSpace.NonemptyCompacts ℂ} (hF : IsHausdorffUpper F)
    (ha : Continuous a) (hb : Continuous b) :
    IsHausdorffUpper (nonemptyCompactsAffineImage a b F) := fun x₀ ε hε ↦ by
  obtain ⟨δ, hδ, haff⟩ := eventually_dist_affine_le ha hb (F x₀) x₀ hε
  filter_upwards [haff, hF x₀ δ hδ] with x hxaff hxd
  simp only [coe_nonemptyCompactsAffineImage]
  refine lt_of_le_of_lt (Metric.hausdorffSemidist_le_of_mem_dist (r := 3 * ε / 4) (by linarith)
    fun _ ⟨z, hz, hz'⟩ ↦ ?_) (by linarith)
  obtain ⟨w, hw, hzw⟩ := Metric.exists_dist_lt_of_hausdorffSemidist_lt
    (F x).isCompact.isBounded (F x₀).nonempty hz hxd
  exact ⟨a x₀ * w + b x₀, ⟨w, hw, rfl⟩, hz' ▸ hxaff z w hw hzw⟩

/-- Lower Hausdorff semicontinuity transfers under continuous affine families. -/
theorem IsHausdorffLower.affineImage [TopologicalSpace X] {a b : X → ℂ}
    {F : X → TopologicalSpace.NonemptyCompacts ℂ} (hF : IsHausdorffLower F)
    (ha : Continuous a) (hb : Continuous b) :
    IsHausdorffLower (nonemptyCompactsAffineImage a b F) := fun x₀ ε hε ↦ by
  obtain ⟨δ, hδ, haff⟩ := eventually_dist_affine_le ha hb (F x₀) x₀ hε
  filter_upwards [haff, hF x₀ δ hδ] with x hxaff hxd
  simp only [coe_nonemptyCompactsAffineImage]
  refine lt_of_le_of_lt (Metric.hausdorffSemidist_le_of_mem_dist (r := 3 * ε / 4) (by linarith)
    fun _ ⟨w, hw, hw'⟩ ↦ ?_) (by linarith)
  obtain ⟨z, hz, hwz⟩ := Metric.exists_dist_lt_of_hausdorffSemidist_lt
    (F x₀).isCompact.isBounded (F x).nonempty hw hxd
  exact ⟨a x * z + b x, ⟨z, hz, rfl⟩,
    hw' ▸ by rw [dist_comm]; exact hxaff z w hw (by rwa [dist_comm])⟩

private lemma eventually_forall_mem_of_continuous_open [TopologicalSpace X] {Y : Type*}
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {P : X × Y → Prop}
    (hopen : IsOpen {p : X × Y | P p}) {x₀ : X} (hsub : ∀ y ∈ K, P (x₀, y)) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, P (x, y) := by
  obtain ⟨U, _, hU_open, _, hx₀U, hKV, hUV⟩ :=
    generalized_tube_lemma (s := {x₀}) isCompact_singleton hK hopen fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      obtain rfl : x = x₀ := hx; exact hsub y hy
  filter_upwards [hU_open.mem_nhds (hx₀U rfl)] with x hxU y hyK using hUV ⟨hxU, hKV hyK⟩

section CompactSemicontinuity
variable [TopologicalSpace X] [CompactSpace X]

/-- The family $x \mapsto K_x$ valued in `TopologicalSpace.NonemptyCompacts ℂ`. -/
noncomputable def fiberFilledJuliaNonemptyCompacts {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ}
    (hc : Continuous c) (τ : X → X) (x : X) : TopologicalSpace.NonemptyCompacts ℂ where
  carrier := fiberFilledJulia d c τ x
  isCompact' := isCompact_fiberFilledJulia hd hc τ x
  nonempty' := fiberFilledJulia_nonempty hd hc τ x

@[simp, grind =] lemma coe_fiberFilledJuliaNonemptyCompacts {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ}
    (hc : Continuous c) (τ : X → X) (x : X) :
    (fiberFilledJuliaNonemptyCompacts hd hc τ x : Set ℂ) = fiberFilledJulia d c τ x := rfl

/-- The family $x \mapsto J_x$ valued in `TopologicalSpace.NonemptyCompacts ℂ`. -/
noncomputable def fiberJuliaNonemptyCompacts {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ}
    (hc : Continuous c) (τ : X → X) (x : X) : TopologicalSpace.NonemptyCompacts ℂ where
  carrier := fiberJulia d c τ x
  isCompact' := isCompact_fiberJulia hd hc τ x
  nonempty' := fiberJulia_nonempty hd hc τ x

@[simp, grind =] lemma coe_fiberJuliaNonemptyCompacts {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ}
    (hc : Continuous c) (τ : X → X) (x : X) :
    (fiberJuliaNonemptyCompacts hd hc τ x : Set ℂ) = fiberJulia d c τ x := rfl

/-- Douady–Sester upper Hausdorff semicontinuity of $x \mapsto K_x$. -/
theorem isHausdorffUpper_fiberFilledJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c)
    {τ : X → X} (hτ : Continuous τ) :
    IsHausdorffUpper (fiberFilledJuliaNonemptyCompacts hd hc τ) := fun x₀ ε hε ↦ by
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_of_continuous hc
  have hS_comp : IsCompact (Metric.closedBall (0 : ℂ) (1 + M) ∩
      {z : ℂ | ε / 2 ≤ Metric.infDist z (fiberFilledJulia d c τ x₀)}) :=
    (isCompact_closedBall (0 : ℂ) (1 + M)).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
      inter_subset_left
  have hev := eventually_forall_mem_of_continuous_open hS_comp
    (isOpen_lt continuous_const (continuous_fiberGreen hd hc hτ)) (x₀ := x₀) fun z ⟨_, hzS⟩ ↦
      (fiberGreen_pos_iff hd hc τ).mpr fun hzK ↦ by
        linarith [Metric.infDist_zero_of_mem hzK,
          show ε / 2 ≤ Metric.infDist z (fiberFilledJulia d c τ x₀) from hzS]
  filter_upwards [hev] with x hx
  simp only [coe_fiberFilledJuliaNonemptyCompacts]
  refine lt_of_le_of_lt (Metric.hausdorffSemidist_le_of_forall_le (r := ε / 2) (by linarith)
    fun z hz ↦ by_contra fun hlt ↦ ?_) (by linarith)
  push Not at hlt
  linarith [hx z ⟨fiberFilledJulia_subset_closedBall hd hM0 hM x hz, hlt.le⟩,
    (fiberGreen_eq_zero_iff hd hc τ).mpr hz]

private lemma eventually_inter_fiberJulia_nonempty {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ}
    (hc : Continuous c) {τ : X → X} (hτ : Continuous τ) {x₀ : X} {w : ℂ}
    (hw : w ∈ fiberJulia d c τ x₀) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 x₀, (Metric.ball w r ∩ fiberJulia d c τ x).Nonempty := by
  borelize ℂ; let μ : Measure ℂ := Measure.addHaar
  have hwK₀ : w ∈ fiberFilledJulia d c τ x₀ :=
    frontier_subset_iff_isClosed.mpr (isCompact_fiberFilledJulia hd hc τ x₀).isClosed hw
  set ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  obtain ⟨w₁, hw₁_ball, hw₁_notK⟩ := Set.not_subset.mp fun hsub ↦
    hw.2 (mem_interior.mpr ⟨Metric.ball w ρ, hsub, isOpen_ball, mem_ball_self hρ⟩)
  have hw₁_pos : 0 < fiberGreen d c τ x₀ w₁ := (fiberGreen_pos_iff hd hc τ).mpr hw₁_notK
  have hcont (y : X) : Continuous (fiberGreen d c τ y) :=
    (continuous_fiberGreen hd hc hτ).comp (continuous_const.prodMk continuous_id)
  have hint (y : X) : IntegrableOn (fiberGreen d c τ y) (Metric.ball w ρ) μ :=
    ((hcont y).continuousOn.integrableOn_compact (isCompact_closedBall w ρ)).mono_set
      ball_subset_closedBall
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.inter (isOpen_lt (continuous_const (y := fiberGreen d c τ x₀ w₁ / 2)) (hcont x₀)))
    w₁ ⟨hw₁_ball, by dsimp; linarith⟩
  have hμρ : 0 < μ.real (Metric.ball w ρ) :=
    ENNReal.toReal_pos (measure_ball_pos μ w hρ).ne' measure_ball_lt_top.ne
  have hμs : 0 < μ.real (Metric.ball w₁ s) :=
    ENNReal.toReal_pos (measure_ball_pos μ w₁ hs_pos).ne' measure_ball_lt_top.ne
  set η : ℝ := ⨍ y in Metric.ball w ρ, fiberGreen d c τ x₀ y ∂μ
  have hη_pos : 0 < η := by
    have hs_in : Metric.ball w₁ s ⊆ Metric.ball w ρ := fun y hy ↦ (hs_sub hy).1
    have hlow : (fiberGreen d c τ x₀ w₁ / 2) * μ.real (Metric.ball w₁ s) ≤
        ∫ y in Metric.ball w₁ s, fiberGreen d c τ x₀ y ∂μ := by
      have hle := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        ((hint x₀).mono_set hs_in) measurableSet_ball fun y hy ↦ (hs_sub hy).2.le
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hle
    have hmono := setIntegral_mono_set (hint x₀)
      (Eventually.of_forall fun y ↦ fiberGreen_nonneg hd hc τ x₀ y) hs_in.eventuallySubset
    have hint_pos : 0 < ∫ y in Metric.ball w ρ, fiberGreen d c τ x₀ y ∂μ := by
      linarith [mul_pos (half_pos hw₁_pos) hμs]
    rw [show η = (μ.real (Metric.ball w ρ))⁻¹ * ∫ y in Metric.ball w ρ, fiberGreen d c τ x₀ y ∂μ
      by simp [η, setAverage_eq, smul_eq_mul]]; positivity
  set δ : ℝ := min (fiberGreen d c τ x₀ w₁ / 2) (η / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hw₁_pos) (by linarith)
  have hev := eventually_forall_mem_of_continuous_open (isCompact_closedBall w ρ)
    (P := fun p ↦ |fiberGreen d c τ p.1 p.2 - fiberGreen d c τ x₀ p.2| < δ)
    (isOpen_lt ((continuous_fiberGreen hd hc hτ).sub ((hcont x₀).comp continuous_snd)).abs
      continuous_const) (x₀ := x₀) fun _ _ ↦ by simpa only [sub_self, abs_zero] using hδ_pos
  filter_upwards [hev] with x hclose
  have hw₁_notKx : w₁ ∉ fiberFilledJulia d c τ x := (fiberGreen_pos_iff hd hc τ).mp <| by
    linarith [(abs_lt.mp (hclose w₁ (ball_subset_closedBall hw₁_ball))).1,
      show δ ≤ fiberGreen d c τ x₀ w₁ / 2 from min_le_left _ _]
  have hK_inter : (Metric.closedBall w ρ ∩ fiberFilledJulia d c τ x).Nonempty := by
    by_contra hemp
    have havg_eq := ((harmonicOnNhd_fiberGreen hd hc τ x).mono
      fun y hy hyK ↦ hemp ⟨y, hy, hyK⟩).setAverage_ball_eq (μ := μ) hρ
    have hconst_int : IntegrableOn (fun _ : ℂ ↦ δ) (Metric.ball w ρ) μ :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hle_int : ∫ y in Metric.ball w ρ, (fiberGreen d c τ x₀ y - δ) ∂μ ≤
        ∫ y in Metric.ball w ρ, fiberGreen d c τ x y ∂μ :=
      setIntegral_mono_on ((hint x₀).sub hconst_int) (hint x) measurableSet_ball fun y hy ↦ by
        linarith [(abs_lt.mp (hclose y (ball_subset_closedBall hy))).1]
    rw [integral_sub (hint x₀) hconst_int, setIntegral_const, smul_eq_mul] at hle_int
    have hlow_avg : η - δ ≤ ⨍ y in Metric.ball w ρ, fiberGreen d c τ x y ∂μ := by
      have hmul := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hμρ.le)
      have hsimp : (μ.real (Metric.ball w ρ))⁻¹ *
          ((∫ y in Metric.ball w ρ, fiberGreen d c τ x₀ y ∂μ) - μ.real (Metric.ball w ρ) * δ) =
          η - δ := by
        simp only [η, setAverage_eq, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hμρ.ne',
          one_mul]
      simpa only [setAverage_eq, smul_eq_mul, hsimp] using hmul
    linarith [(abs_lt.mp (hclose w (mem_closedBall_self hρ.le))).2,
      (fiberGreen_eq_zero_iff hd hc τ).mpr hwK₀, show δ ≤ η / 3 from min_le_right _ _]
  obtain ⟨w₂, hw₂_cb, hw₂_Kx⟩ := hK_inter
  by_contra hemp_J
  have hmem_int {y : ℂ} (hy : y ∈ Metric.ball w r) (hyK : y ∈ fiberFilledJulia d c τ x) :
      y ∈ interior (fiberFilledJulia d c τ x) :=
    by_contra fun hnot ↦ hemp_J ⟨y, hy, subset_closure hyK, hnot⟩
  rcases (convex_ball w r).isPreconnected (interior (fiberFilledJulia d c τ x))
      (fiberFilledJulia d c τ x)ᶜ isOpen_interior
      (isCompact_fiberFilledJulia hd hc τ x).isClosed.isOpen_compl
      (fun y hy ↦ by by_cases hyK : y ∈ fiberFilledJulia d c τ x
                     · exact Or.inl (hmem_int hy hyK)
                     · exact Or.inr hyK)
      ⟨w₂, closedBall_subset_ball hρr hw₂_cb, hmem_int (closedBall_subset_ball hρr hw₂_cb) hw₂_Kx⟩
      ⟨w₁, ball_subset_ball hρr.le hw₁_ball, hw₁_notKx⟩
    with ⟨_, _, hy1, hy2⟩
  exact hy2 (interior_subset hy1)

/-- Douady–Sester lower Hausdorff semicontinuity of $x \mapsto J_x$. -/
theorem isHausdorffLower_fiberJulia {d : ℕ} (hd : 2 ≤ d) {c : X → ℂ} (hc : Continuous c)
    {τ : X → X} (hτ : Continuous τ) : IsHausdorffLower (fiberJuliaNonemptyCompacts hd hc τ) :=
  fun x₀ ε hε ↦ by
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ :=
    (isCompact_fiberJulia hd hc τ x₀).elim_finite_subcover_image
      (c := fun w : ℂ ↦ Metric.ball w (ε / 3)) (fun _ _ ↦ isOpen_ball)
      fun w hw ↦ mem_biUnion hw (mem_ball_self (by positivity))
  filter_upwards [(Filter.eventually_all_finite ht_fin).mpr fun w hw ↦
    eventually_inter_fiberJulia_nonempty hd hc hτ (ht_sub hw) (r := ε / 3) (by positivity)]
    with x hx
  simp only [coe_fiberJuliaNonemptyCompacts]
  refine lt_of_le_of_lt (Metric.hausdorffSemidist_le_of_mem_dist (r := 2 * ε / 3) (by linarith)
    fun z hz ↦ ?_) (by linarith)
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht_cover hz)
  obtain ⟨y, hy_ball, hyJ⟩ := hx w hwt
  rw [mem_ball] at hzw hy_ball
  exact ⟨y, hyJ, by linarith [dist_triangle z w y, dist_comm w y]⟩

end CompactSemicontinuity
end HausdorffSemicontinuity

/-! ### Nontrivial Witnesses -/

section Witnesses

private noncomputable def closedBallNonemptyCompact (r : ℝ) (hr : 0 ≤ r) :
    TopologicalSpace.NonemptyCompacts ℂ where
  carrier := Metric.closedBall 0 r
  isCompact' := isCompact_closedBall 0 r
  nonempty' := nonempty_closedBall.mpr hr

private lemma one_le_hausdorffSemidist_closedBall_two_one :
    1 ≤ Metric.hausdorffSemidist (Metric.closedBall (0 : ℂ) 2) (Metric.closedBall (0 : ℂ) 1) :=
  ((Metric.le_infDist (nonempty_closedBall.mpr zero_le_one)).mpr fun y hy ↦ by
    rw [mem_closedBall, dist_zero_right] at hy; rw [dist_eq_norm]
    have htri := norm_sub_norm_le (2 : ℂ) y; norm_num at htri; linarith).trans
    (Metric.infDist_le_hausdorffSemidist isBounded_closedBall
      (by simp [mem_closedBall, dist_zero_right]))

private lemma not_eventually_ge_one_lt_half {f : ℝ → ℝ} (hf : ∀ x : ℝ, x ≠ 0 → 1 ≤ f x)
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), f x < 1 / 2) : False := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hlt := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  linarith [hf (δ / 2) (half_pos hδ).ne']

/-- Positive and negative witnesses on the nontrivial space $\mathbb{R}$ separating
`Dynamics.IsHausdorffUpper` and `Dynamics.IsHausdorffLower`. -/
theorem exists_isHausdorffUpper_and_isHausdorffLower_witnesses :
    (∃ F : ℝ → TopologicalSpace.NonemptyCompacts ℂ,
      IsHausdorffUpper F ∧ ¬ IsHausdorffLower F) ∧
    (∃ F : ℝ → TopologicalSpace.NonemptyCompacts ℂ,
      IsHausdorffLower F ∧ ¬ IsHausdorffUpper F) := by
  classical
  let K₁ := closedBallNonemptyCompact 1 zero_le_one
  let K₂ := closedBallNonemptyCompact 2 (by norm_num)
  have h012 : Metric.hausdorffSemidist (K₁ : Set ℂ) (K₂ : Set ℂ) = 0 :=
    (Metric.hausdorffSemidist_eq_zero_iff_subset_closure K₁.isCompact.isBounded
      K₂.nonempty).mpr ((closedBall_subset_closedBall (by norm_num)).trans subset_closure)
  let F_up : ℝ → TopologicalSpace.NonemptyCompacts ℂ := fun x ↦ if x = 0 then K₂ else K₁
  let F_lo : ℝ → TopologicalSpace.NonemptyCompacts ℂ := fun x ↦ if x = 0 then K₁ else K₂
  refine ⟨⟨F_up, fun x₀ ε hε ↦ ?_, fun hlo ↦ ?_⟩, ⟨F_lo, fun x₀ ε hε ↦ ?_, fun hup ↦ ?_⟩⟩
  · by_cases hx₀ : x₀ = 0
    · subst hx₀; exact Eventually.of_forall fun x ↦ by
        by_cases hx : x = 0 <;> simp [F_up, hx, h012, hε]
    · filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx; simp [F_up, hx, hx₀, hε]
  · exact not_eventually_ge_one_lt_half
      (fun x hx ↦ by simpa [F_up, hx, K₁, K₂, closedBallNonemptyCompact] using
        one_le_hausdorffSemidist_closedBall_two_one) (hlo 0 (1 / 2) (by norm_num))
  · by_cases hx₀ : x₀ = 0
    · subst hx₀; exact Eventually.of_forall fun x ↦ by
        by_cases hx : x = 0 <;> simp [F_lo, hx, h012, hε]
    · filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx; simp [F_lo, hx, hx₀, hε]
  · exact not_eventually_ge_one_lt_half
      (fun x hx ↦ by simpa [F_lo, hx, K₁, K₂, closedBallNonemptyCompact] using
        one_le_hausdorffSemidist_closedBall_two_one) (hup 0 (1 / 2) (by norm_num))

/-- Concrete witness over `(Bool, Bool.not)` for $P_x(z) = z^2$:
$K_{\mathrm{false}} = \overline{B}(0, 1)$, $J_{\mathrm{false}} = S^1$,
$0 \in K_{\mathrm{false}}$, $2 \notin K_{\mathrm{false}}$, and $G(\mathrm{false}, 2) = \log 2$. -/
theorem witness_fibered_quadratic_zero :
    fiberFilledJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false = Metric.closedBall 0 1 ∧
      fiberJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false = Metric.sphere 0 1 ∧
      (0 : ℂ) ∈ fiberFilledJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false ∧
      (2 : ℂ) ∉ fiberFilledJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false ∧
      fiberGreen 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false 2 = Real.log 2 := by
  have hiter (n : ℕ) (x : Bool) (z : ℂ) :
      monicFiberIter 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not n x z = z ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [monicFiberIter_succ, ih, monicFiberMap_apply, add_zero, ← pow_mul, ← pow_succ]
  have hK : fiberFilledJulia 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false = Metric.closedBall 0 1 := by
    ext z
    rw [mem_fiberFilledJulia_iff_forall_norm_le le_rfl le_rfl (fun _ ↦ by simp), add_zero,
      mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ by simpa using h 0, fun hz n ↦ by
      rw [hiter, norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz⟩
  have hG : fiberGreen 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not false 2 = Real.log 2 := by
    have happrox (n : ℕ) :
        fiberGreenApprox 2 (fun _ : Bool ↦ (0 : ℂ)) Bool.not n false 2 = Real.log 2 := by
      rw [fiberGreenApprox_def, hiter, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
        max_eq_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)), Real.log_pow, Nat.cast_pow,
        Nat.cast_ofNat]; field_simp
    have hlim := tendsto_fiberGreenApprox (X := Bool) (c := fun _ ↦ (0 : ℂ)) le_rfl
      continuous_const Bool.not false 2
    simp_rw [happrox] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact ⟨hK, by rw [fiberJulia_def, hK, frontier_closedBall (0 : ℂ) one_ne_zero],
    by rw [hK]; simp, by rw [hK, mem_closedBall, dist_zero_right]; norm_num, hG⟩

end Witnesses

end Dynamics
