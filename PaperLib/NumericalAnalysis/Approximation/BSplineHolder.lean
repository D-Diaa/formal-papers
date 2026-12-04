module

public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Stability
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Quasi-Interpolant Approximation of Hölder Functions and Saturation Lower Bounds

Develops de Boor–Fix quasi-interpolant uniform approximation on one-dimensional Hölder smoothness
classes `BSpline.HasHolderSmoothDerivOn` ($C^{r,\alpha}([a, b])$), local Taylor remainder bounds,
exact polynomial reproduction, uniform approximation rates on clamped uniform knots, sharp
degree-`1` quadratic $L^2$ saturation lower bounds, and positive/negative smoothness witnesses.

## Main declarations

* `BSpline.HasHolderSmoothDerivOn`, `BSpline.hasHolderSmoothDerivOn_def`,
  `BSpline.hasHolderSmoothDerivOn_iff`, `BSpline.HasHolderSmoothDerivOn.mono_const`,
  `BSpline.HasHolderSmoothDerivOn.congr`, `BSpline.hasHolderSmoothDerivOn_const`,
  `BSpline.HasHolderSmoothDerivOn.neg`, `BSpline.HasHolderSmoothDerivOn.const_mul`,
  `BSpline.HasHolderSmoothDerivOn.add`, `BSpline.HasHolderSmoothDerivOn.sub`,
  `BSpline.HasHolderSmoothDerivOn.of_contDiff_iteratedDeriv_const`,
  `BSpline.HasHolderSmoothDerivOn.of_contDiff`,
  `BSpline.hasHolderSmoothDerivOn_eval_of_natDegree_le`.
* `BSpline.taylorWithinPoly`, `BSpline.eval_taylorWithinPoly`,
  `BSpline.natDegree_taylorWithinPoly_le`,
  `BSpline.abs_sub_taylorWithinEval_le_of_hasHolderSmoothDerivOn`.
* `BSpline.quasiInterpCoeff`, `BSpline.quasiInterp`,
  `BSpline.quasiInterpCoeff_eval_eq_deBoorFixDual`, `BSpline.quasiInterpCoeff_clampedBasis`,
  `BSpline.quasiInterp_eval_eq`, `BSpline.abs_quasiInterpCoeff_le`.
* `BSpline.abs_sub_quasiInterp_le_of_step_le`, `BSpline.holderApproxConst`,
  `BSpline.holderApproxConst_pos`, `BSpline.abs_sub_quasiInterp_clampedUniformKnot_le`,
  `BSpline.exists_clampedSpline_approx_holder`.
* `BSpline.integral_sq_sub_affine_ge`, `BSpline.linear_spline_sq_l2_lower_bound_on`,
  `BSpline.linear_spline_sq_l2_lower_bound`,
  `BSpline.integral_shiftedLegendre_mul_clampedBasis_one`, `BSpline.integral_shiftedLegendre_sq`.
* `BSpline.hasHolderSmoothDerivOn_sq_zero_one`,
  `BSpline.hasHolderSmoothDerivOn_shiftedLegendre_zero_one`,
  `BSpline.not_hasHolderSmoothDerivOn_abs_sub_half`.
-/

@[expose] public section

open Polynomial Finset
open scoped Polynomial
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero integral_nonneg

namespace BSpline

section HolderClass

/-- One-dimensional Hölder smoothness class $C^{r,\alpha}([a, b])$ with seminorm bound `M`:
`a < b`, `0 < α ≤ 1`, `0 ≤ M`, `f` is `C^r` on `Set.Icc a b`, and its `r`-th within-interval
derivative satisfies `|f^{(r)}(s) - f^{(r)}(t)| ≤ M * |s - t| ^ α` on `Set.Icc a b`. -/
def HasHolderSmoothDerivOn (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) (α M : ℝ) : Prop :=
  a < b ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ ContDiffOn ℝ r f (Set.Icc a b) ∧
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t| ≤
        M * |s - t| ^ α

theorem hasHolderSmoothDerivOn_def (f : ℝ → ℝ) (a b : ℝ) (r : ℕ) (α M : ℝ) :
    HasHolderSmoothDerivOn f a b r α M =
      (a < b ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ ContDiffOn ℝ r f (Set.Icc a b) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
          |iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t| ≤
            M * |s - t| ^ α) := rfl

@[simp, grind =]
theorem hasHolderSmoothDerivOn_iff {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ} :
    HasHolderSmoothDerivOn f a b r α M ↔
      a < b ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ ContDiffOn ℝ r f (Set.Icc a b) ∧
        ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
          |iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t| ≤
            M * |s - t| ^ α := Iff.rfl

theorem HasHolderSmoothDerivOn.lt {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) : a < b := h.1

theorem HasHolderSmoothDerivOn.alpha_pos {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) : 0 < α := h.2.1

theorem HasHolderSmoothDerivOn.alpha_le_one {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) : α ≤ 1 := h.2.2.1

theorem HasHolderSmoothDerivOn.nonneg {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) : 0 ≤ M := h.2.2.2.1

theorem HasHolderSmoothDerivOn.contDiffOn {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) : ContDiffOn ℝ r f (Set.Icc a b) := h.2.2.2.2.1

theorem HasHolderSmoothDerivOn.continuousOn {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) : ContinuousOn f (Set.Icc a b) :=
  h.contDiffOn.continuousOn

theorem HasHolderSmoothDerivOn.bound {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) {s t : ℝ} (hs : s ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) :
    |iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t| ≤
      M * |s - t| ^ α :=
  h.2.2.2.2.2 s hs t ht

/-- Monotonicity of `HasHolderSmoothDerivOn` in the Hölder seminorm constant `M`. -/
theorem HasHolderSmoothDerivOn.mono_const {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M M' : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) (hMM' : M ≤ M') :
    HasHolderSmoothDerivOn f a b r α M' :=
  ⟨h.lt, h.alpha_pos, h.alpha_le_one, h.nonneg.trans hMM', h.contDiffOn, fun _ hs _ ht ↦
    (h.bound hs ht).trans (mul_le_mul_of_nonneg_right hMM' (Real.rpow_nonneg (abs_nonneg _) α))⟩

/-- Congruence of `HasHolderSmoothDerivOn` under `Set.EqOn` on `Set.Icc a b`. -/
theorem HasHolderSmoothDerivOn.congr {f g : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) (hfg : Set.EqOn f g (Set.Icc a b)) :
    HasHolderSmoothDerivOn g a b r α M :=
  ⟨h.lt, h.alpha_pos, h.alpha_le_one, h.nonneg, h.contDiffOn.congr hfg.symm, fun s hs t ht ↦ by
    rw [← iteratedDerivWithin_congr hfg hs, ← iteratedDerivWithin_congr hfg ht]
    exact h.bound hs ht⟩

/-- Constant functions belong to `HasHolderSmoothDerivOn` for every `r, α` and `M ≥ 0`. -/
theorem hasHolderSmoothDerivOn_const (c : ℝ) {a b : ℝ} (hab : a < b) (r : ℕ) {α M : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) :
    HasHolderSmoothDerivOn (fun _ ↦ c) a b r α M :=
  ⟨hab, hα0, hα1, hM, contDiffOn_const, fun _ _ _ _ ↦ by
    rw [iteratedDerivWithin_const, iteratedDerivWithin_const, sub_self, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) α)⟩

/-- Closure of `HasHolderSmoothDerivOn` under negation. -/
theorem HasHolderSmoothDerivOn.neg {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) :
    HasHolderSmoothDerivOn (fun x ↦ -f x) a b r α M :=
  ⟨h.lt, h.alpha_pos, h.alpha_le_one, h.nonneg, h.contDiffOn.neg, fun s hs t ht ↦ by
    rw [iteratedDerivWithin_fun_neg, iteratedDerivWithin_fun_neg,
      show -iteratedDerivWithin r f (Set.Icc a b) s - -iteratedDerivWithin r f (Set.Icc a b) t =
        -(iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t) by
        ring,
      abs_neg]
    exact h.bound hs ht⟩

/-- Closure of `HasHolderSmoothDerivOn` under scalar multiplication. -/
theorem HasHolderSmoothDerivOn.const_mul {f : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M : ℝ}
    (h : HasHolderSmoothDerivOn f a b r α M) (c : ℝ) :
    HasHolderSmoothDerivOn (fun x ↦ c * f x) a b r α (|c| * M) :=
  ⟨h.lt, h.alpha_pos, h.alpha_le_one, mul_nonneg (abs_nonneg c) h.nonneg,
    contDiffOn_const.mul h.contDiffOn, fun s hs t ht ↦ by
      rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, ← mul_sub,
        abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.bound hs ht) (abs_nonneg c)⟩

/-- Closure of `HasHolderSmoothDerivOn` under pointwise addition. -/
theorem HasHolderSmoothDerivOn.add {f g : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M₁ M₂ : ℝ}
    (hf : HasHolderSmoothDerivOn f a b r α M₁) (hg : HasHolderSmoothDerivOn g a b r α M₂) :
    HasHolderSmoothDerivOn (fun x ↦ f x + g x) a b r α (M₁ + M₂) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hf.lt
  refine ⟨hf.lt, hf.alpha_pos, hf.alpha_le_one, add_nonneg hf.nonneg hg.nonneg,
    hf.contDiffOn.add hg.contDiffOn, fun s hs t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_add hs hu (hf.contDiffOn s hs) (hg.contDiffOn s hs),
    iteratedDerivWithin_fun_add ht hu (hf.contDiffOn t ht) (hg.contDiffOn t ht),
    show iteratedDerivWithin r f (Set.Icc a b) s + iteratedDerivWithin r g (Set.Icc a b) s -
        (iteratedDerivWithin r f (Set.Icc a b) t + iteratedDerivWithin r g (Set.Icc a b) t) =
      (iteratedDerivWithin r f (Set.Icc a b) s - iteratedDerivWithin r f (Set.Icc a b) t) +
        (iteratedDerivWithin r g (Set.Icc a b) s - iteratedDerivWithin r g (Set.Icc a b) t) by ring,
    add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound hs ht) (hg.bound hs ht))

/-- Closure of `HasHolderSmoothDerivOn` under pointwise subtraction. -/
theorem HasHolderSmoothDerivOn.sub {f g : ℝ → ℝ} {a b : ℝ} {r : ℕ} {α M₁ M₂ : ℝ}
    (hf : HasHolderSmoothDerivOn f a b r α M₁) (hg : HasHolderSmoothDerivOn g a b r α M₂) :
    HasHolderSmoothDerivOn (fun x ↦ f x - g x) a b r α (M₁ + M₂) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Any `C^r` function on `ℝ` whose `r`-th derivative is constant on `Set.Icc a b` belongs to
`HasHolderSmoothDerivOn f a b r α M` for every `0 < α ≤ 1` and `M ≥ 0` (including `M = 0`). -/
theorem HasHolderSmoothDerivOn.of_contDiff_iteratedDeriv_const {f : ℝ → ℝ} {a b c : ℝ} {r : ℕ}
    (hab : a < b) (hf : ContDiff ℝ r f) (hc : ∀ x ∈ Set.Icc a b, iteratedDeriv r f x = c)
    {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) :
    HasHolderSmoothDerivOn f a b r α M := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hab, hα0, hα1, hM, hf.contDiffOn, fun s hs t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hs,
    iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt ht, hc s hs, hc t ht, sub_self, abs_zero]
  exact mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) α)

/-- Any `C^{r+1}` function on `ℝ` with `|iteratedDeriv (r + 1) f x| ≤ L` on `Set.Icc a b` belongs
to `HasHolderSmoothDerivOn f a b r α (L * (b - a) ^ (1 - α))` for every `0 < α ≤ 1`. -/
theorem HasHolderSmoothDerivOn.of_contDiff {f : ℝ → ℝ} {a b : ℝ} {r : ℕ}
    (hab : a < b) (hf : ContDiff ℝ (r + 1 : ℕ) f) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc a b, |iteratedDeriv (r + 1) f x| ≤ L) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasHolderSmoothDerivOn f a b r α (L * (b - a) ^ (1 - α)) := by
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  refine ⟨hab, hα0, hα1, mul_nonneg hL0 (Real.rpow_nonneg hba _),
    (hf.of_le (mod_cast Nat.le_succ r)).contDiffOn, fun s hs t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (mod_cast Nat.le_succ r)).contDiffAt hs,
    iteratedDerivWithin_eq_iteratedDeriv hu (hf.of_le (mod_cast Nat.le_succ r)).contDiffAt ht]
  have hlip : |iteratedDeriv r f s - iteratedDeriv r f t| ≤ L * |s - t| := by
    have hd : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv r f) x := fun x _ ↦
      hf.differentiable_iteratedDeriv r (Nat.cast_lt.mpr r.lt_succ_self) x
    have hbound : ∀ x ∈ Set.Icc a b, ‖deriv (iteratedDeriv r f) x‖ ≤ L := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact hL x hx
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hd hbound (convex_Icc a b) ht hs
  rcases eq_or_lt_of_le (abs_nonneg (s - t)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
    exact hlip.trans (by rw [← h0, mul_zero])
  · have hst_le : |s - t| ≤ b - a := by
      rw [abs_sub_le_iff]; exact ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    have hrpow : |s - t| = |s - t| ^ (1 - α) * |s - t| ^ α := by
      rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    rw [hrpow, ← mul_assoc] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hst_le (sub_nonneg.mpr hα1)) hL0)
      (Real.rpow_nonneg hpos.le α))

/-- Every polynomial `q : ℝ[X]` of degree `q.natDegree ≤ r` satisfies
`HasHolderSmoothDerivOn (fun x ↦ q.eval x) a b r α M` for every `0 < α ≤ 1` and `M ≥ 0`. -/
theorem hasHolderSmoothDerivOn_eval_of_natDegree_le {q : ℝ[X]} {r : ℕ} (hq : q.natDegree ≤ r)
    {a b : ℝ} (hab : a < b) {α M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M) :
    HasHolderSmoothDerivOn (fun x ↦ q.eval x) a b r α M := by
  have hcd : ContDiff ℝ r (fun x ↦ q.eval x) := by simpa using q.contDiff_aeval (𝕜 := ℝ) r
  have hconst : ∀ x ∈ Set.Icc a b,
      iteratedDeriv r (fun y ↦ q.eval y) x = (r.factorial : ℝ) * q.coeff r := fun x _ ↦ by
    rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv]
    have hdeg : (hasseDeriv r q).natDegree = 0 := by
      have := natDegree_hasseDeriv_le q r; omega
    rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, hasseDeriv_coeff, Nat.zero_add, Nat.choose_self,
      Nat.cast_one, one_mul]
  exact HasHolderSmoothDerivOn.of_contDiff_iteratedDeriv_const hab hcd hconst hα0 hα1 hM

end HolderClass

section TaylorHolder

/-- Degree-`≤ r` Taylor polynomial of `f` within `s` centered at `x₀` as an element of `ℝ[X]`. -/
noncomputable def taylorWithinPoly (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) : ℝ[X] :=
  ∑ j ∈ range (r + 1),
    C ((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f s x₀) * (X - C x₀) ^ j

theorem taylorWithinPoly_def (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    taylorWithinPoly f r s x₀ =
      ∑ j ∈ range (r + 1),
        C ((j.factorial : ℝ)⁻¹ * iteratedDerivWithin j f s x₀) * (X - C x₀) ^ j := rfl

/-- Evaluating `taylorWithinPoly f r s x₀` at `x` coincides with Mathlib's `taylorWithinEval`. -/
@[simp, grind =]
theorem eval_taylorWithinPoly (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ x : ℝ) :
    (taylorWithinPoly f r s x₀).eval x = taylorWithinEval f r s x₀ x := by
  rw [taylorWithinPoly_def, taylor_within_apply, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, smul_eq_mul]
  ring

/-- Degree bound `(taylorWithinPoly f r s x₀).natDegree ≤ r`. -/
theorem natDegree_taylorWithinPoly_le (f : ℝ → ℝ) (r : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    (taylorWithinPoly f r s x₀).natDegree ≤ r := by
  rw [taylorWithinPoly_def]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hjle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_pow_le.trans (by simp only [natDegree_X_sub_C, mul_one]; exact hjle)))

private lemma iteratedDerivWithin_subset_Icc {f : ℝ → ℝ} {a b u v : ℝ} {m : ℕ}
    (huv : u < v) (hab : a < b) (hsub : Set.Icc u v ⊆ Set.Icc a b)
    (hf : ContDiffOn ℝ m f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc u v) :
    iteratedDerivWithin m f (Set.Icc u v) x = iteratedDerivWithin m f (Set.Icc a b) x := by
  rw [iteratedDerivWithin_eq_equiv_comp, iteratedDerivWithin_eq_equiv_comp, Function.comp_apply,
    Function.comp_apply,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc huv) (uniqueDiffOn_Icc hab) hf hx]

private lemma taylorWithinEval_subset_Icc {f : ℝ → ℝ} {a b u v x₀ x : ℝ} {m : ℕ}
    (huv : u < v) (hab : a < b) (hsub : Set.Icc u v ⊆ Set.Icc a b)
    (hf : ContDiffOn ℝ m f (Set.Icc a b)) (hx₀ : x₀ ∈ Set.Icc u v) :
    taylorWithinEval f m (Set.Icc u v) x₀ x = taylorWithinEval f m (Set.Icc a b) x₀ x := by
  simp only [taylor_within_apply]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [iteratedDerivWithin_subset_Icc huv hab hsub (hf.of_le (mod_cast hjle)) hx₀]

/-- **Local Taylor remainder bound on $C^{r,\alpha}([a, b])$**: if
`HasHolderSmoothDerivOn f a b r α M`, then for every expansion point `x₀ ∈ Set.Icc a b` and
evaluation point `t ∈ Set.Icc a b`,
`|f t - taylorWithinEval f r (Set.Icc a b) x₀ t| ≤ (M / r.factorial) * |t - x₀| ^ (r + α)`. -/
theorem abs_sub_taylorWithinEval_le_of_hasHolderSmoothDerivOn {f : ℝ → ℝ} {a b : ℝ} {r : ℕ}
    {α M : ℝ} (hf : HasHolderSmoothDerivOn f a b r α M) {x₀ t : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |f t - taylorWithinEval f r (Set.Icc a b) x₀ t| ≤
      (M / (r.factorial : ℝ)) * |t - x₀| ^ ((r : ℝ) + α) := by
  rcases eq_or_ne x₀ t with rfl | hne
  · rw [taylorWithinEval_self, sub_self, abs_zero, sub_self, abs_zero,
      Real.zero_rpow (by linarith [hf.alpha_pos] : (r : ℝ) + α ≠ 0), mul_zero]
  · cases r with
    | zero =>
      rw [taylor_within_zero_eval, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
        zero_add]
      have h0 := hf.bound ht hx₀
      simpa only [iteratedDerivWithin_zero] using h0
    | succ m =>
      have huv : min x₀ t < max x₀ t := min_lt_max.mpr hne
      have hsub : Set.uIcc x₀ t ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ ht
      have hf_u : ContDiffOn ℝ (m + 1 : ℕ) f (Set.uIcc x₀ t) := hf.contDiffOn.mono hsub
      have hu : UniqueDiffOn ℝ (Set.uIcc x₀ t) := uniqueDiffOn_uIcc hne
      have hd : DifferentiableOn ℝ (iteratedDerivWithin m f (Set.uIcc x₀ t)) (Set.uIcc x₀ t) :=
        hf_u.differentiableOn_iteratedDerivWithin (mod_cast m.lt_succ_self) hu
      obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange hne hf_u.of_succ
        (hd.mono Set.Ioo_subset_Icc_self)
      have hξ_u : ξ ∈ Set.uIcc x₀ t := Set.Ioo_subset_Icc_self hξ
      have hξ_ab : ξ ∈ Set.Icc a b := hsub hξ_u
      have htay_eq : taylorWithinEval f m (Set.uIcc x₀ t) x₀ t =
          taylorWithinEval f m (Set.Icc a b) x₀ t :=
        taylorWithinEval_subset_Icc huv hf.lt hsub hf.contDiffOn.of_succ Set.left_mem_uIcc
      have hder_eq : iteratedDerivWithin (m + 1) f (Set.uIcc x₀ t) ξ =
          iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ :=
        iteratedDerivWithin_subset_Icc huv hf.lt hsub hf.contDiffOn hξ_u
      rw [htay_eq, hder_eq] at hlag
      have hdiff : f t - taylorWithinEval f (m + 1) (Set.Icc a b) x₀ t =
          (iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ -
            iteratedDerivWithin (m + 1) f (Set.Icc a b) x₀) *
            (t - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [taylorWithinEval_succ, smul_eq_mul, sub_add_eq_sub_sub, hlag, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
          show (m : ℝ) + 1 ≠ 0 by positivity]
      have hξ_dist : |ξ - x₀| ≤ |t - x₀| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Set.uIoo_of_lt hlt] at hξ
          rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]
          linarith [hξ.2]
        · rw [Set.uIoo_of_gt hgt] at hξ
          rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hgt)]
          linarith [hξ.1]
      have hpos : 0 < |t - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      have hholder : |iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ -
          iteratedDerivWithin (m + 1) f (Set.Icc a b) x₀| ≤ M * |t - x₀| ^ α :=
        (hf.bound hξ_ab hx₀).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hξ_dist hf.alpha_pos.le)
            hf.nonneg)
      rw [hdiff, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      calc
        |iteratedDerivWithin (m + 1) f (Set.Icc a b) ξ -
            iteratedDerivWithin (m + 1) f (Set.Icc a b) x₀| *
            |t - x₀| ^ (m + 1) / ((m + 1).factorial : ℝ)
          ≤ (M * |t - x₀| ^ α) * |t - x₀| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              gcongr
        _ = (M / ((m + 1).factorial : ℝ)) * (|t - x₀| ^ ((m + 1 : ℕ) : ℝ) * |t - x₀| ^ α) := by
              rw [Real.rpow_natCast]; ring
        _ = (M / ((m + 1).factorial : ℝ)) * |t - x₀| ^ (((m + 1 : ℕ) : ℝ) + α) := by
              rw [← Real.rpow_add hpos]

end TaylorHolder

section QuasiInterpolant
open intervalIntegral

private lemma knot_free_of_monotone {k : ℕ → ℝ} (hk : Monotone k) (q : ℕ) :
    ∀ j, k j ≤ k q ∨ k (q + 1) ≤ k j := fun j ↦ (le_or_gt j q).imp (hk ·) (hk ·)

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_mono_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Set.Ioo a b, f x ≤ g x) : ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  simp only [integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_mono_on (hf.1.mono_set Set.Ioo_subset_Ioc_self)
    (hg.1.mono_set Set.Ioo_subset_Ioc_self) measurableSet_Ioo h

private noncomputable def dualKernelPolyAux (k : ℕ → ℝ) (p i : ℕ) (a b x : ℝ) : ℝ :=
  ∑ ν ∈ range (p + 1), ((-1 : ℝ) ^ (p - ν) / (p.factorial : ℝ)) *
    ((derivative^[p - ν] (marsdenPoly k p i)).eval ((a + b) / 2)) *
    ((b - a) ^ (ν + 1))⁻¹ * (rieszKernel p ν).eval ((x - a) / (b - a))

private lemma continuous_dualKernelPolyAux (k : ℕ → ℝ) (p i : ℕ) (a b : ℝ) :
    Continuous (dualKernelPolyAux k p i a b) :=
  continuous_finsetSum _ fun _ _ ↦ by fun_prop

private lemma dualKernel_eq_ite_polyAux (k : ℕ → ℝ) (p i : ℕ) (a b x : ℝ) :
    dualKernel k p i a b x = if a ≤ x ∧ x < b then dualKernelPolyAux k p i a b x else 0 :=
  dualKernel_def k p i a b x

private lemma intervalIntegrable_mul_dualKernel {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (k : ℕ → ℝ) (p i : ℕ) :
    IntervalIntegrable (fun x ↦ f x * dualKernel k p i a b x) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hcont : ContinuousOn (fun x ↦ f x * dualKernelPolyAux k p i a b x) (Set.Icc a b) :=
      hf.mul (continuous_dualKernelPolyAux k p i a b).continuousOn
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
        (hcont.intervalIntegrable_of_Icc hab)).congr_fun
        (fun x hx ↦ by rw [dualKernel_eq_ite_polyAux, ite_eq_left ⟨hx.1.le, hx.2⟩])
        measurableSet_Ioo

private lemma longestSpan_Icc_subset {k : ℕ → ℝ} (hk : Monotone k) {p n i : ℕ}
    (hi : i ≤ n) (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1)) :
    Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1)) ⊆
      Set.Icc (k p) (k (n + 1)) := by
  set q := longestSpan k p i
  have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i)
  have hlo : k p ≤ k q := by
    rcases le_or_gt q p with h | h
    · rw [hleft q h]
    · exact hk h.le
  have hhi : k (q + 1) ≤ k (n + 1) := by
    rcases le_or_gt (q + 1) (n + 1) with h | h
    · exact hk h
    · rw [hright (q + 1) h.le (by omega)]
  exact Set.Icc_subset_Icc hlo hhi

/-- **de Boor–Fix quasi-interpolant coefficient** `λ_i(f)` of `f : ℝ → ℝ` on knot sequence `k` at
degree `p` and basis index `i`, integrating `f` against `BSpline.dualKernel` on the longest active
span of `B_{i,p}`. -/
noncomputable def quasiInterpCoeff (k : ℕ → ℝ) (p i : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in k (longestSpan k p i)..k (longestSpan k p i + 1),
    f x * dualKernel k p i (k (longestSpan k p i)) (k (longestSpan k p i + 1)) x

theorem quasiInterpCoeff_def (k : ℕ → ℝ) (p i : ℕ) (f : ℝ → ℝ) :
    quasiInterpCoeff k p i f =
      ∫ x in k (longestSpan k p i)..k (longestSpan k p i + 1),
        f x * dualKernel k p i (k (longestSpan k p i)) (k (longestSpan k p i + 1)) x := rfl

@[simp, grind =]
theorem quasiInterpCoeff_zero (k : ℕ → ℝ) (p i : ℕ) :
    quasiInterpCoeff k p i (fun _ ↦ 0) = 0 := by
  simp [quasiInterpCoeff_def]

theorem quasiInterpCoeff_smul (k : ℕ → ℝ) (p i : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    quasiInterpCoeff k p i (fun x ↦ c * f x) = c * quasiInterpCoeff k p i f := by
  rw [quasiInterpCoeff_def, quasiInterpCoeff_def,
    show (fun x ↦ c * f x *
        dualKernel k p i (k (longestSpan k p i)) (k (longestSpan k p i + 1)) x) =
      fun x ↦ c * (f x *
        dualKernel k p i (k (longestSpan k p i)) (k (longestSpan k p i + 1)) x) by
      ext x; ring,
    integral_const_mul]

theorem quasiInterpCoeff_neg (k : ℕ → ℝ) (p i : ℕ) (f : ℝ → ℝ) :
    quasiInterpCoeff k p i (fun x ↦ -f x) = -quasiInterpCoeff k p i f := by
  simpa using quasiInterpCoeff_smul k p i (-1) f

theorem quasiInterpCoeff_add {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1))))
    (hg : ContinuousOn g (Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1)))) :
    quasiInterpCoeff k p i (fun x ↦ f x + g x) =
      quasiInterpCoeff k p i f + quasiInterpCoeff k p i g := by
  set q := longestSpan k p i
  have hle : k q ≤ k (q + 1) := hk (Nat.le_succ q)
  rw [quasiInterpCoeff_def, quasiInterpCoeff_def, quasiInterpCoeff_def,
    show (fun x ↦ (f x + g x) * dualKernel k p i (k q) (k (q + 1)) x) =
      fun x ↦ f x * dualKernel k p i (k q) (k (q + 1)) x +
        g x * dualKernel k p i (k q) (k (q + 1)) x by ext x; ring,
    integral_add (intervalIntegrable_mul_dualKernel hle hf k p i)
      (intervalIntegrable_mul_dualKernel hle hg k p i)]

theorem quasiInterpCoeff_sub {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1))))
    (hg : ContinuousOn g (Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1)))) :
    quasiInterpCoeff k p i (fun x ↦ f x - g x) =
      quasiInterpCoeff k p i f - quasiInterpCoeff k p i g := by
  have hg' : ContinuousOn (fun x ↦ -g x)
      (Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1))) := hg.neg
  simpa only [sub_eq_add_neg, quasiInterpCoeff_neg] using quasiInterpCoeff_add hk p i hf hg'

/-- **de Boor–Fix quasi-interpolant** `(Q_{k,p,n} f)(x) = ∑_{i=0}^n λ_i(f) B̃_{i,p,n}(x)`. -/
noncomputable def quasiInterp (k : ℕ → ℝ) (p n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), quasiInterpCoeff k p i.val f * clampedBasis k p n i.val x

theorem quasiInterp_def (k : ℕ → ℝ) (p n : ℕ) (f : ℝ → ℝ) :
    quasiInterp k p n f =
      fun x ↦ ∑ i : Fin (n + 1), quasiInterpCoeff k p i.val f * clampedBasis k p n i.val x := rfl

@[grind =]
theorem quasiInterp_apply (k : ℕ → ℝ) (p n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    quasiInterp k p n f x =
      ∑ i : Fin (n + 1), quasiInterpCoeff k p i.val f * clampedBasis k p n i.val x := rfl

@[simp, grind =]
theorem quasiInterp_zero (k : ℕ → ℝ) (p n : ℕ) (x : ℝ) :
    quasiInterp k p n (fun _ ↦ 0) x = 0 := by
  simp [quasiInterp_apply]

theorem quasiInterp_smul (k : ℕ → ℝ) (p n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    quasiInterp k p n (fun t ↦ c * f t) x = c * quasiInterp k p n f x := by
  simp only [quasiInterp_apply, quasiInterpCoeff_smul, mul_assoc, mul_sum]

theorem quasiInterp_neg (k : ℕ → ℝ) (p n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    quasiInterp k p n (fun t ↦ -f t) x = -quasiInterp k p n f x := by
  simpa using quasiInterp_smul k p n (-1) f x

theorem quasiInterp_add {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (k p) (k (n + 1))))
    (hg : ContinuousOn g (Set.Icc (k p) (k (n + 1)))) (x : ℝ) :
    quasiInterp k p n (fun t ↦ f t + g t) x = quasiInterp k p n f x + quasiInterp k p n g x := by
  simp only [quasiInterp_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsub := longestSpan_Icc_subset hk (Nat.lt_succ_iff.mp i.isLt) hleft hright
  rw [quasiInterpCoeff_add hk p i.val (hf.mono hsub) (hg.mono hsub), add_mul]

theorem quasiInterp_sub {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (k p) (k (n + 1))))
    (hg : ContinuousOn g (Set.Icc (k p) (k (n + 1)))) (x : ℝ) :
    quasiInterp k p n (fun t ↦ f t - g t) x = quasiInterp k p n f x - quasiInterp k p n g x := by
  have hg' : ContinuousOn (fun t ↦ -g t) (Set.Icc (k p) (k (n + 1))) := hg.neg
  simpa only [sub_eq_add_neg, quasiInterp_neg] using
    quasiInterp_add hk hleft hright hf hg' x

/-- On any nondegenerate longest span, `quasiInterpCoeff` reproduces `deBoorFixDual` on polynomials
of degree `≤ p`. -/
theorem quasiInterpCoeff_eval_eq_deBoorFixDual {k : ℕ → ℝ} {p i : ℕ}
    (hi_pos : k (longestSpan k p i) < k (longestSpan k p i + 1)) {g : ℝ[X]}
    (hg : g.natDegree ≤ p) :
    quasiInterpCoeff k p i (fun x ↦ g.eval x) =
      deBoorFixDual k p i ((k (longestSpan k p i) + k (longestSpan k p i + 1)) / 2) g :=
  integral_eval_mul_dualKernel k hi_pos hg

/-- Biorthogonality of `quasiInterpCoeff` on clamped B-splines with nondegenerate support. -/
theorem quasiInterpCoeff_clampedBasis {k : ℕ → ℝ} (hk : Monotone k) {p n i m : ℕ}
    (hi : i ≤ n) (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    (hi_pos : k i < k (i + p + 1)) :
    quasiInterpCoeff k p i (clampedBasis k p n m) = if i = m then 1 else 0 := by
  set q := longestSpan k p i
  have hq : k q < k (q + 1) := by
    have := lt_of_lt_of_le (sub_pos.mpr hi_pos) (knot_span_le_mul_longestSpan k p i)
    nlinarith [show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity]
  have hpq : p ≤ q := by
    by_contra hlt; push Not at hlt; linarith [hleft q (by omega), hleft (q + 1) (by omega)]
  have hq_hi : k (q + 1) ≤ k (n + 1) :=
    (longestSpan_Icc_subset hk hi hleft hright ⟨hq.le, le_rfl⟩).2
  rw [quasiInterpCoeff_def,
    intervalIntegral_congr_Ioo hq.le
      (g := fun x ↦ basis k p m x * dualKernel k p i (k q) (k (q + 1)) x)
      fun x hx ↦ by rw [clampedBasis_eq_basis_of_lt k p n m (hx.2.trans_le hq_hi)]]
  exact integral_basis_mul_dualKernel hk hpq hq (mem_activeSpanIndices_longestSpan k p i) m

private lemma eval_deBoorFixDual_indep_tau {k : ℕ → ℝ} (hk : Monotone k) {p q : ℕ}
    (hpq : p ≤ q) (hq : k q < k (q + 1)) {i : ℕ} (hi : i ∈ activeSpanIndices p q)
    (τ₁ τ₂ : ℝ) {g : ℝ[X]} (hg : g.natDegree ≤ p) :
    deBoorFixDual k p i τ₁ g = deBoorFixDual k p i τ₂ g := by
  have h1 := sum_deBoorFixDual_mul_basisPoly hk hpq hq τ₁ hg
  have h2 := congrArg (deBoorFixDual k p i τ₂) h1
  rw [deBoorFixDual_sum] at h2
  have hterm : ∀ j ∈ activeSpanIndices p q,
      deBoorFixDual k p i τ₂ (C (deBoorFixDual k p j τ₁ g) * basisPoly k (k q) (k (q + 1)) p j) =
        deBoorFixDual k p j τ₁ g * (if i = j then 1 else 0) := fun j _ ↦ by
    rw [← smul_eq_C_mul, deBoorFixDual_smul, deBoorFixDual_basisPoly hk hpq hq τ₂ hi j]
  rw [sum_congr rfl hterm, sum_eq_single i (fun j _ hj ↦ by rw [ite_eq_right hj.symm, mul_zero])
    (fun hni ↦ absurd hi hni), ite_eq_left rfl, mul_one] at h2
  exact h2

private lemma basis_eq_eval_basisPoly_Ico {k : ℕ → ℝ} (hk : Monotone k) {q : ℕ}
    (p i : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (k q) (k (q + 1))) :
    basis k p i x = (basisPoly k (k q) (k (q + 1)) p i).eval x := by
  induction p generalizing i with
  | zero =>
    rw [basis_zero_apply, basisPoly_zero]
    have h1 : k i ≤ x ↔ k i ≤ k q :=
      ⟨fun h ↦ (knot_free_of_monotone hk q i).resolve_right (by linarith [hx.2]),
        fun h ↦ h.trans hx.1⟩
    have h2 : x < k (i + 1) ↔ k (q + 1) ≤ k (i + 1) :=
      ⟨fun h ↦ (knot_free_of_monotone hk q (i + 1)).resolve_left (by linarith [hx.1]),
        fun h ↦ hx.2.trans_le h⟩
    by_cases hc : k i ≤ k q ∧ k (q + 1) ≤ k (i + 1)
    · rw [ite_eq_left ⟨h1.mpr hc.1, h2.mpr hc.2⟩, ite_eq_left hc, eval_one]
    · rw [ite_eq_right fun h ↦ hc ⟨h1.mp h.1, h2.mp h.2⟩, ite_eq_right hc, eval_zero]
  | succ p ih =>
    rw [basis_succ_apply, basisPoly_succ, eval_add]
    congr 1
    · split_ifs
      · simp
      · simp only [eval_mul, eval_C, eval_sub, eval_X, ih i]; ring
    · split_ifs
      · simp
      · simp only [eval_mul, eval_C, eval_sub, eval_X, ih (i + 1)]; ring

private lemma iterate_derivative_C_sub_X_pow (c : ℝ) (m p : ℕ) :
    derivative^[m] ((C c - X) ^ p) =
      C ((-1 : ℝ) ^ m * (p.descFactorial m : ℝ)) * (C c - X) ^ (p - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_pow]
    simp only [derivative_sub, derivative_C, derivative_X, zero_sub]
    rcases le_or_gt (p - m) 0 with _ | _
    · simp [Nat.sub_eq_zero_of_le (by omega : p ≤ m)]
    · rw [show p - m - 1 = p - (m + 1) by omega, Nat.descFactorial_succ]
      push_cast; rw [pow_succ]; simp only [C_mul, C_neg, C_1]; ring

private lemma deBoorFixDual_right_endpoint {k : ℕ → ℝ} {p n : ℕ}
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1)) (g : ℝ[X]) :
    deBoorFixDual k p n (k (n + 1)) g = g.eval (k (n + 1)) := by
  set c := k (n + 1)
  have hm : marsdenPoly k p n = (C c - X) ^ p := by
    have hprod : ∏ r ∈ Icc 1 p, (C (k (n + r)) - X) = ∏ _r ∈ Icc 1 p, (C c - X) :=
      prod_congr rfl fun r hr ↦ by
        rw [hright (n + r) (by have := (mem_Icc.mp hr).1; omega)
          (by have := (mem_Icc.mp hr).2; omega)]
    rw [marsdenPoly_def, hprod, prod_const, Nat.card_Icc]
    simp
  rw [deBoorFixDual_def, hm, sum_eq_single 0]
  · rw [Nat.sub_zero, iterate_derivative_C_sub_X_pow, Nat.sub_self, pow_zero, mul_one,
      eval_C, Function.iterate_zero, id_eq, Nat.descFactorial_self]
    have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]
    linear_combination g.eval c * hsign
  · intro ν hν hν0
    have hνle : ν ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hν)
    rw [iterate_derivative_C_sub_X_pow, eval_mul, eval_C, eval_pow, eval_sub, eval_C, eval_X,
      sub_self, Nat.sub_sub_self hνle, zero_pow hν0, mul_zero, mul_zero, zero_mul]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos p)) h0

/-- **Exact polynomial reproduction of the de Boor–Fix quasi-interpolant**: for every clamped
monotone knot vector `k` (`p ≤ n`, `k n < k (n + 1)`) and every polynomial `g` with
`g.natDegree ≤ p`, `quasiInterp k p n (fun t ↦ g.eval t) x = g.eval x` on `[k p, k (n + 1)]`. -/
theorem quasiInterp_eval_eq {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (hkn : k n < k (n + 1)) (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    {g : ℝ[X]} (hg : g.natDegree ≤ p) {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (n + 1))) :
    quasiInterp k p n (fun t ↦ g.eval t) x = g.eval x := by
  have hk_lt : k p < k (n + 1) := (hk hpn).trans_lt hkn
  have hactive_repro : ∀ (q : ℕ), p ≤ q → q ≤ n → k q < k (q + 1) →
      ∀ i ∈ activeSpanIndices p q, ∀ τ : ℝ,
        quasiInterpCoeff k p i (fun t ↦ g.eval t) = deBoorFixDual k p i τ g := by
    intro q hpq _ hq i hi τ
    have hq_sub : q ∈ Icc i (i + p) := by
      rw [mem_activeSpanIndices] at hi; rw [mem_Icc]; omega
    set qi := longestSpan k p i
    have hqi : k qi < k (qi + 1) :=
      lt_of_lt_of_le (sub_pos.mpr hq) (knot_step_le_longestSpan k p i q hq_sub) |> sub_pos.mp
    have hpqi : p ≤ qi := by
      by_contra hlt; push Not at hlt; linarith [hleft qi (by omega), hleft (qi + 1) (by omega)]
    rw [quasiInterpCoeff_eval_eq_deBoorFixDual hqi hg]
    exact eval_deBoorFixDual_indep_tau hk hpqi hqi (mem_activeSpanIndices_longestSpan k p i) _ τ hg
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [quasiInterp_apply, sum_eq_single ⟨n, Nat.lt_succ_self n⟩
      (fun i _ hi ↦ by
        rw [clampedBasis_right hk_lt, ite_eq_right (fun h ↦ hi (Fin.ext h)), mul_zero])
      (fun h ↦ absurd (mem_univ _) h), clampedBasis_right hk_lt, ite_eq_left rfl, mul_one,
      hactive_repro n hpn le_rfl hkn n (by rw [mem_activeSpanIndices]; omega) (k (n + 1)),
      deBoorFixDual_right_endpoint hright g]
  · let S : Finset ℕ := (Icc p n).filter (fun q ↦ x < k (q + 1))
    have hS : S.Nonempty := ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨hpn, le_rfl⟩, hx_lt⟩⟩
    let q : ℕ := S.min' hS
    have hq_mem : q ∈ S := min'_mem S hS
    have hq_Icc : q ∈ Icc p n := (mem_filter.mp hq_mem).1
    have hpq : p ≤ q := (mem_Icc.mp hq_Icc).1
    have hqn : q ≤ n := (mem_Icc.mp hq_Icc).2
    have hx_q_lt : x < k (q + 1) := (mem_filter.mp hq_mem).2
    have hx_q_le : k q ≤ x := by
      rcases eq_or_lt_of_le hpq with heq | hlt
      · rw [← heq]; exact hx.1
      · have hprev_not : q - 1 ∉ S := fun h ↦ Nat.not_lt_of_ge (min'_le S _ h) (by omega)
        rw [mem_filter] at hprev_not
        push Not at hprev_not
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ q)] using
          hprev_not (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hq : k q < k (q + 1) := hx_q_le.trans_lt hx_q_lt
    have hsub : activeSpanIndices p q ⊆ range (n + 1) := fun i hi ↦ by
      rw [mem_activeSpanIndices] at hi; exact mem_range.mpr (by omega)
    rw [quasiInterp_apply,
      sum_congr rfl fun i _ ↦ by rw [clampedBasis_eq_basis_of_lt k p n i.val hx_lt],
      Fin.sum_univ_eq_sum_range (fun i ↦ quasiInterpCoeff k p i (fun t ↦ g.eval t) *
        basis k p i x) (n + 1),
      ← sum_subset hsub fun i _ hi ↦ by
        have hz : basis k p i x = 0 := by
          by_contra hne
          exact hi (mem_activeSpanIndices_of_basis_ne_zero hk ⟨hx_q_le, hx_q_lt⟩ hne)
        rw [hz, mul_zero],
      sum_congr rfl fun i hi ↦ by
        rw [hactive_repro q hpq hqn hq i hi (k q),
          basis_eq_eval_basisPoly_Ico hk p i ⟨hx_q_le, hx_q_lt⟩]]
    have hrepro := congrArg (eval x) (sum_deBoorFixDual_mul_basisPoly hk hpq hq (k q) hg)
    simpa only [eval_finsetSum, eval_mul, eval_C] using hrepro

/-- Uniform $L^\infty \to \ell^\infty$ stability bound for `quasiInterpCoeff` on continuous
functions: if `|f x| ≤ B` on the longest active span of `B_{i,p}`, then
`|quasiInterpCoeff k p i f| ≤ dualL1Const p (p + 1) * B`. -/
theorem abs_quasiInterpCoeff_le {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) {f : ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B)
    (hf : ContinuousOn f (Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1))))
    (hB : ∀ x ∈ Set.Icc (k (longestSpan k p i)) (k (longestSpan k p i + 1)), |f x| ≤ B) :
    |quasiInterpCoeff k p i f| ≤ dualL1Const p ((p + 1 : ℕ) : ℝ) * B := by
  set q := longestSpan k p i
  rcases eq_or_lt_of_le (hk (Nat.le_succ q)) with heq | hq
  · rw [quasiInterpCoeff_def, heq, integral_same, abs_zero]
    exact mul_nonneg (dualL1Const_pos p (by positivity)).le hB0
  · have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i)
    let Q := dualKernelPolyAux k p i (k q) (k (q + 1))
    have hQc : Continuous Q := continuous_dualKernelPolyAux k p i (k q) (k (q + 1))
    rw [quasiInterpCoeff_def, intervalIntegral_congr_Ioo hq.le (g := fun x ↦ f x * Q x)
      fun _ hx ↦ by rw [dualKernel_eq_ite_polyAux, ite_eq_left ⟨hx.1.le, hx.2⟩]]
    refine (abs_integral_le_integral_abs hq.le).trans <| (intervalIntegral_mono_Ioo hq.le
      (g := fun x ↦ B * |Q x|)
      ((hf.mul hQc.continuousOn).abs.intervalIntegrable_of_Icc hq.le)
      ((continuous_const.mul hQc.abs).intervalIntegrable _ _) fun x hx ↦ by
        dsimp only [Pi.mul_apply]; rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hB x ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _)).trans ?_
    rw [integral_const_mul, intervalIntegral_congr_Ioo hq.le
        (g := fun x ↦ |dualKernel k p i (k q) (k (q + 1)) x|) fun _ hx ↦ by
          rw [dualKernel_eq_ite_polyAux, ite_eq_left ⟨hx.1.le, hx.2⟩], mul_comm B]
    exact mul_le_mul_of_nonneg_right
      (integral_abs_dualKernel_le hk hq (hk hqmem.1) (hk (by omega))
        (knot_span_le_mul_longestSpan k p i)) hB0

end QuasiInterpolant

section HolderApproximation

/-- **General mesh-size uniform Hölder approximation bound for the de Boor–Fix quasi-interpolant**:
on any clamped monotone knot vector `k` (`r ≤ p ≤ n`, `k n < k (n + 1)`) with knot steps
`k (q + 1) - k q ≤ h_max` (`q < n + p + 1`) and any `f ∈ C^{r,α}([k p, k (n + 1)])` with seminorm
bound `M`,
`|f x - quasiInterp k p n f x| ≤ (dualL1Const p (p + 1) / r!) * M * ((p + 1) * h_max)^(r + α)`. -/
theorem abs_sub_quasiInterp_le_of_step_le {k : ℕ → ℝ} (hk : Monotone k) {p n r : ℕ}
    (hrp : r ≤ p) (hpn : p ≤ n) (hkn : k n < k (n + 1)) (hleft : ∀ j ≤ p, k j = k p)
    (hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1))
    {h_max : ℝ} (hh0 : 0 ≤ h_max) (hstep : ∀ q < n + p + 1, k (q + 1) - k q ≤ h_max)
    {f : ℝ → ℝ} {α M : ℝ} (hf : HasHolderSmoothDerivOn f (k p) (k (n + 1)) r α M)
    {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (n + 1))) :
    |f x - quasiInterp k p n f x| ≤
      (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) * M *
        (((p + 1 : ℕ) : ℝ) * h_max) ^ ((r : ℝ) + α) := by
  have hk_lt : k p < k (n + 1) := (hk hpn).trans_lt hkn
  let T : ℝ[X] := taylorWithinPoly f r (Set.Icc (k p) (k (n + 1))) x
  have hTdeg : T.natDegree ≤ p := (natDegree_taylorWithinPoly_le ..).trans hrp
  have hTeval : T.eval x = f x := by
    rw [eval_taylorWithinPoly, taylorWithinEval_self]
  have hTrepro : quasiInterp k p n (fun t ↦ T.eval t) x = f x := by
    rw [quasiInterp_eval_eq hk hpn hkn hleft hright hTdeg hx, hTeval]
  have hdiff : f x - quasiInterp k p n f x = quasiInterp k p n (fun t ↦ T.eval t - f t) x := by
    rw [quasiInterp_sub hk hleft hright T.continuous.continuousOn hf.continuousOn x, hTrepro]
  set B : ℝ := (M / (r.factorial : ℝ)) * (((p + 1 : ℕ) : ℝ) * h_max) ^ ((r : ℝ) + α)
  have hB0 : 0 ≤ B :=
    mul_nonneg (div_nonneg hf.nonneg (by positivity)) (Real.rpow_nonneg (by positivity) _)
  have hC0 : 0 ≤ dualL1Const p ((p + 1 : ℕ) : ℝ) := (dualL1Const_pos p (by positivity)).le
  rw [hdiff, quasiInterp_apply]
  calc
    |∑ i : Fin (n + 1), quasiInterpCoeff k p i.val (fun t ↦ T.eval t - f t) *
        clampedBasis k p n i.val x|
      ≤ ∑ i : Fin (n + 1), |quasiInterpCoeff k p i.val (fun t ↦ T.eval t - f t) *
          clampedBasis k p n i.val x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1), (dualL1Const p ((p + 1 : ℕ) : ℝ) * B) * clampedBasis k p n i.val x := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (clampedBasis_nonneg hk p n i.val x)]
        by_cases hbz : clampedBasis k p n i.val x = 0
        · rw [hbz, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ (clampedBasis_nonneg hk p n i.val x)
          have hx_supp : x ∈ Set.Icc (k i.val) (k (i.val + p + 1)) := by
            rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
            · rw [clampedBasis_right hk_lt] at hbz
              have hin : i.val = n := by by_contra hne; exact hbz (ite_eq_right hne)
              rw [hin]
              exact ⟨hkn.le, (hright (n + p + 1) (by omega) le_rfl).symm.le⟩
            · rw [clampedBasis_eq_basis_of_lt k p n i.val hx_lt] at hbz
              have hm := mem_Ico_of_basis_ne_zero hk hbz
              exact ⟨hm.1, hm.2.le⟩
          have hspan_len : k (i.val + p + 1) - k i.val ≤ ((p + 1 : ℕ) : ℝ) * h_max := by
            rw [show k (i.val + p + 1) - k i.val =
                ∑ j ∈ range (p + 1), (k (i.val + j + 1) - k (i.val + j)) by
              simpa [Nat.add_assoc] using (sum_range_sub (fun j ↦ k (i.val + j)) (p + 1)).symm]
            exact (sum_le_sum fun j hj ↦ hstep (i.val + j) (by
              have := mem_range.mp hj; have := i.isLt; omega)).trans (by simp)
          have hsub := longestSpan_Icc_subset hk (Nat.lt_succ_iff.mp i.isLt) hleft hright
          have hqmem := mem_Icc.mp (longestSpan_mem_Icc k p i.val)
          refine abs_quasiInterpCoeff_le hk p i.val hB0
            ((T.continuous.continuousOn.sub hf.continuousOn).mono hsub) fun t ht ↦ ?_
          have ht_supp : t ∈ Set.Icc (k i.val) (k (i.val + p + 1)) :=
            ⟨(hk hqmem.1).trans ht.1, ht.2.trans (hk (by omega))⟩
          have htx_le : |t - x| ≤ ((p + 1 : ℕ) : ℝ) * h_max := by
            have habs : |t - x| ≤ k (i.val + p + 1) - k i.val := by
              rw [abs_sub_le_iff]
              exact ⟨by linarith [ht_supp.2, hx_supp.1], by linarith [hx_supp.2, ht_supp.1]⟩
            exact habs.trans hspan_len
          rw [abs_sub_comm, eval_taylorWithinPoly]
          exact (abs_sub_taylorWithinEval_le_of_hasHolderSmoothDerivOn hf hx (hsub ht)).trans <|
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) htx_le (by linarith [hf.alpha_pos]))
              (div_nonneg hf.nonneg (by positivity))
    _ = dualL1Const p ((p + 1 : ℕ) : ℝ) * B := by
        rw [← mul_sum, sum_clampedBasis_fin_eq_one hk hpn hk_lt hx, mul_one]
    _ = (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) * M *
          (((p + 1 : ℕ) : ℝ) * h_max) ^ ((r : ℝ) + α) := by
        dsimp only [B]; ring

/-- Explicit mesh-independent constant for uniform $C^{r,\alpha}([a, b])$ approximation by
degree-`p` clamped uniform B-splines:
`(dualL1Const p (p + 1) / r!) * ((p + 1)^2 * (b - a))^(r + α)`. -/
noncomputable def holderApproxConst (p r : ℕ) (a b α : ℝ) : ℝ :=
  (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) *
    ((((p + 1 : ℕ) : ℝ) ^ 2 * (b - a)) ^ ((r : ℝ) + α))

theorem holderApproxConst_def (p r : ℕ) (a b α : ℝ) :
    holderApproxConst p r a b α =
      (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) *
        ((((p + 1 : ℕ) : ℝ) ^ 2 * (b - a)) ^ ((r : ℝ) + α)) := rfl

/-- Strict positivity of `BSpline.holderApproxConst p r a b α` whenever `a < b`. -/
theorem holderApproxConst_pos (p r : ℕ) {a b : ℝ} (hab : a < b) (α : ℝ) :
    0 < holderApproxConst p r a b α := by
  rw [holderApproxConst_def]
  exact mul_pos (div_pos (dualL1Const_pos p (by positivity)) (by positivity))
    (Real.rpow_pos_of_pos (mul_pos (by positivity) (sub_pos.mpr hab)) _)

/-- **Uniform Hölder approximation theorem on clamped uniform knots**: for every `r ≤ p ≤ n` and
every `f` satisfying `HasHolderSmoothDerivOn f a b r α M`, the de Boor–Fix quasi-interpolant on
`clampedUniformKnot n p a b` satisfies
`|f x - quasiInterp (clampedUniformKnot n p a b) p n f x| ≤
  holderApproxConst p r a b α * M * (n + 1)^(-(r + α))`
uniformly for all `x ∈ Set.Icc a b`. -/
theorem abs_sub_quasiInterp_clampedUniformKnot_le {f : ℝ → ℝ} {a b α M : ℝ} {p n r : ℕ}
    (hrp : r ≤ p) (hpn : p ≤ n) (hf : HasHolderSmoothDerivOn f a b r α M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |f x - quasiInterp (clampedUniformKnot n p a b) p n f x| ≤
      holderApproxConst p r a b α * M * ((n + 1 : ℝ) ^ (-((r : ℝ) + α))) := by
  let k := clampedUniformKnot n p a b
  have hk : Monotone k := monotone_clampedUniformKnot n p hf.lt.le
  have hkp : k p = a := clampedUniformKnot_of_le n p a b le_rfl
  have hkn1 : k (n + 1) = b := clampedUniformKnot_of_ge hpn a b le_rfl
  have hkn : k n < k (n + 1) := by
    have hsub := clampedUniformKnot_sub hpn a b n (n + 1)
    rw [show min (n + 1) (n + 1) - min (n + 1) p = n - p + 1 by omega,
      show min n (n + 1) - min n p = n - p by omega] at hsub
    have hpos : 0 < (b - a) / ((n - p + 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hf.lt) (by positivity)
    dsimp only [k]
    push_cast at hsub hpos; linarith
  have hleft : ∀ j ≤ p, k j = k p := fun j hj ↦ by
    rw [hkp]; exact clampedUniformKnot_of_le n p a b hj
  have hright : ∀ j, n + 1 ≤ j → j ≤ n + p + 1 → k j = k (n + 1) := fun j hj _ ↦ by
    rw [hkn1]; exact clampedUniformKnot_of_ge hpn a b hj
  set h : ℝ := (b - a) / ((n - p + 1 : ℕ) : ℝ)
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hf.lt.le) (by positivity)
  have hstep : ∀ q < n + p + 1, k (q + 1) - k q ≤ h := fun q _ ↦
    clampedUniformKnot_step_le hpn hf.lt.le q
  have hmain := abs_sub_quasiInterp_le_of_step_le hk hrp hpn hkn hleft hright hh0 hstep
    (by simpa only [hkp, hkn1] using hf) (by simpa only [hkp, hkn1] using hx)
  have hden_le : (n + 1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) * ((n - p + 1 : ℕ) : ℝ) := by
    have hnat : n + 1 ≤ (p + 1) * (n - p + 1) := by
      have hmul : n - p ≤ (p + 1) * (n - p) := Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
      rw [Nat.mul_add, Nat.mul_one]; omega
    exact_mod_cast hnat
  have hph_le : ((p + 1 : ℕ) : ℝ) * h ≤ (((p + 1 : ℕ) : ℝ) ^ 2 * (b - a)) / (n + 1 : ℝ) := by
    dsimp only [h]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hba : 0 ≤ b - a := (sub_pos.mpr hf.lt).le
    have hp1 : (0 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hden_le (mul_nonneg hp1 hba)
    rw [sq]; linarith
  have hrα : 0 ≤ (r : ℝ) + α := by linarith [hf.alpha_pos]
  have hpow : (((p + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) + α) ≤
      ((((p + 1 : ℕ) : ℝ) ^ 2 * (b - a)) ^ ((r : ℝ) + α)) * ((n + 1 : ℝ) ^ (-((r : ℝ) + α))) := by
    refine (Real.rpow_le_rpow (by positivity) hph_le hrα).trans_eq ?_
    rw [Real.div_rpow (mul_nonneg (by positivity) (sub_nonneg.mpr hf.lt.le)) (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  have hpref : 0 ≤ (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) * M :=
    mul_nonneg (div_nonneg (dualL1Const_pos p (by positivity)).le (by positivity)) hf.nonneg
  calc
    |f x - quasiInterp k p n f x|
      ≤ (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) * M *
          (((p + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) + α) := hmain
    _ ≤ (dualL1Const p ((p + 1 : ℕ) : ℝ) / (r.factorial : ℝ)) * M *
          (((((p + 1 : ℕ) : ℝ) ^ 2 * (b - a)) ^ ((r : ℝ) + α)) *
            ((n + 1 : ℝ) ^ (-((r : ℝ) + α)))) := mul_le_mul_of_nonneg_left hpow hpref
    _ = holderApproxConst p r a b α * M * ((n + 1 : ℝ) ^ (-((r : ℝ) + α))) := by
        rw [holderApproxConst_def]; ring

/-- Existential form of the uniform Hölder approximation theorem on clamped uniform knots:
for `r ≤ p ≤ n` and `HasHolderSmoothDerivOn f a b r α M`, there exist spline coefficients
`η : Fin (n + 1) → ℝ` achieving the uniform error bound
`holderApproxConst p r a b α * M * (n + 1)^(-(r + α))` on `Set.Icc a b`. -/
theorem exists_clampedSpline_approx_holder {f : ℝ → ℝ} {a b α M : ℝ} {p n r : ℕ}
    (hrp : r ≤ p) (hpn : p ≤ n) (hf : HasHolderSmoothDerivOn f a b r α M) :
    ∃ η : Fin (n + 1) → ℝ, ∀ x ∈ Set.Icc a b,
      |f x - ∑ i : Fin (n + 1),
        η i * clampedBasis (clampedUniformKnot n p a b) p n i.val x| ≤
        holderApproxConst p r a b α * M * ((n + 1 : ℝ) ^ (-((r : ℝ) + α))) :=
  ⟨fun i ↦ quasiInterpCoeff (clampedUniformKnot n p a b) p i.val f,
    fun _ hx ↦ abs_sub_quasiInterp_clampedUniformKnot_le hrp hpn hf hx⟩

end HolderApproximation

section LinearSplineSaturation
open intervalIntegral

private lemma poly_eval_eq_affine {P : ℝ[X]} (hP : P.natDegree ≤ 1) (x : ℝ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x := by
  have h := congrArg (eval x) (as_sum_range' P 2 (by omega))
  simp only [sum_range_succ, sum_range_zero, zero_add, eval_add, eval_monomial, pow_zero, pow_one,
    mul_one] at h
  exact h

private lemma intervalIntegrable_sq_sub_clampedSpline {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ}
    (η : Fin (n + 1) → ℝ) (u v : ℝ) :
    IntervalIntegrable
      (fun x ↦ (x ^ 2 - ∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2) volume u v := by
  have hmeas : Measurable
      (fun x ↦ (x ^ 2 - ∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x) ^ 2) :=
    ((measurable_id.pow_const 2).sub
      (measurable_sum univ fun (i : Fin (n + 1)) _ ↦
        measurable_const.mul (measurable_clampedBasis k p n i.val))).pow_const 2
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (continuous_pow 2).continuousOn (s := Set.uIcc u v)
  let B : ℝ := max C 0 + ∑ i : Fin (n + 1), |η i|
  refine (IntegrableOn.of_bound measure_Icc_lt_top
    (hmeas.aestronglyMeasurable (μ := volume)).restrict (B ^ 2)
    ((ae_restrict_mem measurableSet_uIcc).mono fun x hx ↦ ?_)).intervalIntegrable
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have h1 : |x ^ 2| ≤ max C 0 :=
    (by simpa [Real.norm_eq_abs] using hC x hx : |x ^ 2| ≤ C).trans (le_max_left _ _)
  have h2 : |∑ i : Fin (n + 1), η i * clampedBasis k p n i.val x| ≤
      ∑ i : Fin (n + 1), |η i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (clampedBasis_nonneg hk p n i.val x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (clampedBasis_le_one hk p n i.val x))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Best affine $L^2$ approximation lower bound for `x ↦ x ^ 2` on `[u, v]`**:
for every `u ≤ v` and affine function `c₀ + c₁ * x`,
`(v - u) ^ 5 / 180 ≤ ∫ x in u..v, (x ^ 2 - (c₀ + c₁ * x)) ^ 2`. -/
theorem integral_sq_sub_affine_ge {u v : ℝ} (huv : u ≤ v) (c₀ c₁ : ℝ) :
    (v - u) ^ 5 / 180 ≤ ∫ x in u..v, (x ^ 2 - (c₀ + c₁ * x)) ^ 2 := by
  set m : ℝ := (u + v) / 2
  set h : ℝ := v - u
  set a₁ : ℝ := 2 * m - c₁
  set a₀ : ℝ := m ^ 2 + h ^ 2 / 12 - c₀ - c₁ * m
  have hshift : ∫ x in u..v, (x ^ 2 - (c₀ + c₁ * x)) ^ 2 =
      ∫ y in (-h / 2)..(h / 2), ((y ^ 2 - h ^ 2 / 12) + (a₀ + a₁ * y)) ^ 2 := by
    have hcomp := integral_comp_sub_right
      (fun y ↦ ((y ^ 2 - h ^ 2 / 12) + (a₀ + a₁ * y)) ^ 2) m (a := u) (b := v)
    rw [show u - m = -h / 2 by dsimp [m, h]; ring,
      show v - m = h / 2 by dsimp [m, h]; ring] at hcomp
    rw [← hcomp]
    congr 1; ext x; dsimp [a₀, a₁]; ring
  have hexpand : (fun y : ℝ ↦ ((y ^ 2 - h ^ 2 / 12) + (a₀ + a₁ * y)) ^ 2) =
      fun y ↦ y ^ 4 + (2 * a₁) * y ^ 3 + (2 * a₀ + a₁ ^ 2 - h ^ 2 / 6) * y ^ 2 +
        (2 * a₀ * a₁ - a₁ * h ^ 2 / 6) * y ^ 1 + (a₀ - h ^ 2 / 12) ^ 2 * y ^ 0 := by
    ext y; ring
  have hint (k : ℕ) (c : ℝ) :
      IntervalIntegrable (fun y : ℝ ↦ c * y ^ k) volume (-h / 2) (h / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hshift, hexpand,
    integral_add ((((Continuous.intervalIntegrable (by fun_prop) _ _).add (hint 3 _)).add
      (hint 2 _)).add (hint 1 _)) (hint 0 _),
    integral_add (((Continuous.intervalIntegrable (by fun_prop) _ _).add (hint 3 _)).add
      (hint 2 _)) (hint 1 _),
    integral_add ((Continuous.intervalIntegrable (by fun_prop) _ _).add (hint 3 _)) (hint 2 _),
    integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (hint 3 _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow, integral_pow]
  have hval :
      ((h / 2) ^ (4 + 1) - (-h / 2) ^ (4 + 1)) / ((4 : ℕ) + 1) +
        (2 * a₁) * (((h / 2) ^ (3 + 1) - (-h / 2) ^ (3 + 1)) / ((3 : ℕ) + 1)) +
        (2 * a₀ + a₁ ^ 2 - h ^ 2 / 6) *
          (((h / 2) ^ (2 + 1) - (-h / 2) ^ (2 + 1)) / ((2 : ℕ) + 1)) +
        (2 * a₀ * a₁ - a₁ * h ^ 2 / 6) *
          (((h / 2) ^ (1 + 1) - (-h / 2) ^ (1 + 1)) / ((1 : ℕ) + 1)) +
        (a₀ - h ^ 2 / 12) ^ 2 *
          (((h / 2) ^ (0 + 1) - (-h / 2) ^ (0 + 1)) / ((0 : ℕ) + 1)) =
      h ^ 5 / 180 + h * a₀ ^ 2 + h ^ 3 * a₁ ^ 2 / 12 := by
    norm_num; ring
  rw [hval]
  have hh : 0 ≤ h := sub_nonneg.mpr huv
  have h1 : 0 ≤ h * a₀ ^ 2 := mul_nonneg hh (sq_nonneg _)
  have h2 : 0 ≤ h ^ 3 * a₁ ^ 2 / 12 := by positivity
  linarith

/-- **Linear spline $L^2$ saturation lower bound on `[a, b]`**: for `p = 1`, `1 ≤ n`, `a ≤ b`,
and any linear clamped uniform spline coefficients `η : Fin (n + 1) → ℝ`,
`(b - a) ^ 5 / 180 * n^(-4) ≤ ∫ x in a..b, (x^2 - ∑ i, η i * B̃_{i,1,n}(x))^2`. -/
theorem linear_spline_sq_l2_lower_bound_on {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b)
    (η : Fin (n + 1) → ℝ) :
    (b - a) ^ 5 / 180 * ((n : ℝ) ^ (-4 : ℤ)) ≤
      ∫ x in a..b,
        (x ^ 2 - ∑ i : Fin (n + 1),
          η i * clampedBasis (clampedUniformKnot n 1 a b) 1 n i.val x) ^ 2 := by
  let k := clampedUniformKnot n 1 a b
  have hk : Monotone k := monotone_clampedUniformKnot n 1 hab
  have hk1 : k 1 = a := clampedUniformKnot_of_le n 1 a b le_rfl
  have hkn1 : k (n + 1) = b := clampedUniformKnot_of_ge hn a b le_rfl
  let F : ℝ → ℝ := fun x ↦ (x ^ 2 - ∑ i : Fin (n + 1), η i * clampedBasis k 1 n i.val x) ^ 2
  have hadj := sum_integral_adjacent_intervals (f := F) (a := fun j ↦ k (1 + j)) (n := n)
    fun j _ ↦ intervalIntegrable_sq_sub_clampedSpline hk η _ _
  simp only [Nat.add_zero, hk1, show 1 + n = n + 1 by omega, hkn1] at hadj
  rw [show ∫ x in a..b, F x = ∑ j ∈ range n, ∫ x in k (1 + j)..k (1 + (j + 1)), F x from hadj.symm]
  have hstep : ∀ j ∈ range n, k (1 + (j + 1)) - k (1 + j) = (b - a) / (n : ℝ) := fun j hj ↦ by
    have hjlt : j < n := mem_range.mp hj
    have hsub := clampedUniformKnot_sub hn a b (1 + j) (1 + (j + 1))
    rw [show min (1 + (j + 1)) (n + 1) - min (1 + (j + 1)) 1 = j + 1 by omega,
      show min (1 + j) (n + 1) - min (1 + j) 1 = j by omega,
      show n - 1 + 1 = n by omega] at hsub
    push_cast at hsub; linarith
  have hterm : ∀ j ∈ range n,
      ((b - a) / (n : ℝ)) ^ 5 / 180 ≤ ∫ x in k (1 + j)..k (1 + (j + 1)), F x := fun j hj ↦ by
    have hjlt : j < n := mem_range.mp hj
    set u := k (1 + j)
    set v := k (1 + (j + 1))
    have huv : u ≤ v := hk (by omega)
    let P : ℝ[X] := ∑ i : Fin (n + 1), C (η i) * basisPoly k u v 1 i.val
    have hPdeg : P.natDegree ≤ 1 := (natDegree_sum_le _ _).trans
      (Finset.sup_le fun i _ ↦ (natDegree_C_mul_le _ _).trans (natDegree_basisPoly_le ..))
    have hcongr : ∫ x in u..v, F x = ∫ x in u..v, (x ^ 2 - (P.coeff 0 + P.coeff 1 * x)) ^ 2 := by
      refine intervalIntegral_congr_Ioo huv fun x hx ↦ ?_
      dsimp only [F]; congr 2
      have hxlt : x < k (n + 1) := hx.2.trans_le (hk (by omega))
      rw [← poly_eval_eq_affine hPdeg x]
      simp only [P, eval_finsetSum, eval_mul, eval_C]
      refine sum_congr rfl fun i _ ↦ ?_
      have hveq : v = k ((1 + j) + 1) := rfl
      rw [clampedBasis_eq_basis_of_lt k 1 n i.val hxlt, hveq,
        basis_eq_eval_basisPoly (knot_free_of_monotone hk (1 + j)) 1 i.val (by rwa [← hveq])]
    rw [hcongr, ← hstep j hj]
    exact integral_sq_sub_affine_ge huv (P.coeff 0) (P.coeff 1)
  refine (le_trans ?_ (sum_le_sum hterm))
  rw [sum_const, card_range, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zpow_neg, zpow_ofNat, div_pow]
  field_simp [hn_ne]
  ring_nf; exact le_rfl

/-- **Linear spline $L^2$ saturation lower bound on `[0, 1]`**: for `p = 1`, `1 ≤ n`, and any
`η : Fin (n + 1) → ℝ`,
`(1 / 180) * n^(-4) ≤ ∫ x in (0 : ℝ)..1, (x^2 - ∑ i, η i * B̃_{i,1,n}(x))^2`. -/
theorem linear_spline_sq_l2_lower_bound {n : ℕ} (hn : 1 ≤ n) (η : Fin (n + 1) → ℝ) :
    (1 / 180 : ℝ) * ((n : ℝ) ^ (-4 : ℤ)) ≤
      ∫ x in (0 : ℝ)..1,
        (x ^ 2 - ∑ i : Fin (n + 1),
          η i * clampedBasis (clampedUniformKnot n 1 0 1) 1 n i.val x) ^ 2 := by
  simpa using linear_spline_sq_l2_lower_bound_on hn zero_le_one η

/-- **Shifted Legendre orthogonality at `p = 1, n = 1`**: the degree-2 shifted Legendre polynomial
`x ↦ x^2 - x + 1/6` is $L^2([0, 1])$-orthogonal to every linear clamped uniform B-spline on the
single-span mesh (`n = 1`). -/
theorem integral_shiftedLegendre_mul_clampedBasis_one (i : Fin 2) :
    ∫ x in (0 : ℝ)..1,
      (x ^ 2 - x + 1 / 6) * clampedBasis (clampedUniformKnot 1 1 0 1) 1 1 i.val x = 0 := by
  let k := clampedUniformKnot 1 1 0 1
  have hk0 : k 0 = 0 := clampedUniformKnot_of_le 1 1 0 1 (by decide)
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 1 1 0 1 le_rfl
  have hk2 : k 2 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 le_rfl
  have hk3 : k 3 = 1 := clampedUniformKnot_of_ge le_rfl 0 1 (by decide)
  have hhint (m : ℕ) (c : ℝ) : IntervalIntegrable (fun x : ℝ ↦ c * x ^ m) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  fin_cases i
  · have hcongr : ∫ x in (0 : ℝ)..1, (x ^ 2 - x + 1 / 6) * clampedBasis k 1 1 0 x =
        ∫ x in (0 : ℝ)..1,
          ((-1 : ℝ) * x ^ 3 + 2 * x ^ 2 + (-7 / 6) * x ^ 1 + (1 / 6) * x ^ 0) := by
      refine intervalIntegral_congr_Ioo zero_le_one fun x hx ↦ ?_
      rw [clampedBasis_eq_basis_of_lt k 1 1 0 (by rw [hk2]; exact hx.2),
        basis_succ_apply, basis_zero_apply, basis_zero_apply, hk0, hk1, hk2]
      have h1 : (0 : ℝ) ≤ x := hx.1.le
      have h2 : x < 1 := hx.2
      simp only [h1, h2, one_ne_zero, and_self, ↓reduceIte, sub_zero, div_one, mul_one, zero_add]
      ring
    rw [hcongr, integral_add (((hhint 3 _).add (hhint 2 _)).add (hhint 1 _)) (hhint 0 _),
      integral_add ((hhint 3 _).add (hhint 2 _)) (hhint 1 _),
      integral_add (hhint 3 _) (hhint 2 _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow, integral_pow, integral_pow, integral_pow]
    norm_num
  · have hcongr : ∫ x in (0 : ℝ)..1, (x ^ 2 - x + 1 / 6) * clampedBasis k 1 1 1 x =
        ∫ x in (0 : ℝ)..1, ((1 : ℝ) * x ^ 3 + (-1) * x ^ 2 + (1 / 6) * x ^ 1) := by
      refine intervalIntegral_congr_Ioo zero_le_one fun x hx ↦ ?_
      rw [clampedBasis_eq_basis_of_lt k 1 1 1 (by rw [hk2]; exact hx.2),
        basis_succ_apply, basis_zero_apply, basis_zero_apply, hk1, hk2, hk3]
      have h1 : (0 : ℝ) ≤ x := hx.1.le
      have h2 : x < 1 := hx.2
      simp only [h1, h2, one_ne_zero, and_self, ↓reduceIte, sub_zero, div_one, mul_one, add_zero]
      ring
    rw [hcongr, integral_add ((hhint 3 _).add (hhint 2 _)) (hhint 1 _),
      integral_add (hhint 3 _) (hhint 2 _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    norm_num

/-- Exact $L^2([0, 1])$ squared norm of the degree-2 shifted Legendre polynomial
`x ↦ x^2 - x + 1/6`: `∫ x in (0 : ℝ)..1, (x^2 - x + 1/6)^2 = 1 / 180`. -/
theorem integral_shiftedLegendre_sq :
    ∫ x in (0 : ℝ)..1, (x ^ 2 - x + 1 / 6) ^ 2 = 1 / 180 := by
  have hexp : (fun x : ℝ ↦ (x ^ 2 - x + 1 / 6) ^ 2) =
      fun x ↦ (1 : ℝ) * x ^ 4 + (-2) * x ^ 3 + (4 / 3) * x ^ 2 +
        (-1 / 3) * x ^ 1 + (1 / 36) * x ^ 0 := by ext x; ring
  have hhint (m : ℕ) (c : ℝ) : IntervalIntegrable (fun x : ℝ ↦ c * x ^ m) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hexp,
    integral_add ((((hhint 4 _).add (hhint 3 _)).add (hhint 2 _)).add (hhint 1 _)) (hhint 0 _),
    integral_add (((hhint 4 _).add (hhint 3 _)).add (hhint 2 _)) (hhint 1 _),
    integral_add ((hhint 4 _).add (hhint 3 _)) (hhint 2 _),
    integral_add (hhint 4 _) (hhint 3 _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num

end LinearSplineSaturation

section Witnesses

/-- Positive witness for `BSpline.HasHolderSmoothDerivOn`: `x ↦ x ^ 2` belongs to
`C^{2,1}([0, 1])` with Hölder seminorm constant `M = 0`. -/
theorem hasHolderSmoothDerivOn_sq_zero_one :
    HasHolderSmoothDerivOn (fun x : ℝ ↦ x ^ 2) 0 1 2 1 0 := by
  have h := hasHolderSmoothDerivOn_eval_of_natDegree_le (q := (X : ℝ[X]) ^ 2) (r := 2)
    (by simp) zero_lt_one zero_lt_one le_rfl le_rfl
  simpa only [eval_pow, eval_X] using h

/-- Positive witness for `BSpline.HasHolderSmoothDerivOn`: the shifted Legendre quadratic
`x ↦ x ^ 2 - x + 1 / 6` belongs to `C^{2,1}([0, 1])` with Hölder seminorm constant `M = 0`. -/
theorem hasHolderSmoothDerivOn_shiftedLegendre_zero_one :
    HasHolderSmoothDerivOn (fun x : ℝ ↦ x ^ 2 - x + 1 / 6) 0 1 2 1 0 := by
  let q : ℝ[X] := X ^ 2 - X + C (1 / 6 : ℝ)
  have hdeg : q.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have h := hasHolderSmoothDerivOn_eval_of_natDegree_le hdeg zero_lt_one zero_lt_one le_rfl le_rfl
  simpa only [q, eval_add, eval_sub, eval_pow, eval_X, eval_C] using h

/-- Negative witness for `BSpline.HasHolderSmoothDerivOn`: the kinked function `x ↦ |x - 1 / 2|`
fails to belong to `C^{1,1}([0, 1])` for every constant `M : ℝ`. -/
theorem not_hasHolderSmoothDerivOn_abs_sub_half (M : ℝ) :
    ¬ HasHolderSmoothDerivOn (fun x : ℝ ↦ |x - 1 / 2|) 0 1 1 1 M := by
  intro h
  have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ |x - 1 / 2|) (1 / 2) :=
    (h.contDiffOn.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt
      (by norm_num)
  have hd := hdiff.hasDerivAt
  have hright : HasDerivWithinAt (fun x : ℝ ↦ |x - 1 / 2|) 1 (Set.Ici (1 / 2)) (1 / 2) := by
    have h1 : HasDerivWithinAt (fun x : ℝ ↦ x - 1 / 2) 1 (Set.Ici (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_id _ _).sub_const _
    refine h1.congr (fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr hx)) (by norm_num)
  have hleft : HasDerivWithinAt (fun x : ℝ ↦ |x - 1 / 2|) (-1) (Set.Iic (1 / 2)) (1 / 2) := by
    have h1 : HasDerivWithinAt (fun x : ℝ ↦ 1 / 2 - x) (-1) (Set.Iic (1 / 2)) (1 / 2) :=
      (hasDerivWithinAt_id (1 / 2 : ℝ) (Set.Iic (1 / 2))).const_sub (1 / 2 : ℝ)
    refine h1.congr (fun x hx ↦ ?_) (by norm_num)
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]; ring
  have hd1 : deriv (fun x : ℝ ↦ |x - 1 / 2|) (1 / 2) = 1 :=
    (HasDerivWithinAt.derivWithin (hd.hasDerivWithinAt (s := Set.Ici (1 / 2)))
      (uniqueDiffWithinAt_Ici (1 / 2 : ℝ))).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici (1 / 2 : ℝ)))
  have hd2 : deriv (fun x : ℝ ↦ |x - 1 / 2|) (1 / 2) = -1 :=
    (HasDerivWithinAt.derivWithin (hd.hasDerivWithinAt (s := Set.Iic (1 / 2)))
      (uniqueDiffWithinAt_Iic (1 / 2 : ℝ))).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic (1 / 2 : ℝ)))
  linarith

end Witnesses

end BSpline
