module

public import PaperLib.Analysis.CompletelyMonotone.HankelKernel
public import Mathlib.Analysis.Calculus.AbsolutelyMonotone
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmically Completely Monotone and Logarithmically Absolutely Monotone Functions

This module develops the theory of logarithmically completely monotone (LCM) and logarithmically
absolutely monotone (LAM) real-valued functions on arbitrary subsets `s : Set ℝ` and on intervals,
following Schilling–Song–Vondraček and Qi–Ward.

A smooth positive function `f : ℝ → ℝ` on `s` is **logarithmically completely monotone on `s`** if
`(-1) ^ n * iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x ≥ 0` for every order `n ≥ 1` and
every `x ∈ s`. Dually, it is **logarithmically absolutely monotone on `s`** if
`iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x ≥ 0` for every `n ≥ 1` and `x ∈ s`. Note that
the positivity condition on the logarithmic derivatives begins at `n = 1` (since `Real.log (f x)`
itself need not be nonnegative).

## Main declarations

* `Real.IsLogCompletelyMonotoneOn`, `Real.isLogCompletelyMonotoneOn_def`,
  `Real.isLogCompletelyMonotoneOn_iff`: predicate and basic unfolding lemmas for logarithmic
  complete monotonicity on `s : Set ℝ`.
* `Real.IsLogAbsolutelyMonotoneOn`, `Real.isLogAbsolutelyMonotoneOn_def`,
  `Real.isLogAbsolutelyMonotoneOn_iff`: predicate and basic unfolding lemmas for logarithmic
  absolute monotonicity on `s : Set ℝ`.
* `Real.isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg`,
  `Real.isLogAbsolutelyMonotoneOn_iff_isLogCompletelyMonotoneOn_comp_neg`,
  `Real.IsLogCompletelyMonotoneOn.comp_add_const`,
  `Real.IsLogAbsolutelyMonotoneOn.comp_const_sub`: reflection duality and affine shift invariance.
* `Real.isLogCompletelyMonotoneOn_of_contDiff`, `Real.isLogAbsolutelyMonotoneOn_of_contDiff`,
  `Real.isLogAbsolutelyMonotoneOn_of_iteratedDerivWithin_derivWithin_log_nonneg`,
  `Real.isLogAbsolutelyMonotoneOn_of_absolutelyMonotoneOn_derivWithin_log`,
  `Real.isLogAbsolutelyMonotoneOn_of_absolutelyMonotoneOn_logDeriv`,
  `Real.isLogAbsolutelyMonotoneOn_iff_absolutelyMonotoneOn_derivWithin_log`,
  `Real.isLogCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_derivWithin_log`:
  constructors and characterizations via the first logarithmic derivative.
* `Real.IsLogAbsolutelyMonotoneOn.absolutelyMonotoneOn`,
  `Real.IsLogCompletelyMonotoneOn.completelyMonotoneOn`,
  `Real.IsLogCompletelyMonotoneOn.isCompletelyMonotone`,
  `Real.IsLogCompletelyMonotoneOn.isCompletelyMonotoneOnIoi`,
  `Real.IsLogCompletelyMonotoneOn.isContinuousCompletelyMonotoneOnIoi`:
  every LCM (resp. LAM) function on a uniquely differentiable set is completely monotone
  (resp. absolutely monotone).
* `Real.isLogCompletelyMonotoneOn_const`, `Real.isLogAbsolutelyMonotoneOn_const`,
  `Real.isLogCompletelyMonotoneOn_exp_neg_mul`, `Real.isLogAbsolutelyMonotoneOn_exp_mul`,
  `Real.IsLogCompletelyMonotoneOn.mul`, `Real.IsLogAbsolutelyMonotoneOn.mul`,
  `Real.IsLogCompletelyMonotoneOn.const_mul`, `Real.IsLogAbsolutelyMonotoneOn.const_mul`,
  `Real.IsLogCompletelyMonotoneOn.pow`, `Real.IsLogAbsolutelyMonotoneOn.pow`,
  `Real.IsLogCompletelyMonotoneOn.rpow`, `Real.IsLogAbsolutelyMonotoneOn.rpow`:
  building blocks and closure under products, positive scalar multiples, and nonnegative powers.
* `Real.IsLogCompletelyMonotoneOn.sq_iteratedDerivWithin_succ_le`,
  `Real.IsLogCompletelyMonotoneOn.sq_derivWithin_le_mul_iteratedDerivWithin_two`,
  `Real.IsLogCompletelyMonotoneOn.sq_iteratedDeriv_succ_le`,
  `Real.IsLogAbsolutelyMonotoneOn.sq_iteratedDerivWithin_succ_le`,
  `Real.IsLogAbsolutelyMonotoneOn.sq_iteratedDeriv_succ_le`,
  `Real.IsLogAbsolutelyMonotoneOn.sq_iteratedDeriv_succ_le_of_Iio`:
  Turán–Fink logarithmic convexity inequalities for iterated derivatives of LCM and LAM functions.
* `Real.exists_completelyMonotone_not_isLogCompletelyMonotoneOn`,
  `Real.exists_absolutelyMonotoneOn_not_isLogAbsolutelyMonotoneOn`:
  strict inclusion witnesses showing complete monotonicity does not imply logarithmic complete
  monotonicity (via `t ↦ 1 / 2 + Real.exp (-t)` on `[0, ∞)`), and dually for absolute
  monotonicity (via `t ↦ 1 / 2 + Real.exp t` on `(-∞, 0]`).
-/

public section

open Set Filter
open scoped ContDiff Pointwise Topology

namespace Real

/-! ### Definitions and basic projections -/

/-- A function `f : ℝ → ℝ` is **logarithmically completely monotone on `s`** if it is strictly
positive and `C^∞` on `s`, and its logarithmic derivatives of order `n ≥ 1` within `s` alternate in
sign: `0 ≤ (-1) ^ n * iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x` for all `x ∈ s`. -/
def IsLogCompletelyMonotoneOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
      0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x

/-- Definitional unfolding of `IsLogCompletelyMonotoneOn`. -/
theorem isLogCompletelyMonotoneOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsLogCompletelyMonotoneOn f s =
      ((∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x) := by
  rfl

/-- Characterization of `IsLogCompletelyMonotoneOn` by its defining conditions. -/
theorem isLogCompletelyMonotoneOn_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsLogCompletelyMonotoneOn f s ↔
      (∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
          0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **logarithmically absolutely monotone on `s`** if it is strictly
positive and `C^∞` on `s`, and its logarithmic derivatives of order `n ≥ 1` within `s` are
nonnegative: `0 ≤ iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x` for all `x ∈ s`. -/
def IsLogAbsolutelyMonotoneOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
      0 ≤ iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x

/-- Definitional unfolding of `IsLogAbsolutelyMonotoneOn`. -/
theorem isLogAbsolutelyMonotoneOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsLogAbsolutelyMonotoneOn f s =
      ((∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
          0 ≤ iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x) := by
  rfl

/-- Characterization of `IsLogAbsolutelyMonotoneOn` by its defining conditions. -/
theorem isLogAbsolutelyMonotoneOn_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsLogAbsolutelyMonotoneOn f s ↔
      (∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
          0 ≤ iteratedDerivWithin n (fun t ↦ Real.log (f t)) s x :=
  Iff.rfl

namespace IsLogCompletelyMonotoneOn

variable {f g : ℝ → ℝ} {s : Set ℝ}

/-- A logarithmically completely monotone function on `s` is strictly positive on `s`. -/
theorem pos (hf : IsLogCompletelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : 0 < f x :=
  hf.1 x hx

/-- A logarithmically completely monotone function on `s` is nonzero on `s`. -/
theorem ne_zero (hf : IsLogCompletelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : f x ≠ 0 :=
  (hf.pos hx).ne'

/-- A logarithmically completely monotone function on `s` is nonnegative on `s`. -/
theorem nonneg (hf : IsLogCompletelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : 0 ≤ f x :=
  (hf.pos hx).le

/-- A logarithmically completely monotone function on `s` is `C^∞` on `s`. -/
theorem contDiffOn (hf : IsLogCompletelyMonotoneOn f s) : ContDiffOn ℝ ∞ f s :=
  hf.2.1

/-- The logarithm of a logarithmically completely monotone function on `s` is `C^∞` on `s`. -/
theorem contDiffOn_log (hf : IsLogCompletelyMonotoneOn f s) :
    ContDiffOn ℝ ∞ (fun u ↦ Real.log (f u)) s :=
  hf.contDiffOn.log fun _ hx ↦ hf.ne_zero hx

/-- Alternating-sign condition on the positive-order iterated derivatives of `Real.log ∘ f`. -/
theorem neg_one_pow_mul_iteratedDerivWithin_log_nonneg (hf : IsLogCompletelyMonotoneOn f s)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ s) :
    0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n (fun u ↦ Real.log (f u)) s x :=
  hf.2.2 n hn x hx

/-- Logarithmic complete monotonicity on `s` is preserved by agreement on `s`. -/
theorem congr (hf : IsLogCompletelyMonotoneOn f s) (h : Set.EqOn g f s) :
    IsLogCompletelyMonotoneOn g s := by
  refine ⟨fun x hx ↦ by rw [h hx]; exact hf.pos hx, hf.contDiffOn.congr fun _ hx ↦ h hx, ?_⟩
  intro n hn x hx
  have hlog : Set.EqOn (fun u ↦ Real.log (g u)) (fun u ↦ Real.log (f u)) s := fun u hu ↦ by
    dsimp only; rw [h hu]
  rw [iteratedDerivWithin_congr hlog hx]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_log_nonneg hn hx

end IsLogCompletelyMonotoneOn

namespace IsLogAbsolutelyMonotoneOn

variable {f g : ℝ → ℝ} {s : Set ℝ}

/-- A logarithmically absolutely monotone function on `s` is strictly positive on `s`. -/
theorem pos (hf : IsLogAbsolutelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : 0 < f x :=
  hf.1 x hx

/-- A logarithmically absolutely monotone function on `s` is nonzero on `s`. -/
theorem ne_zero (hf : IsLogAbsolutelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : f x ≠ 0 :=
  (hf.pos hx).ne'

/-- A logarithmically absolutely monotone function on `s` is nonnegative on `s`. -/
theorem nonneg (hf : IsLogAbsolutelyMonotoneOn f s) {x : ℝ} (hx : x ∈ s) : 0 ≤ f x :=
  (hf.pos hx).le

/-- A logarithmically absolutely monotone function on `s` is `C^∞` on `s`. -/
theorem contDiffOn (hf : IsLogAbsolutelyMonotoneOn f s) : ContDiffOn ℝ ∞ f s :=
  hf.2.1

/-- The logarithm of a logarithmically absolutely monotone function on `s` is `C^∞` on `s`. -/
theorem contDiffOn_log (hf : IsLogAbsolutelyMonotoneOn f s) :
    ContDiffOn ℝ ∞ (fun u ↦ Real.log (f u)) s :=
  hf.contDiffOn.log fun _ hx ↦ hf.ne_zero hx

/-- Nonnegativity of positive-order iterated derivatives of `Real.log ∘ f` within `s`. -/
theorem iteratedDerivWithin_log_nonneg (hf : IsLogAbsolutelyMonotoneOn f s)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ s) :
    0 ≤ iteratedDerivWithin n (fun u ↦ Real.log (f u)) s x :=
  hf.2.2 n hn x hx

/-- Logarithmic absolute monotonicity on `s` is preserved by agreement on `s`. -/
theorem congr (hf : IsLogAbsolutelyMonotoneOn f s) (h : Set.EqOn g f s) :
    IsLogAbsolutelyMonotoneOn g s := by
  refine ⟨fun x hx ↦ by rw [h hx]; exact hf.pos hx, hf.contDiffOn.congr fun _ hx ↦ h hx, ?_⟩
  intro n hn x hx
  have hlog : Set.EqOn (fun u ↦ Real.log (g u)) (fun u ↦ Real.log (f u)) s := fun u hu ↦ by
    dsimp only; rw [h hu]
  rw [iteratedDerivWithin_congr hlog hx]
  exact hf.iteratedDerivWithin_log_nonneg hn hx

end IsLogAbsolutelyMonotoneOn

/-! ### Helper lemmas on `iteratedDerivWithin` under subsets, shifts, and reflections -/

private lemma uniqueDiffOn_neg {s : Set ℝ} (hs : UniqueDiffOn ℝ s) : UniqueDiffOn ℝ (-s) := by
  rw [← Set.image_neg_eq_neg]
  exact (ContinuousLinearEquiv.neg ℝ).uniqueDiffOn_image hs

private lemma uniqueDiffOn_vadd {s : Set ℝ} (c : ℝ) (hs : UniqueDiffOn ℝ s) :
    UniqueDiffOn ℝ (c +ᵥ s) := by
  rw [← Set.image_vadd]
  exact hs.image (f := fun x ↦ c + x) (f' := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (fun x _ ↦ ((hasFDerivAt_id x).const_add c).hasFDerivWithinAt)
    (fun _ _ ↦ Function.surjective_id.denseRange)

private lemma contDiffOn_comp_neg_iff {f : ℝ → ℝ} {s : Set ℝ} :
    ContDiffOn ℝ ∞ (fun u ↦ f (-u)) (-s) ↔ ContDiffOn ℝ ∞ f s := by
  have hpre : (ContinuousLinearEquiv.neg ℝ) ⁻¹' s = -s := by
    ext x; simp
  rw [← hpre]
  simpa [Function.comp_def] using
    (ContinuousLinearEquiv.neg ℝ).contDiffOn_comp_iff (f := f) (s := s) (n := ∞)

private lemma iteratedDerivWithin_subset {g : ℝ → ℝ} {s t : Set ℝ}
    (hg : ContDiffOn ℝ ∞ g s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hts : t ⊆ s) (n : ℕ) {x : ℝ} (hx : x ∈ t) :
    iteratedDerivWithin n g t x = iteratedDerivWithin n g s x := by
  have hft : HasFTaylorSeriesUpToOn ∞ g (ftaylorSeriesWithin ℝ g s) t :=
    (hg.ftaylorSeriesWithin hs).mono hts
  have h1 : iteratedFDerivWithin ℝ n g t x = ftaylorSeriesWithin ℝ g s x n :=
    (hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast le_top) ht hx).symm
  have h2 : iteratedFDerivWithin ℝ n g s x = ftaylorSeriesWithin ℝ g s x n := rfl
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, h1, h2]

/-! ### Reflection duality, domain restriction, and affine shifts -/

/-- **Reflection duality (LCM to LAM).** `f` is logarithmically completely monotone on `s` if and
only if `u ↦ f (-u)` is logarithmically absolutely monotone on `-s`. -/
theorem isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg
    {f : ℝ → ℝ} {s : Set ℝ} :
    IsLogCompletelyMonotoneOn f s ↔ IsLogAbsolutelyMonotoneOn (fun u ↦ f (-u)) (-s) := by
  rw [isLogCompletelyMonotoneOn_iff, isLogAbsolutelyMonotoneOn_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpos, hcd, hsign⟩
    refine ⟨fun u hu ↦ hpos (-u) (by simpa using hu), contDiffOn_comp_neg_iff.mpr hcd, ?_⟩
    intro n hn u hu
    change 0 ≤ iteratedDerivWithin n (fun t ↦ (fun v ↦ Real.log (f v)) (-t)) (-s) u
    rw [iteratedDerivWithin_comp_neg (f := fun v ↦ Real.log (f v)), neg_neg s, smul_eq_mul]
    exact hsign n hn (-u) (by simpa using hu)
  · rintro ⟨hpos, hcd, hnn⟩
    refine ⟨fun x hx ↦ by simpa using hpos (-x) (by simpa using hx),
      contDiffOn_comp_neg_iff.mp hcd, ?_⟩
    intro n hn x hx
    have h := hnn n hn (-x) (by simpa using hx)
    change 0 ≤ iteratedDerivWithin n (fun t ↦ (fun v ↦ Real.log (f v)) (-t)) (-s) (-x) at h
    rw [iteratedDerivWithin_comp_neg (f := fun v ↦ Real.log (f v)), neg_neg s, smul_eq_mul,
      neg_neg] at h
    exact h

/-- **Reflection duality (LAM to LCM).** `f` is logarithmically absolutely monotone on `s` if and
only if `u ↦ f (-u)` is logarithmically completely monotone on `-s`. -/
theorem isLogAbsolutelyMonotoneOn_iff_isLogCompletelyMonotoneOn_comp_neg
    {f : ℝ → ℝ} {s : Set ℝ} :
    IsLogAbsolutelyMonotoneOn f s ↔ IsLogCompletelyMonotoneOn (fun u ↦ f (-u)) (-s) := by
  rw [isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg, neg_neg s]
  simp only [neg_neg]

/-- If `f` is logarithmically completely monotone on `s`, then `u ↦ f (-u)` is logarithmically
absolutely monotone on `-s`. -/
theorem IsLogCompletelyMonotoneOn.comp_neg {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) :
    IsLogAbsolutelyMonotoneOn (fun u ↦ f (-u)) (-s) :=
  isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg.mp hf

/-- If `f` is logarithmically absolutely monotone on `s`, then `u ↦ f (-u)` is logarithmically
completely monotone on `-s`. -/
theorem IsLogAbsolutelyMonotoneOn.comp_neg {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) :
    IsLogCompletelyMonotoneOn (fun u ↦ f (-u)) (-s) :=
  isLogAbsolutelyMonotoneOn_iff_isLogCompletelyMonotoneOn_comp_neg.mp hf

/-- Monotonicity with respect to subsets of a uniquely differentiable domain for LCM functions. -/
theorem IsLogCompletelyMonotoneOn.mono {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) (hts : t ⊆ s)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) :
    IsLogCompletelyMonotoneOn f t := by
  refine ⟨fun x hx ↦ hf.pos (hts hx), hf.contDiffOn.mono hts, fun n hn x hx ↦ ?_⟩
  rw [iteratedDerivWithin_subset hf.contDiffOn_log ht hs hts n hx]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_log_nonneg hn (hts hx)

/-- Monotonicity with respect to subsets of a uniquely differentiable domain for LAM functions. -/
theorem IsLogAbsolutelyMonotoneOn.mono {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) (hts : t ⊆ s)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s) :
    IsLogAbsolutelyMonotoneOn f t := by
  refine ⟨fun x hx ↦ hf.pos (hts hx), hf.contDiffOn.mono hts, fun n hn x hx ↦ ?_⟩
  rw [iteratedDerivWithin_subset hf.contDiffOn_log ht hs hts n hx]
  exact hf.iteratedDerivWithin_log_nonneg hn (hts hx)

/-- Right translation preserves logarithmic complete monotonicity on uniquely differentiable
sets. -/
theorem IsLogCompletelyMonotoneOn.comp_add_const {f : ℝ → ℝ} {s t : Set ℝ} {c : ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hmap : MapsTo (fun x ↦ x + c) t s) :
    IsLogCompletelyMonotoneOn (fun x ↦ f (x + c)) t := by
  refine ⟨fun x hx ↦ hf.pos (hmap hx), hf.contDiffOn.comp (by fun_prop) hmap, ?_⟩
  have hsub : c +ᵥ t ⊆ s := by
    rintro y ⟨x, hx, rfl⟩
    dsimp only
    rw [vadd_eq_add, add_comm]
    exact hmap hx
  intro n hn x hx
  have heq : iteratedDerivWithin n (fun u ↦ Real.log (f (u + c))) t x =
      iteratedDerivWithin n (fun z ↦ Real.log (f z)) (c +ᵥ t) (x + c) := by
    simpa [Function.comp_def] using
      congrFun (iteratedDerivWithin_comp_add_const (n := n) (f := fun z ↦ Real.log (f z))
        (s := t) c) x
  rw [heq, iteratedDerivWithin_subset hf.contDiffOn_log (uniqueDiffOn_vadd c ht) hs hsub n
    ⟨x, hx, by simp [vadd_eq_add, add_comm]⟩]
  exact hf.neg_one_pow_mul_iteratedDerivWithin_log_nonneg hn (hmap hx)

/-- Right translation preserves logarithmic absolute monotonicity on uniquely differentiable
sets. -/
theorem IsLogAbsolutelyMonotoneOn.comp_add_const {f : ℝ → ℝ} {s t : Set ℝ} {c : ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hmap : MapsTo (fun x ↦ x + c) t s) :
    IsLogAbsolutelyMonotoneOn (fun x ↦ f (x + c)) t := by
  refine ⟨fun x hx ↦ hf.pos (hmap hx), hf.contDiffOn.comp (by fun_prop) hmap, ?_⟩
  have hsub : c +ᵥ t ⊆ s := by
    rintro y ⟨x, hx, rfl⟩
    dsimp only
    rw [vadd_eq_add, add_comm]
    exact hmap hx
  intro n hn x hx
  have heq : iteratedDerivWithin n (fun u ↦ Real.log (f (u + c))) t x =
      iteratedDerivWithin n (fun z ↦ Real.log (f z)) (c +ᵥ t) (x + c) := by
    simpa [Function.comp_def] using
      congrFun (iteratedDerivWithin_comp_add_const (n := n) (f := fun z ↦ Real.log (f z))
        (s := t) c) x
  rw [heq, iteratedDerivWithin_subset hf.contDiffOn_log (uniqueDiffOn_vadd c ht) hs hsub n
    ⟨x, hx, by simp [vadd_eq_add, add_comm]⟩]
  exact hf.iteratedDerivWithin_log_nonneg hn (hmap hx)

/-- Reflecting and shifting (`x ↦ c - x`) turns a LAM function into an LCM function. -/
theorem IsLogAbsolutelyMonotoneOn.comp_const_sub {f : ℝ → ℝ} {s t : Set ℝ} {c : ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hmap : MapsTo (fun x ↦ c - x) t s) :
    IsLogCompletelyMonotoneOn (fun x ↦ f (c - x)) t := by
  rw [isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg]
  have hmap' : MapsTo (fun u ↦ u + c) (-t) s := fun u hu ↦ by
    have hmem : -u ∈ t := by simpa using hu
    simpa [sub_neg_eq_add, add_comm] using hmap hmem
  simpa [sub_neg_eq_add, add_comm] using
    hf.comp_add_const (uniqueDiffOn_neg ht) hs hmap'

/-- Reflecting and shifting (`x ↦ c - x`) turns an LCM function into a LAM function. -/
theorem IsLogCompletelyMonotoneOn.comp_const_sub {f : ℝ → ℝ} {s t : Set ℝ} {c : ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hmap : MapsTo (fun x ↦ c - x) t s) :
    IsLogAbsolutelyMonotoneOn (fun x ↦ f (c - x)) t := by
  rw [isLogAbsolutelyMonotoneOn_iff_isLogCompletelyMonotoneOn_comp_neg]
  have hmap' : MapsTo (fun u ↦ u + c) (-t) s := fun u hu ↦ by
    have hmem : -u ∈ t := by simpa using hu
    simpa [sub_neg_eq_add, add_comm] using hmap hmem
  simpa [sub_neg_eq_add, add_comm] using
    hf.comp_add_const (uniqueDiffOn_neg ht) hs hmap'

/-! ### Constructors from smooth functions and logarithmic derivatives -/

/-- A globally `C^∞` function that is strictly positive on a uniquely differentiable set `s` and
has alternating-sign ordinary iterated derivatives of `Real.log ∘ f` of order `n ≥ 1` on `s` is
logarithmically completely monotone on `s`. -/
theorem isLogCompletelyMonotoneOn_of_contDiff {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hpos : ∀ x ∈ s, 0 < f x) (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
      0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (f t)) x) :
    IsLogCompletelyMonotoneOn f s := by
  refine ⟨hpos, hf.contDiffOn, fun n hn x hx ↦ ?_⟩
  have hcd : ContDiffAt ℝ (n : ℕ∞ω) (fun t ↦ Real.log (f t)) x :=
    (hf.contDiffAt.log (hpos x hx).ne').of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hcd hx]
  exact h n hn x hx

/-- A globally `C^∞` function that is strictly positive on a uniquely differentiable set `s` and
has nonnegative ordinary iterated derivatives of `Real.log ∘ f` of order `n ≥ 1` on `s` is
logarithmically absolutely monotone on `s`. -/
theorem isLogAbsolutelyMonotoneOn_of_contDiff {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hpos : ∀ x ∈ s, 0 < f x) (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ s,
      0 ≤ iteratedDeriv n (fun t ↦ Real.log (f t)) x) :
    IsLogAbsolutelyMonotoneOn f s := by
  refine ⟨hpos, hf.contDiffOn, fun n hn x hx ↦ ?_⟩
  have hcd : ContDiffAt ℝ (n : ℕ∞ω) (fun t ↦ Real.log (f t)) x :=
    (hf.contDiffAt.log (hpos x hx).ne').of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv hs hcd hx]
  exact h n hn x hx

/-- A smooth strictly positive function on `s` is logarithmically absolutely monotone on `s` if all
iterated derivatives within `s` of its logarithmic derivative `derivWithin (Real.log ∘ f) s` are
nonnegative on `s`. -/
theorem isLogAbsolutelyMonotoneOn_of_iteratedDerivWithin_derivWithin_log_nonneg
    {f : ℝ → ℝ} {s : Set ℝ} (hpos : ∀ x ∈ s, 0 < f x) (hcont : ContDiffOn ℝ ∞ f s)
    (hderiv : ∀ n : ℕ, ∀ x ∈ s,
      0 ≤ iteratedDerivWithin n (derivWithin (fun t ↦ Real.log (f t)) s) s x) :
    IsLogAbsolutelyMonotoneOn f s := by
  refine ⟨hpos, hcont, fun n hn x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [iteratedDerivWithin_succ']
  exact hderiv m x hx

/-- A smooth strictly positive function on a uniquely differentiable set `s` whose logarithmic
derivative `derivWithin (fun t ↦ Real.log (f t)) s` is absolutely monotone on `s` is
logarithmically absolutely monotone on `s`. -/
theorem isLogAbsolutelyMonotoneOn_of_absolutelyMonotoneOn_derivWithin_log
    {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hpos : ∀ x ∈ s, 0 < f x) (hcont : ContDiffOn ℝ ∞ f s)
    (hd : AbsolutelyMonotoneOn (derivWithin (fun t ↦ Real.log (f t)) s) s) :
    IsLogAbsolutelyMonotoneOn f s :=
  isLogAbsolutelyMonotoneOn_of_iteratedDerivWithin_derivWithin_log_nonneg hpos hcont
    fun n _ hx ↦ hd.iteratedDerivWithin_nonneg hs n hx

/-- A smooth strictly positive function on `s` whose logarithmic derivative agrees on `s` with an
absolutely monotone function `g` on `s` is logarithmically absolutely monotone on `s`. -/
theorem isLogAbsolutelyMonotoneOn_of_absolutelyMonotoneOn_logDeriv
    {f g : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hpos : ∀ x ∈ s, 0 < f x) (hcont : ContDiffOn ℝ ∞ f s)
    (heq : Set.EqOn (derivWithin (fun t ↦ Real.log (f t)) s) g s)
    (hg : AbsolutelyMonotoneOn g s) :
    IsLogAbsolutelyMonotoneOn f s := by
  refine isLogAbsolutelyMonotoneOn_of_iteratedDerivWithin_derivWithin_log_nonneg hpos hcont ?_
  intro n x hx
  rw [iteratedDerivWithin_congr heq hx]
  exact hg.iteratedDerivWithin_nonneg hs n hx

/-- On a uniquely differentiable set `s`, `f` is logarithmically absolutely monotone on `s` if and
only if `f` is strictly positive and `C^∞` on `s` and `derivWithin (fun t ↦ Real.log (f t)) s` is
absolutely monotone on `s`. -/
theorem isLogAbsolutelyMonotoneOn_iff_absolutelyMonotoneOn_derivWithin_log
    {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsLogAbsolutelyMonotoneOn f s ↔
      (∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
        AbsolutelyMonotoneOn (derivWithin (fun t ↦ Real.log (f t)) s) s := by
  refine ⟨fun hf ↦ ⟨fun _ hx ↦ hf.pos hx, hf.contDiffOn, ?_⟩, ?_⟩
  · rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs]
    refine ⟨hf.contDiffOn_log.derivWithin hs le_rfl, fun n x hx ↦ ?_⟩
    rw [← iteratedDerivWithin_succ']
    exact hf.iteratedDerivWithin_log_nonneg (Nat.succ_pos n) hx
  · rintro ⟨hpos, hcont, hd⟩
    exact isLogAbsolutelyMonotoneOn_of_absolutelyMonotoneOn_derivWithin_log hs hpos hcont hd

/-- A smooth strictly positive function on `s` whose negated logarithmic derivative
`fun t ↦ -derivWithin (fun u ↦ Real.log (f u)) s t` is completely monotone on `s` is
logarithmically completely monotone on `s`. -/
theorem isLogCompletelyMonotoneOn_of_completelyMonotoneOn_neg_derivWithin_log
    {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hpos : ∀ x ∈ s, 0 < f x) (hcont : ContDiffOn ℝ ∞ f s)
    (hd : TauCeti.CompletelyMonotoneOn (fun t ↦ -derivWithin (fun u ↦ Real.log (f u)) s t) s) :
    IsLogCompletelyMonotoneOn f s := by
  refine ⟨hpos, hcont, fun n hn x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hcm := hd.neg_one_pow_mul_iteratedDerivWithin_nonneg hs m hx
  change 0 ≤ (-1 : ℝ) ^ m *
    iteratedDerivWithin m (-(derivWithin (fun u ↦ Real.log (f u)) s)) s x at hcm
  rw [iteratedDerivWithin_neg] at hcm
  have hmul : (-1 : ℝ) ^ (m + 1) * iteratedDerivWithin (m + 1) (fun u ↦ Real.log (f u)) s x =
      (-1 : ℝ) ^ m * -iteratedDerivWithin m (derivWithin (fun u ↦ Real.log (f u)) s) s x := by
    rw [iteratedDerivWithin_succ', pow_succ]; ring
  rw [hmul]
  exact hcm

/-- A smooth strictly positive function on `s` whose negated logarithmic derivative agrees on `s`
with a completely monotone function `g` on `s` is logarithmically completely monotone on `s`. -/
theorem isLogCompletelyMonotoneOn_of_completelyMonotoneOn_neg_logDeriv
    {f g : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hpos : ∀ x ∈ s, 0 < f x) (hcont : ContDiffOn ℝ ∞ f s)
    (heq : Set.EqOn (fun t ↦ -derivWithin (fun u ↦ Real.log (f u)) s t) g s)
    (hg : TauCeti.CompletelyMonotoneOn g s) :
    IsLogCompletelyMonotoneOn f s := by
  refine ⟨hpos, hcont, fun n hn x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hcm := hg.neg_one_pow_mul_iteratedDerivWithin_nonneg hs m hx
  rw [← iteratedDerivWithin_congr heq hx] at hcm
  change 0 ≤ (-1 : ℝ) ^ m *
    iteratedDerivWithin m (-(derivWithin (fun u ↦ Real.log (f u)) s)) s x at hcm
  rw [iteratedDerivWithin_neg] at hcm
  have hmul : (-1 : ℝ) ^ (m + 1) * iteratedDerivWithin (m + 1) (fun u ↦ Real.log (f u)) s x =
      (-1 : ℝ) ^ m * -iteratedDerivWithin m (derivWithin (fun u ↦ Real.log (f u)) s) s x := by
    rw [iteratedDerivWithin_succ', pow_succ]; ring
  rw [hmul]
  exact hcm

/-- On a uniquely differentiable set `s`, `f` is logarithmically completely monotone on `s` if and
only if `f` is strictly positive and `C^∞` on `s` and
`fun t ↦ -derivWithin (fun u ↦ Real.log (f u)) s t` is completely monotone on `s`. -/
theorem isLogCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_derivWithin_log
    {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsLogCompletelyMonotoneOn f s ↔
      (∀ x ∈ s, 0 < f x) ∧ ContDiffOn ℝ ∞ f s ∧
        TauCeti.CompletelyMonotoneOn
          (fun t ↦ -derivWithin (fun u ↦ Real.log (f u)) s t) s := by
  refine ⟨fun hf ↦ ⟨fun _ hx ↦ hf.pos hx, hf.contDiffOn, ?_⟩, ?_⟩
  · rw [TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg hs]
    refine ⟨(hf.contDiffOn_log.derivWithin hs le_rfl).neg, fun n x hx ↦ ?_⟩
    change 0 ≤ (-1 : ℝ) ^ n *
      iteratedDerivWithin n (-(derivWithin (fun u ↦ Real.log (f u)) s)) s x
    rw [iteratedDerivWithin_neg]
    have hmul : (-1 : ℝ) ^ n * -iteratedDerivWithin n
        (derivWithin (fun u ↦ Real.log (f u)) s) s x =
        (-1 : ℝ) ^ (n + 1) * iteratedDerivWithin (n + 1) (fun u ↦ Real.log (f u)) s x := by
      rw [iteratedDerivWithin_succ', pow_succ]; ring
    rw [hmul]
    exact hf.neg_one_pow_mul_iteratedDerivWithin_log_nonneg (Nat.succ_pos n) hx
  · rintro ⟨hpos, hcont, hd⟩
    exact isLogCompletelyMonotoneOn_of_completelyMonotoneOn_neg_derivWithin_log hs hpos hcont hd

/-! ### Core hierarchy and closure properties -/

/-- **LAM implies AM.** Every logarithmically absolutely monotone function on a uniquely
differentiable set `s` is absolutely monotone on `s`. -/
theorem IsLogAbsolutelyMonotoneOn.absolutelyMonotoneOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogAbsolutelyMonotoneOn f s) :
    AbsolutelyMonotoneOn f s := by
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs]
  refine ⟨hf.contDiffOn, ?_⟩
  let g : ℝ → ℝ := fun t ↦ Real.log (f t)
  have hcd_dg : ContDiffOn ℝ ∞ (derivWithin g s) s := hf.contDiffOn_log.derivWithin hs le_rfl
  have hderiv_eq : Set.EqOn (derivWithin f s) (f * derivWithin g s) s := fun y hy ↦ by
    have hdiff : DifferentiableWithinAt ℝ f s y :=
      (hf.contDiffOn.differentiableOn (by simp)) y hy
    have hlog : derivWithin g s y = derivWithin f s y / f y :=
      derivWithin.log hdiff (hf.ne_zero hy) (hs y hy)
    dsimp only [Pi.mul_apply]
    rw [hlog, mul_div_cancel₀ _ (hf.ne_zero hy)]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    cases n with
    | zero =>
      rw [iteratedDerivWithin_zero]
      exact hf.nonneg hx
    | succ m =>
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv_eq hx]
      have hfm : ContDiffWithinAt ℝ m f s x := (hf.contDiffOn x hx).of_le (by exact_mod_cast le_top)
      have hdm : ContDiffWithinAt ℝ m (derivWithin g s) s x :=
        (hcd_dg x hx).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_mul hx hs hfm hdm]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have him : i < m + 1 := Nat.lt_succ_iff.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih i him x hx)) ?_
      rw [← iteratedDerivWithin_succ']
      exact hf.iteratedDerivWithin_log_nonneg (Nat.succ_pos _) hx

/-- **LCM implies CM.** Every logarithmically completely monotone function on a uniquely
differentiable set `s` is completely monotone on `s`. -/
theorem IsLogCompletelyMonotoneOn.completelyMonotoneOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogCompletelyMonotoneOn f s) :
    TauCeti.CompletelyMonotoneOn f s := by
  rw [TauCeti.completelyMonotoneOn_iff_absolutelyMonotoneOn_comp_neg]
  exact (hf.comp_neg).absolutelyMonotoneOn (uniqueDiffOn_neg hs)

/-- Every function logarithmically completely monotone on `[0, ∞)` is completely monotone on
`[0, ∞)`. -/
theorem IsLogCompletelyMonotoneOn.isCompletelyMonotone {f : ℝ → ℝ}
    (hf : IsLogCompletelyMonotoneOn f (Ici 0)) : TauCeti.IsCompletelyMonotone f :=
  TauCeti.isCompletelyMonotone_iff_completelyMonotoneOn.mpr
    (hf.completelyMonotoneOn (uniqueDiffOn_Ici 0))

/-- Every function logarithmically completely monotone on `(0, ∞)` is completely monotone on
`(0, ∞)`. -/
theorem IsLogCompletelyMonotoneOn.isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsLogCompletelyMonotoneOn f (Ioi 0)) : TauCeti.IsCompletelyMonotoneOnIoi f :=
  TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn.mpr
    (hf.completelyMonotoneOn (uniqueDiffOn_Ioi 0))

/-- Every function logarithmically completely monotone on `[0, ∞)` satisfies
`TauCeti.IsContinuousCompletelyMonotoneOnIoi`. -/
theorem IsLogCompletelyMonotoneOn.isContinuousCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsLogCompletelyMonotoneOn f (Ici 0)) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi f :=
  TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone hf.isCompletelyMonotone

/-- A positive constant function is logarithmically completely monotone on any set. -/
theorem isLogCompletelyMonotoneOn_const {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    IsLogCompletelyMonotoneOn (fun _ ↦ c) s := by
  refine ⟨fun _ _ ↦ hc, contDiffOn_const, fun n hn x _ ↦ ?_⟩
  rw [iteratedDerivWithin_const,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hn), mul_zero]

/-- A positive constant function is logarithmically absolutely monotone on any set. -/
theorem isLogAbsolutelyMonotoneOn_const {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    IsLogAbsolutelyMonotoneOn (fun _ ↦ c) s := by
  refine ⟨fun _ _ ↦ hc, contDiffOn_const, fun n hn x _ ↦ ?_⟩
  rw [iteratedDerivWithin_const,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hn)]

/-- The exponential `t ↦ Real.exp (-a * t)` with `0 ≤ a` is logarithmically completely monotone
on any uniquely differentiable set. -/
theorem isLogCompletelyMonotoneOn_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    IsLogCompletelyMonotoneOn (fun t ↦ Real.exp (-a * t)) s := by
  refine isLogCompletelyMonotoneOn_of_contDiff hs (fun _ _ ↦ Real.exp_pos _) (by fun_prop) ?_
  intro n hn x _
  have hlog : (fun t : ℝ ↦ Real.log (Real.exp (-a * t))) = fun t ↦ -a * t := by
    ext t; exact Real.log_exp _
  rw [hlog]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  cases m with
  | zero =>
    rw [pow_one, iteratedDeriv_one]
    have hd : deriv (fun t : ℝ ↦ -a * t) x = -a := by simp
    rw [hd]; linarith
  | succ k =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd1 : deriv (fun t : ℝ ↦ -a * t) = fun _ ↦ -a := by ext t; simp
    have hd2 : deriv (fun _ : ℝ ↦ -a) = 0 := by ext t; simp
    rw [hd1, hd2, iteratedDeriv_const_zero, mul_zero]

/-- The exponential `t ↦ Real.exp (a * t)` with `0 ≤ a` is logarithmically absolutely monotone
on any uniquely differentiable set. -/
theorem isLogAbsolutelyMonotoneOn_exp_mul {a : ℝ} (ha : 0 ≤ a) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    IsLogAbsolutelyMonotoneOn (fun t ↦ Real.exp (a * t)) s := by
  rw [isLogAbsolutelyMonotoneOn_iff_isLogCompletelyMonotoneOn_comp_neg]
  have heq : (fun u ↦ Real.exp (a * -u)) = fun u ↦ Real.exp (-a * u) := by
    ext u; ring_nf
  rw [heq]
  exact isLogCompletelyMonotoneOn_exp_neg_mul ha (uniqueDiffOn_neg hs)

/-- Product of two logarithmically absolutely monotone functions on a uniquely differentiable
set. -/
theorem IsLogAbsolutelyMonotoneOn.mul {f g : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : IsLogAbsolutelyMonotoneOn f s) (hg : IsLogAbsolutelyMonotoneOn g s) :
    IsLogAbsolutelyMonotoneOn (f * g) s := by
  refine ⟨fun x hx ↦ mul_pos (hf.pos hx) (hg.pos hx), hf.contDiffOn.mul hg.contDiffOn, ?_⟩
  intro n hn x hx
  have heq : Set.EqOn (fun t ↦ Real.log ((f * g) t))
      (fun t ↦ Real.log (f t) + Real.log (g t)) s := fun t ht ↦ by
    dsimp only [Pi.mul_apply]
    exact Real.log_mul (hf.ne_zero ht) (hg.ne_zero ht)
  rw [iteratedDerivWithin_congr heq hx,
    iteratedDerivWithin_fun_add hx hs
      ((hf.contDiffOn_log x hx).of_le (by exact_mod_cast le_top))
      ((hg.contDiffOn_log x hx).of_le (by exact_mod_cast le_top))]
  exact add_nonneg (hf.iteratedDerivWithin_log_nonneg hn hx)
    (hg.iteratedDerivWithin_log_nonneg hn hx)

/-- Product of two logarithmically completely monotone functions on a uniquely differentiable
set. -/
theorem IsLogCompletelyMonotoneOn.mul {f g : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : IsLogCompletelyMonotoneOn f s) (hg : IsLogCompletelyMonotoneOn g s) :
    IsLogCompletelyMonotoneOn (f * g) s := by
  rw [isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg]
  exact (hf.comp_neg).mul (uniqueDiffOn_neg hs) (hg.comp_neg)

/-- Positive scalar multiple of a logarithmically absolutely monotone function. -/
theorem IsLogAbsolutelyMonotoneOn.const_mul {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) (hc : 0 < c) :
    IsLogAbsolutelyMonotoneOn (fun t ↦ c * f t) s := by
  refine ⟨fun x hx ↦ mul_pos hc (hf.pos hx), hf.contDiffOn.const_smul c, ?_⟩
  intro n hn x hx
  have heq : Set.EqOn (fun t ↦ Real.log (c * f t))
      (fun t ↦ Real.log c + Real.log (f t)) s := fun t ht ↦ by
    dsimp only; exact Real.log_mul hc.ne' (hf.ne_zero ht)
  rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_const_add hn]
  exact hf.iteratedDerivWithin_log_nonneg hn hx

/-- Positive scalar multiple of a logarithmically completely monotone function. -/
theorem IsLogCompletelyMonotoneOn.const_mul {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) (hc : 0 < c) :
    IsLogCompletelyMonotoneOn (fun t ↦ c * f t) s := by
  rw [isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg]
  exact (hf.comp_neg).const_mul hc

/-- Natural-number powers preserve logarithmic absolute monotonicity on any set. -/
theorem IsLogAbsolutelyMonotoneOn.pow {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) (k : ℕ) :
    IsLogAbsolutelyMonotoneOn (fun t ↦ f t ^ k) s := by
  refine ⟨fun x hx ↦ pow_pos (hf.pos hx) k, hf.contDiffOn.pow k, ?_⟩
  intro n hn x hx
  have heq : Set.EqOn (fun t ↦ Real.log (f t ^ k)) (fun t ↦ (k : ℝ) * Real.log (f t)) s :=
    fun t _ ↦ Real.log_pow (f t) k
  rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_const_mul_field]
  exact mul_nonneg (Nat.cast_nonneg k) (hf.iteratedDerivWithin_log_nonneg hn hx)

/-- Natural-number powers preserve logarithmic complete monotonicity on any set. -/
theorem IsLogCompletelyMonotoneOn.pow {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) (k : ℕ) :
    IsLogCompletelyMonotoneOn (fun t ↦ f t ^ k) s := by
  rw [isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg]
  exact (hf.comp_neg).pow k

/-- Nonnegative real powers preserve logarithmic absolute monotonicity on any set. -/
theorem IsLogAbsolutelyMonotoneOn.rpow {f : ℝ → ℝ} {s : Set ℝ} {p : ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f s) (hp : 0 ≤ p) :
    IsLogAbsolutelyMonotoneOn (fun t ↦ f t ^ p) s := by
  have hcd : ContDiffOn ℝ ∞ (fun t ↦ f t ^ p) s := by
    have hfun : Set.EqOn (fun t ↦ f t ^ p) (fun t ↦ Real.exp (Real.log (f t) * p)) s :=
      fun t ht ↦ Real.rpow_def_of_pos (hf.pos ht) p
    exact (Real.contDiff_exp.comp_contDiffOn (hf.contDiffOn_log.mul contDiffOn_const)).congr hfun
  refine ⟨fun x hx ↦ Real.rpow_pos_of_pos (hf.pos hx) p, hcd, ?_⟩
  intro n hn x hx
  have heq : Set.EqOn (fun t ↦ Real.log (f t ^ p)) (fun t ↦ p * Real.log (f t)) s :=
    fun t ht ↦ by dsimp only; rw [Real.log_rpow (hf.pos ht)]
  rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_const_mul_field]
  exact mul_nonneg hp (hf.iteratedDerivWithin_log_nonneg hn hx)

/-- Nonnegative real powers preserve logarithmic complete monotonicity on any set. -/
theorem IsLogCompletelyMonotoneOn.rpow {f : ℝ → ℝ} {s : Set ℝ} {p : ℝ}
    (hf : IsLogCompletelyMonotoneOn f s) (hp : 0 ≤ p) :
    IsLogCompletelyMonotoneOn (fun t ↦ f t ^ p) s := by
  rw [isLogCompletelyMonotoneOn_iff_isLogAbsolutelyMonotoneOn_comp_neg]
  exact (hf.comp_neg).rpow hp

/-! ### Turán–Fink log-convexity inequalities -/

/-- **Turán–Fink inequality on `[0, ∞)` for LCM functions.** For every `f` logarithmically
completely monotone on `[0, ∞)`, every `n : ℕ`, and every `t ≥ 0`,
`(iteratedDerivWithin (n + 1) f (Ici 0) t) ^ 2 ≤
  iteratedDerivWithin n f (Ici 0) t * iteratedDerivWithin (n + 2) f (Ici 0) t`. -/
theorem IsLogCompletelyMonotoneOn.sq_iteratedDerivWithin_succ_le {f : ℝ → ℝ}
    (hf : IsLogCompletelyMonotoneOn f (Ici 0)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (iteratedDerivWithin (n + 1) f (Ici 0) t) ^ 2 ≤
      iteratedDerivWithin n f (Ici 0) t * iteratedDerivWithin (n + 2) f (Ici 0) t :=
  hf.isCompletelyMonotone.sq_iteratedDerivWithin_succ_le n ht

/-- Second-order specialization `n = 0` of
`IsLogCompletelyMonotoneOn.sq_iteratedDerivWithin_succ_le` on `[0, ∞)`:
`(derivWithin f (Ici 0) t) ^ 2 ≤ f t * iteratedDerivWithin 2 f (Ici 0) t`. -/
theorem IsLogCompletelyMonotoneOn.sq_derivWithin_le_mul_iteratedDerivWithin_two {f : ℝ → ℝ}
    (hf : IsLogCompletelyMonotoneOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (derivWithin f (Ici 0) t) ^ 2 ≤ f t * iteratedDerivWithin 2 f (Ici 0) t :=
  hf.isCompletelyMonotone.sq_derivWithin_le_mul_iteratedDerivWithin_two ht

/-- **Shifted Turán–Fink inequality for LCM functions.** If `f` is logarithmically completely
monotone on a uniquely differentiable set `s` containing `[c, ∞)`, then the iterated derivatives
within `s` at `c` are log-convex. -/
theorem IsLogCompletelyMonotoneOn.sq_iteratedDerivWithin_succ_le_of_add {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogCompletelyMonotoneOn f s) {c : ℝ}
    (hc : ∀ t : ℝ, 0 ≤ t → c + t ∈ s) (n : ℕ) :
    (iteratedDerivWithin (n + 1) f s c) ^ 2 ≤
      iteratedDerivWithin n f s c * iteratedDerivWithin (n + 2) f s c := by
  have hmap : MapsTo (fun t ↦ t + c) (Ici 0) s := fun t ht ↦ by
    dsimp only; rw [add_comm]; exact hc t ht
  have hg : IsLogCompletelyMonotoneOn (fun t ↦ f (t + c)) (Ici 0) :=
    hf.comp_add_const (uniqueDiffOn_Ici 0) hs hmap
  have hbase := hg.sq_iteratedDerivWithin_succ_le n le_rfl
  have hsub : c +ᵥ Ici (0 : ℝ) ⊆ s := by
    rintro y ⟨t, ht, rfl⟩; dsimp only; rw [vadd_eq_add]; exact hc t ht
  have hid (k : ℕ) : iteratedDerivWithin k (fun t ↦ f (t + c)) (Ici 0) 0 =
      iteratedDerivWithin k f s c := by
    have heq : iteratedDerivWithin k (fun t ↦ f (t + c)) (Ici 0) 0 =
        iteratedDerivWithin k f (c +ᵥ Ici (0 : ℝ)) (0 + c) :=
      congrFun (iteratedDerivWithin_comp_add_const (n := k) (f := f) (s := Ici 0) c) 0
    rw [heq, zero_add]
    exact iteratedDerivWithin_subset hf.contDiffOn (uniqueDiffOn_vadd c (uniqueDiffOn_Ici 0)) hs
      hsub k ⟨0, le_rfl, by simp [vadd_eq_add]⟩
  simpa only [hid (n + 1), hid n, hid (n + 2)] using hbase

/-- **Open-neighborhood Turán–Fink inequality for LCM functions.** When `s ∈ 𝓝 c` contains
`[c, ∞)`, the ordinary iterated derivatives at `c` satisfy
`(iteratedDeriv (n + 1) f c) ^ 2 ≤ iteratedDeriv n f c * iteratedDeriv (n + 2) f c`. -/
theorem IsLogCompletelyMonotoneOn.sq_iteratedDeriv_succ_le {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogCompletelyMonotoneOn f s) {c : ℝ}
    (hcs : s ∈ 𝓝 c) (hc : ∀ t : ℝ, 0 ≤ t → c + t ∈ s) (n : ℕ) :
    (iteratedDeriv (n + 1) f c) ^ 2 ≤ iteratedDeriv n f c * iteratedDeriv (n + 2) f c := by
  have heq (k : ℕ) : iteratedDerivWithin k f s c = iteratedDeriv k f c :=
    iteratedDerivWithin_eq_iteratedDeriv hs
      ((hf.contDiffOn.contDiffAt hcs).of_le (by exact_mod_cast le_top)) (mem_of_mem_nhds hcs)
  have h := hf.sq_iteratedDerivWithin_succ_le_of_add hs hc n
  rwa [heq (n + 1), heq n, heq (n + 2)] at h

/-- Specialization `n = 0` of `IsLogCompletelyMonotoneOn.sq_iteratedDeriv_succ_le`. -/
theorem IsLogCompletelyMonotoneOn.sq_deriv_le_mul_iteratedDeriv_two {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogCompletelyMonotoneOn f s) {c : ℝ}
    (hcs : s ∈ 𝓝 c) (hc : ∀ t : ℝ, 0 ≤ t → c + t ∈ s) :
    (deriv f c) ^ 2 ≤ f c * iteratedDeriv 2 f c := by
  simpa only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    hf.sq_iteratedDeriv_succ_le hs hcs hc 0

/-- Turán–Fink inequality for LCM functions on an open ray `(a, ∞)`. -/
theorem IsLogCompletelyMonotoneOn.sq_iteratedDeriv_succ_le_of_Ioi {f : ℝ → ℝ} {a c : ℝ}
    (hf : IsLogCompletelyMonotoneOn f (Ioi a)) (hac : a < c) (n : ℕ) :
    (iteratedDeriv (n + 1) f c) ^ 2 ≤ iteratedDeriv n f c * iteratedDeriv (n + 2) f c :=
  hf.sq_iteratedDeriv_succ_le (uniqueDiffOn_Ioi a) (isOpen_Ioi.mem_nhds hac)
    (fun _ ht ↦ mem_Ioi.mpr (by linarith)) n

/-- **Shifted Turán–Fink inequality for LAM functions.** If `f` is logarithmically absolutely
monotone on a uniquely differentiable set `s` containing `(-∞, c]`, then the iterated derivatives
within `s` at `c` satisfy
`(iteratedDerivWithin (n + 1) f s c) ^ 2 ≤
  iteratedDerivWithin n f s c * iteratedDerivWithin (n + 2) f s c`. -/
theorem IsLogAbsolutelyMonotoneOn.sq_iteratedDerivWithin_succ_le {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogAbsolutelyMonotoneOn f s) {c : ℝ}
    (hc : ∀ t : ℝ, 0 ≤ t → c - t ∈ s) (n : ℕ) :
    (iteratedDerivWithin (n + 1) f s c) ^ 2 ≤
      iteratedDerivWithin n f s c * iteratedDerivWithin (n + 2) f s c := by
  have hmap : MapsTo (fun t ↦ c - t) (Ici 0) s := fun t ht ↦ hc t ht
  have hg : IsLogCompletelyMonotoneOn (fun t ↦ f (c - t)) (Ici 0) :=
    hf.comp_const_sub (uniqueDiffOn_Ici 0) hs hmap
  have hbase := hg.sq_iteratedDerivWithin_succ_le n le_rfl
  have hsub : c +ᵥ -(Ici (0 : ℝ)) ⊆ s := by
    rintro y ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ -t := by simpa using ht
    simpa [vadd_eq_add, sub_eq_add_neg] using hc (-t) ht0
  have hid (k : ℕ) : iteratedDerivWithin k (fun t ↦ f (c - t)) (Ici 0) 0 =
      (-1 : ℝ) ^ k * iteratedDerivWithin k f s c := by
    have heq : iteratedDerivWithin k (fun t ↦ f (c - t)) (Ici 0) 0 =
        (-1 : ℝ) ^ k * iteratedDerivWithin k f (c +ᵥ -(Ici (0 : ℝ))) (c - 0) := by
      simpa [smul_eq_mul] using
        congrFun (iteratedDerivWithin_comp_const_sub (n := k) (f := f) (s := Ici 0) c) 0
    rw [heq, sub_zero]
    congr 1
    exact iteratedDerivWithin_subset hf.contDiffOn
      (uniqueDiffOn_vadd c (uniqueDiffOn_neg (uniqueDiffOn_Ici 0))) hs hsub k
      ⟨0, by simp, by simp [vadd_eq_add]⟩
  rw [hid (n + 1), hid n, hid (n + 2)] at hbase
  have hsign1 : ((-1 : ℝ) ^ (n + 1) * iteratedDerivWithin (n + 1) f s c) ^ 2 =
      (iteratedDerivWithin (n + 1) f s c) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * (n + 1) by ring, pow_mul]; norm_num
  have hsign2 : ((-1 : ℝ) ^ n * iteratedDerivWithin n f s c) *
      ((-1 : ℝ) ^ (n + 2) * iteratedDerivWithin (n + 2) f s c) =
      iteratedDerivWithin n f s c * iteratedDerivWithin (n + 2) f s c := by
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 2) = 1 := by
      rw [← pow_add, show n + (n + 2) = 2 * (n + 1) by ring, pow_mul]; norm_num
    calc
      (-1 : ℝ) ^ n * iteratedDerivWithin n f s c *
          ((-1 : ℝ) ^ (n + 2) * iteratedDerivWithin (n + 2) f s c)
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 2)) *
              (iteratedDerivWithin n f s c * iteratedDerivWithin (n + 2) f s c) := by ring
      _ = iteratedDerivWithin n f s c * iteratedDerivWithin (n + 2) f s c := by rw [hpow, one_mul]
  rwa [hsign1, hsign2] at hbase

/-- Specialization `n = 0` of `IsLogAbsolutelyMonotoneOn.sq_iteratedDerivWithin_succ_le`. -/
theorem IsLogAbsolutelyMonotoneOn.sq_derivWithin_le_mul_iteratedDerivWithin_two
    {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hf : IsLogAbsolutelyMonotoneOn f s)
    {c : ℝ} (hc : ∀ t : ℝ, 0 ≤ t → c - t ∈ s) :
    (derivWithin f s c) ^ 2 ≤ f c * iteratedDerivWithin 2 f s c := by
  simpa only [zero_add, iteratedDerivWithin_zero, iteratedDerivWithin_one] using
    hf.sq_iteratedDerivWithin_succ_le hs hc 0

/-- **Open-neighborhood Turán–Fink inequality for LAM functions.** When `s ∈ 𝓝 c` contains
`(-∞, c]`, the ordinary iterated derivatives at `c` satisfy
`(iteratedDeriv (n + 1) f c) ^ 2 ≤ iteratedDeriv n f c * iteratedDeriv (n + 2) f c`. -/
theorem IsLogAbsolutelyMonotoneOn.sq_iteratedDeriv_succ_le {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogAbsolutelyMonotoneOn f s) {c : ℝ}
    (hcs : s ∈ 𝓝 c) (hc : ∀ t : ℝ, 0 ≤ t → c - t ∈ s) (n : ℕ) :
    (iteratedDeriv (n + 1) f c) ^ 2 ≤ iteratedDeriv n f c * iteratedDeriv (n + 2) f c := by
  have heq (k : ℕ) : iteratedDerivWithin k f s c = iteratedDeriv k f c :=
    iteratedDerivWithin_eq_iteratedDeriv hs
      ((hf.contDiffOn.contDiffAt hcs).of_le (by exact_mod_cast le_top)) (mem_of_mem_nhds hcs)
  have h := hf.sq_iteratedDerivWithin_succ_le hs hc n
  rwa [heq (n + 1), heq n, heq (n + 2)] at h

/-- Specialization `n = 0` of `IsLogAbsolutelyMonotoneOn.sq_iteratedDeriv_succ_le`. -/
theorem IsLogAbsolutelyMonotoneOn.sq_deriv_le_mul_iteratedDeriv_two {f : ℝ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hf : IsLogAbsolutelyMonotoneOn f s) {c : ℝ}
    (hcs : s ∈ 𝓝 c) (hc : ∀ t : ℝ, 0 ≤ t → c - t ∈ s) :
    (deriv f c) ^ 2 ≤ f c * iteratedDeriv 2 f c := by
  simpa only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    hf.sq_iteratedDeriv_succ_le hs hcs hc 0

/-- Turán–Fink inequality for LAM functions on an open left ray `(-∞, b)`. -/
theorem IsLogAbsolutelyMonotoneOn.sq_iteratedDeriv_succ_le_of_Iio {f : ℝ → ℝ} {b c : ℝ}
    (hf : IsLogAbsolutelyMonotoneOn f (Iio b)) (hcb : c < b) (n : ℕ) :
    (iteratedDeriv (n + 1) f c) ^ 2 ≤ iteratedDeriv n f c * iteratedDeriv (n + 2) f c :=
  hf.sq_iteratedDeriv_succ_le (uniqueDiffOn_Iio b) (isOpen_Iio.mem_nhds hcb)
    (fun _ ht ↦ mem_Iio.mpr (by linarith)) n

/-! ### Sharpness witnesses: CM does not imply LCM, and AM does not imply LAM -/

private lemma deriv_log_half_add_exp_neg :
    deriv (fun t : ℝ ↦ Real.log (1 / 2 + Real.exp (-t))) =
      fun t : ℝ ↦ -1 + (1 + 2 * Real.exp (-t))⁻¹ := by
  ext x
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 / 2 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x |>.neg.exp).const_add (1 / 2 : ℝ)
  have hpos : (1 / 2 + Real.exp (-x) : ℝ) ≠ 0 := by positivity
  have hden : (1 + 2 * Real.exp (-x) : ℝ) ≠ 0 := by positivity
  rw [(hexp.log hpos).deriv]
  field_simp [hpos, hden]
  ring

private lemma deriv_inv_one_add_two_exp_neg :
    deriv (fun t : ℝ ↦ -1 + (1 + 2 * Real.exp (-t))⁻¹) =
      fun t : ℝ ↦ 2 * Real.exp (-t) / (1 + 2 * Real.exp (-t)) ^ 2 := by
  ext x
  have hden_deriv : HasDerivAt (fun t : ℝ ↦ 1 + 2 * Real.exp (-t)) (-2 * Real.exp (-x)) x := by
    have h1 := ((hasDerivAt_id x).neg.exp.const_mul (2 : ℝ)).const_add (1 : ℝ)
    simpa [mul_neg, neg_mul] using h1
  have hden : (1 + 2 * Real.exp (-x) : ℝ) ≠ 0 := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ -1 + (1 + 2 * Real.exp (-t))⁻¹)
      (-(-2 * Real.exp (-x)) / (1 + 2 * Real.exp (-x)) ^ 2) x := by
    simpa using (hden_deriv.inv hden).const_add (-1 : ℝ)
  rw [hinv.deriv]
  ring

private lemma iteratedDeriv_three_log_half_add_exp_neg_zero :
    iteratedDeriv 3 (fun t : ℝ ↦ Real.log (1 / 2 + Real.exp (-t))) 0 = 2 / 27 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_log_half_add_exp_neg, deriv_inv_one_add_two_exp_neg]
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-t)) (-2 : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_mul (2 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * Real.exp (-t)) (-2 : ℝ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.exp).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + 2 * Real.exp (-t)) ^ 2) (-12 : ℝ) 0 := by
    have hmul := h1.mul h1
    simp only [← sq] at hmul
    convert hmul using 1
    norm_num
  have hq : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (-t) / (1 + 2 * Real.exp (-t)) ^ 2)
      (2 / 27 : ℝ) 0 := by
    have hmul := hnum.mul (hden.inv (by norm_num))
    simp only [← div_eq_mul_inv] at hmul
    convert hmul using 1
    norm_num
  rw [hq.deriv]

/-- `t ↦ 1 / 2 + Real.exp (-t)` is completely monotone and strictly positive on `[0, ∞)`, yet is
not logarithmically completely monotone on `[0, ∞)` since `(-1)^3 (log f)'''(0) = -2/27 < 0`. -/
theorem not_isLogCompletelyMonotoneOn_half_add_exp_neg :
    ¬ IsLogCompletelyMonotoneOn (fun t : ℝ ↦ 1 / 2 + Real.exp (-t)) (Ici 0) := by
  intro hcm
  have hsign := hcm.neg_one_pow_mul_iteratedDerivWithin_log_nonneg (n := 3) (by decide)
    (mem_Ici.mpr le_rfl)
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.log (1 / 2 + Real.exp (-t))) := by
    refine ContDiff.log (by fun_prop) fun t ↦ ?_; positivity
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hcd.contDiffAt.of_le (by simp)) (mem_Ici.mpr le_rfl),
    iteratedDeriv_three_log_half_add_exp_neg_zero] at hsign
  norm_num at hsign

private lemma isCompletelyMonotone_half_add_exp_neg :
    TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ 1 / 2 + Real.exp (-t)) := by
  have h1 : TauCeti.IsCompletelyMonotone (fun _ : ℝ ↦ (1 / 2 : ℝ)) :=
    TauCeti.isCompletelyMonotone_const (by norm_num)
  have h2 : TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ Real.exp (-t)) := by
    simpa only [neg_one_mul] using TauCeti.isCompletelyMonotone_exp_neg_mul zero_le_one
  exact h1.add h2

/-- **Strict inclusion witness (CM does not imply LCM).** There exists a strictly positive
completely monotone function on `[0, ∞)` that is not logarithmically completely monotone on
`[0, ∞)`. -/
theorem exists_completelyMonotone_not_isLogCompletelyMonotoneOn :
    ∃ f : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < f t) ∧
      TauCeti.IsCompletelyMonotone f ∧ ¬ IsLogCompletelyMonotoneOn f (Ici 0) :=
  ⟨fun t ↦ 1 / 2 + Real.exp (-t), fun _ _ ↦ by positivity,
    isCompletelyMonotone_half_add_exp_neg, not_isLogCompletelyMonotoneOn_half_add_exp_neg⟩

/-- `t ↦ 1 / 2 + Real.exp t` is strictly positive and absolutely monotone on `(-∞, 0]`, yet is not
logarithmically absolutely monotone on `(-∞, 0]`. -/
theorem not_isLogAbsolutelyMonotoneOn_half_add_exp :
    ¬ IsLogAbsolutelyMonotoneOn (fun t : ℝ ↦ 1 / 2 + Real.exp t) (Iic 0) := by
  intro ham
  apply not_isLogCompletelyMonotoneOn_half_add_exp_neg
  have hlam : IsLogCompletelyMonotoneOn (fun t : ℝ ↦ 1 / 2 + Real.exp (-t)) (-Iic (0 : ℝ)) := by
    simpa [Function.comp_def] using ham.comp_neg
  simpa using hlam

/-- **Strict inclusion witness (AM does not imply LAM).** There exists a strictly positive
absolutely monotone function on `(-∞, 0]` that is not logarithmically absolutely monotone on
`(-∞, 0]`. -/
theorem exists_absolutelyMonotoneOn_not_isLogAbsolutelyMonotoneOn :
    ∃ f : ℝ → ℝ, (∀ t ∈ Iic (0 : ℝ), 0 < f t) ∧
      AbsolutelyMonotoneOn f (Iic 0) ∧ ¬ IsLogAbsolutelyMonotoneOn f (Iic 0) := by
  refine ⟨fun t ↦ 1 / 2 + Real.exp t, fun _ _ ↦ by positivity, ?_,
    not_isLogAbsolutelyMonotoneOn_half_add_exp⟩
  have hcm := isCompletelyMonotone_half_add_exp_neg
  rw [TauCeti.isCompletelyMonotone_iff_completelyMonotoneOn,
    TauCeti.completelyMonotoneOn_iff_absolutelyMonotoneOn_comp_neg] at hcm
  simpa using hcm

end Real
