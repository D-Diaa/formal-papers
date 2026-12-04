module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Generalized Hyper-Lambert Towers and Generating Maps

This module defines the iterated exponential power towers `Complex.hyperLambertTower` (finite list
parameterization) and `Complex.hyperLambertSeq` (sequential indexing $F_1 = 1$,
$F_{n+1} = e^{f_n F_n}$), the generalized hyper-Lambert generating maps
`Complex.hyperLambertGen` ($G(f_1, \dots, f_n; z) = z \cdot F_{n+1}(z)$), and the multivalued
preimage relation `Complex.hyperLambertPreimage`.

We establish non-vanishing, closed forms for orders $n = 0, 1, 2$, analyticity and complex
differentiability on open sets and at points, the nonzero derivative at the origin
`Complex.deriv_hyperLambertGen_zero`, and a concrete witness showing that parameter order matters
for $n \ge 2$ (`Complex.hyperLambertGen_pair_ne_comm`).

## Main declarations

* `Complex.hyperLambertTower`, `Complex.hyperLambertTower_def`, `Complex.hyperLambertTower_nil`,
  `Complex.hyperLambertTower_cons`, `Complex.hyperLambertTower_singleton`,
  `Complex.hyperLambertTower_pair`, `Complex.hyperLambertTower_ne_zero`.
* `Complex.hyperLambertSeq`, `Complex.hyperLambertSeq_def`, `Complex.hyperLambertSeq_zero`,
  `Complex.hyperLambertSeq_succ`, `Complex.hyperLambertSeq_ne_zero`,
  `Complex.hyperLambertSeq_eq_hyperLambertTower`.
* `Complex.hyperLambertGen`, `Complex.hyperLambertGen_def`, `Complex.hyperLambertGen_nil`,
  `Complex.hyperLambertGen_singleton`, `Complex.hyperLambertGen_pair`,
  `Complex.hyperLambertGen_zero`, `Complex.hyperLambertGen_eq_zero_iff`.
* `Complex.hyperLambertPreimage`, `Complex.hyperLambertPreimage_def`,
  `Complex.mem_hyperLambertPreimage_iff`, `Complex.zero_mem_hyperLambertPreimage_zero`,
  `Complex.hyperLambertPreimage_zero`.
* `Complex.analyticAt_hyperLambertTower`, `Complex.differentiableAt_hyperLambertTower`,
  `Complex.analyticOnNhd_hyperLambertTower`, `Complex.differentiableOn_hyperLambertTower`,
  `Complex.analyticAt_hyperLambertGen`, `Complex.differentiableAt_hyperLambertGen`,
  `Complex.analyticOnNhd_hyperLambertGen`, `Complex.differentiableOn_hyperLambertGen`,
  `Complex.hasDerivAt_hyperLambertGen_zero`, `Complex.deriv_hyperLambertGen_zero`,
  `Complex.deriv_hyperLambertGen_zero_ne_zero`.
* `Complex.hyperLambertGen_pair_ne_comm`: concrete non-commutativity witness for order $n = 2$.
-/

public section

open Filter Set Topology

namespace Complex

/-! ### Iterated Exponential Towers and Generating Maps -/

/-- The iterated exponential power tower $F(f_1, \dots, f_n; z)$ defined recursively on a finite
list of complex functions by `hyperLambertTower [] z = 1` and
`hyperLambertTower (f :: fs) z = Complex.exp (f z * hyperLambertTower fs z)`. -/
noncomputable def hyperLambertTower : List (ℂ → ℂ) → ℂ → ℂ
  | [], _ => 1
  | f :: fs, z => Complex.exp (f z * hyperLambertTower fs z)

/-- Definitional unfolding of `Complex.hyperLambertTower`. -/
theorem hyperLambertTower_def (fs : List (ℂ → ℂ)) (z : ℂ) :
    hyperLambertTower fs z =
      match fs with
      | [] => 1
      | f :: fs' => Complex.exp (f z * hyperLambertTower fs' z) := by
  cases fs <;> rfl

/-- Base case for `Complex.hyperLambertTower` on the empty list. -/
@[simp, grind =]
theorem hyperLambertTower_nil (z : ℂ) : hyperLambertTower [] z = 1 := by
  rfl

/-- Recursive step for `Complex.hyperLambertTower`. -/
@[simp, grind =]
theorem hyperLambertTower_cons (f : ℂ → ℂ) (fs : List (ℂ → ℂ)) (z : ℂ) :
    hyperLambertTower (f :: fs) z = Complex.exp (f z * hyperLambertTower fs z) := by
  rfl

/-- Single-parameter evaluation of `Complex.hyperLambertTower`. -/
theorem hyperLambertTower_singleton (f : ℂ → ℂ) (z : ℂ) :
    hyperLambertTower [f] z = Complex.exp (f z) := by
  simp

/-- Two-parameter evaluation of `Complex.hyperLambertTower`. -/
theorem hyperLambertTower_pair (f₂ f₁ : ℂ → ℂ) (z : ℂ) :
    hyperLambertTower [f₂, f₁] z = Complex.exp (f₂ z * Complex.exp (f₁ z)) := by
  simp

/-- Every value of `Complex.hyperLambertTower` is nonzero. -/
@[simp]
theorem hyperLambertTower_ne_zero (fs : List (ℂ → ℂ)) (z : ℂ) :
    hyperLambertTower fs z ≠ 0 := by
  cases fs with
  | nil => simp
  | cons f fs => exact Complex.exp_ne_zero _

/-- Sequential 0-indexed hyper-Lambert tower: `hyperLambertSeq f 0 z = 1` and
`hyperLambertSeq f (n + 1) z = Complex.exp (f n z * hyperLambertSeq f n z)`.
In 1-based indexing $F_1 = 1$, $F_{k+1} = e^{f_k F_k}$, $F_{n+1}(z)$ equals
`hyperLambertSeq (fun k ↦ f (k + 1)) n z`. -/
noncomputable def hyperLambertSeq (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | n + 1, z => Complex.exp (f n z * hyperLambertSeq f n z)

/-- Definitional unfolding of `Complex.hyperLambertSeq`. -/
theorem hyperLambertSeq_def (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    hyperLambertSeq f n z =
      match n with
      | 0 => 1
      | k + 1 => Complex.exp (f k z * hyperLambertSeq f k z) := by
  cases n <;> rfl

/-- Base step of `Complex.hyperLambertSeq`. -/
@[simp, grind =]
theorem hyperLambertSeq_zero (f : ℕ → ℂ → ℂ) (z : ℂ) :
    hyperLambertSeq f 0 z = 1 := by
  rfl

/-- Recursive step of `Complex.hyperLambertSeq`. -/
@[simp, grind =]
theorem hyperLambertSeq_succ (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    hyperLambertSeq f (n + 1) z = Complex.exp (f n z * hyperLambertSeq f n z) := by
  rfl

/-- Every value of `Complex.hyperLambertSeq` is nonzero. -/
@[simp]
theorem hyperLambertSeq_ne_zero (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    hyperLambertSeq f n z ≠ 0 := by
  cases n with
  | zero => simp
  | succ k => exact Complex.exp_ne_zero _

/-- Equivalence between `Complex.hyperLambertSeq` and `Complex.hyperLambertTower` on the
reversed list of the first `n` parameter functions. -/
theorem hyperLambertSeq_eq_hyperLambertTower (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    hyperLambertSeq f n z =
      hyperLambertTower ((List.ofFn fun i : Fin n ↦ f i).reverse) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hyperLambertSeq_succ, ih, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, hyperLambertTower_cons]
    simp

/-- The generalized hyper-Lambert generating map $G(f_1, \dots, f_n; z) = z \cdot F_{n+1}(z)$. -/
noncomputable def hyperLambertGen (fs : List (ℂ → ℂ)) (z : ℂ) : ℂ :=
  z * hyperLambertTower fs z

/-- Definitional unfolding of `Complex.hyperLambertGen`. -/
theorem hyperLambertGen_def (fs : List (ℂ → ℂ)) (z : ℂ) :
    hyperLambertGen fs z = z * hyperLambertTower fs z := by
  rfl

/-- Order-$0$ hyper-Lambert generating map: `hyperLambertGen [] z = z`. -/
@[simp, grind =]
theorem hyperLambertGen_nil (z : ℂ) : hyperLambertGen [] z = z := by
  simp [hyperLambertGen]

/-- Order-$1$ hyper-Lambert generating map: `hyperLambertGen [f] z = z * Complex.exp (f z)`. -/
theorem hyperLambertGen_singleton (f : ℂ → ℂ) (z : ℂ) :
    hyperLambertGen [f] z = z * Complex.exp (f z) := by
  simp [hyperLambertGen]

/-- Order-$2$ hyper-Lambert generating map:
`hyperLambertGen [f₂, f₁] z = z * Complex.exp (f₂ z * Complex.exp (f₁ z))`. -/
theorem hyperLambertGen_pair (f₂ f₁ : ℂ → ℂ) (z : ℂ) :
    hyperLambertGen [f₂, f₁] z = z * Complex.exp (f₂ z * Complex.exp (f₁ z)) := by
  simp [hyperLambertGen]

/-- Every generalized hyper-Lambert generating map fixes `0`. -/
@[simp, grind =]
theorem hyperLambertGen_zero (fs : List (ℂ → ℂ)) : hyperLambertGen fs 0 = 0 := by
  simp [hyperLambertGen]

/-- Zero-locus characterization for `Complex.hyperLambertGen`: `G(fs; z) = 0 ↔ z = 0`. -/
@[simp]
theorem hyperLambertGen_eq_zero_iff (fs : List (ℂ → ℂ)) (z : ℂ) :
    hyperLambertGen fs z = 0 ↔ z = 0 := by
  simp [hyperLambertGen, hyperLambertTower_ne_zero]

/-- The multivalued hyper-Lambert preimage `{z : ℂ | hyperLambertGen fs z = y}` corresponding to
solutions of $G(f_1, \dots, f_n; z) = y$. -/
def hyperLambertPreimage (fs : List (ℂ → ℂ)) (y : ℂ) : Set ℂ :=
  {z : ℂ | hyperLambertGen fs z = y}

/-- Definitional unfolding of `Complex.hyperLambertPreimage`. -/
theorem hyperLambertPreimage_def (fs : List (ℂ → ℂ)) (y : ℂ) :
    hyperLambertPreimage fs y = {z : ℂ | hyperLambertGen fs z = y} := by
  rfl

/-- Membership characterization for `Complex.hyperLambertPreimage`. -/
@[simp, grind =]
theorem mem_hyperLambertPreimage_iff (fs : List (ℂ → ℂ)) (y z : ℂ) :
    z ∈ hyperLambertPreimage fs y ↔ hyperLambertGen fs z = y := by
  rfl

/-- `0` always belongs to `hyperLambertPreimage fs 0`. -/
theorem zero_mem_hyperLambertPreimage_zero (fs : List (ℂ → ℂ)) :
    (0 : ℂ) ∈ hyperLambertPreimage fs 0 :=
  hyperLambertGen_zero fs

/-- At `y = 0`, the multivalued preimage `hyperLambertPreimage fs 0` is `{0}`. -/
@[simp]
theorem hyperLambertPreimage_zero (fs : List (ℂ → ℂ)) :
    hyperLambertPreimage fs 0 = {0} := by
  ext z
  simp

/-! ### Analyticity and Derivatives -/

/-- If every parameter function in `fs` is analytic at `z`, then `hyperLambertTower fs` is
analytic at `z`. -/
theorem analyticAt_hyperLambertTower {fs : List (ℂ → ℂ)} {z : ℂ}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f z) : AnalyticAt ℂ (hyperLambertTower fs) z := by
  induction fs with
  | nil =>
    exact analyticAt_const.congr (.of_forall fun _ ↦ (hyperLambertTower_nil _).symm)
  | cons f fs ih =>
    have hf : AnalyticAt ℂ f z := hfs f (by simp)
    have hrest : AnalyticAt ℂ (hyperLambertTower fs) z :=
      ih fun g hg ↦ hfs g (by simp [hg])
    exact (hf.mul hrest).cexp.congr (.of_forall fun _ ↦ (hyperLambertTower_cons _ _ _).symm)

/-- If every parameter function in `fs` is complex differentiable at `z`, then
`hyperLambertTower fs` is complex differentiable at `z`. -/
theorem differentiableAt_hyperLambertTower {fs : List (ℂ → ℂ)} {z : ℂ}
    (hfs : ∀ f ∈ fs, DifferentiableAt ℂ f z) : DifferentiableAt ℂ (hyperLambertTower fs) z := by
  induction fs with
  | nil => simp [hyperLambertTower]
  | cons f fs ih =>
    have hf : DifferentiableAt ℂ f z := hfs f (by simp)
    have hrest : DifferentiableAt ℂ (hyperLambertTower fs) z :=
      ih fun g hg ↦ hfs g (by simp [hg])
    simpa [hyperLambertTower] using (hf.mul hrest).cexp

/-- If every parameter function in `fs` is analytic on `U`, then `hyperLambertTower fs` is
analytic on `U`. -/
theorem analyticOnNhd_hyperLambertTower {fs : List (ℂ → ℂ)} {U : Set ℂ}
    (hfs : ∀ f ∈ fs, AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (hyperLambertTower fs) U :=
  fun z hz ↦ analyticAt_hyperLambertTower fun f hf ↦ hfs f hf z hz

/-- If every parameter function in `fs` is complex differentiable on `U`, then
`hyperLambertTower fs` is complex differentiable on `U`. -/
theorem differentiableOn_hyperLambertTower {fs : List (ℂ → ℂ)} {U : Set ℂ}
    (hfs : ∀ f ∈ fs, DifferentiableOn ℂ f U) : DifferentiableOn ℂ (hyperLambertTower fs) U := by
  induction fs with
  | nil => simp [hyperLambertTower]
  | cons f fs ih =>
    have hf : DifferentiableOn ℂ f U := hfs f (by simp)
    have hrest : DifferentiableOn ℂ (hyperLambertTower fs) U :=
      ih fun g hg ↦ hfs g (by simp [hg])
    simpa [hyperLambertTower] using (hf.mul hrest).cexp

/-- If every parameter function in `fs` is analytic at `z`, then `hyperLambertGen fs` is
analytic at `z`. -/
theorem analyticAt_hyperLambertGen {fs : List (ℂ → ℂ)} {z : ℂ}
    (hfs : ∀ f ∈ fs, AnalyticAt ℂ f z) : AnalyticAt ℂ (hyperLambertGen fs) z :=
  (analyticAt_id.mul (analyticAt_hyperLambertTower hfs)).congr
    (.of_forall fun _ ↦ (hyperLambertGen_def _ _).symm)

/-- If every parameter function in `fs` is complex differentiable at `z`, then
`hyperLambertGen fs` is complex differentiable at `z`. -/
theorem differentiableAt_hyperLambertGen {fs : List (ℂ → ℂ)} {z : ℂ}
    (hfs : ∀ f ∈ fs, DifferentiableAt ℂ f z) : DifferentiableAt ℂ (hyperLambertGen fs) z :=
  differentiableAt_id.mul (differentiableAt_hyperLambertTower hfs)

/-- If every parameter function in `fs` is analytic on `U`, then `hyperLambertGen fs` is
analytic on `U`. -/
theorem analyticOnNhd_hyperLambertGen {fs : List (ℂ → ℂ)} {U : Set ℂ}
    (hfs : ∀ f ∈ fs, AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (hyperLambertGen fs) U :=
  fun z hz ↦ analyticAt_hyperLambertGen fun f hf ↦ hfs f hf z hz

/-- If every parameter function in `fs` is complex differentiable on `U`, then
`hyperLambertGen fs` is complex differentiable on `U`. -/
theorem differentiableOn_hyperLambertGen {fs : List (ℂ → ℂ)} {U : Set ℂ}
    (hfs : ∀ f ∈ fs, DifferentiableOn ℂ f U) : DifferentiableOn ℂ (hyperLambertGen fs) U :=
  differentiableOn_id.mul (differentiableOn_hyperLambertTower hfs)

/-- At the origin, `hyperLambertGen fs` has derivative `hyperLambertTower fs 0` whenever all
parameter functions are complex differentiable at `0`. -/
theorem hasDerivAt_hyperLambertGen_zero {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, DifferentiableAt ℂ f 0) :
    HasDerivAt (hyperLambertGen fs) (hyperLambertTower fs 0) 0 := by
  have hd : HasDerivAt (fun z ↦ z * hyperLambertTower fs z)
      (1 * hyperLambertTower fs 0 +
        0 * deriv (hyperLambertTower fs) 0) 0 :=
    (hasDerivAt_id 0).mul (differentiableAt_hyperLambertTower hfs).hasDerivAt
  rw [one_mul, zero_mul, add_zero] at hd
  exact hd.congr_of_eventuallyEq (.of_forall fun _ ↦ hyperLambertGen_def _ _)

/-- Derivative formula at `0`: `deriv (hyperLambertGen fs) 0 = hyperLambertTower fs 0`. -/
theorem deriv_hyperLambertGen_zero {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, DifferentiableAt ℂ f 0) :
    deriv (hyperLambertGen fs) 0 = hyperLambertTower fs 0 :=
  (hasDerivAt_hyperLambertGen_zero hfs).deriv

/-- Nonvanishing of the derivative of `hyperLambertGen fs` at `0`. -/
theorem deriv_hyperLambertGen_zero_ne_zero {fs : List (ℂ → ℂ)}
    (hfs : ∀ f ∈ fs, DifferentiableAt ℂ f 0) :
    deriv (hyperLambertGen fs) 0 ≠ 0 := by
  rw [deriv_hyperLambertGen_zero hfs]
  exact hyperLambertTower_ne_zero fs 0

/-! ### Non-Commutativity Witness for Parameter Ordering -/

/-- Parameter order matters for generalized hyper-Lambert maps of order `n ≥ 2`: swapping the
constant functions `1` and `2` changes `hyperLambertGen [f₂, f₁] 1`. -/
theorem hyperLambertGen_pair_ne_comm :
    hyperLambertGen [fun _ ↦ (1 : ℂ), fun _ ↦ (2 : ℂ)] 1 ≠
      hyperLambertGen [fun _ ↦ (2 : ℂ), fun _ ↦ (1 : ℂ)] 1 := by
  rw [hyperLambertGen_pair, hyperLambertGen_pair, one_mul, one_mul, ne_eq]
  have hlt : 2 * Real.exp 1 < 1 * Real.exp 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero)
      linarith
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hreal : Real.exp (1 * Real.exp 2) ≠ Real.exp (2 * Real.exp 1) :=
    (Real.exp_strictMono hlt).ne'
  intro hceq
  apply hreal
  have hce : (Complex.exp ((1 * Real.exp 2 : ℝ) : ℂ)) =
      Complex.exp ((2 * Real.exp 1 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_exp] using hceq
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at hce
  exact Complex.ofReal_inj.mp hce

end Complex
