/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FriedrichsHeatKernel

/-!
# Exponentially Twisted Friedrichs Heat Semigroups on Weighted Graphs

This module develops bounded pointwise multiplication operators, exponential weight operators
$e^w$, and exponentially twisted Friedrichs heat semigroups $P_t^w = e^w P_t e^{-w}$ on
locally finite weighted graphs $(G, \omega, c)$ over `WeightedL2 ω hω`. It establishes the
semigroup law, adjoint duality $(P_t^w)^* = P_t^{-w}$, operator-norm symmetry
$\|P_t^{-w}\| = \|P_t^w\|$, positivity preservation, the twisted heat kernel sum representation,
strong and pointwise continuity, the pointwise twisted heat equation, and the twisted
Chapman–Kolmogorov factorization underlying Davies' perturbation method.

## Main declarations

- **Bounded and exponential multiplication operators**: `SimpleGraph.abs_bdd_neg`,
  `SimpleGraph.abs_bdd_exp`, `SimpleGraph.mulBoundedWeightedL2`,
  `SimpleGraph.mulBoundedWeightedL2_apply`, `SimpleGraph.mulBoundedWeightedL2_symm`,
  `SimpleGraph.norm_mulBoundedWeightedL2_le`, `SimpleGraph.expMulWeightedL2`,
  `SimpleGraph.expMulWeightedL2_def`, `SimpleGraph.expMulWeightedL2_apply`,
  `SimpleGraph.expMulWeightedL2_symm`, `SimpleGraph.expMulWeightedL2_comp_neg`,
  `SimpleGraph.expMulWeightedL2_neg_comp`, `SimpleGraph.expMulWeightedL2_diracWeightedL2`,
  `SimpleGraph.expMulWeightedL2_nonneg`.
- **Twisted heat semigroup**: `SimpleGraph.twistedHeatSemigroup`,
  `SimpleGraph.twistedHeatSemigroup_def`, `SimpleGraph.twistedHeatSemigroup_apply`,
  `SimpleGraph.twistedHeatSemigroup_zero`, `SimpleGraph.twistedHeatSemigroup_add`,
  `SimpleGraph.twistedHeatSemigroup_symm`, `SimpleGraph.adjoint_twistedHeatSemigroup`,
  `SimpleGraph.norm_twistedHeatSemigroup_neg`, `SimpleGraph.twistedHeatSemigroup_nonneg`,
  `SimpleGraph.twistedHeatSemigroup_apply_eq_tsum`,
  `SimpleGraph.continuousOn_twistedHeatSemigroup_apply`,
  `SimpleGraph.continuousOn_twistedHeatSemigroup_apply_vertex`,
  `SimpleGraph.hasDerivAt_twistedHeatSemigroup_apply`,
  `SimpleGraph.continuousOn_deriv_twistedHeatSemigroup_apply`,
  `SimpleGraph.twistedHeatSemigroup_pos_eval_eq_heatKernel`,
  `SimpleGraph.friedrichsHeatKernel_eq_exp_mul_inner_twisted`,
  `SimpleGraph.friedrichsHeatKernel_add_eq_exp_mul_inner_twisted`.

## References

- E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989).
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer (2021).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace LinearPMap

namespace SimpleGraph

/-! ### 1. Bounded and Exponential Multiplication Operators -/

section MultiplicationOperators

variable {V : Type*}

/-- If `w : V → ℝ` is uniformly bounded, then `-w` is uniformly bounded. -/
lemma abs_bdd_neg {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    ∃ M : ℝ, ∀ x : V, |(-w) x| ≤ M :=
  hw.imp fun _ hM x ↦ by simpa using hM x

/-- If `w : V → ℝ` is uniformly bounded, then `fun x ↦ Real.exp (w x)` is uniformly bounded. -/
lemma abs_bdd_exp {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    ∃ M : ℝ, ∀ x : V, |Real.exp (w x)| ≤ M := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨Real.exp M, fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hM x))

private lemma summable_mulBounded {ω : V → ℝ} {hω : ∀ x : V, 0 < ω x}
    {g : V → ℝ} (hg : ∃ M : ℝ, ∀ x : V, |g x| ≤ M) (f : WeightedL2 ω hω) :
    Summable (fun x : V ↦ (ω x) ^ 2 * (g x * f x) ^ 2) := by
  obtain ⟨M, hM⟩ := hg
  refine Summable.of_nonneg_of_le (fun x ↦ by positivity) (fun x ↦ ?_)
    ((weightedL2_summable_sq_mul_sq f).mul_left (M ^ 2))
  have hsq : (g x) ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  calc (ω x) ^ 2 * (g x * f x) ^ 2
      = (g x) ^ 2 * ((ω x) ^ 2 * (f x) ^ 2) := by ring
    _ ≤ M ^ 2 * ((ω x) ^ 2 * (f x) ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)

private def mulBoundedWeightedL2LM {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {g : V → ℝ} (hg : ∃ M : ℝ, ∀ x : V, |g x| ≤ M) :
    WeightedL2 ω hω →ₗ[ℝ] WeightedL2 ω hω where
  toFun f := weightedL2OfFun ω hω (fun x ↦ g x * f x) (summable_mulBounded hg f)
  map_add' f₁ f₂ := weightedL2_ext fun x ↦ by
    simp only [weightedL2OfFun_apply, weightedL2_apply_add, mul_add]
  map_smul' c f := weightedL2_ext fun x ↦ by
    simp only [RingHom.id_apply, weightedL2OfFun_apply, weightedL2_apply_smul]
    ring

/-- Pointwise multiplication by a bounded function `g : V → ℝ` as a bounded linear operator on
`WeightedL2 ω hω`. -/
def mulBoundedWeightedL2 {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {g : V → ℝ} (hg : ∃ M : ℝ, ∀ x : V, |g x| ≤ M) :
    WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω :=
  (mulBoundedWeightedL2LM hω hg).mkContinuous (max (Classical.choose hg) 0) fun f ↦ by
    set M := max (Classical.choose hg) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hM : ∀ x : V, |g x| ≤ M := fun x ↦
      (Classical.choose_spec hg x).trans (le_max_left _ _)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp ?_
    rw [mul_pow, weightedL2_norm_sq_eq_tsum, weightedL2_norm_sq_eq_tsum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ ?_)
      (weightedL2_summable_sq_mul_sq _) ((weightedL2_summable_sq_mul_sq f).mul_left (M ^ 2))
    have hsq : (g x) ^ 2 ≤ M ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    change (ω x) ^ 2 * (mulBoundedWeightedL2LM hω hg f x) ^ 2 ≤ _
    rw [show mulBoundedWeightedL2LM hω hg f x = g x * f x from
      weightedL2OfFun_apply ω hω (fun y ↦ g y * f y) (summable_mulBounded hg f) x]
    calc (ω x) ^ 2 * (g x * f x) ^ 2
        = (g x) ^ 2 * ((ω x) ^ 2 * (f x) ^ 2) := by ring
      _ ≤ M ^ 2 * ((ω x) ^ 2 * (f x) ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Pointwise evaluation of `mulBoundedWeightedL2`. -/
@[simp, grind =]
theorem mulBoundedWeightedL2_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {g : V → ℝ} (hg : ∃ M : ℝ, ∀ x : V, |g x| ≤ M) (f : WeightedL2 ω hω) (x : V) :
    mulBoundedWeightedL2 hω hg f x = g x * f x :=
  weightedL2OfFun_apply ω hω (fun y ↦ g y * f y) (summable_mulBounded hg f) x

/-- Bounded pointwise multiplication is symmetric on `WeightedL2 ω hω`. -/
theorem mulBoundedWeightedL2_symm {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {g : V → ℝ} (hg : ∃ M : ℝ, ∀ x : V, |g x| ≤ M) (f h : WeightedL2 ω hω) :
    ⟪mulBoundedWeightedL2 hω hg f, h⟫_ℝ = ⟪f, mulBoundedWeightedL2 hω hg h⟫_ℝ := by
  rw [weightedL2_inner_eq_tsum, weightedL2_inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  simp only [mulBoundedWeightedL2_apply]; ring

/-- Operator norm bound for `mulBoundedWeightedL2`. -/
theorem norm_mulBoundedWeightedL2_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {g : V → ℝ} (hg : ∃ M : ℝ, ∀ x : V, |g x| ≤ M) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : V, |g x| ≤ M) :
    ‖mulBoundedWeightedL2 hω hg‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun f ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).mp ?_
  rw [mul_pow, weightedL2_norm_sq_eq_tsum, weightedL2_norm_sq_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_)
    (weightedL2_summable_sq_mul_sq _) ((weightedL2_summable_sq_mul_sq f).mul_left (M ^ 2))
  have hsq : (g x) ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  rw [mulBoundedWeightedL2_apply]
  calc (ω x) ^ 2 * (g x * f x) ^ 2
      = (g x) ^ 2 * ((ω x) ^ 2 * (f x) ^ 2) := by ring
    _ ≤ M ^ 2 * ((ω x) ^ 2 * (f x) ^ 2) := mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Pointwise multiplication by `fun x ↦ Real.exp (w x)` on `WeightedL2 ω hω` for a bounded
exponent `w : V → ℝ`. -/
def expMulWeightedL2 {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω :=
  mulBoundedWeightedL2 hω (abs_bdd_exp hw)

/-- Definitional unfolding of `SimpleGraph.expMulWeightedL2`. -/
theorem expMulWeightedL2_def {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    expMulWeightedL2 hω hw = mulBoundedWeightedL2 hω (abs_bdd_exp hw) := by rfl

/-- Pointwise evaluation of `expMulWeightedL2`. -/
@[simp, grind =]
theorem expMulWeightedL2_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (f : WeightedL2 ω hω) (x : V) :
    expMulWeightedL2 hω hw f x = Real.exp (w x) * f x :=
  mulBoundedWeightedL2_apply hω (abs_bdd_exp hw) f x

/-- Exponential multiplication is symmetric on `WeightedL2 ω hω`. -/
theorem expMulWeightedL2_symm {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (f g : WeightedL2 ω hω) :
    ⟪expMulWeightedL2 hω hw f, g⟫_ℝ = ⟪f, expMulWeightedL2 hω hw g⟫_ℝ :=
  mulBoundedWeightedL2_symm hω (abs_bdd_exp hw) f g

/-- Right inverse law: $e^w \circ e^{-w} = I$ on `WeightedL2 ω hω`. -/
@[simp]
theorem expMulWeightedL2_comp_neg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    (expMulWeightedL2 hω hw).comp (expMulWeightedL2 hω (abs_bdd_neg hw)) =
      ContinuousLinearMap.id ℝ (WeightedL2 ω hω) := by
  refine ContinuousLinearMap.ext fun f ↦ weightedL2_ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, expMulWeightedL2_apply,
    Pi.neg_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Left inverse law: $e^{-w} \circ e^w = I$ on `WeightedL2 ω hω`. -/
@[simp]
theorem expMulWeightedL2_neg_comp {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    (expMulWeightedL2 hω (abs_bdd_neg hw)).comp (expMulWeightedL2 hω hw) =
      ContinuousLinearMap.id ℝ (WeightedL2 ω hω) := by
  refine ContinuousLinearMap.ext fun f ↦ weightedL2_ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, expMulWeightedL2_apply,
    Pi.neg_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Action of `expMulWeightedL2` on a normalized vertex Dirac vector. -/
@[simp]
theorem expMulWeightedL2_diracWeightedL2 {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (y : V) :
    expMulWeightedL2 hω hw (diracWeightedL2 ω hω y) =
      Real.exp (w y) • diracWeightedL2 ω hω y := by
  classical
  refine weightedL2_ext fun x ↦ ?_
  rw [expMulWeightedL2_apply, weightedL2_apply_smul, diracWeightedL2_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Exponential multiplication preserves pointwise nonnegativity. -/
theorem expMulWeightedL2_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {f : WeightedL2 ω hω}
    (hf : ∀ x : V, 0 ≤ f x) (x : V) :
    0 ≤ expMulWeightedL2 hω hw f x := by
  rw [expMulWeightedL2_apply]
  exact mul_nonneg (Real.exp_nonneg _) (hf x)

end MultiplicationOperators

/-! ### 2. Exponentially Twisted Friedrichs Heat Semigroup -/

section TwistedHeatSemigroup

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The exponentially twisted Friedrichs heat semigroup $P_t^w = e^w P_t e^{-w}$ on
`WeightedL2 ω hω` for a bounded twist function `w : V → ℝ`. -/
def twistedHeatSemigroup {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (t : ℝ) :
    WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω :=
  (expMulWeightedL2 hω hw).comp
    ((G.friedrichsHeatSemigroup hω hc hc_nonneg t).comp
      (expMulWeightedL2 hω (abs_bdd_neg hw)))

/-- Definitional unfolding of `SimpleGraph.twistedHeatSemigroup`. -/
theorem twistedHeatSemigroup_def {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (t : ℝ) :
    G.twistedHeatSemigroup hω hc hc_nonneg hw t =
      (expMulWeightedL2 hω hw).comp
        ((G.friedrichsHeatSemigroup hω hc hc_nonneg t).comp
          (expMulWeightedL2 hω (abs_bdd_neg hw))) := by rfl

/-- Pointwise evaluation of `twistedHeatSemigroup`. -/
@[simp]
theorem twistedHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (t : ℝ) (f : WeightedL2 ω hω) (x : V) :
    G.twistedHeatSemigroup hω hc hc_nonneg hw t f x =
      Real.exp (w x) *
        G.friedrichsHeatSemigroup hω hc hc_nonneg t
          (expMulWeightedL2 hω (abs_bdd_neg hw) f) x := by
  rw [twistedHeatSemigroup_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    expMulWeightedL2_apply]

/-- At $t = 0$, the twisted heat semigroup equals the identity operator. -/
@[simp]
theorem twistedHeatSemigroup_zero {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    G.twistedHeatSemigroup hω hc hc_nonneg hw 0 =
      ContinuousLinearMap.id ℝ (WeightedL2 ω hω) := by
  rw [twistedHeatSemigroup_def, G.friedrichsHeatSemigroup_zero hω hc hc_nonneg,
    ContinuousLinearMap.id_comp, expMulWeightedL2_comp_neg]

/-- Semigroup law for the twisted heat semigroup: $P_{s + t}^w = P_s^w \circ P_t^w$ for
$s, t \ge 0$. -/
theorem twistedHeatSemigroup_add {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G.twistedHeatSemigroup hω hc hc_nonneg hw (s + t) =
      (G.twistedHeatSemigroup hω hc hc_nonneg hw s).comp
        (G.twistedHeatSemigroup hω hc hc_nonneg hw t) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [twistedHeatSemigroup_def, G.friedrichsHeatSemigroup_add hω hc hc_nonneg hs ht,
    ContinuousLinearMap.comp_apply]
  congr 2
  have hcancel := congrArg (fun T : WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω ↦
    T (G.friedrichsHeatSemigroup hω hc hc_nonneg t (expMulWeightedL2 hω (abs_bdd_neg hw) f)))
    (expMulWeightedL2_neg_comp hω hw)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcancel
  exact hcancel.symm

/-- Adjoint duality of twisted heat semigroups:
$\langle P_t^w f, g \rangle_\omega = \langle f, P_t^{-w} g \rangle_\omega$ for $t \ge 0$. -/
theorem twistedHeatSemigroup_symm {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (f g : WeightedL2 ω hω) :
    ⟪G.twistedHeatSemigroup hω hc hc_nonneg hw t f, g⟫_ℝ =
      ⟪f, G.twistedHeatSemigroup hω hc hc_nonneg (abs_bdd_neg hw) t g⟫_ℝ := by
  have hneg : expMulWeightedL2 hω (abs_bdd_neg (abs_bdd_neg hw)) = expMulWeightedL2 hω hw := by
    refine ContinuousLinearMap.ext fun u ↦ weightedL2_ext fun x ↦ ?_
    simp
  rw [twistedHeatSemigroup_def, twistedHeatSemigroup_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    expMulWeightedL2_symm, G.friedrichsHeatSemigroup_symm hω hc hc_nonneg ht,
    expMulWeightedL2_symm, hneg]

/-- The Hilbert-space adjoint of $P_t^w$ is $P_t^{-w}$ for all $t \ge 0$. -/
theorem adjoint_twistedHeatSemigroup {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousLinearMap.adjoint (G.twistedHeatSemigroup hω hc hc_nonneg hw t) =
      G.twistedHeatSemigroup hω hc hc_nonneg (abs_bdd_neg hw) t := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact G.twistedHeatSemigroup_symm hω hc hc_nonneg hw ht f g

/-- Operator norm symmetry: $\|P_t^{-w}\| = \|P_t^w\|$ for all $t \ge 0$. -/
theorem norm_twistedHeatSemigroup_neg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖G.twistedHeatSemigroup hω hc hc_nonneg (abs_bdd_neg hw) t‖ =
      ‖G.twistedHeatSemigroup hω hc hc_nonneg hw t‖ := by
  rw [← G.adjoint_twistedHeatSemigroup hω hc hc_nonneg hw ht]
  exact ContinuousLinearMap.adjoint.norm_map _

/-- Positivity preservation for the twisted heat semigroup for all $t \ge 0$. -/
theorem twistedHeatSemigroup_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t)
    {f : WeightedL2 ω hω} (hf : ∀ x : V, 0 ≤ f x) (x : V) :
    0 ≤ G.twistedHeatSemigroup hω hc hc_nonneg hw t f x := by
  rw [twistedHeatSemigroup_apply]
  exact mul_nonneg (Real.exp_nonneg _)
    (G.friedrichsHeatSemigroup_nonneg hω hc hc_nonneg ht (expMulWeightedL2_nonneg hω _ hf) x)

/-- Kernel representation of the twisted heat semigroup for all $t \ge 0$:
$(P_t^w f)(x) = \sum_{y \in V} \omega(y)^2 e^{w(x) - w(y)} p_t(x, y) f(y)$. -/
theorem twistedHeatSemigroup_apply_eq_tsum {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (f : WeightedL2 ω hω) (x : V) :
    G.twistedHeatSemigroup hω hc hc_nonneg hw t f x =
      ∑' y : V, (ω y) ^ 2 * Real.exp (w x - w y) *
        G.friedrichsHeatKernel hω hc hc_nonneg t x y * f y := by
  rw [twistedHeatSemigroup_apply, G.friedrichsHeatSemigroup_apply_eq_tsum hω hc hc_nonneg ht,
    ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  rw [expMulWeightedL2_apply, Pi.neg_apply, sub_eq_add_neg, Real.exp_add]
  ring

/-- Strong continuity of $t \mapsto P_t^w f$ on $[0, \infty)$ in `WeightedL2 ω hω`. -/
theorem continuousOn_twistedHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (f : WeightedL2 ω hω) :
    ContinuousOn (fun t : ℝ ↦ G.twistedHeatSemigroup hω hc hc_nonneg hw t f) (Set.Ici 0) :=
  (expMulWeightedL2 hω hw).continuous.comp_continuousOn
    (G.continuousOn_friedrichsHeatSemigroup_apply hω hc hc_nonneg
      (expMulWeightedL2 hω (abs_bdd_neg hw) f))

/-- Pointwise continuity of $t \mapsto (P_t^w f)(x)$ on $[0, \infty)$ at every vertex $x \in V$. -/
theorem continuousOn_twistedHeatSemigroup_apply_vertex {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (f : WeightedL2 ω hω) (x : V) :
    ContinuousOn (fun t : ℝ ↦ G.twistedHeatSemigroup hω hc hc_nonneg hw t f x) (Set.Ici 0) := by
  simp_rw [twistedHeatSemigroup_apply]
  exact continuousOn_const.mul
    (G.continuousOn_friedrichsHeatSemigroup_apply_vertex hω hc hc_nonneg
      (expMulWeightedL2 hω (abs_bdd_neg hw) f) x)

/-- Pointwise twisted heat equation: for $t > 0$ and $x \in V$,
$\frac{d}{dt} (P_t^w f)(x) = -\frac{1}{\omega(x)^2} \sum_{y \sim x} c(x, y)
\bigl((P_t^w f)(x) - e^{w(x) - w(y)} (P_t^w f)(y)\bigr)$. -/
theorem hasDerivAt_twistedHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {t : ℝ} (ht : 0 < t)
    (f : WeightedL2 ω hω) (x : V) :
    HasDerivAt (fun s : ℝ ↦ G.twistedHeatSemigroup hω hc hc_nonneg hw s f x)
      (-(1 / (ω x) ^ 2) * ∑ y ∈ G.neighborFinset x, c x y *
        (G.twistedHeatSemigroup hω hc hc_nonneg hw t f x -
          Real.exp (w x - w y) * G.twistedHeatSemigroup hω hc hc_nonneg hw t f y)) t := by
  have hfn : (fun s : ℝ ↦ G.twistedHeatSemigroup hω hc hc_nonneg hw s f x) =
      fun s : ℝ ↦ Real.exp (w x) *
        G.friedrichsHeatSemigroup hω hc hc_nonneg s
          (expMulWeightedL2 hω (abs_bdd_neg hw) f) x :=
    funext fun s ↦ G.twistedHeatSemigroup_apply hω hc hc_nonneg hw s f x
  rw [hfn]
  have hd := (G.hasDerivAt_friedrichsHeatSemigroup_apply hω hc hc_nonneg ht
    (expMulWeightedL2 hω (abs_bdd_neg hw) f) x).const_mul (Real.exp (w x))
  refine hd.congr_deriv ?_
  rw [formalWeightedLaplacian_def, mul_neg, ← mul_assoc, mul_comm (Real.exp (w x)), mul_assoc,
    Finset.mul_sum, neg_mul]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [twistedHeatSemigroup_apply, twistedHeatSemigroup_apply]
  have hexp : Real.exp (w x - w y) * Real.exp (w y) = Real.exp (w x) := by
    rw [← Real.exp_add, sub_add_cancel]
  linear_combination
    c x y * G.friedrichsHeatSemigroup hω hc hc_nonneg t
      (expMulWeightedL2 hω (abs_bdd_neg hw) f) y * hexp

/-- Continuity of the pointwise time derivative of $t \mapsto (P_t^w f)(x)$ on $(0, \infty)$. -/
theorem continuousOn_deriv_twistedHeatSemigroup_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (f : WeightedL2 ω hω) (x : V) :
    ContinuousOn (fun t : ℝ ↦ -(1 / (ω x) ^ 2) * ∑ y ∈ G.neighborFinset x, c x y *
      (G.twistedHeatSemigroup hω hc hc_nonneg hw t f x -
        Real.exp (w x - w y) * G.twistedHeatSemigroup hω hc hc_nonneg hw t f y)) (Set.Ioi 0) := by
  classical
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 := fun _ ht ↦ ht.le
  refine continuousOn_const.mul ?_
  have hsum : ∀ s : Finset V, ContinuousOn
      (fun t : ℝ ↦ ∑ y ∈ s, c x y *
        (G.twistedHeatSemigroup hω hc hc_nonneg hw t f x -
          Real.exp (w x - w y) * G.twistedHeatSemigroup hω hc hc_nonneg hw t f y))
      (Set.Ioi 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert y s hy ih =>
      simp_rw [Finset.sum_insert hy]
      have hx :=
        (G.continuousOn_twistedHeatSemigroup_apply_vertex hω hc hc_nonneg hw f x).mono hsub
      have hy' :=
        (G.continuousOn_twistedHeatSemigroup_apply_vertex hω hc hc_nonneg hw f y).mono hsub
      exact (continuousOn_const.mul (hx.sub (continuousOn_const.mul hy'))).add ih
  exact hsum (G.neighborFinset x)

/-- Recovering the heat kernel from the twisted heat semigroup acting on a vertex Dirac vector:
$p_t(x, y) = e^{w(y) - w(x)} (P_t^w \delta_y)(x)$. -/
theorem twistedHeatSemigroup_pos_eval_eq_heatKernel {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (t : ℝ) (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg t x y =
      Real.exp (w y - w x) *
        G.twistedHeatSemigroup hω hc hc_nonneg hw t (diracWeightedL2 ω hω y) x := by
  rw [twistedHeatSemigroup_apply, expMulWeightedL2_diracWeightedL2, map_smul,
    weightedL2_apply_smul, Pi.neg_apply, friedrichsHeatKernel_def]
  rw [← mul_assoc, ← Real.exp_add, show w y - w x + w x = w y by ring, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Inner-product recovery of the heat kernel from the twisted heat semigroup:
$p_t(x, y) = e^{w(y) - w(x)} \langle \delta_x, P_t^w \delta_y \rangle_\omega$. -/
theorem friedrichsHeatKernel_eq_exp_mul_inner_twisted {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) (t : ℝ) (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg t x y =
      Real.exp (w y - w x) *
        ⟪diracWeightedL2 ω hω x,
          G.twistedHeatSemigroup hω hc hc_nonneg hw t (diracWeightedL2 ω hω y)⟫_ℝ := by
  rw [inner_diracWeightedL2_left]
  exact G.twistedHeatSemigroup_pos_eval_eq_heatKernel hω hc hc_nonneg hw t x y

/-- Twisted Chapman–Kolmogorov factorization for Davies' method: for $s, t \ge 0$,
$p_{s + t}(x, y) = e^{w(y) - w(x)} \langle P_s^{-w} \delta_x, P_t^w \delta_y \rangle_\omega$. -/
theorem friedrichsHeatKernel_add_eq_exp_mul_inner_twisted {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x y : V) :
    G.friedrichsHeatKernel hω hc hc_nonneg (s + t) x y =
      Real.exp (w y - w x) *
        ⟪G.twistedHeatSemigroup hω hc hc_nonneg (abs_bdd_neg hw) s (diracWeightedL2 ω hω x),
          G.twistedHeatSemigroup hω hc hc_nonneg hw t (diracWeightedL2 ω hω y)⟫_ℝ := by
  rw [G.friedrichsHeatKernel_eq_exp_mul_inner_twisted hω hc hc_nonneg hw (s + t) x y,
    G.twistedHeatSemigroup_add hω hc hc_nonneg hw hs ht, ContinuousLinearMap.comp_apply,
    G.twistedHeatSemigroup_symm hω hc hc_nonneg (abs_bdd_neg hw) hs]
  have hneg : G.twistedHeatSemigroup hω hc hc_nonneg (abs_bdd_neg (abs_bdd_neg hw)) s =
      G.twistedHeatSemigroup hω hc hc_nonneg hw s := by
    refine ContinuousLinearMap.ext fun u ↦ weightedL2_ext fun z ↦ ?_
    simp [twistedHeatSemigroup_apply]
  rw [hneg]

end TwistedHeatSemigroup

end SimpleGraph
