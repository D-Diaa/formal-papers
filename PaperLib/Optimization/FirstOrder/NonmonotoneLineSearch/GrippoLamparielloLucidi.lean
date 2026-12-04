module

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import PaperLib.Optimization.FirstOrder.NonmonotoneLineSearch.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Grippo–Lampariello–Lucidi Variable-Window Nonmonotone Armijo Line Search

Coordinate-free real inner-product-space theory of the Grippo–Lampariello–Lucidi (GLL, 1986)
variable-window nonmonotone Armijo backtracking line search built directly on top of
`PaperLib.Optimization.FirstOrder.NonmonotoneLineSearch.Basic`
(`PaperLib.Optimization.fullWindowMax`, `PaperLib.Optimization.nonmonotoneBacktrackExp`,
`PaperLib.Optimization.IsMinimalBacktrackExp`) and `PaperLib.Optimization.FirstOrder.Zoutendijk`
(`Optimization.sublevelSet`):

1. **Variable-window helpers for `PaperLib.Optimization.fullWindowMax`**: attainment inside the
   window and the variable-window one-step ceiling update (`m' ≤ m + 1`).
2. **GLL Armijo backtracking exponent**: `PaperLib.Optimization.gllBacktrackExp` specializing
   `PaperLib.Optimization.nonmonotoneBacktrackExp` with initial stepsize `α₀`, contraction `θ`,
   zero slack, finite termination under strict or gradient-related descent, and minimality along
   trajectories.
3. **Grippo–Lampariello–Lucidi (1986) global convergence theorem**: variable-window ceiling
   monotonicity, sublevel invariance, objective convergence and vanishing steps, cluster-point
   stationarity and non-maximality, full-sequence convergence for finite stationary sets, and
   finite-dimensional bounded-sublevel, constant-`θ`, and Hilbert-gradient specializations.
4. **Non-vacuity and sharpness witnesses**: positive Euclidean quadratic witness on
   `EuclideanSpace ℝ (Fin 2)` with `m k = min k 1` and `h k = 1`, and an unbounded-window
   two-cycle counterexample (`m k = k`) on `ℝ` showing failure of convergence and stationarity.

## Main declarations

- **Variable-window helpers**: `PaperLib.Optimization.exists_le_eq_fullWindowMax`,
  `PaperLib.Optimization.fullWindowMax_succ_le_of_le_succ`.
- **GLL backtracking exponent**: `PaperLib.Optimization.gllBacktrackExp`,
  `PaperLib.Optimization.gllBacktrackExp_def`,
  `PaperLib.Optimization.isMinimalBacktrackExp_gll_iff`,
  `PaperLib.Optimization.exists_gllBacktrackExp`, `PaperLib.Optimization.gllBacktrackExp_spec`,
  `PaperLib.Optimization.gllBacktrackExp_min`, `PaperLib.Optimization.gllBacktrackExp_eq_zero`,
  `PaperLib.Optimization.exists_gllBacktrackExp_of_gradient_descent`,
  `PaperLib.Optimization.gllBacktrackExp_iterates_spec_and_min`.
- **GLL convergence theory**: `PaperLib.Optimization.antitone_fullWindowMax_gll`,
  `PaperLib.Optimization.mem_sublevelSet_of_gll`,
  `PaperLib.Optimization.tendsto_gll_obj_and_step_zero`,
  `PaperLib.Optimization.eq_zero_of_tendsto_subseq_gll`,
  `PaperLib.Optimization.gll_clusterPt_stationary`,
  `PaperLib.Optimization.gll_clusterPt_not_isLocalMax`,
  `PaperLib.Optimization.gll_tendsto_of_finite_stationary`,
  `PaperLib.Optimization.gll_convergence_of_isBounded_sublevel`,
  `PaperLib.Optimization.gll_convergence_const_theta`,
  `PaperLib.Optimization.hasFDerivAt_innerSL_gradient`.
- **Witnesses**: `PaperLib.Optimization.exists_unboundedWindow_nonmonotone_twoCycle` (plus private
  positive witness).

## References

- L. Grippo, F. Lampariello, and S. Lucidi, "A nonmonotone line search technique for Newton's
  method", *SIAM J. Numer. Anal.* 23(4), 1986, 707–716, DOI: 10.1137/0723046.
- L. Grippo, F. Lampariello, and S. Lucidi, "A truncated Newton method with nonmonotone line
  search for unconstrained optimization", *J. Optim. Theory Appl.* 60(3), 1989, 401–419,
  DOI: 10.1007/BF00940345.
-/

public section

open Filter Set Optimization
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.Optimization

section WindowHelpers

/-! ### 1. Variable-window helpers for `PaperLib.Optimization.fullWindowMax` -/

variable {E : Type*}

/-- There exists an offset `j ≤ m` realizing `fullWindowMax f x m k = f (x (k - j))`. -/
theorem exists_le_eq_fullWindowMax (f : E → ℝ) (x : ℕ → E) (m k : ℕ) :
    ∃ j ≤ m, fullWindowMax f x m k = f (x (k - j)) := by
  rw [fullWindowMax_def]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup'
    Finset.nonempty_range_add_one (fun i ↦ f (x (k - i)))
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), heq⟩

/-- Variable-window one-step ceiling update: if `m' ≤ m + 1` and
`f (x (k + 1)) ≤ fullWindowMax f x m k`, then
`fullWindowMax f x m' (k + 1) ≤ fullWindowMax f x m k`. -/
theorem fullWindowMax_succ_le_of_le_succ {f : E → ℝ} {x : ℕ → E} {m m' k : ℕ}
    (hm : m' ≤ m + 1) (hsucc : f (x (k + 1)) ≤ fullWindowMax f x m k) :
    fullWindowMax f x m' (k + 1) ≤ fullWindowMax f x m k := by
  refine fullWindowMax_le_iff.mpr fun j hj ↦ ?_
  rcases j with _ | j
  · simpa using hsucc
  · simpa [Nat.succ_sub_succ_eq_sub] using
      le_fullWindowMax_of_le f x (Nat.le_of_succ_le_succ (hj.trans hm))

end WindowHelpers

section GllBacktracking

/-! ### 2. Grippo–Lampariello–Lucidi backtracking exponent -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Least nonnegative integer `h` satisfying the GLL nonmonotone Armijo condition
`f (x + (α₀ * θ ^ h) • d) ≤ refVal + γ * (α₀ * θ ^ h) * ⟪g x, d⟫_ℝ`, implemented as
`PaperLib.Optimization.nonmonotoneBacktrackExp f refVal θ γ 0 x (g x) (α₀ • d)`. -/
@[expose] noncomputable def gllBacktrackExp (f : E → ℝ) (g : E → E) (α₀ θ γ refVal : ℝ)
    (x d : E) : ℕ :=
  nonmonotoneBacktrackExp f refVal θ γ 0 x (g x) (α₀ • d)

/-- Definitional unfolding of `PaperLib.Optimization.gllBacktrackExp`. -/
theorem gllBacktrackExp_def (f : E → ℝ) (g : E → E) (α₀ θ γ refVal : ℝ) (x d : E) :
    gllBacktrackExp f g α₀ θ γ refVal x d =
      nonmonotoneBacktrackExp f refVal θ γ 0 x (g x) (α₀ • d) := rfl

private lemma gll_step_vec (α₀ θ : ℝ) (d : E) (r : ℕ) :
    (θ ^ r) • (α₀ • d) = (α₀ * θ ^ r) • d := by
  rw [smul_smul, mul_comm]

private lemma gll_rhs_term (refVal γ α₀ θ : ℝ) (gx d : E) (r : ℕ) :
    refVal + γ * (θ ^ r) * ⟪gx, α₀ • d⟫_ℝ + 0 = refVal + γ * (α₀ * θ ^ r) * ⟪gx, d⟫_ℝ := by
  rw [real_inner_smul_right, add_zero]; ring

/-- Characterization of `IsMinimalBacktrackExp` in GLL initial-step form (`α₀ * θ ^ h` with zero
additive slack). -/
theorem isMinimalBacktrackExp_gll_iff {f : E → ℝ} {g : E → E} {α₀ θ γ refVal : ℝ}
    {x d : E} {h : ℕ} :
    IsMinimalBacktrackExp f refVal θ γ 0 x (g x) (α₀ • d) h ↔
      f (x + (α₀ * θ ^ h) • d) ≤ refVal + γ * (α₀ * θ ^ h) * ⟪g x, d⟫_ℝ ∧
        ∀ r < h, refVal + γ * (α₀ * θ ^ r) * ⟪g x, d⟫_ℝ < f (x + (α₀ * θ ^ r) • d) := by
  simp only [isMinimalBacktrackExp_iff, gll_step_vec, gll_rhs_term]

/-- Finite termination of nonmonotone Armijo backtracking whenever `f x ≤ refVal`, `f` is Fréchet
differentiable at `x` with gradient `g x`, `α₀ > 0`, `0 < θ < 1`, `γ < 1`, and `d` is a strict
descent direction `⟪g x, d⟫_ℝ < 0`. -/
theorem exists_gllBacktrackExp {f : E → ℝ} {g : E → E} {α₀ θ γ refVal : ℝ} {x d : E}
    (href : f x ≤ refVal) (hf : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hα₀ : 0 < α₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : γ < 1) (hdesc : ⟪g x, d⟫_ℝ < 0) :
    ∃ r : ℕ, f (x + (α₀ * θ ^ r) • d) ≤ refVal + γ * (α₀ * θ ^ r) * ⟪g x, d⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • d) := by simpa using hf
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g x, d⟫_ℝ 0 := by
    simpa [Function.comp_def] using hf0.comp_hasDerivAt 0 hline
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hpow0 : Tendsto (fun r : ℕ ↦ α₀ * θ ^ r) atTop (𝓝 (α₀ * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1)
  rw [mul_zero] at hpow0
  have hpow : Tendsto (fun r : ℕ ↦ α₀ * θ ^ r) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hpow0, .of_forall fun r ↦ (mul_pos hα₀ (pow_pos hθ0 r)).ne'⟩
  have hlim : Tendsto (fun r : ℕ ↦ (α₀ * θ ^ r)⁻¹ * (f (x + (α₀ * θ ^ r) • d) - f x)) atTop
      (𝓝 ⟪g x, d⟫_ℝ) := by
    simpa [Function.comp_def, slope_def_field, div_eq_inv_mul] using hslope.comp hpow
  have hlt : ⟪g x, d⟫_ℝ < γ * ⟪g x, d⟫_ℝ := by nlinarith
  obtain ⟨r, hr⟩ := (hlim.eventually (Iio_mem_nhds hlt)).exists
  have hpos : 0 < α₀ * θ ^ r := mul_pos hα₀ (pow_pos hθ0 r)
  have hmul := mul_le_mul_of_nonneg_left hr.le hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  exact ⟨r, by linarith⟩

/-- If a valid GLL Armijo exponent exists, `gllBacktrackExp` satisfies the nonmonotone Armijo
sufficient-decrease inequality. -/
theorem gllBacktrackExp_spec {f : E → ℝ} {g : E → E} {α₀ θ γ refVal : ℝ} {x d : E}
    (h : ∃ r : ℕ, f (x + (α₀ * θ ^ r) • d) ≤ refVal + γ * (α₀ * θ ^ r) * ⟪g x, d⟫_ℝ) :
    f (x + (α₀ * θ ^ (gllBacktrackExp f g α₀ θ γ refVal x d)) • d) ≤
      refVal + γ * (α₀ * θ ^ (gllBacktrackExp f g α₀ θ γ refVal x d)) * ⟪g x, d⟫_ℝ := by
  have hex : ∃ r : ℕ,
      f (x + (θ ^ r) • (α₀ • d)) ≤ refVal + γ * (θ ^ r) * ⟪g x, α₀ • d⟫_ℝ + 0 := by
    simpa only [gll_step_vec, gll_rhs_term] using h
  rw [gllBacktrackExp_def]
  exact (isMinimalBacktrackExp_gll_iff.mp (nonmonotoneBacktrackExp_spec hex)).1

/-- Every smaller exponent `r < gllBacktrackExp ...` strictly violates the GLL Armijo condition. -/
theorem gllBacktrackExp_min {f : E → ℝ} {g : E → E} {α₀ θ γ refVal : ℝ} {x d : E} {r : ℕ}
    (hr : r < gllBacktrackExp f g α₀ θ γ refVal x d) :
    refVal + γ * (α₀ * θ ^ r) * ⟪g x, d⟫_ℝ < f (x + (α₀ * θ ^ r) • d) := by
  classical
  rw [gllBacktrackExp_def] at hr
  by_cases hex :
      ∃ k : ℕ, f (x + (θ ^ k) • (α₀ • d)) ≤ refVal + γ * (θ ^ k) * ⟪g x, α₀ • d⟫_ℝ + 0
  · exact (isMinimalBacktrackExp_gll_iff.mp (nonmonotoneBacktrackExp_spec hex)).2 r hr
  · rw [nonmonotoneBacktrackExp_of_not_exists hex] at hr
    exact absurd hr (Nat.not_lt_zero r)

/-- When the initial trial step `α₀` already satisfies the nonmonotone Armijo test,
`gllBacktrackExp` equals `0`. -/
theorem gllBacktrackExp_eq_zero {f : E → ℝ} {g : E → E} {α₀ θ γ refVal : ℝ} {x d : E}
    (h0 : f (x + α₀ • d) ≤ refVal + γ * α₀ * ⟪g x, d⟫_ℝ) :
    gllBacktrackExp f g α₀ θ γ refVal x d = 0 := by
  by_contra hne
  have hmin := gllBacktrackExp_min (Nat.pos_of_ne_zero hne)
  rw [pow_zero, mul_one] at hmin
  linarith

/-- Existence of a valid GLL Armijo exponent under gradient-related descent bounds
`⟪g x, d⟫_ℝ ≤ -c₁ * ‖g x‖ ^ 2` and `‖d‖ ≤ c₂ * ‖g x‖` (covering both `g x = 0` and `g x ≠ 0`). -/
theorem exists_gllBacktrackExp_of_gradient_descent
    {f : E → ℝ} {g : E → E} {α₀ θ γ refVal c₁ c₂ : ℝ} {x d : E}
    (href : f x ≤ refVal) (hf : HasFDerivAt f (innerSL ℝ (g x)) x)
    (hα₀ : 0 < α₀) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : γ < 1)
    (hc₁ : 0 < c₁) (hdesc : ⟪g x, d⟫_ℝ ≤ -c₁ * ‖g x‖ ^ 2) (hd : ‖d‖ ≤ c₂ * ‖g x‖) :
    ∃ r : ℕ, f (x + (α₀ * θ ^ r) • d) ≤ refVal + γ * (α₀ * θ ^ r) * ⟪g x, d⟫_ℝ := by
  by_cases hg : g x = 0
  · rw [hg, norm_zero, mul_zero] at hd
    have hd0 : d = 0 := norm_eq_zero.mp (le_antisymm hd (norm_nonneg d))
    exact ⟨0, by simpa [hg, hd0] using href⟩
  · have hpos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    exact exists_gllBacktrackExp href hf hα₀ hθ0 hθ1 hγ (by nlinarith)

/-- Choosing `h k = gllBacktrackExp ... (fullWindowMax f x (m k) k) (x k) (d k)` along a
gradient-related descent sequence keeps all iterates inside `sublevelSet f (x 0)` and satisfies
both nonmonotone Armijo acceptance and minimality at every step. -/
theorem gllBacktrackExp_iterates_spec_and_min
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ γ c₁ c₂ : ℝ}
    (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hα₀ : 0 < α₀) (hθ0 : ∀ k, 0 < θ k) (hθ1 : ∀ k, θ k < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hc₁ : 0 < c₁)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1)
    (hh : ∀ k, h k =
      gllBacktrackExp f g α₀ (θ k) γ (fullWindowMax f x (m k) k) (x k) (d k))
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖) :
    (∀ k, x k ∈ sublevelSet f (x 0)) ∧
      (∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
        fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) ∧
      (∀ k, ∀ r < h k,
        fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
          f (x k + (α₀ * θ k ^ r) • d k)) := by
  have hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
        f (x k + (α₀ * θ k ^ r) • d k) := fun k _ hr ↦ gllBacktrackExp_min (hh k ▸ hr)
  have hmain : ∀ n, (∀ j ≤ n, x j ∈ sublevelSet f (x 0)) ∧
      (∀ j < n, f (x j + (α₀ * θ j ^ h j) • d j) ≤
        fullWindowMax f x (m j) j + γ * (α₀ * θ j ^ h j) * ⟪g (x j), d j⟫_ℝ) ∧
      (∀ j ≤ n, fullWindowMax f x (m j) j ≤ f (x 0)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun j hj ↦ ?_⟩
      · rw [Nat.le_zero.mp hj]; exact self_mem_sublevelSet f (x 0)
      · rw [Nat.le_zero.mp hj, hm0, fullWindowMax_zero_left]
    | succ n ih =>
      rcases ih with ⟨ih_mem, ih_arm, ih_max⟩
      have hex_n := exists_gllBacktrackExp_of_gradient_descent
        (le_fullWindowMax_self f x (m n) n) (hdiff _ (hsub (ih_mem n le_rfl)))
        hα₀ (hθ0 n) (hθ1 n) hγ1 hc₁ (hdesc n) (hd_bound n)
      have harm_n : f (x n + (α₀ * θ n ^ h n) • d n) ≤
          fullWindowMax f x (m n) n + γ * (α₀ * θ n ^ h n) * ⟪g (x n), d n⟫_ℝ :=
        hh n ▸ gllBacktrackExp_spec hex_n
      have hdesc_n : ⟪g (x n), d n⟫_ℝ ≤ 0 := by
        linarith [hdesc n, mul_nonneg hc₁.le (sq_nonneg ‖g (x n)‖)]
      have hprod_n : γ * (α₀ * θ n ^ h n) * ⟪g (x n), d n⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hγ0 (mul_nonneg hα₀.le (pow_nonneg (hθ0 n).le _))) hdesc_n
      have hfx_succ : f (x (n + 1)) ≤ fullWindowMax f x (m n) n := by rw [hstep n]; linarith
      have hmax_succ := fullWindowMax_succ_le_of_le_succ (hm_succ n) hfx_succ
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · rcases Nat.of_le_succ hj with hle | rfl
        · exact ih_mem j hle
        · rw [mem_sublevelSet_iff]; exact hfx_succ.trans (ih_max n le_rfl)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ih_arm j hlt
        · exact harm_n
      · rcases Nat.of_le_succ hj with hle | rfl
        · exact ih_max j hle
        · exact hmax_succ.trans (ih_max n le_rfl)
  exact ⟨fun k ↦ (hmain k).1 k le_rfl, fun k ↦ (hmain (k + 1)).2.1 k (Nat.lt_succ_self k), hmin⟩

end GllBacktracking

section GrippoLamparielloLucidi

/-! ### 3. Grippo–Lampariello–Lucidi (1986) Global Convergence Theorem -/

section Helpers

variable {E : Type*}

private lemma exists_max_index_window (f : E → ℝ) (x : ℕ → E) (m : ℕ → ℕ) (k : ℕ) :
    ∃ l, k - m k ≤ l ∧ l ≤ k ∧ fullWindowMax f x (m k) k = f (x l) := by
  obtain ⟨j, hj, heq⟩ := exists_le_eq_fullWindowMax f x (m k) k
  exact ⟨k - j, Nat.sub_le_sub_left hj k, Nat.sub_le k j, heq⟩

end Helpers

section UniformContHelper

variable {E : Type*} [NormedAddCommGroup E]

private lemma tendsto_diff_zero_of_uniformContinuousOn {K : Set E} {f : E → ℝ} {a b : ℕ → E}
    (hf : UniformContinuousOn f K) (ha : ∀ k, a k ∈ K) (hb : ∀ k, b k ∈ K)
    (hdist : Tendsto (fun k ↦ ‖a k - b k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ f (a k) - f (b k)) atTop (𝓝 0) := by
  rw [Metric.uniformContinuousOn_iff] at hf
  rw [Metric.tendsto_atTop] at hdist ⊢
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hdist δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdk : dist (a k) (b k) < δ := by
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN k hk
  simpa [Real.dist_eq, sub_zero] using huc (a k) (ha k) (b k) (hb k) hdk

private lemma norm_sub_add_le_sum_range (x : ℕ → E) (a n : ℕ) :
    ‖x (a + n) - x a‖ ≤ ∑ r ∈ Finset.range n, ‖x (a + r + 1) - x (a + r)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc,
      ← sub_add_sub_cancel (x (a + n + 1)) (x (a + n)) (x a)]
    exact (norm_add_le _ _).trans (by linarith)

end UniformContHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of the GLL reference ceiling `k ↦ fullWindowMax f x (m k) k`. -/
theorem antitone_fullWindowMax_gll {f : E → ℝ} {g : E → E} {x d : ℕ → E} {m h : ℕ → ℕ}
    {θ : ℕ → ℝ} {α₀ γ : ℝ}
    (hα₀ : 0 ≤ α₀) (hθ : ∀ k, 0 ≤ θ k) (hγ : 0 ≤ γ)
    (hm_succ : ∀ k, m (k + 1) ≤ m k + 1)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ 0)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) :
    Antitone (fun k ↦ fullWindowMax f x (m k) k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hαk : 0 ≤ α₀ * θ k ^ h k := mul_nonneg hα₀ (pow_nonneg (hθ k) (h k))
  have hprod : γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hαk) (hdesc k)
  exact fullWindowMax_succ_le_of_le_succ (hm_succ k) (by rw [hstep k]; linarith [harm k])

/-- All iterates produced by a GLL nonmonotone Armijo descent method stay inside the initial
sublevel set `sublevelSet f (x 0)`. -/
theorem mem_sublevelSet_of_gll {f : E → ℝ} {g : E → E} {x d : ℕ → E} {m h : ℕ → ℕ}
    {θ : ℕ → ℝ} {α₀ γ : ℝ}
    (hα₀ : 0 ≤ α₀) (hθ : ∀ k, 0 ≤ θ k) (hγ : 0 ≤ γ)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ 0)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) :
    ∀ k, x k ∈ sublevelSet f (x 0) := by
  have hanti := antitone_fullWindowMax_gll hα₀ hθ hγ hm_succ hstep hdesc harm
  intro k
  rw [mem_sublevelSet_iff]
  calc f (x k) ≤ fullWindowMax f x (m k) k := le_fullWindowMax_self f x (m k) k
    _ ≤ fullWindowMax f x (m 0) 0 := hanti (Nat.zero_le k)
    _ = f (x 0) := by rw [hm0, fullWindowMax_zero_left]

private lemma gll_bounds_and_sublevel {f : E → ℝ} {g : E → E} {x d : ℕ → E} {m h : ℕ → ℕ}
    {θ : ℕ → ℝ} {α₀ θMin θMax γ c₁ : ℝ}
    (hα₀ : 0 < α₀) (hθMin : 0 < θMin) (hθMax : θMax < 1) (hγ0 : 0 < γ) (hc₁ : 0 < c₁)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hθ : ∀ k, θ k ∈ Icc θMin θMax)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) :
    (∀ k, 0 ≤ θ k) ∧ (∀ k, θ k ≤ 1) ∧ (∀ k, ⟪g (x k), d k⟫_ℝ ≤ 0) ∧
      (∀ k, x k ∈ sublevelSet f (x 0)) ∧ Antitone (fun k ↦ fullWindowMax f x (m k) k) := by
  have hθ0 : ∀ k, 0 ≤ θ k := fun k ↦ hθMin.le.trans (hθ k).1
  have hθ1 : ∀ k, θ k ≤ 1 := fun k ↦ (hθ k).2.trans hθMax.le
  have hdesc_le : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ 0 := fun k ↦ by
    linarith [hdesc k, mul_nonneg hc₁.le (sq_nonneg ‖g (x k)‖)]
  exact ⟨hθ0, hθ1, hdesc_le,
    mem_sublevelSet_of_gll hα₀.le hθ0 hγ0.le hm0 hm_succ hstep hdesc_le harm,
    antitone_fullWindowMax_gll hα₀.le hθ0 hγ0.le hm_succ hstep hdesc_le harm⟩

private lemma tendsto_gll_max_obj_and_step_zero
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hα₀ : 0 < α₀) (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1)
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) :
    ∃ fStar, Tendsto (fun k ↦ fullWindowMax f x (m k) k) atTop (𝓝 fStar) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  let Mseq : ℕ → ℝ := fun k ↦ fullWindowMax f x (m k) k
  have hdesc_le : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ 0 := fun k ↦ by
    linarith [hdesc k, mul_nonneg hc₁.le (sq_nonneg ‖g (x k)‖)]
  have hmem : ∀ k, x k ∈ sublevelSet f (x 0) :=
    mem_sublevelSet_of_gll hα₀.le hθ0 hγ.le hm0 hm_succ hstep hdesc_le harm
  have hanti : Antitone Mseq :=
    antitone_fullWindowMax_gll hα₀.le hθ0 hγ.le hm_succ hstep hdesc_le harm
  have hf_cont_sub : ContinuousOn f (sublevelSet f (x 0)) := fun z hz ↦
    (hdiff z (hsub hz)).continuousAt.continuousWithinAt
  have hf_uc : UniformContinuousOn f (sublevelSet f (x 0)) :=
    hcomp.uniformContinuousOn_of_continuous hf_cont_sub
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hf_cont_sub).bddBelow
  have hbdd_Mseq : BddBelow (Set.range Mseq) := ⟨B, by
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, _, heq⟩ := exists_le_eq_fullWindowMax f x (m k) k
    exact (show Mseq k = f (x (k - j)) from heq) ▸ hB ⟨x (k - j), hmem (k - j), rfl⟩⟩
  let fStar : ℝ := ⨅ k, Mseq k
  have hM_lim : Tendsto Mseq atTop (𝓝 fStar) := tendsto_atTop_ciInf hanti hbdd_Mseq
  choose l hl_lo hl_hi hl_eq using fun k ↦ exists_max_index_window f x m k
  let κ : ℝ := γ * c₁ / (α₀ * c₂ ^ 2)
  have hκ_pos : 0 < κ := div_pos (mul_pos hγ hc₁) (mul_pos hα₀ (sq_pos_of_pos hc₂))
  have harm_step_sq : ∀ q, κ * ‖x (q + 1) - x q‖ ^ 2 ≤ Mseq q - f (x (q + 1)) := fun q ↦ by
    let αq : ℝ := α₀ * θ q ^ h q
    have hαq_nn : 0 ≤ αq := mul_nonneg hα₀.le (pow_nonneg (hθ0 q) (h q))
    have hαq_le : αq ≤ α₀ := by nlinarith [pow_le_one₀ (n := h q) (hθ0 q) (hθ1 q)]
    have hnorm_sq : ‖x (q + 1) - x q‖ ^ 2 ≤ α₀ * c₂ ^ 2 * (αq * ‖g (x q)‖ ^ 2) := by
      rw [hstep q, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hαq_nn]
      have hd_sq := pow_le_pow_left₀ (norm_nonneg _) (hd_bound q) 2
      calc (αq * ‖d q‖) ^ 2 = αq ^ 2 * ‖d q‖ ^ 2 := by ring
        _ ≤ (α₀ * αq) * (c₂ * ‖g (x q)‖) ^ 2 :=
          mul_le_mul (by nlinarith) hd_sq (sq_nonneg _) (mul_nonneg hα₀.le hαq_nn)
        _ = α₀ * c₂ ^ 2 * (αq * ‖g (x q)‖ ^ 2) := by ring
    have hκ_mul : κ * ‖x (q + 1) - x q‖ ^ 2 ≤ γ * c₁ * (αq * ‖g (x q)‖ ^ 2) :=
      calc κ * ‖x (q + 1) - x q‖ ^ 2
          ≤ κ * (α₀ * c₂ ^ 2 * (αq * ‖g (x q)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hnorm_sq hκ_pos.le
        _ = γ * c₁ * (αq * ‖g (x q)‖ ^ 2) := by
          dsimp only [κ]; field_simp [hα₀.ne', hc₂.ne']
    have hdesc_mul := mul_le_mul_of_nonneg_left (hdesc q) (mul_nonneg hγ.le hαq_nn)
    have h1 := hstep q ▸ harm q
    linarith
  let p : ℕ → ℕ := fun k ↦ l (k + M_win + 1)
  have hp_lo : ∀ k, k + 1 ≤ p k := fun k ↦ by
    dsimp only [p]; have := hl_lo (k + M_win + 1); have := hm_bdd (k + M_win + 1); omega
  have hp_hi : ∀ k, p k ≤ k + M_win + 1 := fun k ↦ hl_hi (k + M_win + 1)
  have hp_eq : ∀ k, f (x (p k)) = Mseq (k + M_win + 1) := fun k ↦ (hl_eq (k + M_win + 1)).symm
  have hfp_lim : Tendsto (fun k ↦ f (x (p k))) atTop (𝓝 fStar) := by
    simpa [hp_eq, Function.comp_def, add_assoc] using
      hM_lim.comp (tendsto_add_atTop_nat (M_win + 1))
  have hstep_from_val : ∀ r : ℕ, Tendsto (fun k ↦ f (x (p k - r))) atTop (𝓝 fStar) →
      Tendsto (fun k ↦ ‖x ((p k - (r + 1)) + 1) - x (p k - (r + 1))‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x (p k - (r + 1)))) atTop (𝓝 fStar) := fun r hr_val ↦ by
    have hev_eq : ∀ᶠ k in atTop, (p k - (r + 1)) + 1 = p k - r :=
      eventually_atTop.2 ⟨r, fun k hk ↦ by have := hp_lo k; omega⟩
    have hq_ge : Tendsto (fun k ↦ p k - (r + 1)) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b + r, fun k hk ↦ by have := hp_lo k; omega⟩
    have hfp_succ : Tendsto (fun k ↦ f (x ((p k - (r + 1)) + 1))) atTop (𝓝 fStar) :=
      hr_val.congr' (hev_eq.mono fun k hk ↦ by dsimp only; rw [hk])
    have hM_diff : Tendsto (fun k ↦ Mseq (p k - (r + 1)) - f (x ((p k - (r + 1)) + 1)))
        atTop (𝓝 0) := by simpa using (hM_lim.comp hq_ge).sub hfp_succ
    have hsqueeze : Tendsto (fun k ↦ κ * ‖x ((p k - (r + 1)) + 1) - x (p k - (r + 1))‖ ^ 2)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM_diff
        (fun _ ↦ mul_nonneg hκ_pos.le (sq_nonneg _)) (fun k ↦ harm_step_sq (p k - (r + 1)))
    have hsq_lim : Tendsto (fun k ↦ ‖x ((p k - (r + 1)) + 1) - x (p k - (r + 1))‖ ^ 2)
        atTop (𝓝 0) := by
      simpa [hκ_pos.ne'] using
        (hsqueeze.const_mul κ⁻¹).congr fun _ ↦ by field_simp [hκ_pos.ne']
    have hstep_r : Tendsto (fun k ↦ ‖x ((p k - (r + 1)) + 1) - x (p k - (r + 1))‖)
        atTop (𝓝 0) := by simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
    have hdiff_lim : Tendsto (fun k ↦ f (x (p k - (r + 1))) - f (x ((p k - (r + 1)) + 1)))
        atTop (𝓝 0) :=
      tendsto_diff_zero_of_uniformContinuousOn hf_uc (fun _ ↦ hmem _) (fun _ ↦ hmem _)
        (by simpa [norm_sub_rev] using hstep_r)
    exact ⟨hstep_r, by simpa using hdiff_lim.add hfp_succ⟩
  have hval : ∀ r : ℕ, Tendsto (fun k ↦ f (x (p k - r))) atTop (𝓝 fStar) := by
    intro r
    induction r with
    | zero => simpa using hfp_lim
    | succ r ih => exact (hstep_from_val r ih).2
  have hshift : ∀ {u : ℕ → ℝ} {L : ℝ},
      (∀ r, Tendsto (fun k ↦ u (p k - (r + 1))) atTop (𝓝 L)) → Tendsto u atTop (𝓝 L) := by
    intro u L hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hall : ∀ᶠ k in atTop, ∀ r ∈ Finset.range (M_win + 1), dist (u (p k - (r + 1))) L < ε :=
      (Finset.eventually_all (Finset.range (M_win + 1))).2 fun r _ ↦
        eventually_atTop.2 (Metric.tendsto_atTop.1 (hu r) ε hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hall
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlo := hp_lo k; have hhi := hp_hi k
    have hr : p k - k - 1 ∈ Finset.range (M_win + 1) := Finset.mem_range.2 (by omega)
    have heq : p k - (p k - k - 1 + 1) = k := by omega
    simpa [heq] using hN k hk (p k - k - 1) hr
  exact ⟨fStar, hM_lim, hshift fun r ↦ hval (r + 1), hshift fun r ↦ (hstep_from_val r (hval r)).1⟩

/-- Under the GLL assumptions with bounded window `m k ≤ M_win`, the objective values `f (x k)`
converge to some finite limit `fStar` and the step lengths `‖x (k + 1) - x k‖` tend to `0`. -/
theorem tendsto_gll_obj_and_step_zero
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hα₀ : 0 < α₀) (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1)
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) :
    ∃ fStar, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  obtain ⟨fStar, _, hf, hs⟩ := tendsto_gll_max_obj_and_step_zero hcomp hsub hdiff hα₀ hθ0 hθ1 hγ
    hc₁ hc₂ hm0 hm_succ hm_bdd hstep hdesc hd_bound harm
  exact ⟨fStar, hf, hs⟩

/-- Every limit `xStar` of a convergent subsequence `x ∘ φ` (`φ → ∞`) of a GLL nonmonotone Armijo
trajectory is stationary (`g xStar = 0`). -/
theorem eq_zero_of_tendsto_subseq_gll
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ θMin θMax γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hU : IsOpen U) (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_cont : ContinuousOn g U)
    (hα₀ : 0 < α₀) (hθMin : 0 < θMin) (hθMax : θMax < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hθ : ∀ k, θ k ∈ Icc θMin θMax)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ)
    (hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
        f (x k + (α₀ * θ k ^ r) • d k))
    {φ : ℕ → ℕ} {xStar : E} (hφ : Tendsto φ atTop atTop) (hxφ : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    g xStar = 0 := by
  obtain ⟨hθ0, hθ1, _, hmem, _⟩ :=
    gll_bounds_and_sublevel hα₀ hθMin hθMax hγ0 hc₁ hm0 hm_succ hθ hstep hdesc harm
  have hxStar_mem : xStar ∈ sublevelSet f (x 0) :=
    hcomp.isClosed.mem_of_tendsto hxφ (Eventually.of_forall fun i ↦ hmem (φ i))
  have hxStar_U : xStar ∈ U := hsub hxStar_mem
  have hg_at : ContinuousAt g xStar := hg_cont.continuousAt (hU.mem_nhds hxStar_U)
  obtain ⟨_, _, _, hstep_zero⟩ := tendsto_gll_max_obj_and_step_zero hcomp hsub hdiff hα₀ hθ0 hθ1
    hγ0 hc₁ hc₂ hm0 hm_succ hm_bdd hstep hdesc hd_bound harm
  have hstep_sub : Tendsto (fun i ↦ ‖x (φ i + 1) - x (φ i)‖) atTop (𝓝 0) :=
    hstep_zero.comp hφ
  have hgφ : Tendsto (fun i ↦ g (x (φ i))) atTop (𝓝 (g xStar)) := hg_at.tendsto.comp hxφ
  by_contra hg_ne
  have hg_pos : 0 < ‖g xStar‖ := norm_pos_iff.mpr hg_ne
  have hh_ge1 : ∀ᶠ i in atTop, 1 ≤ h (φ i) := by
    have hlim_lhs : Tendsto (fun i ↦ α₀ * c₁ * ‖g (x (φ i))‖ ^ 2) atTop
        (𝓝 (α₀ * c₁ * ‖g xStar‖ ^ 2)) := (hgφ.norm.pow 2).const_mul (α₀ * c₁)
    have hlim_rhs : Tendsto (fun i ↦ ‖g (x (φ i))‖ * ‖x (φ i + 1) - x (φ i)‖) atTop (𝓝 0) := by
      simpa using hgφ.norm.mul hstep_sub
    have hdiff_lim := hlim_lhs.sub hlim_rhs
    rw [sub_zero] at hdiff_lim
    refine (hdiff_lim.eventually (Ioi_mem_nhds (by positivity))).mono fun i hi ↦ ?_
    by_contra hlt1
    have h0 : h (φ i) = 0 := by omega
    have hstep0 : ‖x (φ i + 1) - x (φ i)‖ = α₀ * ‖d (φ i)‖ := by
      rw [hstep (φ i), h0, pow_zero, mul_one, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hα₀.le]
    have hcs : c₁ * ‖g (x (φ i))‖ ^ 2 ≤ ‖g (x (φ i))‖ * ‖d (φ i)‖ :=
      calc c₁ * ‖g (x (φ i))‖ ^ 2 ≤ -⟪g (x (φ i)), d (φ i)⟫_ℝ := by linarith [hdesc (φ i)]
        _ = ⟪g (x (φ i)), -d (φ i)⟫_ℝ := by rw [inner_neg_right]
        _ ≤ ‖g (x (φ i))‖ * ‖-d (φ i)‖ := real_inner_le_norm _ _
        _ = ‖g (x (φ i))‖ * ‖d (φ i)‖ := by rw [norm_neg]
    rw [hstep0] at hi
    nlinarith [mul_le_mul_of_nonneg_left hcs hα₀.le]
  let β : ℕ → ℝ := fun k ↦ α₀ * θ k ^ (h k - 1)
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ mul_pos hα₀ (pow_pos (hθMin.trans_le (hθ k).1) _)
  have hβd_lim : Tendsto (fun i ↦ β (φ i) * ‖d (φ i)‖) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i ↦ (1 / θMin) * ‖x (φ i + 1) - x (φ i)‖) atTop (𝓝 0) := by
      simpa using hstep_sub.const_mul (1 / θMin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun i ↦ mul_nonneg (hβ_pos (φ i)).le (norm_nonneg _)) ?_
    refine hh_ge1.mono fun i hi ↦ ?_
    have hθ_pos : 0 < θ (φ i) := hθMin.trans_le (hθ (φ i)).1
    have hα_eq : α₀ * θ (φ i) ^ h (φ i) = θ (φ i) * β (φ i) := by
      dsimp only [β]
      conv_lhs => rw [(Nat.sub_add_cancel hi).symm, pow_succ']
      ring
    have hstep_norm : ‖x (φ i + 1) - x (φ i)‖ = θ (φ i) * (β (φ i) * ‖d (φ i)‖) := by
      rw [hstep (φ i), add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hα₀.le (pow_nonneg hθ_pos.le _)), hα_eq, mul_assoc]
    have hinv_le : (θ (φ i))⁻¹ ≤ 1 / θMin := one_div θMin ▸ inv_anti₀ hθMin (hθ (φ i)).1
    have hEq : β (φ i) * ‖d (φ i)‖ = (θ (φ i))⁻¹ * ‖x (φ i + 1) - x (φ i)‖ := by
      rw [hstep_norm, ← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hU xStar hxStar_U
  have hev_x : ∀ᶠ i in atTop, dist (x (φ i)) xStar < δ / 2 :=
    eventually_atTop.2 (Metric.tendsto_atTop.1 hxφ (δ / 2) (half_pos hδ_pos))
  have hev_step : ∀ᶠ i in atTop, β (φ i) * ‖d (φ i)‖ < δ / 2 := by
    refine (eventually_atTop.2 (Metric.tendsto_atTop.1 hβd_lim (δ / 2) (half_pos hδ_pos))).mono
      fun i hi ↦ ?_
    simpa [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos (φ i))] using hi
  have hev_ineq : ∀ᶠ i in atTop, ∃ t ∈ Ioo (0 : ℝ) 1,
      (1 - γ) * c₁ * ‖g (x (φ i))‖ ^ 2 <
        ‖g (x (φ i) + (t * β (φ i)) • d (φ i)) - g (x (φ i))‖ * (c₂ * ‖g (x (φ i))‖) := by
    refine ((hh_ge1.and hev_x).and hev_step).mono fun i ⟨⟨hi_h, hi_x⟩, hi_s⟩ ↦ ?_
    let k : ℕ := φ i
    let v : E := β k • d k
    have hv_norm : ‖v‖ = β k * ‖d k‖ := by rw [norm_smul, Real.norm_of_nonneg (hβ_pos k).le]
    have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, x k + s • v ∈ U := fun s hs ↦
      hball <| Metric.mem_ball.2 <|
        calc dist (x k + s • v) xStar
            ≤ dist (x k + s • v) (x k) + dist (x k) xStar := dist_triangle _ _ _
          _ = ‖s • v‖ + dist (x k) xStar := by rw [dist_eq_norm, add_sub_cancel_left]
          _ ≤ 1 * ‖v‖ + dist (x k) xStar := by
            rw [norm_smul, Real.norm_of_nonneg hs.1]; gcongr; exact hs.2
          _ < δ / 2 + δ / 2 := by rw [one_mul, hv_norm]; exact add_lt_add hi_s hi_x
          _ = δ := add_halves δ
    let ψ : ℝ → ℝ := fun s ↦ f (x k + s • v)
    let ψ' : ℝ → ℝ := fun s ↦ ⟪g (x k + s • v), v⟫_ℝ
    have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
      have hline : HasDerivAt (fun u : ℝ ↦ x k + u • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add (x k)
      simpa [ψ, ψ', Function.comp_def] using (hdiff _ (hseg_in s hs)).comp_hasDerivAt s hline
    obtain ⟨t, ht, hmvt⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Ioo_subset_Icc_self hs))
    have hmvt_eq : f (x k + β k • d k) - f (x k) =
        β k * ⟪g (x k + (t * β k) • d k), d k⟫_ℝ := by
      have h1 : ψ' t = (ψ 1 - ψ 0) / (1 - 0) := hmvt
      simp only [ψ, ψ', sub_zero, div_one, one_smul, zero_smul, add_zero] at h1
      rw [← h1]; simp only [v, smul_smul, inner_smul_right]
    have hstrict : γ * β k * ⟪g (x k), d k⟫_ℝ < f (x k + β k • d k) - f (x k) := by
      linarith [hmin k (h k - 1) (Nat.sub_lt hi_h zero_lt_one),
        le_fullWindowMax_self f x (m k) k]
    rw [hmvt_eq] at hstrict
    have hlt_inner : γ * ⟪g (x k), d k⟫_ℝ < ⟪g (x k + (t * β k) • d k), d k⟫_ℝ :=
      lt_of_mul_lt_mul_left (by linarith :
        β k * (γ * ⟪g (x k), d k⟫_ℝ) < β k * ⟪g (x k + (t * β k) • d k), d k⟫_ℝ) (hβ_pos k).le
    have hdiff_inner : (1 - γ) * (-⟪g (x k), d k⟫_ℝ) <
        ⟪g (x k + (t * β k) • d k) - g (x k), d k⟫_ℝ := by rw [inner_sub_left]; linarith
    have hlhs : (1 - γ) * c₁ * ‖g (x k)‖ ^ 2 ≤ (1 - γ) * (-⟪g (x k), d k⟫_ℝ) := by
      have h1 : c₁ * ‖g (x k)‖ ^ 2 ≤ -⟪g (x k), d k⟫_ℝ := by linarith [hdesc k]
      linarith [mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hγ1).le]
    have hrhs : ⟪g (x k + (t * β k) • d k) - g (x k), d k⟫_ℝ ≤
        ‖g (x k + (t * β k) • d k) - g (x k)‖ * (c₂ * ‖g (x k)‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hd_bound k) (norm_nonneg _))
    exact ⟨t, ht, lt_of_le_of_lt hlhs (lt_of_lt_of_le hdiff_inner hrhs)⟩
  classical
  let tSeq : ℕ → ℝ := fun i ↦
    if hti : ∃ t ∈ Ioo (0 : ℝ) 1, (1 - γ) * c₁ * ‖g (x (φ i))‖ ^ 2 <
        ‖g (x (φ i) + (t * β (φ i)) • d (φ i)) - g (x (φ i))‖ * (c₂ * ‖g (x (φ i))‖)
    then Classical.choose hti else 1 / 2
  have htSeq_mem : ∀ᶠ i in atTop, tSeq i ∈ Ioo (0 : ℝ) 1 :=
    hev_ineq.mono fun i hi ↦ by
      simp only [tSeq, hi, ↓reduceDIte]; exact (Classical.choose_spec hi).1
  have htSeq_ineq : ∀ᶠ i in atTop, (1 - γ) * c₁ * ‖g (x (φ i))‖ ^ 2 <
      ‖g (x (φ i) + (tSeq i * β (φ i)) • d (φ i)) - g (x (φ i))‖ * (c₂ * ‖g (x (φ i))‖) :=
    hev_ineq.mono fun i hi ↦ by
      simp only [tSeq, hi, ↓reduceDIte]; exact (Classical.choose_spec hi).2
  have hmid_step : Tendsto (fun i ↦ ‖(tSeq i * β (φ i)) • d (φ i)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hβd_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (htSeq_mem.mono fun i hti ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hti.1.le (hβ_pos (φ i)).le), mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (hβ_pos (φ i)).le (norm_nonneg _)) hti.2.le
  have hmid_lim : Tendsto (fun i ↦ x (φ i) + (tSeq i * β (φ i)) • d (φ i)) atTop (𝓝 xStar) := by
    simpa using hxφ.add (tendsto_zero_iff_norm_tendsto_zero.2 hmid_step)
  have hg_mid :
      Tendsto (fun i ↦ g (x (φ i) + (tSeq i * β (φ i)) • d (φ i))) atTop (𝓝 (g xStar)) :=
    hg_at.tendsto.comp hmid_lim
  have hlim_lhs : Tendsto (fun i ↦ (1 - γ) * c₁ * ‖g (x (φ i))‖ ^ 2) atTop
      (𝓝 ((1 - γ) * c₁ * ‖g xStar‖ ^ 2)) := (hgφ.norm.pow 2).const_mul ((1 - γ) * c₁)
  have hlim_rhs : Tendsto
      (fun i ↦ ‖g (x (φ i) + (tSeq i * β (φ i)) • d (φ i)) - g (x (φ i))‖ * (c₂ * ‖g (x (φ i))‖))
      atTop (𝓝 0) := by
    have hdiff_g := hg_mid.sub hgφ
    rw [sub_self] at hdiff_g
    simpa using hdiff_g.norm.mul (hgφ.norm.const_mul c₂)
  have hle_lim : (1 - γ) * c₁ * ‖g xStar‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (htSeq_ineq.mono fun _ hi ↦ hi.le)
  exact not_le_of_gt (mul_pos (mul_pos (sub_pos.mpr hγ1) hc₁) (sq_pos_of_pos hg_pos)) hle_lim

/-- **Grippo–Lampariello–Lucidi (1986) stationarity theorem**: every cluster point `xStar` of a
bounded-window nonmonotone Armijo trajectory lies in `sublevelSet f (x 0)` and satisfies
`g xStar = 0`. -/
theorem gll_clusterPt_stationary
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ θMin θMax γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hU : IsOpen U) (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_cont : ContinuousOn g U)
    (hα₀ : 0 < α₀) (hθMin : 0 < θMin) (hθMax : θMax < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hθ : ∀ k, θ k ∈ Icc θMin θMax)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ)
    (hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
        f (x k + (α₀ * θ k ^ r) • d k))
    {xStar : E} (hxStar : MapClusterPt xStar atTop x) :
    xStar ∈ sublevelSet f (x 0) ∧ g xStar = 0 := by
  obtain ⟨_, _, _, hmem, _⟩ :=
    gll_bounds_and_sublevel hα₀ hθMin hθMax hγ0 hc₁ hm0 hm_succ hθ hstep hdesc harm
  obtain ⟨φ, hφ, hxφ⟩ := hxStar.tendsto_subseq
  exact ⟨hcomp.isClosed.mem_of_tendsto hxφ (Eventually.of_forall fun i ↦ hmem (φ i)),
    eq_zero_of_tendsto_subseq_gll hcomp hU hsub hdiff hg_cont hα₀ hθMin hθMax hγ0 hγ1 hc₁ hc₂
      hm0 hm_succ hm_bdd hθ hstep hdesc hd_bound harm hmin hφ.tendsto_atTop hxφ⟩

/-- If in addition every iterate gradient is nonzero (`∀ k, g (x k) ≠ 0`), then no cluster point
`xStar` of a GLL nonmonotone Armijo sequence can be a local maximum of `f`. -/
theorem gll_clusterPt_not_isLocalMax
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ θMin θMax γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hU : IsOpen U) (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hα₀ : 0 < α₀) (hθMin : 0 < θMin) (hθMax : θMax < 1)
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hθ : ∀ k, θ k ∈ Icc θMin θMax)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ)
    (hg_ne : ∀ k, g (x k) ≠ 0)
    {xStar : E} (hxStar : MapClusterPt xStar atTop x) :
    ¬ IsLocalMax f xStar := by
  obtain ⟨hθ0, hθ1, _, hmem, hanti⟩ :=
    gll_bounds_and_sublevel hα₀ hθMin hθMax hγ hc₁ hm0 hm_succ hθ hstep hdesc harm
  obtain ⟨fStar, hM_lim, hf_lim, hstep_lim⟩ := tendsto_gll_max_obj_and_step_zero hcomp hsub hdiff
    hα₀ hθ0 hθ1 hγ hc₁ hc₂ hm0 hm_succ hm_bdd hstep hdesc hd_bound harm
  obtain ⟨φ, hφ, hxφ⟩ := hxStar.tendsto_subseq
  have hxStar_mem : xStar ∈ sublevelSet f (x 0) :=
    hcomp.isClosed.mem_of_tendsto hxφ (Eventually.of_forall fun i ↦ hmem (φ i))
  have hf_at : ContinuousAt f xStar :=
    ContinuousOn.continuousAt (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt)
      (hU.mem_nhds (hsub hxStar_mem))
  have hfxStar : f xStar = fStar :=
    tendsto_nhds_unique (hf_at.tendsto.comp hxφ) (hf_lim.comp hφ.tendsto_atTop)
  choose l hl_lo hl_hi hl_eq using fun k ↦ exists_max_index_window f x m k
  have hfStar_le : ∀ k, fStar ≤ fullWindowMax f x (m k) k := fun k ↦
    le_of_tendsto hM_lim (eventually_atTop.2 ⟨k, fun _ hj ↦ hanti hj⟩)
  have hfStar_lt : ∀ k, fStar < fullWindowMax f x (m k) k := fun k ↦ by
    by_contra hle
    have hk_eq : fullWindowMax f x (m k) k = fStar := le_antisymm (not_lt.1 hle) (hfStar_le k)
    have hconst : ∀ n ≥ k, fullWindowMax f x (m n) n = fStar := fun n hn ↦
      le_antisymm ((hanti hn).trans hk_eq.le) (hfStar_le n)
    let r : ℕ := k + M_win + 1
    have hl'_lo : k + 1 ≤ l r := by have := hl_lo r; have := hm_bdd r; omega
    let p : ℕ := l r - 1
    have hMp : fullWindowMax f x (m p) p = fStar := hconst p (by omega)
    have hfp : f (x (p + 1)) = fStar := by
      rw [show p + 1 = l r by omega, ← hl_eq r, hconst r (by omega)]
    have hαp_pos : 0 < α₀ * θ p ^ h p := mul_pos hα₀ (pow_pos (hθMin.trans_le (hθ p).1) (h p))
    have harm_p : f (x (p + 1)) ≤
        fullWindowMax f x (m p) p + γ * (α₀ * θ p ^ h p) * ⟪g (x p), d p⟫_ℝ :=
      hstep p ▸ harm p
    have hmul_le := mul_le_mul_of_nonneg_left (hdesc p) (mul_nonneg hγ.le hαp_pos.le)
    have hg_pos : 0 < γ * c₁ * (α₀ * θ p ^ h p) * ‖g (x p)‖ ^ 2 :=
      mul_pos (mul_pos (mul_pos hγ hc₁) hαp_pos) (sq_pos_of_pos (norm_pos_iff.mpr (hg_ne p)))
    linarith
  have hl_diff_zero : Tendsto (fun k ↦ ‖x k - x (l k)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (M_win + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hstep_lim δ hδ
    refine ⟨N + M_win, fun k hk ↦ ?_⟩
    have hstep_r : ∀ r < k - l k, ‖x (l k + r + 1) - x (l k + r)‖ < δ := fun r _ ↦ by
      have hidx : N ≤ l k + r := by have := hl_lo k; have := hm_bdd k; omega
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN (l k + r) hidx
    have hsum_le : ‖x k - x (l k)‖ ≤ ∑ _r ∈ Finset.range (k - l k), δ := by
      have h1 := norm_sub_add_le_sum_range x (l k) (k - l k)
      rw [Nat.add_sub_of_le (hl_hi k)] at h1
      exact h1.trans (Finset.sum_le_sum fun r hr ↦ (hstep_r r (Finset.mem_range.mp hr)).le)
    have hcard : ((k - l k : ℕ) : ℝ) ≤ M_win :=
      Nat.cast_le.mpr (by have := hl_lo k; have := hm_bdd k; omega)
    have hlt_eps : ((k - l k : ℕ) : ℝ) * δ < ε :=
      calc ((k - l k : ℕ) : ℝ) * δ ≤ (M_win : ℝ) * (ε / (M_win + 1)) :=
            mul_le_mul_of_nonneg_right hcard hδ.le
        _ < (M_win + 1 : ℝ) * (ε / (M_win + 1)) := by gcongr; linarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    calc ‖x k - x (l k)‖ ≤ ∑ _r ∈ Finset.range (k - l k), δ := hsum_le
      _ = ((k - l k : ℕ) : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := hlt_eps
  have hl_lim : Tendsto (fun i ↦ x (l (φ i))) atTop (𝓝 xStar) := by
    have hzero : Tendsto (fun i ↦ x (l (φ i)) - x (φ i)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Function.comp_def, norm_sub_rev] using hl_diff_zero.comp hφ.tendsto_atTop
    simpa using hzero.add hxφ
  intro hmax
  obtain ⟨i, hi⟩ := (hl_lim.eventually (hmax.mono fun _ hy ↦ hy)).exists
  exact not_le_of_gt (by rw [hfxStar, ← hl_eq (φ i)]; exact hfStar_lt (φ i)) hi

/-- If the set of stationary points in `sublevelSet f (x 0)` is finite, then the entire GLL
nonmonotone Armijo iterate sequence converges to a single stationary point
`xStar ∈ sublevelSet f (x 0)`. -/
theorem gll_tendsto_of_finite_stationary
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ θMin θMax γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hU : IsOpen U) (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_cont : ContinuousOn g U)
    (hα₀ : 0 < α₀) (hθMin : 0 < θMin) (hθMax : θMax < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hθ : ∀ k, θ k ∈ Icc θMin θMax)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ)
    (hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
        f (x k + (α₀ * θ k ^ r) • d k))
    (hfin : {z ∈ sublevelSet f (x 0) | g z = 0}.Finite) :
    ∃ xStar ∈ sublevelSet f (x 0), g xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hθ0, hθ1, _, hmem, _⟩ :=
    gll_bounds_and_sublevel hα₀ hθMin hθMax hγ0 hc₁ hm0 hm_succ hθ hstep hdesc harm
  obtain ⟨xStar, hxStar_mem, φ, hφ, hxφ⟩ := hcomp.tendsto_subseq hmem
  have hxStar_zero : g xStar = 0 :=
    eq_zero_of_tendsto_subseq_gll hcomp hU hsub hdiff hg_cont hα₀ hθMin hθMax hγ0 hγ1 hc₁ hc₂
      hm0 hm_succ hm_bdd hθ hstep hdesc hd_bound harm hmin hφ.tendsto_atTop hxφ
  refine ⟨xStar, hxStar_mem, hxStar_zero, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  let S : Set E := {z ∈ sublevelSet f (x 0) | g z = 0}
  classical
  let S' : Finset E := hfin.toFinset.erase xStar
  let r : ℝ :=
    if hS' : S'.Nonempty then min (ε / 2) (S'.inf' hS' (fun z ↦ dist z xStar) / 3) else ε / 2
  have hr_pos : 0 < r := by
    by_cases hS' : S'.Nonempty
    · simp only [r, hS', ↓reduceDIte]
      refine lt_min (half_pos hε) (div_pos ?_ (by norm_num))
      exact (Finset.lt_inf'_iff _).2 fun z hz ↦ dist_pos.mpr (Finset.mem_erase.mp hz).1
    · simp only [r, hS', ↓reduceDIte]; exact half_pos hε
  have hr_lt_eps : r < ε := by
    have hle : r ≤ ε / 2 := by
      by_cases hS' : S'.Nonempty <;> simp [r, hS']
    linarith
  have hS_sep : ∀ z ∈ S, z ≠ xStar → 2 * r < dist z xStar := fun z hz hzne ↦ by
    have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨hzne, hfin.mem_toFinset.mpr hz⟩
    have hS' : S'.Nonempty := ⟨z, hzS'⟩
    have hle : r ≤ S'.inf' hS' (fun w ↦ dist w xStar) / 3 := by
      simp only [r, hS', ↓reduceDIte]; exact min_le_right _ _
    have hinf_le : S'.inf' hS' (fun w ↦ dist w xStar) ≤ dist z xStar :=
      Finset.inf'_le (fun w ↦ dist w xStar) hzS'
    linarith
  let A : Set E := {z : E | r ≤ dist z xStar ∧ dist z xStar ≤ 2 * r}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hA_disj : ∀ z ∈ sublevelSet f (x 0) ∩ A, z ∉ S := fun z ⟨_, hzA⟩ hzS ↦ by
    have hne : z ≠ xStar := fun hzx ↦ by
      have h1 : r ≤ dist z xStar := hzA.1
      rw [hzx, dist_self] at h1; linarith
    linarith [hS_sep z hzS hne, hzA.2]
  have hnot_freq : ¬ ∃ᶠ k in atTop, x k ∈ A := fun hfreq ↦ by
    obtain ⟨w, hw_mem, ψ, hψ, hxψ⟩ := (hcomp.inter_right hA_closed).tendsto_subseq'
      (hfreq.mono fun k hk ↦ ⟨hmem k, hk⟩)
    exact hA_disj w hw_mem ⟨hw_mem.1,
      eq_zero_of_tendsto_subseq_gll hcomp hU hsub hdiff hg_cont hα₀ hθMin hθMax hγ0 hγ1 hc₁ hc₂
        hm0 hm_succ hm_bdd hθ hstep hdesc hd_bound harm hmin hψ.tendsto_atTop hxψ⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (Filter.not_frequently.mp hnot_freq)
  obtain ⟨_, _, _, hstep_lim⟩ := tendsto_gll_max_obj_and_step_zero hcomp hsub hdiff hα₀ hθ0 hθ1
    hγ0 hc₁ hc₂ hm0 hm_succ hm_bdd hstep hdesc hd_bound harm
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hstep_lim r hr_pos
  have hev_close : ∀ᶠ i in atTop, dist (x (φ i)) xStar < r :=
    eventually_atTop.2 (Metric.tendsto_atTop.1 hxφ r hr_pos)
  obtain ⟨i, hi_close, hi_ge⟩ :=
    (hev_close.and (hφ.tendsto_atTop.eventually_ge_atTop (max K₀ K₁))).exists
  let k₀ : ℕ := φ i
  have hball_all : ∀ n : ℕ, dist (x (k₀ + n)) xStar < r := by
    intro n
    induction n with
    | zero => simpa [k₀] using hi_close
    | succ n ih =>
      have hk_ge1 : K₁ ≤ k₀ + n := le_trans (le_max_right K₀ K₁) (by omega)
      have hstep_r : ‖x (k₀ + n + 1) - x (k₀ + n)‖ < r := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hK₁ (k₀ + n) hk_ge1
      have hlt_2r : dist (x (k₀ + n + 1)) xStar ≤ 2 * r := by
        have htri := dist_triangle (x (k₀ + n + 1)) (x (k₀ + n)) xStar
        rw [dist_eq_norm (x (k₀ + n + 1)) (x (k₀ + n))] at htri
        linarith
      have hnotA : x (k₀ + n + 1) ∉ A :=
        hK₀ (k₀ + n + 1) (le_trans (le_max_left K₀ K₁) (by omega))
      by_contra hge
      exact hnotA ⟨not_lt.1 hge, hlt_2r⟩
  obtain ⟨k, hk_ge, hk_far⟩ := hfar k₀
  have hk_close : dist (x k) xStar < r := by
    simpa [Nat.add_sub_of_le hk_ge] using hball_all (k - k₀)
  linarith

section HilbertAndSpecializations

/-- In a real Hilbert space, `InnerProductSpace.toDual ℝ E (∇ f z)` equals `innerSL ℝ (∇ f z)`,
yielding the `innerSL` Fréchet derivative from `DifferentiableAt ℝ f z`. -/
theorem hasFDerivAt_innerSL_gradient [CompleteSpace E] {f : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt f (innerSL ℝ (∇ f z)) z := by
  have hdual : InnerProductSpace.toDual ℝ E (∇ f z) = innerSL ℝ (∇ f z) := by
    ext v; simp [innerSL_apply_apply]
  exact hdual ▸ hf.hasGradientAt.hasFDerivAt

/-- **Finite-dimensional GLL convergence theorem**: when `E` is finite-dimensional, `f` is
continuous, and `sublevelSet f (x 0)` is bounded,
`isCompact_sublevelSet_of_isBounded_of_continuous` supplies compactness and yields full GLL
sublevel invariance, ceiling monotonicity, vanishing steps, objective convergence, and
stationarity of every cluster point. -/
theorem gll_convergence_of_isBounded_sublevel [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ} {θ : ℕ → ℝ}
    {α₀ θMin θMax γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hf_cont : Continuous f) (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hU : IsOpen U) (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_cont : ContinuousOn g U)
    (hα₀ : 0 < α₀) (hθMin : 0 < θMin) (hθMax : θMax < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hθ : ∀ k, θ k ∈ Icc θMin θMax)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ k ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ)
    (hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k + γ * (α₀ * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
        f (x k + (α₀ * θ k ^ r) • d k)) :
    (∀ k, x k ∈ sublevelSet f (x 0)) ∧
      Antitone (fun k ↦ fullWindowMax f x (m k) k) ∧
      (∃ fStar, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) ∧
        Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) ∧
      (∀ xStar, MapClusterPt xStar atTop x → xStar ∈ sublevelSet f (x 0) ∧ g xStar = 0) := by
  have hcomp : IsCompact (sublevelSet f (x 0)) :=
    isCompact_sublevelSet_of_isBounded_of_continuous hf_cont hbdd
  obtain ⟨hθ0, hθ1, _, hmem, hanti⟩ :=
    gll_bounds_and_sublevel hα₀ hθMin hθMax hγ0 hc₁ hm0 hm_succ hθ hstep hdesc harm
  exact ⟨hmem, hanti,
    tendsto_gll_obj_and_step_zero hcomp hsub hdiff hα₀ hθ0 hθ1 hγ0 hc₁ hc₂ hm0
      hm_succ hm_bdd hstep hdesc hd_bound harm,
    fun _ hxStar ↦ gll_clusterPt_stationary hcomp hU hsub hdiff hg_cont hα₀
      hθMin hθMax hγ0 hγ1 hc₁ hc₂ hm0 hm_succ hm_bdd hθ hstep hdesc hd_bound harm hmin hxStar⟩

/-- **Constant-`θ` GLL convergence specialization**: specialization of the GLL convergence theorem
to a fixed backtracking contraction factor `θ ∈ (0, 1)`. -/
theorem gll_convergence_const_theta
    {f : E → ℝ} {g : E → E} {U : Set E} {x d : ℕ → E} {m h : ℕ → ℕ}
    {α₀ θ γ c₁ c₂ : ℝ} {M_win : ℕ}
    (hcomp : IsCompact (sublevelSet f (x 0)))
    (hU : IsOpen U) (hsub : sublevelSet f (x 0) ⊆ U)
    (hdiff : ∀ z ∈ U, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_cont : ContinuousOn g U)
    (hα₀ : 0 < α₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hm0 : m 0 = 0) (hm_succ : ∀ k, m (k + 1) ≤ m k + 1) (hm_bdd : ∀ k, m k ≤ M_win)
    (hstep : ∀ k, x (k + 1) = x k + (α₀ * θ ^ h k) • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -c₁ * ‖g (x k)‖ ^ 2)
    (hd_bound : ∀ k, ‖d k‖ ≤ c₂ * ‖g (x k)‖)
    (harm : ∀ k, f (x k + (α₀ * θ ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + γ * (α₀ * θ ^ h k) * ⟪g (x k), d k⟫_ℝ)
    (hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k + γ * (α₀ * θ ^ r) * ⟪g (x k), d k⟫_ℝ <
        f (x k + (α₀ * θ ^ r) • d k)) :
    (∀ k, x k ∈ sublevelSet f (x 0)) ∧
      Antitone (fun k ↦ fullWindowMax f x (m k) k) ∧
      (∃ fStar, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) ∧
        Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) ∧
      (∀ xStar, MapClusterPt xStar atTop x → xStar ∈ sublevelSet f (x 0) ∧ g xStar = 0) := by
  have hθ_const : ∀ _ : ℕ, θ ∈ Icc θ θ := fun _ ↦ ⟨le_rfl, le_rfl⟩
  obtain ⟨hθ_nn, hθ_le1, _, hmem, hanti⟩ :=
    gll_bounds_and_sublevel hα₀ hθ0 hθ1 hγ0 hc₁ hm0 hm_succ hθ_const hstep hdesc harm
  exact ⟨hmem, hanti,
    tendsto_gll_obj_and_step_zero hcomp hsub hdiff hα₀ hθ_nn hθ_le1 hγ0 hc₁ hc₂
      hm0 hm_succ hm_bdd hstep hdesc hd_bound harm,
    fun _ hxStar ↦ gll_clusterPt_stationary hcomp hU hsub hdiff hg_cont hα₀ hθ0
      hθ1 hγ0 hγ1 hc₁ hc₂ hm0 hm_succ hm_bdd hθ_const hstep hdesc hd_bound harm hmin hxStar⟩

end HilbertAndSpecializations

end GrippoLamparielloLucidi

section Witnesses

/-! ### 4. Positive Euclidean witness and unbounded-window sharpness counterexample -/

private lemma hasFDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
  have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = innerSL ℝ x := by
    ext v
    simp [two_smul, innerSL_apply_apply]
    ring
  exact hsmul ▸ h2

/-- **Positive Euclidean witness on `EuclideanSpace ℝ (Fin 2)`**: for `f z = (1 / 2) * ‖z‖ ^ 2`,
`g z = z`, `x k = (1 / 2) ^ k • e₀`, `d k = -x k`, sliding window `m k = min k 1` (`M_win = 1`),
`α₀ = 6`, `θ = 1 / 12`, and `γ = 1 / 4`, the backtracking exponent `gllBacktrackExp` equals `1`
at every step, every GLL hypothesis holds, and `x k → 0` and `f (x k) → 0`. -/
private theorem gll_half_norm_sq_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : E → E := fun z ↦ z
    let e₀ : E := EuclideanSpace.single 0 1
    let x : ℕ → E := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
    let d : ℕ → E := fun k ↦ -x k
    let m : ℕ → ℕ := fun k ↦ min k 1
    let h : ℕ → ℕ := fun k ↦
      gllBacktrackExp f g 6 (1 / 12) (1 / 4) (fullWindowMax f x (m k) k) (x k) (d k)
    IsCompact (sublevelSet f (x 0)) ∧
      (∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      Continuous g ∧
      m 0 = 0 ∧ (∀ k, m (k + 1) ≤ m k + 1) ∧ (∀ k, m k ≤ 1) ∧
      (∀ k, h k = 1) ∧
      (∀ k, x (k + 1) = x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) • d k) ∧
      (∀ k, ⟪g (x k), d k⟫_ℝ ≤ -(1 : ℝ) * ‖g (x k)‖ ^ 2) ∧
      (∀ k, ‖d k‖ ≤ (1 : ℝ) * ‖g (x k)‖) ∧
      (∀ k, f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) • d k) ≤
        fullWindowMax f x (m k) k +
          (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) * ⟪g (x k), d k⟫_ℝ) ∧
      (∀ k, ∀ r < h k,
        fullWindowMax f x (m k) k +
          (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ r) * ⟪g (x k), d k⟫_ℝ <
            f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ r) • d k)) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 0) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let g : E → E := fun z ↦ z
  let e₀ : E := EuclideanSpace.single 0 1
  let x : ℕ → E := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
  let d : ℕ → E := fun k ↦ -x k
  let m : ℕ → ℕ := fun k ↦ min k 1
  let h : ℕ → ℕ := fun k ↦
    gllBacktrackExp f g 6 (1 / 12) (1 / 4) (fullWindowMax f x (m k) k) (x k) (d k)
  have hpow4 : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [sq, ← mul_pow]; norm_num
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hx_norm : ∀ k, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hfx : ∀ k, f (x k) = (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ k) := fun k ↦ by
    dsimp only [f]; rw [hx_norm k, hpow4 k]
  have hf_cont : Continuous f := by fun_prop
  have hbdd : Bornology.IsBounded (sublevelSet f (x 0)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [mem_sublevelSet_iff, show f (x 0) = 1 / 2 by simpa using hfx 0] at hz
    have hsq : ‖z‖ ^ 2 ≤ 1 := by dsimp [f] at hz; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z]
  have hcomp : IsCompact (sublevelSet f (x 0)) :=
    isCompact_sublevelSet_of_isBounded_of_continuous hf_cont hbdd
  have hm_bdd : ∀ k, m k ≤ 1 := fun k ↦ min_le_right k 1
  have hM_val : ∀ k, fullWindowMax f x (m k) k ≤ 2 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    refine fullWindowMax_le_iff.mpr fun j hj ↦ ?_
    rw [hfx (k - j)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hj.trans (hm_bdd k)) with rfl | rfl
    · simp only [Nat.sub_zero]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k by positivity]
    · rcases k with _ | k
      · norm_num
      · simp only [Nat.add_sub_cancel, pow_succ']; linarith
  have hinner : ∀ k, ⟪g (x k), d k⟫_ℝ = -(1 / 4 : ℝ) ^ k := fun k ↦ by
    dsimp only [g, d]; rw [inner_neg_right, real_inner_self_eq_norm_sq, hx_norm k, hpow4 k]
  have hfail0 : ∀ k, fullWindowMax f x (m k) k +
      (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ 0) * ⟪g (x k), d k⟫_ℝ <
        f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ 0) • d k) := fun k ↦ by
    have hpt : x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ 0) • d k = (-5 : ℝ) • x k := by
      dsimp only [d]; rw [pow_zero, mul_one, smul_neg, ← sub_eq_add_neg]; module
    have hf_pt : f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ 0) • d k) =
        (25 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
      rw [hpt]; dsimp only [f]
      rw [norm_smul, Real.norm_of_nonpos (by norm_num), hx_norm k, mul_pow, hpow4 k]; ring
    rw [hf_pt, hinner k, pow_zero, mul_one]
    linarith [hM_val k, show (0 : ℝ) < (1 / 4 : ℝ) ^ k by positivity]
  have hpass1 : ∀ k, f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ 1) • d k) ≤
      fullWindowMax f x (m k) k +
        (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ 1) * ⟪g (x k), d k⟫_ℝ := fun k ↦ by
    have hpt : x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ 1) • d k = x (k + 1) := by
      dsimp only [x, d]; rw [pow_one, pow_succ']; module
    rw [hpt, hfx (k + 1), hinner k, pow_one, pow_succ']
    have hself := le_fullWindowMax_self f x (m k) k
    rw [hfx k] at hself
    linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k by positivity]
  have hh_eq : ∀ k, h k = 1 := fun k ↦ by
    refine le_antisymm ?_ (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ ?_))
    · by_contra hgt
      have hmin := gllBacktrackExp_min (f := f) (g := g) (α₀ := 6) (θ := 1 / 12) (γ := 1 / 4)
        (refVal := fullWindowMax f x (m k) k) (x := x k) (d := d k) (r := 1) (not_le.mp hgt)
      exact not_lt_of_ge (hpass1 k) hmin
    · have hex : ∃ r : ℕ, f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ r) • d k) ≤
          fullWindowMax f x (m k) k +
            (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ r) * ⟪g (x k), d k⟫_ℝ := ⟨1, hpass1 k⟩
      have hspec := gllBacktrackExp_spec hex
      change f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) • d k) ≤
          fullWindowMax f x (m k) k +
            (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) * ⟪g (x k), d k⟫_ℝ at hspec
      rw [h0] at hspec
      exact not_lt_of_ge hspec (hfail0 k)
  have hstep : ∀ k, x (k + 1) = x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) • d k := fun k ↦ by
    rw [hh_eq k, pow_one]; dsimp only [x, d]; rw [pow_succ']; module
  have hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -(1 : ℝ) * ‖g (x k)‖ ^ 2 := fun k ↦ by
    dsimp only [g]; rw [hinner k, hx_norm k, hpow4 k]; linarith
  have hd_bound : ∀ k, ‖d k‖ ≤ (1 : ℝ) * ‖g (x k)‖ := fun k ↦ by
    dsimp only [d, g]; rw [norm_neg, one_mul]
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).smul_const e₀
  have hfx_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at hmul
    exact hmul.congr fun k ↦ (hfx k).symm
  have harm : ∀ k, f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) • d k) ≤
      fullWindowMax f x (m k) k +
        (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ h k) * ⟪g (x k), d k⟫_ℝ := fun k ↦ by
    rw [hh_eq k]; exact hpass1 k
  have hmin : ∀ k, ∀ r < h k,
      fullWindowMax f x (m k) k +
        (1 / 4 : ℝ) * ((6 : ℝ) * (1 / 12 : ℝ) ^ r) * ⟪g (x k), d k⟫_ℝ <
          f (x k + ((6 : ℝ) * (1 / 12 : ℝ) ^ r) • d k) := fun k r hr ↦ by
    rw [hh_eq k] at hr; obtain rfl := Nat.lt_one_iff.mp hr; exact hfail0 k
  exact ⟨hcomp, hasFDerivAt_half_norm_sq, continuous_id, rfl, fun _ ↦ by omega, hm_bdd, hh_eq,
    hstep, hdesc, hd_bound, harm, hmin, hx_lim, hfx_lim⟩

/-- **Sharpness counterexample (necessity of bounded window `m k ≤ M_win`)**: on `ℝ` with
`f z = (1 / 2) * z ^ 2`, `g z = z`, `x 0 = 2`, `x (k + 1) = (-1) ^ k`, `m k = k`, `d 0 = -1`,
`d (k + 1) = -2 * (-1) ^ k`, `α k = 1` (`α₀ = 1`, `θ k = 1 / 2`, `h k = 0`), and `γ = 1 / 4`,
every GLL hypothesis EXCEPT `m k ≤ M_win` holds, yet `x` diverges and its cluster points `1` and
`-1` are non-stationary (`g 1 = 1 ≠ 0` and `g (-1) = -1 ≠ 0`). -/
theorem exists_unboundedWindow_nonmonotone_twoCycle :
    let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let g : ℝ → ℝ := fun z ↦ z
    let x : ℕ → ℝ := fun | 0 => 2 | k + 1 => (-1 : ℝ) ^ k
    let d : ℕ → ℝ := fun | 0 => -1 | k + 1 => -2 * (-1 : ℝ) ^ k
    let m : ℕ → ℕ := fun k ↦ k
    let h : ℕ → ℕ := fun _ ↦ 0
    let θ : ℕ → ℝ := fun _ ↦ 1 / 2
    IsCompact (sublevelSet f (x 0)) ∧
      (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      Continuous g ∧
      m 0 = 0 ∧
      (∀ k, m (k + 1) ≤ m k + 1) ∧
      (∀ k, θ k ∈ Icc (1 / 2 : ℝ) (1 / 2)) ∧
      (∀ k, x (k + 1) = x k + ((1 : ℝ) * θ k ^ h k) • d k) ∧
      (∀ k, ⟪g (x k), d k⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖g (x k)‖ ^ 2) ∧
      (∀ k, ‖d k‖ ≤ (2 : ℝ) * ‖g (x k)‖) ∧
      (∀ k, f (x k + ((1 : ℝ) * θ k ^ h k) • d k) ≤
        fullWindowMax f x (m k) k + (1 / 4 : ℝ) * ((1 : ℝ) * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ) ∧
      (∀ k, ∀ r < h k, fullWindowMax f x (m k) k +
        (1 / 4 : ℝ) * ((1 : ℝ) * θ k ^ r) * ⟪g (x k), d k⟫_ℝ <
          f (x k + ((1 : ℝ) * θ k ^ r) • d k)) ∧
      (¬ ∃ M_win : ℕ, ∀ k, m k ≤ M_win) ∧
      (¬ ∃ xStar : ℝ, Tendsto x atTop (𝓝 xStar)) ∧
      MapClusterPt (1 : ℝ) atTop x ∧ g 1 ≠ 0 ∧
      MapClusterPt (-1 : ℝ) atTop x ∧ g (-1) ≠ 0 := by
  dsimp only
  let f : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
  let g : ℝ → ℝ := fun z ↦ z
  let x : ℕ → ℝ := fun | 0 => 2 | k + 1 => (-1 : ℝ) ^ k
  let d : ℕ → ℝ := fun | 0 => -1 | k + 1 => -2 * (-1 : ℝ) ^ k
  let m : ℕ → ℕ := fun k ↦ k
  let h : ℕ → ℕ := fun _ ↦ 0
  let θ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hf_cont : Continuous f := by fun_prop
  have hbdd : Bornology.IsBounded (sublevelSet f (x 0)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨2, fun z hz ↦ ?_⟩
    rw [mem_sublevelSet_iff, show f (x 0) = 2 by dsimp only [f, x]; norm_num] at hz
    have hsq : z ^ 2 ≤ 4 := by dsimp only [f] at hz; linarith
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hcomp : IsCompact (sublevelSet f (x 0)) :=
    isCompact_sublevelSet_of_isBounded_of_continuous hf_cont hbdd
  have hdiff : ∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
    simpa [f, g, Real.norm_eq_abs, sq_abs] using hasFDerivAt_half_norm_sq z
  have hstep : ∀ k, x (k + 1) = x k + ((1 : ℝ) * θ k ^ h k) • d k := fun k ↦ by
    rcases k with _ | k
    · norm_num [x, d, θ, h]
    · simp only [h, pow_zero, mul_one, one_smul, x, d]; rw [pow_succ']; ring
  have hsq1 : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖g (x k)‖ ^ 2 := fun k ↦ by
    rcases k with _ | k
    · norm_num [g, x, d]
    · simp only [g, x, d, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      nlinarith [hsq1 k]
  have hd_bound : ∀ k, ‖d k‖ ≤ (2 : ℝ) * ‖g (x k)‖ := fun k ↦ by
    rcases k with _ | k
    · norm_num [g, x, d]
    · simp only [g, x, d, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_one, one_pow, mul_one]
      norm_num
  have hM_eq2 : ∀ k, fullWindowMax f x (m k) k = 2 := fun k ↦ by
    apply le_antisymm
    · refine fullWindowMax_le_iff.mpr fun j _ ↦ ?_
      rcases k - j with _ | r
      · norm_num [f, x]
      · dsimp only [f, x]; rw [hsq1 r]; norm_num
    · have h0 := le_fullWindowMax_of_le f x (k := k) (le_rfl : k ≤ m k)
      rw [Nat.sub_self, show f (x 0) = 2 by norm_num [f, x]] at h0
      exact h0
  have harm : ∀ k, f (x k + ((1 : ℝ) * θ k ^ h k) • d k) ≤
      fullWindowMax f x (m k) k + (1 / 4 : ℝ) * ((1 : ℝ) * θ k ^ h k) * ⟪g (x k), d k⟫_ℝ := by
    intro k
    rw [← hstep k, hM_eq2 k]
    rcases k with _ | k
    · norm_num [f, g, x, d, θ, h]
    · simp only [f, g, x, d, h, pow_zero, mul_one, RCLike.inner_apply, conj_trivial]
      rw [hsq1 (k + 1)]; nlinarith [hsq1 k]
  have hunbdd : ¬ ∃ M_win : ℕ, ∀ k, m k ≤ M_win := fun ⟨M_win, hM⟩ ↦
    Nat.not_succ_le_self M_win (hM (M_win + 1))
  have hsub1 : Tendsto (fun n ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
  have hsub2 : Tendsto (fun n ↦ 2 * n + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
  have hφ1_lim : Tendsto (x ∘ fun n ↦ 2 * n + 1) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ by
      dsimp only [Function.comp_apply, x]; rw [pow_mul]; norm_num
  have hφ2_lim : Tendsto (x ∘ fun n ↦ 2 * n + 2) atTop (𝓝 (-1 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ by
      dsimp only [Function.comp_apply, x]; rw [pow_succ, pow_mul]; norm_num
  have hcl1 : MapClusterPt (1 : ℝ) atTop x :=
    (mapClusterPt_comp.mp hφ1_lim.mapClusterPt).mono hsub1
  have hcl2 : MapClusterPt (-1 : ℝ) atTop x :=
    (mapClusterPt_comp.mp hφ2_lim.mapClusterPt).mono hsub2
  have hdiv : ¬ ∃ xStar : ℝ, Tendsto x atTop (𝓝 xStar) := fun ⟨xStar, hxStar⟩ ↦ by
    have eq1 : xStar = 1 := tendsto_nhds_unique (hxStar.comp hsub1) hφ1_lim
    have eq2 : xStar = -1 := tendsto_nhds_unique (hxStar.comp hsub2) hφ2_lim
    linarith
  exact ⟨hcomp, hdiff, continuous_id, rfl, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, hstep, hdesc,
    hd_bound, harm, fun _ r hr ↦ absurd hr (Nat.not_lt_zero r), hunbdd, hdiv, hcl1,
    by norm_num [g], hcl2, by norm_num [g]⟩

end Witnesses

end PaperLib.Optimization
