module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Sign-Aware Bounds, Tangent--Secant Envelopes, and Breakpoint Partitions

Reusable foundations on `ℝ` for sign-aware bilinear bounds, univariate tangent--secant and
two-tangent envelopes, and strictly increasing breakpoint partitions
(`PaperLib.Optimization.GlobalOptimization.SpatialBranchAndBound.Envelope`):

1. **Sign-aware linear bounds**: `PaperLib.Optimization.posPartReal`,
   `PaperLib.Optimization.negPartReal`, `PaperLib.Optimization.signAwareLower`,
   `PaperLib.Optimization.signAwareUpper`, decomposition identities, exact width
   `|α| * (kU - kL)`, endpoint attainment, and finite-sum extensions.
2. **Univariate tangent--secant and two-tangent envelopes**: `PaperLib.Optimization.intervalSecant`,
   `PaperLib.Optimization.tangentLine`, `PaperLib.Optimization.twoTangentLower`,
   `PaperLib.Optimization.twoTangentUpper`, convex and concave validity with endpoint
   interpolation, single-tangent validity at arbitrary interior points, monotone box-tightness,
   and uniform $O(b - a)$ gap estimates.
3. **Breakpoint partitions**: `PaperLib.Optimization.BreakpointPartition`,
   `PaperLib.Optimization.BreakpointPartition.uniform`,
   `PaperLib.Optimization.BreakpointPartition.insert`,
   `PaperLib.Optimization.BreakpointPartition.segIndex`, mesh-size bounds, and covering.

## Main declarations

- `PaperLib.Optimization.posPartReal`, `PaperLib.Optimization.negPartReal`,
  `PaperLib.Optimization.signAwareLower`, `PaperLib.Optimization.signAwareUpper`,
  `PaperLib.Optimization.signAwareLower_le_mul`, `PaperLib.Optimization.mul_le_signAwareUpper`,
  `PaperLib.Optimization.signAwareUpper_sub_signAwareLower`,
  `PaperLib.Optimization.exists_mul_eq_signAwareLower`,
  `PaperLib.Optimization.exists_mul_eq_signAwareUpper`,
  `PaperLib.Optimization.sum_signAwareLower_le`, `PaperLib.Optimization.le_sum_signAwareUpper`,
  `PaperLib.Optimization.sum_signAwareUpper_sub_sum_signAwareLower`.
- `PaperLib.Optimization.intervalSecant`, `PaperLib.Optimization.tangentLine`,
  `PaperLib.Optimization.twoTangentLower`, `PaperLib.Optimization.twoTangentUpper`,
  `PaperLib.Optimization.tangentLine_le_of_convexOn`,
  `PaperLib.Optimization.twoTangentLower_le_of_convexOn`,
  `PaperLib.Optimization.le_intervalSecant_of_convexOn`,
  `PaperLib.Optimization.le_tangentLine_of_concaveOn`,
  `PaperLib.Optimization.le_twoTangentUpper_of_concaveOn`,
  `PaperLib.Optimization.intervalSecant_le_of_concaveOn`,
  `PaperLib.Optimization.boxTightness_of_convexOn`,
  `PaperLib.Optimization.boxTightness_of_concaveOn`,
  `PaperLib.Optimization.intervalSecant_sub_twoTangentLower_le`,
  `PaperLib.Optimization.convex_envelope_errors_le`,
  `PaperLib.Optimization.twoTangentUpper_sub_intervalSecant_le`,
  `PaperLib.Optimization.concave_envelope_errors_le`.
- `PaperLib.Optimization.BreakpointPartition`,
  `PaperLib.Optimization.BreakpointPartition.uniform`,
  `PaperLib.Optimization.BreakpointPartition.insert`,
  `PaperLib.Optimization.BreakpointPartition.insert_meshSize_le`,
  `PaperLib.Optimization.BreakpointPartition.insert_segIcc_subset_Icc`,
  `PaperLib.Optimization.BreakpointPartition.segIndex`,
  `PaperLib.Optimization.BreakpointPartition.mem_segIcc_segIndex`.

## References

- R. Horst, P. M. Pardalos, and N. V. Thoai, *Introduction to Global Optimization*, 2nd ed.,
  Springer, 2000 (DOI: 10.1007/978-1-4615-0015-5).
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I ---
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147--175
  (DOI: 10.1007/bf01580665).
- E. M. B. Smith and C. C. Pantelides, *A symbolic reformulation/spatial branch-and-bound
  algorithm for the global optimisation of nonconvex MINLPs*, Computers & Chemical Engineering 23
  (1999), 457--478 (DOI: 10.1016/s0098-1354(98)00286-5).
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002 (DOI: 10.1007/978-1-4757-3532-1).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Sign-Aware Linear Bounds -/

section SignAwareBounds

/-- Nonnegative positive part $\alpha^+ := \max(\alpha, 0)$ of a real scalar $\alpha$. -/
def posPartReal (α : ℝ) : ℝ := max α 0

theorem posPartReal_def (α : ℝ) : posPartReal α = max α 0 := by unfold posPartReal; rfl

/-- Nonnegative negative part $\alpha^- := \max(-\alpha, 0)$ of a real scalar $\alpha$. -/
def negPartReal (α : ℝ) : ℝ := max (-α) 0

theorem negPartReal_def (α : ℝ) : negPartReal α = max (-α) 0 := by unfold negPartReal; rfl

/-- Zero evaluation `posPartReal 0 = 0`. -/
@[grind =] theorem posPartReal_zero : posPartReal 0 = 0 := by simp [posPartReal_def]

/-- Zero evaluation `negPartReal 0 = 0`. -/
@[grind =] theorem negPartReal_zero : negPartReal 0 = 0 := by simp [negPartReal_def]

/-- Nonnegativity of `posPartReal α`. -/
theorem posPartReal_nonneg (α : ℝ) : 0 ≤ posPartReal α := le_max_right α 0

/-- Nonnegativity of `negPartReal α`. -/
theorem negPartReal_nonneg (α : ℝ) : 0 ≤ negPartReal α := le_max_right (-α) 0

@[simp, grind =]
theorem posPartReal_of_nonneg {α : ℝ} (h : 0 ≤ α) : posPartReal α = α := max_eq_left h

@[simp, grind =]
theorem posPartReal_of_nonpos {α : ℝ} (h : α ≤ 0) : posPartReal α = 0 := max_eq_right h

@[simp, grind =]
theorem negPartReal_of_nonneg {α : ℝ} (h : 0 ≤ α) : negPartReal α = 0 :=
  max_eq_right (neg_nonpos.mpr h)

@[simp, grind =]
theorem negPartReal_of_nonpos {α : ℝ} (h : α ≤ 0) : negPartReal α = -α :=
  max_eq_left (neg_nonneg.mpr h)

@[simp, grind =]
theorem posPartReal_sub_negPartReal (α : ℝ) : posPartReal α - negPartReal α = α := by
  rcases le_total 0 α with h | h <;> simp [h]

@[simp, grind =]
theorem posPartReal_add_negPartReal (α : ℝ) : posPartReal α + negPartReal α = |α| := by
  rcases le_total 0 α with h | h
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_nonpos h]

@[simp, grind =]
theorem posPartReal_mul_negPartReal (α : ℝ) : posPartReal α * negPartReal α = 0 := by
  rcases le_total 0 α with h | h <;> simp [h]

/-- Sign-aware linear lower estimator $\alpha^+ k^L - \alpha^- k^U$ for $\alpha k$ when
$k \in [k^L, k^U]$. -/
def signAwareLower (α kL kU : ℝ) : ℝ := posPartReal α * kL - negPartReal α * kU

theorem signAwareLower_def (α kL kU : ℝ) :
    signAwareLower α kL kU = posPartReal α * kL - negPartReal α * kU := by
  unfold signAwareLower; rfl

/-- Sign-aware linear upper estimator $\alpha^+ k^U - \alpha^- k^L$ for $\alpha k$ when
$k \in [k^L, k^U]$. -/
def signAwareUpper (α kL kU : ℝ) : ℝ := posPartReal α * kU - negPartReal α * kL

theorem signAwareUpper_def (α kL kU : ℝ) :
    signAwareUpper α kL kU = posPartReal α * kU - negPartReal α * kL := by
  unfold signAwareUpper; rfl

@[simp, grind =]
theorem signAwareLower_of_nonneg {α : ℝ} (h : 0 ≤ α) (kL kU : ℝ) :
    signAwareLower α kL kU = α * kL := by simp [signAwareLower_def, h]

@[simp, grind =]
theorem signAwareLower_of_nonpos {α : ℝ} (h : α ≤ 0) (kL kU : ℝ) :
    signAwareLower α kL kU = α * kU := by simp [signAwareLower_def, h]

@[simp, grind =]
theorem signAwareUpper_of_nonneg {α : ℝ} (h : 0 ≤ α) (kL kU : ℝ) :
    signAwareUpper α kL kU = α * kU := by simp [signAwareUpper_def, h]

@[simp, grind =]
theorem signAwareUpper_of_nonpos {α : ℝ} (h : α ≤ 0) (kL kU : ℝ) :
    signAwareUpper α kL kU = α * kL := by simp [signAwareUpper_def, h]

/-- Single-term sign-aware lower bound: if $k^L \le k \le k^U$, then
$\alpha^+ k^L - \alpha^- k^U \le \alpha k$. -/
theorem signAwareLower_le_mul (α : ℝ) {k kL kU : ℝ} (hL : kL ≤ k) (hU : k ≤ kU) :
    signAwareLower α kL kU ≤ α * k := by
  rw [signAwareLower_def]
  have h1 : posPartReal α * kL ≤ posPartReal α * k :=
    mul_le_mul_of_nonneg_left hL (posPartReal_nonneg α)
  have h2 : negPartReal α * k ≤ negPartReal α * kU :=
    mul_le_mul_of_nonneg_left hU (negPartReal_nonneg α)
  have hid : α * k = posPartReal α * k - negPartReal α * k := by
    rw [← sub_mul, posPartReal_sub_negPartReal]
  linarith

/-- Single-term sign-aware upper bound: if $k^L \le k \le k^U$, then
$\alpha k \le \alpha^+ k^U - \alpha^- k^L$. -/
theorem mul_le_signAwareUpper (α : ℝ) {k kL kU : ℝ} (hL : kL ≤ k) (hU : k ≤ kU) :
    α * k ≤ signAwareUpper α kL kU := by
  rw [signAwareUpper_def]
  have h1 : posPartReal α * k ≤ posPartReal α * kU :=
    mul_le_mul_of_nonneg_left hU (posPartReal_nonneg α)
  have h2 : negPartReal α * kL ≤ negPartReal α * k :=
    mul_le_mul_of_nonneg_left hL (negPartReal_nonneg α)
  have hid : α * k = posPartReal α * k - negPartReal α * k := by
    rw [← sub_mul, posPartReal_sub_negPartReal]
  linarith

/-- Exact width between sign-aware upper and lower estimators:
`signAwareUpper α kL kU - signAwareLower α kL kU = |α| * (kU - kL)`. -/
theorem signAwareUpper_sub_signAwareLower (α kL kU : ℝ) :
    signAwareUpper α kL kU - signAwareLower α kL kU = |α| * (kU - kL) := by
  rw [signAwareUpper_def, signAwareLower_def, ← posPartReal_add_negPartReal α]
  ring

/-- The sign-aware lower estimator is attained at one of the endpoints `{kL, kU}`. -/
theorem exists_mul_eq_signAwareLower (α kL kU : ℝ) :
    ∃ k ∈ ({kL, kU} : Set ℝ), α * k = signAwareLower α kL kU := by
  rcases le_total 0 α with h | h
  · exact ⟨kL, Set.mem_insert _ _, (signAwareLower_of_nonneg h kL kU).symm⟩
  · exact ⟨kU, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      (signAwareLower_of_nonpos h kL kU).symm⟩

/-- The sign-aware upper estimator is attained at one of the endpoints `{kL, kU}`. -/
theorem exists_mul_eq_signAwareUpper (α kL kU : ℝ) :
    ∃ k ∈ ({kL, kU} : Set ℝ), α * k = signAwareUpper α kL kU := by
  rcases le_total 0 α with h | h
  · exact ⟨kU, Set.mem_insert_of_mem _ (Set.mem_singleton _),
      (signAwareUpper_of_nonneg h kL kU).symm⟩
  · exact ⟨kL, Set.mem_insert _ _, (signAwareUpper_of_nonpos h kL kU).symm⟩

/-- Finite-sum sign-aware lower bound over `s : Finset ι`. -/
theorem sum_signAwareLower_le {ι : Type*} (s : Finset ι) (α k kL kU : ι → ℝ)
    (hL : ∀ i ∈ s, kL i ≤ k i) (hU : ∀ i ∈ s, k i ≤ kU i) :
    ∑ i ∈ s, signAwareLower (α i) (kL i) (kU i) ≤ ∑ i ∈ s, α i * k i :=
  Finset.sum_le_sum fun i hi ↦ signAwareLower_le_mul (α i) (hL i hi) (hU i hi)

/-- Finite-sum sign-aware upper bound over `s : Finset ι`. -/
theorem le_sum_signAwareUpper {ι : Type*} (s : Finset ι) (α k kL kU : ι → ℝ)
    (hL : ∀ i ∈ s, kL i ≤ k i) (hU : ∀ i ∈ s, k i ≤ kU i) :
    ∑ i ∈ s, α i * k i ≤ ∑ i ∈ s, signAwareUpper (α i) (kL i) (kU i) :=
  Finset.sum_le_sum fun i hi ↦ mul_le_signAwareUpper (α i) (hL i hi) (hU i hi)

/-- Exact width between finite sums of sign-aware upper and lower estimators. -/
theorem sum_signAwareUpper_sub_sum_signAwareLower {ι : Type*} (s : Finset ι)
    (α kL kU : ι → ℝ) :
    ∑ i ∈ s, signAwareUpper (α i) (kL i) (kU i) -
        ∑ i ∈ s, signAwareLower (α i) (kL i) (kU i) =
      ∑ i ∈ s, |α i| * (kU i - kL i) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ signAwareUpper_sub_signAwareLower (α i) (kL i) (kU i)

end SignAwareBounds

/-! ### Univariate Tangent--Secant and Two-Tangent Envelopes -/

section TangentSecantEnvelopes

/-- Secant line joining `(a, f a)` and `(b, f b)` evaluated at `x`. -/
noncomputable def intervalSecant (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  f a + ((f b - f a) / (b - a)) * (x - a)

theorem intervalSecant_def (f : ℝ → ℝ) (a b x : ℝ) :
    intervalSecant f a b x = f a + ((f b - f a) / (b - a)) * (x - a) := by
  unfold intervalSecant; rfl

/-- Tangent line to `f` at `(x₀, f x₀)` with slope `df₀` evaluated at `x`. -/
def tangentLine (f : ℝ → ℝ) (df₀ x₀ x : ℝ) : ℝ := f x₀ + df₀ * (x - x₀)

theorem tangentLine_def (f : ℝ → ℝ) (df₀ x₀ x : ℝ) :
    tangentLine f df₀ x₀ x = f x₀ + df₀ * (x - x₀) := by
  unfold tangentLine; rfl

/-- Two-tangent convex lower envelope $\max(T_a(x), T_b(x))$ on `[a, b]`. -/
def twoTangentLower (f : ℝ → ℝ) (da db a b x : ℝ) : ℝ :=
  max (tangentLine f da a x) (tangentLine f db b x)

theorem twoTangentLower_def (f : ℝ → ℝ) (da db a b x : ℝ) :
    twoTangentLower f da db a b x = max (tangentLine f da a x) (tangentLine f db b x) := by
  unfold twoTangentLower; rfl

/-- Two-tangent concave upper envelope $\min(T_a(x), T_b(x))$ on `[a, b]`. -/
def twoTangentUpper (f : ℝ → ℝ) (da db a b x : ℝ) : ℝ :=
  min (tangentLine f da a x) (tangentLine f db b x)

theorem twoTangentUpper_def (f : ℝ → ℝ) (da db a b x : ℝ) :
    twoTangentUpper f da db a b x = min (tangentLine f da a x) (tangentLine f db b x) := by
  unfold twoTangentUpper; rfl

@[simp, grind =]
theorem intervalSecant_left (f : ℝ → ℝ) (a b : ℝ) : intervalSecant f a b a = f a := by
  simp [intervalSecant_def]

@[simp, grind =] theorem intervalSecant_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    intervalSecant f a b b = f b := by
  rw [intervalSecant_def]; have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp; ring

@[simp, grind =] theorem tangentLine_self (f : ℝ → ℝ) (df₀ x₀ : ℝ) :
    tangentLine f df₀ x₀ x₀ = f x₀ := by simp [tangentLine_def]

/-- Continuity of `intervalSecant f a b` in `x`. -/
theorem continuous_intervalSecant (f : ℝ → ℝ) (a b : ℝ) :
    Continuous (intervalSecant f a b) := by
  have heq : intervalSecant f a b = fun x ↦ f a + ((f b - f a) / (b - a)) * (x - a) :=
    funext fun x ↦ intervalSecant_def f a b x
  rw [heq]; fun_prop

/-- Continuity of `tangentLine f df₀ x₀` in `x`. -/
theorem continuous_tangentLine (f : ℝ → ℝ) (df₀ x₀ : ℝ) : Continuous (tangentLine f df₀ x₀) := by
  have heq : tangentLine f df₀ x₀ = fun x ↦ f x₀ + df₀ * (x - x₀) :=
    funext fun x ↦ tangentLine_def f df₀ x₀ x
  rw [heq]; fun_prop

/-- Continuity of `twoTangentLower f da db a b` in `x`. -/
theorem continuous_twoTangentLower (f : ℝ → ℝ) (da db a b : ℝ) :
    Continuous (twoTangentLower f da db a b) :=
  (continuous_tangentLine f da a).max (continuous_tangentLine f db b)

/-- Continuity of `twoTangentUpper f da db a b` in `x`. -/
theorem continuous_twoTangentUpper (f : ℝ → ℝ) (da db a b : ℝ) :
    Continuous (twoTangentUpper f da db a b) :=
  (continuous_tangentLine f da a).min (continuous_tangentLine f db b)

private lemma intervalSecant_neg (f : ℝ → ℝ) (a b x : ℝ) :
    intervalSecant (-f) a b x = -intervalSecant f a b x := by
  simp only [intervalSecant_def, Pi.neg_apply]; ring

private lemma tangentLine_neg (f : ℝ → ℝ) (df₀ x₀ x : ℝ) :
    tangentLine (-f) (-df₀) x₀ x = -tangentLine f df₀ x₀ x := by
  simp only [tangentLine_def, Pi.neg_apply]; ring

private lemma twoTangentLower_neg (f : ℝ → ℝ) (da db a b x : ℝ) :
    twoTangentLower (-f) (-da) (-db) a b x = -twoTangentUpper f da db a b x := by
  simp only [twoTangentLower_def, twoTangentUpper_def, tangentLine_neg, max_neg_neg]

/-- Left-endpoint tangent lower bound: if `f` is convex on `[a, b]` and differentiable at `a` with
derivative `da`, then `tangentLine f da a x ≤ f x` for every `x ∈ [a, b]`. -/
theorem tangentLine_le_of_convexOn_left {f : ℝ → ℝ} {a b da : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : tangentLine f da a x ≤ f x := by
  rw [tangentLine_def]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hxa_pos : 0 < x - a := sub_pos.mpr hax
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
    have htend : Filter.Tendsto (slope f a) (nhdsWithin a (Ioi a)) (nhds da) :=
      (hasDerivAt_iff_tendsto_slope.mp hda).mono_left
        (nhdsWithin_mono a fun (y : ℝ) (hy : y ∈ Ioi a) ↦ ne_of_gt hy)
    have hle : ∀ᶠ y : ℝ in nhdsWithin a (Ioi a), slope f a y ≤ (f x - f a) / (x - a) := by
      filter_upwards [Ioo_mem_nhdsGT hax] with y hy
      have hya_pos : 0 < y - a := sub_pos.mpr hy.1
      let t : ℝ := (y - a) / (x - a)
      have ht0 : 0 ≤ t := (div_pos hya_pos hxa_pos).le
      have ht1 : 0 ≤ 1 - t :=
        sub_nonneg.mpr ((div_le_one hxa_pos).mpr (sub_le_sub_right hy.2.le a))
      have hcomb : (1 - t) * a + t * x = y := by
        simp only [t]; field_simp [hxa_pos.ne']; ring
      have hconv := hf.2 ha hx ht1 ht0 (sub_add_cancel 1 t)
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hconv
      have hdiff : f y - f a ≤ t * (f x - f a) := by linarith
      rw [slope_def_field, div_le_div_iff₀ hya_pos hxa_pos]
      have hmul : (f y - f a) * (x - a) ≤ (t * (f x - f a)) * (x - a) :=
        mul_le_mul_of_nonneg_right hdiff hxa_pos.le
      have htmul : t * (f x - f a) * (x - a) = (f x - f a) * (y - a) := by
        simp only [t]; field_simp [hxa_pos.ne']
      linarith
    have hslope : da ≤ (f x - f a) / (x - a) := le_of_tendsto htend hle
    have hmul := mul_le_mul_of_nonneg_right hslope hxa_pos.le
    rw [div_mul_cancel₀ _ hxa_pos.ne'] at hmul
    linarith

/-- Right-endpoint tangent lower bound: if `f` is convex on `[a, b]` and differentiable at `b` with
derivative `db`, then `tangentLine f db b x ≤ f x` for every `x ∈ [a, b]`. -/
theorem tangentLine_le_of_convexOn_right {f : ℝ → ℝ} {a b db : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hdb : HasDerivAt f db b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : tangentLine f db b x ≤ f x := by
  rw [tangentLine_def]
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · simp
  · have hbx_pos : 0 < b - x := sub_pos.mpr hxb
    have hb : b ∈ Set.Icc a b := ⟨hx.1.trans hx.2, le_rfl⟩
    have htend : Filter.Tendsto (slope f b) (nhdsWithin b (Iio b)) (nhds db) :=
      (hasDerivAt_iff_tendsto_slope.mp hdb).mono_left
        (nhdsWithin_mono b fun (y : ℝ) (hy : y ∈ Iio b) ↦ ne_of_lt hy)
    have hge : ∀ᶠ y : ℝ in nhdsWithin b (Iio b), (f b - f x) / (b - x) ≤ slope f b y := by
      filter_upwards [Ioo_mem_nhdsLT hxb] with y hy
      have hby_pos : 0 < b - y := sub_pos.mpr hy.2
      let t : ℝ := (b - y) / (b - x)
      have ht0 : 0 ≤ t := (div_pos hby_pos hbx_pos).le
      have ht1 : 0 ≤ 1 - t :=
        sub_nonneg.mpr ((div_le_one hbx_pos).mpr (sub_le_sub_left hy.1.le b))
      have hcomb : (1 - t) * b + t * x = y := by
        simp only [t]; field_simp [hbx_pos.ne']; ring
      have hconv := hf.2 hb hx ht1 ht0 (sub_add_cancel 1 t)
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hconv
      have hdiff : t * (f b - f x) ≤ f b - f y := by linarith
      have hslope_eq : slope f b y = (f b - f y) / (b - y) := by
        rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hslope_eq, div_le_div_iff₀ hbx_pos hby_pos]
      have hmul : (t * (f b - f x)) * (b - x) ≤ (f b - f y) * (b - x) :=
        mul_le_mul_of_nonneg_right hdiff hbx_pos.le
      have htmul : t * (f b - f x) * (b - x) = (f b - f x) * (b - y) := by
        simp only [t]; field_simp [hbx_pos.ne']
      linarith
    have hslope : (f b - f x) / (b - x) ≤ db := ge_of_tendsto htend hge
    have hmul := mul_le_mul_of_nonneg_right hslope hbx_pos.le
    rw [div_mul_cancel₀ _ hbx_pos.ne'] at hmul
    linarith

/-- Tangent lower bound at an arbitrary point `ξ ∈ [a, b]` when `f` is convex on `[a, b]`. -/
theorem tangentLine_le_of_convexOn {f : ℝ → ℝ} {a b ξ dξ : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hξ : ξ ∈ Set.Icc a b) (hdξ : HasDerivAt f dξ ξ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : tangentLine f dξ ξ x ≤ f x := by
  rcases lt_trichotomy ξ x with hlt | rfl | hgt
  · exact tangentLine_le_of_convexOn_left
      (hf.subset (Set.Icc_subset_Icc hξ.1 hx.2) (convex_Icc ξ x))
      hdξ ⟨hlt.le, le_rfl⟩
  · simp
  · exact tangentLine_le_of_convexOn_right
      (hf.subset (Set.Icc_subset_Icc hx.1 hξ.2) (convex_Icc x ξ))
      hdξ ⟨le_rfl, hgt.le⟩

/-- Two-tangent lower envelope validity for convex functions:
`twoTangentLower f da db a b x ≤ f x` for all `x ∈ [a, b]`. -/
theorem twoTangentLower_le_of_convexOn {f : ℝ → ℝ} {a b da db : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : twoTangentLower f da db a b x ≤ f x := by
  rw [twoTangentLower_def]
  exact max_le (tangentLine_le_of_convexOn_left hf hda hx)
    (tangentLine_le_of_convexOn_right hf hdb hx)

/-- Secant upper bound for convex functions on `[a, b]` (`a < b`). -/
theorem le_intervalSecant_of_convexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x ≤ intervalSecant f a b x := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let lam : ℝ := (x - a) / (b - a)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hba_pos).mpr (sub_le_sub_right hx.2 a))
  have hxcomb : (1 - lam) • a + lam • b = x := by
    simp only [lam, smul_eq_mul]; field_simp [hba_pos.ne']; ring
  have hconv := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hlam1 hlam0 (by ring)
  rw [hxcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hsec : intervalSecant f a b x = (1 - lam) * f a + lam * f b := by
    simp only [intervalSecant_def, lam]; field_simp [hba_pos.ne']; ring
  linarith

/-- Endpoint interpolation of `twoTangentLower` at `a` when `f` is convex on `[a, b]`. -/
theorem twoTangentLower_left_of_convexOn {f : ℝ → ℝ} {a b da db : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hdb : HasDerivAt f db b) :
    twoTangentLower f da db a b a = f a := by
  rw [twoTangentLower_def, tangentLine_self]
  exact max_eq_left (tangentLine_le_of_convexOn_right hf hdb (Set.left_mem_Icc.mpr hab))

/-- Endpoint interpolation of `twoTangentLower` at `b` when `f` is convex on `[a, b]`. -/
theorem twoTangentLower_right_of_convexOn {f : ℝ → ℝ} {a b da db : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) :
    twoTangentLower f da db a b b = f b := by
  rw [twoTangentLower_def, tangentLine_self]
  exact max_eq_right (tangentLine_le_of_convexOn_left hf hda (Set.right_mem_Icc.mpr hab))

/-- Left-endpoint tangent upper bound for concave functions on `[a, b]`. -/
theorem le_tangentLine_of_concaveOn_left {f : ℝ → ℝ} {a b da : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : f x ≤ tangentLine f da a x := by
  have h := tangentLine_le_of_convexOn_left hf.neg hda.neg hx
  rw [tangentLine_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Right-endpoint tangent upper bound for concave functions on `[a, b]`. -/
theorem le_tangentLine_of_concaveOn_right {f : ℝ → ℝ} {a b db : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hdb : HasDerivAt f db b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : f x ≤ tangentLine f db b x := by
  have h := tangentLine_le_of_convexOn_right hf.neg hdb.neg hx
  rw [tangentLine_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Tangent upper bound at an arbitrary point `ξ ∈ [a, b]` when `f` is concave on `[a, b]`. -/
theorem le_tangentLine_of_concaveOn {f : ℝ → ℝ} {a b ξ dξ : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hξ : ξ ∈ Set.Icc a b) (hdξ : HasDerivAt f dξ ξ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : f x ≤ tangentLine f dξ ξ x := by
  have h := tangentLine_le_of_convexOn hf.neg hξ hdξ.neg hx
  rw [tangentLine_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Two-tangent upper envelope validity for concave functions on `[a, b]`. -/
theorem le_twoTangentUpper_of_concaveOn {f : ℝ → ℝ} {a b da db : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : f x ≤ twoTangentUpper f da db a b x := by
  have h := twoTangentLower_le_of_convexOn hf.neg hda.neg hdb.neg hx
  rw [twoTangentLower_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Secant lower bound for concave functions on `[a, b]` (`a < b`). -/
theorem intervalSecant_le_of_concaveOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    intervalSecant f a b x ≤ f x := by
  have h := le_intervalSecant_of_convexOn hab hf.neg hx
  rw [intervalSecant_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Endpoint interpolation of `twoTangentUpper` at `a` when `f` is concave on `[a, b]`. -/
theorem twoTangentUpper_left_of_concaveOn {f : ℝ → ℝ} {a b da db : ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hdb : HasDerivAt f db b) :
    twoTangentUpper f da db a b a = f a := by
  have h := twoTangentLower_left_of_convexOn hab hf.neg hdb.neg (da := -da)
  rw [twoTangentLower_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Endpoint interpolation of `twoTangentUpper` at `b` when `f` is concave on `[a, b]`. -/
theorem twoTangentUpper_right_of_concaveOn {f : ℝ → ℝ} {a b da db : ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) :
    twoTangentUpper f da db a b b = f b := by
  have h := twoTangentLower_right_of_convexOn hab hf.neg hda.neg (db := -db)
  rw [twoTangentLower_neg] at h; dsimp only [Pi.neg_apply] at h; linarith

/-- Monotone box-tightness in the convex case: if `db ≤ 0`, then
`f b ≤ twoTangentLower f da db a b x ≤ f x ≤ intervalSecant f a b x ≤ f a` for all
`x ∈ [a, b]`. -/
theorem boxTightness_of_convexOn {f : ℝ → ℝ} {a b da db : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    (hdb_nonpos : db ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f b ≤ twoTangentLower f da db a b x ∧ twoTangentLower f da db a b x ≤ f x ∧
      f x ≤ intervalSecant f a b x ∧ intervalSecant f a b x ≤ f a := by
  have hba := tangentLine_le_of_convexOn_right hf hdb (Set.left_mem_Icc.mpr hab.le)
  have hfb_le_fa : f b ≤ f a := by
    rw [tangentLine_def] at hba; nlinarith [sub_nonneg.mpr hab.le]
  have hfb_le_tb : f b ≤ tangentLine f db b x := by
    rw [tangentLine_def]; nlinarith [sub_nonpos.mpr hx.2]
  have hsec_le_fa : intervalSecant f a b x ≤ f a := by
    rw [intervalSecant_def]
    have hslope : (f b - f a) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb_le_fa) (sub_pos.mpr hab).le
    nlinarith [sub_nonneg.mpr hx.1]
  exact ⟨hfb_le_tb.trans (le_max_right _ _), twoTangentLower_le_of_convexOn hf hda hdb hx,
    le_intervalSecant_of_convexOn hab hf hx, hsec_le_fa⟩

/-- Monotone box-tightness in the concave case: if `da ≤ 0`, then
`f b ≤ intervalSecant f a b x ≤ f x ≤ twoTangentUpper f da db a b x ≤ f a` for all
`x ∈ [a, b]`. -/
theorem boxTightness_of_concaveOn {f : ℝ → ℝ} {a b da db : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    (hda_nonpos : da ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f b ≤ intervalSecant f a b x ∧ intervalSecant f a b x ≤ f x ∧
      f x ≤ twoTangentUpper f da db a b x ∧ twoTangentUpper f da db a b x ≤ f a := by
  have hab_tan := le_tangentLine_of_concaveOn_left hf hda (Set.right_mem_Icc.mpr hab.le)
  have hfb_le_fa : f b ≤ f a := by
    rw [tangentLine_def] at hab_tan; nlinarith [sub_nonneg.mpr hab.le]
  have hfb_le_sec : f b ≤ intervalSecant f a b x := by
    rw [intervalSecant_def]
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hid : f a + (f b - f a) / (b - a) * (x - a) =
        f b + (f a - f b) / (b - a) * (b - x) := by field_simp [hba_pos.ne']; ring
    rw [hid]
    have hslope : 0 ≤ (f a - f b) / (b - a) := div_nonneg (sub_nonneg.mpr hfb_le_fa) hba_pos.le
    nlinarith [sub_nonneg.mpr hx.2]
  have hta_le_fa : tangentLine f da a x ≤ f a := by
    rw [tangentLine_def]; nlinarith [sub_nonneg.mpr hx.1]
  exact ⟨hfb_le_sec, intervalSecant_le_of_concaveOn hab hf hx,
    le_twoTangentUpper_of_concaveOn hf hda hdb hx, (min_le_left _ _).trans hta_le_fa⟩

private lemma min_mul_gap_le {A B x a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hax : 0 ≤ x - a) (hxb : 0 ≤ b - x) :
    min (A * (x - a)) (B * (b - x)) ≤ (A + B) * (b - a) / 4 := by
  set γ : ℝ := min (A * (x - a)) (B * (b - x))
  have hγ1 : γ ≤ A * (x - a) := min_le_left _ _
  have hγ2 : γ ≤ B * (b - x) := min_le_right _ _
  rcases eq_or_lt_of_le (add_nonneg hA hB) with h0 | hpos
  · have hA0 : A = 0 := by linarith
    have hγ0 : γ ≤ 0 := by simpa [hA0] using hγ1
    rw [← h0, zero_mul, zero_div]
    exact hγ0
  · have hmul : (A + B) * γ ≤ A * B * (b - a) := by
      calc
        (A + B) * γ = B * γ + A * γ := by ring
        _ ≤ B * (A * (x - a)) + A * (B * (b - x)) :=
          add_le_add (mul_le_mul_of_nonneg_left hγ1 hB) (mul_le_mul_of_nonneg_left hγ2 hA)
        _ = A * B * (b - a) := by ring
    have h4AB : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have h4γ : (A + B) * (4 * γ) ≤ (A + B) * ((A + B) * (b - a)) := by
      rw [show (A + B) * (4 * γ) = 4 * ((A + B) * γ) by ring]
      exact (mul_le_mul_of_nonneg_left hmul (by norm_num)).trans (by
        have _hba : 0 ≤ b - a := by linarith
        nlinarith)
    linarith [le_of_mul_le_mul_left h4γ hpos]

/-- Uniform $O(b - a)$ gap estimate between the secant upper bound and two-tangent lower envelope
for convex functions on `[a, b]`. -/
theorem intervalSecant_sub_twoTangentLower_le {f : ℝ → ℝ} {a b da db M : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    (hdaM : |da| ≤ M) (hdbM : |db| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ intervalSecant f a b x - twoTangentLower f da db a b x ∧
      intervalSecant f a b x - twoTangentLower f da db a b x ≤ (db - da) * (b - a) / 4 ∧
      (db - da) * (b - a) / 4 ≤ M / 2 * (b - a) ∧
      M / 2 * (b - a) ≤ M * (b - a) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hM : 0 ≤ M := (abs_nonneg da).trans hdaM
  let s : ℝ := (f b - f a) / (b - a)
  let A : ℝ := s - da
  let B : ℝ := db - s
  have hTa_b := tangentLine_le_of_convexOn_left hf hda (Set.right_mem_Icc.mpr hab.le)
  have hTb_a := tangentLine_le_of_convexOn_right hf hdb (Set.left_mem_Icc.mpr hab.le)
  have hA : 0 ≤ A := by
    rw [tangentLine_def] at hTa_b
    exact sub_nonneg.mpr ((le_div_iff₀ hba_pos).mpr (by linarith))
  have hB : 0 ≤ B := by
    rw [tangentLine_def] at hTb_a
    exact sub_nonneg.mpr ((div_le_iff₀ hba_pos).mpr (by linarith))
  have hdiff_a : intervalSecant f a b x - tangentLine f da a x = A * (x - a) := by
    simp only [A, s, intervalSecant_def, tangentLine_def]; ring
  have hdiff_b : intervalSecant f a b x - tangentLine f db b x = B * (b - x) := by
    simp only [B, s, intervalSecant_def, tangentLine_def]; field_simp [hba_pos.ne']; ring
  have hgap_eq : intervalSecant f a b x - twoTangentLower f da db a b x =
      min (A * (x - a)) (B * (b - x)) := by
    rw [twoTangentLower_def, ← min_sub_sub_left, hdiff_a, hdiff_b]
  have h0 : 0 ≤ intervalSecant f a b x - twoTangentLower f da db a b x := by
    rw [hgap_eq]
    exact le_min (mul_nonneg hA (sub_nonneg.mpr hx.1)) (mul_nonneg hB (sub_nonneg.mpr hx.2))
  have h1 : intervalSecant f a b x - twoTangentLower f da db a b x ≤ (db - da) * (b - a) / 4 := by
    rw [hgap_eq, show db - da = A + B by simp only [A, B]; ring]
    exact min_mul_gap_le hA hB (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have hbd : db - da ≤ 2 * M := by linarith [le_abs_self db, neg_le_abs da]
  exact ⟨h0, h1, by nlinarith, by nlinarith⟩

/-- Individual lower and upper error bounds `f x - twoTangentLower ≤ (M / 2) * (b - a)` and
`intervalSecant - f x ≤ (M / 2) * (b - a)` in the convex case. -/
theorem convex_envelope_errors_le {f : ℝ → ℝ} {a b da db M : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    (hdaM : |da| ≤ M) (hdbM : |db| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x - twoTangentLower f da db a b x ≤ M / 2 * (b - a) ∧
      intervalSecant f a b x - f x ≤ M / 2 * (b - a) := by
  have hgap := intervalSecant_sub_twoTangentLower_le hab hf hda hdb hdaM hdbM hx
  have hlow := twoTangentLower_le_of_convexOn hf hda hdb hx
  have hup := le_intervalSecant_of_convexOn hab hf hx
  exact ⟨by linarith, by linarith⟩

/-- Uniform $O(b - a)$ gap estimate between the two-tangent upper envelope and secant lower bound
for concave functions on `[a, b]`. -/
theorem twoTangentUpper_sub_intervalSecant_le {f : ℝ → ℝ} {a b da db M : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    (hdaM : |da| ≤ M) (hdbM : |db| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ twoTangentUpper f da db a b x - intervalSecant f a b x ∧
      twoTangentUpper f da db a b x - intervalSecant f a b x ≤ (da - db) * (b - a) / 4 ∧
      (da - db) * (b - a) / 4 ≤ M / 2 * (b - a) ∧
      M / 2 * (b - a) ≤ M * (b - a) := by
  have h := intervalSecant_sub_twoTangentLower_le hab hf.neg hda.neg hdb.neg
    (by simpa using hdaM) (by simpa using hdbM) hx
  rw [intervalSecant_neg, twoTangentLower_neg] at h
  simpa [sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm] using h

/-- Individual lower and upper error bounds `f x - intervalSecant ≤ (M / 2) * (b - a)` and
`twoTangentUpper - f x ≤ (M / 2) * (b - a)` in the concave case. -/
theorem concave_envelope_errors_le {f : ℝ → ℝ} {a b da db M : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hda : HasDerivAt f da a) (hdb : HasDerivAt f db b)
    (hdaM : |da| ≤ M) (hdbM : |db| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x - intervalSecant f a b x ≤ M / 2 * (b - a) ∧
      twoTangentUpper f da db a b x - f x ≤ M / 2 * (b - a) := by
  have hgap := twoTangentUpper_sub_intervalSecant_le hab hf hda hdb hdaM hdbM hx
  have hlow := intervalSecant_le_of_concaveOn hab hf hx
  have hup := le_twoTangentUpper_of_concaveOn hf hda hdb hx
  exact ⟨by linarith, by linarith⟩

end TangentSecantEnvelopes

/-! ### Strictly Increasing Breakpoint Partitions -/

section BreakpointPartitions

/-- Strictly increasing breakpoint partition $t_0 < t_1 < \dots < t_K$ with $K \ge 1$ segments. -/
@[ext]
structure BreakpointPartition where
  /-- Number of segments $K \ge 1$. -/
  numSegs : ℕ
  /-- Positivity of the segment count. -/
  numSegs_pos : 0 < numSegs
  /-- Strictly increasing breakpoint grid $t_0 < t_1 < \dots < t_K$. -/
  points : Fin (numSegs + 1) → ℝ
  /-- Strict monotonicity of the breakpoints. -/
  strictMono : StrictMono points

namespace BreakpointPartition

/-- Left endpoint $t_0$ of the partition interval. -/
def left (P : BreakpointPartition) : ℝ := P.points 0

theorem left_def (P : BreakpointPartition) : P.left = P.points 0 := by unfold left; rfl

/-- Right endpoint $t_K$ of the partition interval. -/
def right (P : BreakpointPartition) : ℝ := P.points (Fin.last P.numSegs)

theorem right_def (P : BreakpointPartition) :
    P.right = P.points (Fin.last P.numSegs) := by unfold right; rfl

/-- Left endpoint of segment `k`. -/
def segLeft (P : BreakpointPartition) (k : Fin P.numSegs) : ℝ := P.points k.castSucc

theorem segLeft_def (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segLeft k = P.points k.castSucc := by unfold segLeft; rfl

/-- Right endpoint of segment `k`. -/
def segRight (P : BreakpointPartition) (k : Fin P.numSegs) : ℝ := P.points k.succ

theorem segRight_def (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segRight k = P.points k.succ := by unfold segRight; rfl

/-- Closed subinterval $[t_k, t_{k+1}]$ of segment `k`. -/
def segIcc (P : BreakpointPartition) (k : Fin P.numSegs) : Set ℝ :=
  Set.Icc (P.segLeft k) (P.segRight k)

theorem segIcc_def (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segIcc k = Set.Icc (P.segLeft k) (P.segRight k) := by unfold segIcc; rfl

@[simp, grind =]
theorem mem_segIcc_iff (P : BreakpointPartition) (k : Fin P.numSegs) (x : ℝ) :
    x ∈ P.segIcc k ↔ P.segLeft k ≤ x ∧ x ≤ P.segRight k := by
  rw [segIcc_def, Set.mem_Icc]

/-- Strict inequality `P.left < P.right` on any breakpoint partition. -/
theorem left_lt_right (P : BreakpointPartition) : P.left < P.right := by
  rw [left_def, right_def]
  exact P.strictMono (by simpa [Fin.lt_def] using P.numSegs_pos)

/-- Strict inequality `P.segLeft k < P.segRight k` on every segment. -/
theorem segLeft_lt_segRight (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segLeft k < P.segRight k := by
  rw [segLeft_def, segRight_def]
  exact P.strictMono k.castSucc_lt_succ

/-- Monotonicity of breakpoints: `P.points i ≤ P.points j` whenever `i ≤ j`. -/
theorem points_le_of_le (P : BreakpointPartition) {i j : Fin (P.numSegs + 1)} (hij : i ≤ j) :
    P.points i ≤ P.points j := P.strictMono.monotone hij

/-- Every breakpoint lies in `[P.left, P.right]`. -/
theorem points_mem_Icc (P : BreakpointPartition) (i : Fin (P.numSegs + 1)) :
    P.points i ∈ Set.Icc P.left P.right := by
  rw [left_def, right_def]
  exact ⟨P.points_le_of_le (Fin.zero_le i), P.points_le_of_le (Fin.le_last i)⟩

/-- Every segment interval is contained in `[P.left, P.right]`. -/
theorem segIcc_subset_Icc (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segIcc k ⊆ Set.Icc P.left P.right := by
  rw [segIcc_def, segLeft_def, segRight_def]
  exact Set.Icc_subset_Icc (P.points_mem_Icc k.castSucc).1 (P.points_mem_Icc k.succ).2

/-- If a breakpoint `P.points i` lies in `P.segIcc m`, it equals `P.segLeft m` or `P.segRight m`. -/
theorem eq_endpoints_of_points_mem_segIcc {P : BreakpointPartition} {i : Fin (P.numSegs + 1)}
    {m : Fin P.numSegs} (h : P.points i ∈ P.segIcc m) :
    P.points i = P.segLeft m ∨ P.points i = P.segRight m := by
  rw [mem_segIcc_iff] at h
  rw [segLeft_def, segRight_def] at h ⊢
  rcases eq_or_lt_of_le h.1 with hl | hlt
  · exact Or.inl hl.symm
  · rcases eq_or_lt_of_le h.2 with hr | hrt
    · exact Or.inr hr
    · have hi1 : m.castSucc < i := P.strictMono.lt_iff_lt.mp hlt
      have hi2 : i < m.succ := P.strictMono.lt_iff_lt.mp hrt
      exfalso; exact absurd hi1 (by change ¬ m.1 < i.1; change i.1 < m.1 + 1 at hi2; omega)

/-- Length $t_{k+1} - t_k$ of segment `k`. -/
def segLength (P : BreakpointPartition) (k : Fin P.numSegs) : ℝ :=
  P.segRight k - P.segLeft k

theorem segLength_def (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segLength k = P.segRight k - P.segLeft k := by unfold segLength; rfl

/-- Positivity of every segment length. -/
theorem segLength_pos (P : BreakpointPartition) (k : Fin P.numSegs) : 0 < P.segLength k := by
  rw [segLength_def]
  exact sub_pos.mpr (P.segLeft_lt_segRight k)

/-- Mesh size $\Delta(P) := \max_{0 \le k < K} (t_{k+1} - t_k)$ of a partition `P`. -/
def meshSize (P : BreakpointPartition) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.numSegs_pos⟩⟩) P.segLength

theorem meshSize_def (P : BreakpointPartition) :
    P.meshSize =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.numSegs_pos⟩⟩) P.segLength := by
  unfold meshSize; rfl

/-- Positivity of `P.meshSize`. -/
theorem meshSize_pos (P : BreakpointPartition) : 0 < P.meshSize := by
  rw [meshSize_def]
  exact (P.segLength_pos ⟨0, P.numSegs_pos⟩).trans_le
    (Finset.le_sup' (f := P.segLength) (Finset.mem_univ _))

/-- Every segment length is at most `P.meshSize`. -/
theorem segLength_le_meshSize (P : BreakpointPartition) (k : Fin P.numSegs) :
    P.segLength k ≤ P.meshSize := by
  rw [meshSize_def]
  exact Finset.le_sup' (f := P.segLength) (Finset.mem_univ k)

/-- Bound on `P.meshSize` by a uniform segment bound. -/
theorem meshSize_le_iff (P : BreakpointPartition) {M : ℝ} :
    P.meshSize ≤ M ↔ ∀ k : Fin P.numSegs, P.segLength k ≤ M :=
  ⟨fun h k ↦ (P.segLength_le_meshSize k).trans h,
    fun h ↦ by rw [meshSize_def]; exact Finset.sup'_le _ _ fun k _ ↦ h k⟩

/-- Every `x ∈ [P.left, P.right)` lies in a half-open segment `[P.segLeft k, P.segRight k)`. -/
theorem exists_mem_Ico_of_mem_Ico {P : BreakpointPartition} {x : ℝ}
    (hxL : P.left ≤ x) (hxR : x < P.right) :
    ∃ k : Fin P.numSegs, P.segLeft k ≤ x ∧ x < P.segRight k := by
  classical
  let S := Finset.univ.filter fun k : Fin P.numSegs ↦ x < P.segRight k
  have hS : S.Nonempty := ⟨⟨P.numSegs - 1, Nat.sub_lt P.numSegs_pos zero_lt_one⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hlast : (⟨P.numSegs - 1, Nat.sub_lt P.numSegs_pos zero_lt_one⟩ :
          Fin P.numSegs).succ = Fin.last P.numSegs := by
        ext; exact Nat.sub_add_cancel P.numSegs_pos
      simpa [segRight_def, hlast, right_def] using hxR⟩⟩
  let k₀ := S.min' hS
  have hk₀ : x < P.segRight k₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨k₀, ?_, hk₀⟩
  rcases Nat.eq_zero_or_pos k₀.1 with hk0 | hkpos
  · have hk_zero : k₀.castSucc = 0 := by ext; exact hk0
    rw [segLeft_def, hk_zero, ← left_def]; exact hxL
  · let prev : Fin P.numSegs := ⟨k₀.1 - 1, by omega⟩
    have hprev_val : prev.1 = k₀.1 - 1 := rfl
    have hnot : prev ∉ S := fun hp ↦ by
      have hle : k₀.1 ≤ prev.1 := Finset.min'_le S prev hp
      omega
    have hprev_le : P.segRight prev ≤ x := by simpa [S] using hnot
    have hsucc : prev.succ = k₀.castSucc := by
      rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, hprev_val]; omega
    rw [segLeft_def, ← hsucc, ← segRight_def]; exact hprev_le

/-- Segment index in `P` containing `x` whenever `x ∈ [P.left, P.right]`. -/
noncomputable def segIndex (P : BreakpointPartition) (x : ℝ) : Fin P.numSegs := by
  classical
  exact if h : P.left ≤ x ∧ x < P.right then (P.exists_mem_Ico_of_mem_Ico h.1 h.2).choose
    else ⟨P.numSegs - 1, Nat.sub_lt P.numSegs_pos zero_lt_one⟩

theorem segIndex_def (P : BreakpointPartition) (x : ℝ) :
    P.segIndex x = by
      classical
      exact if h : P.left ≤ x ∧ x < P.right then (P.exists_mem_Ico_of_mem_Ico h.1 h.2).choose
        else ⟨P.numSegs - 1, Nat.sub_lt P.numSegs_pos zero_lt_one⟩ := by
  unfold segIndex; rfl

/-- Whenever `x ∈ [P.left, P.right]`, `x` belongs to `P.segIcc (P.segIndex x)`. -/
theorem mem_segIcc_segIndex {P : BreakpointPartition} {x : ℝ}
    (hx : x ∈ Set.Icc P.left P.right) : x ∈ P.segIcc (P.segIndex x) := by
  classical
  rw [segIndex_def]
  split_ifs with h
  · exact ⟨(P.exists_mem_Ico_of_mem_Ico h.1 h.2).choose_spec.1,
      (P.exists_mem_Ico_of_mem_Ico h.1 h.2).choose_spec.2.le⟩
  · have hR : x = P.right := le_antisymm hx.2 (by
      by_contra hlt; exact h ⟨hx.1, not_le.mp hlt⟩)
    have hlast : (⟨P.numSegs - 1, Nat.sub_lt P.numSegs_pos zero_lt_one⟩ :
        Fin P.numSegs).succ = Fin.last P.numSegs := by ext; exact Nat.sub_add_cancel P.numSegs_pos
    rw [mem_segIcc_iff, hR, segRight_def, hlast, ← right_def]
    exact ⟨(P.points_mem_Icc _).2, le_rfl⟩

/-- When `x ∈ [P.segLeft k, P.segRight k)`, `P.segIndex x` equals `k`. -/
theorem segIndex_eq_of_mem_Ico {P : BreakpointPartition} {k : Fin P.numSegs} {x : ℝ}
    (hxL : P.segLeft k ≤ x) (hxR : x < P.segRight k) : P.segIndex x = k := by
  classical
  have hxBox : P.left ≤ x ∧ x < P.right :=
    ⟨(P.points_mem_Icc k.castSucc).1.trans hxL, hxR.trans_le (P.points_mem_Icc k.succ).2⟩
  rw [segIndex_def, dite_eq_left hxBox]
  have hspec := (P.exists_mem_Ico_of_mem_Ico hxBox.1 hxBox.2).choose_spec
  set k₀ := (P.exists_mem_Ico_of_mem_Ico hxBox.1 hxBox.2).choose
  rcases lt_trichotomy k₀ k with hlt | heq | hgt
  · exfalso
    have hle : P.segRight k₀ ≤ P.segLeft k := by
      rw [segRight_def, segLeft_def]
      exact P.points_le_of_le (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hspec.2, hxL]
  · exact heq
  · exfalso
    have hle : P.segRight k ≤ P.segLeft k₀ := by
      rw [segRight_def, segLeft_def]
      exact P.points_le_of_le (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hxR, hspec.1]

/-- The segment intervals `P.segIcc k` cover `[P.left, P.right]`. -/
theorem iUnion_segIcc_eq (P : BreakpointPartition) :
    ⋃ k : Fin P.numSegs, P.segIcc k = Set.Icc P.left P.right :=
  Set.Subset.antisymm (Set.iUnion_subset fun k ↦ P.segIcc_subset_Icc k)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨P.segIndex x, P.mem_segIcc_segIndex hx⟩

/-- Uniform $K$-segment partition of `[a, b]` ($a < b$, $K \ge 1$). -/
@[expose] noncomputable def uniform (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K) :
    BreakpointPartition where
  numSegs := K
  numSegs_pos := hK
  points i := a + ((i : ℝ) / (K : ℝ)) * (b - a)
  strictMono i j hij := by
    have hdiv : (i : ℝ) / (K : ℝ) < (j : ℝ) / (K : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hK)
    linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hab)]

@[simp, grind =]
theorem uniform_numSegs (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K) :
    (uniform a b hab K hK).numSegs = K := rfl

@[simp, grind =]
theorem uniform_points (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K) (i : Fin (K + 1)) :
    (uniform a b hab K hK).points i = a + ((i : ℝ) / (K : ℝ)) * (b - a) := rfl

@[simp, grind =]
theorem uniform_left (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K) :
    (uniform a b hab K hK).left = a := by
  rw [left_def]
  change a + (((0 : Fin (K + 1)) : ℝ) / (K : ℝ)) * (b - a) = a
  norm_num

@[simp, grind =]
theorem uniform_right (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K) :
    (uniform a b hab K hK).right = b := by
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  simp only [right_def, uniform_numSegs, uniform_points, Fin.val_last]
  field_simp [hKne]; ring

@[simp, grind =]
theorem uniform_meshSize (a b : ℝ) (hab : a < b) (K : ℕ) (hK : 0 < K) :
    (uniform a b hab K hK).meshSize = (b - a) / (K : ℝ) := by
  let P := uniform a b hab K hK
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hpt : ∀ j : Fin (P.numSegs + 1), P.points j = a + ((j : ℝ) / (K : ℝ)) * (b - a) :=
    fun _ ↦ rfl
  have hseg : ∀ k : Fin P.numSegs, P.segLength k = (b - a) / (K : ℝ) := fun k ↦ by
    simp only [segLength_def, segRight_def, segLeft_def, hpt, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one]
    field_simp [hKne]; ring
  rw [meshSize_def]
  exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ (hseg k).le)
    ((hseg ⟨0, hK⟩).symm.trans_le
      (Finset.le_sup' (f := P.segLength) (Finset.mem_univ (⟨0, hK⟩ : Fin P.numSegs))))

/-- Refine partition `P` by inserting `r` inside the interior of segment `m`. -/
noncomputable def spliceAt (P : BreakpointPartition) (m : Fin P.numSegs) (r : ℝ)
    (hmL : P.segLeft m < r) (hmR : r < P.segRight m) : BreakpointPartition where
  numSegs := P.numSegs + 1
  numSegs_pos := Nat.succ_pos _
  points i :=
    if hi1 : i.1 ≤ m.1 then P.points ⟨i.1, by have := m.isLt; omega⟩
    else if _hi2 : i.1 = m.1 + 1 then r
    else P.points ⟨i.1 - 1, by have := i.isLt; omega⟩
  strictMono := by
    intro i j hij
    have hi_le : i.1 < j.1 := hij
    have hm_lt : m.1 < P.numSegs := m.isLt
    dsimp only
    split_ifs with hi1 hi2 hj1 hj2 hj1' hj2'
    · exact P.strictMono (Fin.mk_lt_mk.mpr hi_le)
    · have hle : (⟨i.1, by omega⟩ : Fin (P.numSegs + 1)) ≤ m.castSucc :=
        Fin.mk_le_mk.mpr hi1
      exact (P.points_le_of_le hle).trans_lt (segLeft_def P m ▸ hmL)
    · exact P.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · exfalso; omega
    · exfalso; omega
    · have hle : m.succ ≤ (⟨j.1 - 1, by omega⟩ : Fin (P.numSegs + 1)) :=
        Fin.mk_le_mk.mpr (by omega)
      exact (segRight_def P m ▸ hmR).trans_le (P.points_le_of_le hle)
    · exfalso; omega
    · exfalso; omega
    · exact P.strictMono (Fin.mk_lt_mk.mpr (by omega))

@[simp, grind =]
theorem spliceAt_numSegs (P : BreakpointPartition) (m : Fin P.numSegs) (r : ℝ)
    (hmL : P.segLeft m < r) (hmR : r < P.segRight m) :
    (P.spliceAt m r hmL hmR).numSegs = P.numSegs + 1 := by
  unfold spliceAt; rfl

private lemma spliceAt_points_of_le (P : BreakpointPartition) (m : Fin P.numSegs) (r : ℝ)
    (hmL : P.segLeft m < r) (hmR : r < P.segRight m)
    {i : Fin ((P.spliceAt m r hmL hmR).numSegs + 1)} (hi : i.1 ≤ m.1) :
    (P.spliceAt m r hmL hmR).points i = P.points ⟨i.1, Nat.lt_succ_of_lt (hi.trans_lt m.isLt)⟩ := by
  unfold spliceAt
  dsimp only
  rw [dite_eq_left hi]

private lemma spliceAt_points_mid (P : BreakpointPartition) (m : Fin P.numSegs) (r : ℝ)
    (hmL : P.segLeft m < r) (hmR : r < P.segRight m)
    {i : Fin ((P.spliceAt m r hmL hmR).numSegs + 1)} (hi : i.1 = m.1 + 1) :
    (P.spliceAt m r hmL hmR).points i = r := by
  unfold spliceAt
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left hi]

private lemma spliceAt_points_of_gt (P : BreakpointPartition) (m : Fin P.numSegs) (r : ℝ)
    (hmL : P.segLeft m < r) (hmR : r < P.segRight m)
    {i : Fin ((P.spliceAt m r hmL hmR).numSegs + 1)} (hi : m.1 + 1 < i.1) :
    (P.spliceAt m r hmL hmR).points i =
      P.points ⟨i.1 - 1, by have h := i.isLt; change i.1 < P.numSegs + 2 at h; omega⟩ := by
  unfold spliceAt
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Strict lower inequality `P.segLeft (P.segIndex r) < r` when `r` is not a breakpoint. -/
theorem segLeft_segIndex_lt (P : BreakpointPartition) {r : ℝ}
    (hr : r ∈ Set.Ioo P.left P.right) (hr_mem : r ∉ Set.range P.points) :
    P.segLeft (P.segIndex r) < r :=
  lt_of_le_of_ne (P.mem_segIcc_segIndex ⟨hr.1.le, hr.2.le⟩).1
    fun heq ↦ hr_mem ⟨(P.segIndex r).castSucc, P.segLeft_def _ ▸ heq⟩

/-- Strict upper inequality `r < P.segRight (P.segIndex r)` when `r` is not a breakpoint. -/
theorem lt_segRight_segIndex (P : BreakpointPartition) {r : ℝ}
    (hr : r ∈ Set.Ioo P.left P.right) (hr_mem : r ∉ Set.range P.points) :
    r < P.segRight (P.segIndex r) :=
  lt_of_le_of_ne (P.mem_segIcc_segIndex ⟨hr.1.le, hr.2.le⟩).2
    fun heq ↦ hr_mem ⟨(P.segIndex r).succ, P.segRight_def _ ▸ heq.symm⟩

/-- Insert an interior point `r ∈ Set.Ioo P.left P.right` into a partition `P`, returning `P`
unchanged if `r` is already a breakpoint. -/
noncomputable def insert (P : BreakpointPartition) (r : ℝ)
    (hr : r ∈ Set.Ioo P.left P.right) : BreakpointPartition :=
  if hr_mem : r ∈ Set.range P.points then P
  else P.spliceAt (P.segIndex r) r
    (P.segLeft_segIndex_lt hr hr_mem) (P.lt_segRight_segIndex hr hr_mem)

theorem insert_def (P : BreakpointPartition) (r : ℝ) (hr : r ∈ Set.Ioo P.left P.right) :
    P.insert r hr =
      if hr_mem : r ∈ Set.range P.points then P
      else P.spliceAt (P.segIndex r) r
        (P.segLeft_segIndex_lt hr hr_mem) (P.lt_segRight_segIndex hr hr_mem) := by
  unfold insert; rfl

private lemma insert_of_mem (P : BreakpointPartition) {r : ℝ} (hr : r ∈ Set.Ioo P.left P.right)
    (h : r ∈ Set.range P.points) : P.insert r hr = P := by
  rw [insert_def]; split_ifs; rfl

private lemma insert_of_not_mem (P : BreakpointPartition) {r : ℝ} (hr : r ∈ Set.Ioo P.left P.right)
    (h : r ∉ Set.range P.points) :
    P.insert r hr = P.spliceAt (P.segIndex r) r
      (P.segLeft_segIndex_lt hr h) (P.lt_segRight_segIndex hr h) := by
  rw [insert_def]; split_ifs; rfl

@[simp, grind =]
theorem insert_left (P : BreakpointPartition) (r : ℝ) (hr : r ∈ Set.Ioo P.left P.right) :
    (P.insert r hr).left = P.left := by
  by_cases h : r ∈ Set.range P.points
  · rw [P.insert_of_mem hr h]
  · rw [P.insert_of_not_mem hr h, left_def, spliceAt_points_of_le (hi := Nat.zero_le _)]; rfl

@[simp, grind =]
theorem insert_right (P : BreakpointPartition) (r : ℝ) (hr : r ∈ Set.Ioo P.left P.right) :
    (P.insert r hr).right = P.right := by
  by_cases h : r ∈ Set.range P.points
  · rw [P.insert_of_mem hr h]
  · rw [P.insert_of_not_mem hr h, right_def]
    have hlast : (P.segIndex r).1 + 1 <
        (Fin.last (P.spliceAt (P.segIndex r) r (P.segLeft_segIndex_lt hr h)
          (P.lt_segRight_segIndex hr h)).numSegs).1 := by
      rw [Fin.val_last, spliceAt_numSegs]
      exact Nat.add_lt_add_right (P.segIndex r).isLt 1
    rw [spliceAt_points_of_gt (hi := hlast)]
    refine congrArg P.points (Fin.ext ?_)
    change (Fin.last _).1 - 1 = (Fin.last P.numSegs).1
    rw [Fin.val_last, Fin.val_last, spliceAt_numSegs]; omega

/-- After `P.insert r hr`, `r` belongs to `Set.range (P.insert r hr).points`. -/
theorem mem_points_insert (P : BreakpointPartition) (r : ℝ) (hr : r ∈ Set.Ioo P.left P.right) :
    r ∈ Set.range (P.insert r hr).points := by
  by_cases h : r ∈ Set.range P.points
  · rw [P.insert_of_mem hr h]; exact h
  · rw [P.insert_of_not_mem hr h]
    have hm : (P.segIndex r).1 < P.numSegs := (P.segIndex r).isLt
    exact ⟨⟨(P.segIndex r).1 + 1, by rw [spliceAt_numSegs]; omega⟩,
      spliceAt_points_mid _ _ _ _ _ rfl⟩

private lemma spliceAt_meshSize_le (P : BreakpointPartition) (m : Fin P.numSegs) (r : ℝ)
    (hmL : P.segLeft m < r) (hmR : r < P.segRight m) :
    (spliceAt P m r hmL hmR).meshSize ≤ P.meshSize := by
  rw [meshSize_le_iff]; intro k
  have hk_lt : k.1 < P.numSegs + 1 := k.isLt
  have hkcast : k.castSucc.1 = k.1 := Fin.val_castSucc k
  have hksucc : k.succ.1 = k.1 + 1 := Fin.val_succ k
  have hm_lt : m.1 < P.numSegs := m.isLt
  rcases lt_trichotomy k.1 m.1 with hlt | heq | hgt
  · let k' : Fin P.numSegs := ⟨k.1, by omega⟩
    have hlen : (spliceAt P m r hmL hmR).segLength k = P.segLength k' := by
      rw [segLength_def, segRight_def, segLeft_def,
        spliceAt_points_of_le (hi := by rw [hksucc]; omega),
        spliceAt_points_of_le (hi := by rw [hkcast]; exact hlt.le),
        segLength_def, segRight_def, segLeft_def]
      rfl
    exact hlen ▸ P.segLength_le_meshSize k'
  · have hlen : (spliceAt P m r hmL hmR).segLength k = r - P.segLeft m := by
      rw [segLength_def, segRight_def, segLeft_def,
        spliceAt_points_mid (hi := by rw [hksucc, heq]),
        spliceAt_points_of_le (hi := by rw [hkcast, heq]), segLeft_def]
      congr 1; refine congrArg P.points (Fin.ext ?_)
      change k.castSucc.1 = m.castSucc.1
      rw [hkcast, heq, Fin.val_castSucc]
    rw [hlen]
    exact (show r - P.segLeft m ≤ P.segLength m by rw [segLength_def]; linarith).trans
      (P.segLength_le_meshSize m)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h1 | hgt1
    · have hm1 : k.1 = m.1 + 1 := h1.symm
      have hlen : (spliceAt P m r hmL hmR).segLength k = P.segRight m - r := by
        rw [segLength_def, segRight_def, segLeft_def,
          spliceAt_points_of_gt (hi := by rw [hksucc, hm1]; omega),
          spliceAt_points_mid (hi := by rw [hkcast, hm1]), segRight_def]
        congr 1; refine congrArg P.points (Fin.ext ?_)
        change k.succ.1 - 1 = m.succ.1
        rw [hksucc, hm1, Fin.val_succ]; omega
      rw [hlen]
      exact (show P.segRight m - r ≤ P.segLength m by rw [segLength_def]; linarith).trans
        (P.segLength_le_meshSize m)
    · let k' : Fin P.numSegs := ⟨k.1 - 1, by omega⟩
      have hk'val : k'.1 = k.1 - 1 := rfl
      have hlen : (spliceAt P m r hmL hmR).segLength k = P.segLength k' := by
        rw [segLength_def, segRight_def, segLeft_def,
          spliceAt_points_of_gt (hi := by rw [hksucc]; omega),
          spliceAt_points_of_gt (hi := by rw [hkcast]; omega),
          segLength_def, segRight_def, segLeft_def]
        congr 1
        refine congrArg P.points (Fin.ext ?_)
        change k.succ.1 - 1 = k'.succ.1
        rw [hksucc, Fin.val_succ, hk'val]; omega
      exact hlen ▸ P.segLength_le_meshSize k'

/-- Inserting an interior point never increases the mesh size:
`(P.insert r hr).meshSize ≤ P.meshSize`. -/
theorem insert_meshSize_le (P : BreakpointPartition) (r : ℝ) (hr : r ∈ Set.Ioo P.left P.right) :
    (P.insert r hr).meshSize ≤ P.meshSize := by
  rw [insert_def]; split_ifs
  · exact le_rfl
  · exact spliceAt_meshSize_le ..

/-- Every segment of `P.insert r hr` lies inside either `[P.left, r]` or `[r, P.right]`. -/
theorem insert_segIcc_subset_Icc (P : BreakpointPartition) (r : ℝ)
    (hr : r ∈ Set.Ioo P.left P.right) (k : Fin (P.insert r hr).numSegs) :
    (P.insert r hr).segIcc k ⊆ Set.Icc P.left r ∨
      (P.insert r hr).segIcc k ⊆ Set.Icc r P.right := by
  let P' := P.insert r hr
  obtain ⟨idx, hidx⟩ := P.mem_points_insert r hr
  have hsub := P'.segIcc_subset_Icc k
  rw [P.insert_left r hr, P.insert_right r hr] at hsub
  rcases le_or_gt (k.1 + 1) idx.1 with hle | hlt
  · left
    refine Set.Icc_subset_Icc (hsub (Set.left_mem_Icc.mpr (P'.segLeft_lt_segRight k).le)).1 ?_
    rw [segRight_def]
    exact (P'.points_le_of_le (Fin.mk_le_mk.mpr hle)).trans_eq hidx
  · right
    refine Set.Icc_subset_Icc ?_ (hsub (Set.right_mem_Icc.mpr (P'.segLeft_lt_segRight k).le)).2
    rw [segLeft_def]
    exact hidx.symm.trans_le (P'.points_le_of_le (Fin.mk_le_mk.mpr (by omega)))

end BreakpointPartition

end BreakpointPartitions

end PaperLib.Optimization

end
