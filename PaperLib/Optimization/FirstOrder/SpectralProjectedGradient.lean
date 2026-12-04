module

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Optimization.FirstOrder.ArmijoProjectedGradient
public import PaperLib.Optimization.FirstOrder.BarzilaiBorwein

import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Tactic.Positivity

/-!
# Spectral Projected Gradient (SPG) Step Sizes, Descent, and Line Search

Coordinate-free foundations for the Spectral Projected Gradient (SPG) method of Birgin, Martínez,
and Raydan over arbitrary real inner product and Hilbert spaces, combining safeguarded
Barzilai–Borwein step sizes with convex metric projections and Armijo backtracking:

1. **Safeguarded Barzilai–Borwein step size (`Optimization.safeguardedBBStep`)**: clamping the
   long Barzilai–Borwein step `Optimization.bbStepLong` into `[αMin, αMax]` via
   `max αMin (min αMax (bbStepLong s y))`, with interval containment, strict positivity for
   `0 < αMin`, invariance under sign negation and nonzero scaling, and exact agreement with
   `bbStepLong` and comparison with `Optimization.bbStepShort` inside the `[1 / L, 1 / μ]`
   spectral bracket of strongly convex smooth objectives.
2. **SPG search direction (`Optimization.spgDirection`)**: the projected gradient displacement
   `TauCeti.projGradStep P g α x - x`, with convex feasibility along `[0, 1]` line segments.
3. **Descent, stationarity, Armijo line search, and Fejér contraction**: quadratic descent bound
   `⟪g x, spgDirection P g α x⟫_ℝ ≤ -(1 / α) * ‖spgDirection P g α x‖ ^ 2`, strict descent
   away from fixed points, constrained minimality equivalence for convex objectives, bridge to
   `Optimization.metricProj` via `Optimization.inner_grad_metricProj_sub_le_zero`, Armijo
   threshold and dyadic backtracking via `Optimization.armijoBacktrackExp`, and one-step Fejér
   contraction via `TauCeti.exists_fejer_contraction_projGradStep`.
4. **Witnesses (`Optimization.spg_box_descent_witness`,
   `Optimization.spg_unbounded_bb_sharpness`)**: concrete `EuclideanSpace ℝ (Fin 2)` witness on
   `Optimization.unitBox` exhibiting active boundary clamping, strict descent, Armijo feasibility,
   and constrained stationarity, together with a sharpness witness showing raw `bbStepLong`
   collapsing to `0` at orthogonal pairs (`⟪s, y⟫_ℝ = 0`) and blowing up above `αMax` while
   `safeguardedBBStep` stays strictly in `[αMin, αMax]`.

## Main declarations

- **Safeguarded BB step**: `Optimization.safeguardedBBStep` (`_def`, `_zero_left`, `_zero_right`,
  `_neg`, `_smul`, `_mem_Icc`, `_pos`, `_eq_bbStepLong`, `_eq_min_of_le`, `_eq_max_of_le`,
  `_eq_of_strongConvex_smooth`), `Optimization.one_div_le_safeguardedBBStep`,
  `Optimization.safeguardedBBStep_le_one_div`, `Optimization.bbStepShort_le_safeguardedBBStep`,
  `Optimization.bbStepShort_le_safeguardedBBStep_of_strongConvex_smooth`.
- **SPG direction & properties**: `Optimization.spgDirection` (`_def`, `_apply`,
  `_eq_zero_iff`), `Optimization.add_spgDirection_eq_projGradStep`,
  `Optimization.add_spgDirection_mem`, `Optimization.add_smul_spgDirection_mem`,
  `Optimization.inner_grad_spgDirection_le`, `Optimization.inner_grad_spgDirection_nonpos`,
  `Optimization.inner_grad_spgDirection_lt_zero`, `Optimization.spgDirection_eq_zero_iff_isMinOn`,
  `Optimization.inner_grad_spgDirection_eq_zero_iff`,
  `Optimization.exists_fejer_contraction_spgDirection`,
  `Optimization.exists_fejer_contraction_safeguardedBB`, `Optimization.isConvexProj_metricProj`,
  `Optimization.inner_grad_spgDirection_metricProj_le`, `Optimization.exists_armijo_spgStep`,
  `Optimization.armijoBacktrackExp_spgDirection_mem_and_lt`.
- **Witnesses**: `Optimization.spg_box_descent_witness`,
  `Optimization.spg_unbounded_bb_sharpness`.
-/

public section

namespace Optimization

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Safeguarded Barzilai–Borwein Step Size -/

section SafeguardedBBStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Safeguarded Barzilai–Borwein step size clamping `Optimization.bbStepLong s y` to the interval
`[αMin, αMax]` via `max αMin (min αMax (bbStepLong s y))`. -/
noncomputable def safeguardedBBStep (αMin αMax : ℝ) (s y : H) : ℝ :=
  max αMin (min αMax (bbStepLong s y))

/-- Definitional unfolding of `Optimization.safeguardedBBStep`. -/
theorem safeguardedBBStep_def (αMin αMax : ℝ) (s y : H) :
    safeguardedBBStep αMin αMax s y = max αMin (min αMax (bbStepLong s y)) := by rfl

/-- Zero left displacement clamps `0` into `[αMin, αMax]`. -/
@[simp, grind =]
theorem safeguardedBBStep_zero_left (αMin αMax : ℝ) (y : H) :
    safeguardedBBStep αMin αMax 0 y = max αMin (min αMax 0) := by
  simp [safeguardedBBStep_def]

/-- Zero right gradient difference clamps `0` into `[αMin, αMax]`. -/
@[simp, grind =]
theorem safeguardedBBStep_zero_right (αMin αMax : ℝ) (s : H) :
    safeguardedBBStep αMin αMax s 0 = max αMin (min αMax 0) := by
  simp [safeguardedBBStep_def]

/-- Simultaneous sign negation invariance of `Optimization.safeguardedBBStep`. -/
theorem safeguardedBBStep_neg (αMin αMax : ℝ) (s y : H) :
    safeguardedBBStep αMin αMax (-s) (-y) = safeguardedBBStep αMin αMax s y := by
  simp only [safeguardedBBStep_def, bbStepLong_neg]

/-- Simultaneous nonzero scalar scaling invariance of `Optimization.safeguardedBBStep`. -/
theorem safeguardedBBStep_smul (αMin αMax : ℝ) {c : ℝ} (hc : c ≠ 0) (s y : H) :
    safeguardedBBStep αMin αMax (c • s) (c • y) = safeguardedBBStep αMin αMax s y := by
  simp only [safeguardedBBStep_def, bbStepLong_smul hc]

/-- Safeguarded BB step sizes remain inside `[αMin, αMax]` whenever `αMin ≤ αMax`. -/
theorem safeguardedBBStep_mem_Icc {αMin αMax : ℝ} (hα : αMin ≤ αMax) (s y : H) :
    αMin ≤ safeguardedBBStep αMin αMax s y ∧ safeguardedBBStep αMin αMax s y ≤ αMax := by
  rw [safeguardedBBStep_def]
  exact ⟨le_max_left _ _, max_le hα (min_le_left _ _)⟩

/-- Strict positivity of `Optimization.safeguardedBBStep` whenever `0 < αMin`. -/
theorem safeguardedBBStep_pos {αMin : ℝ} (αMax : ℝ) (hαMin : 0 < αMin) (s y : H) :
    0 < safeguardedBBStep αMin αMax s y := by
  rw [safeguardedBBStep_def]
  exact hαMin.trans_le (le_max_left _ _)

/-- Inside the safeguard window `αMin ≤ bbStepLong s y ≤ αMax`, `safeguardedBBStep` agrees
exactly with `bbStepLong`. -/
theorem safeguardedBBStep_eq_bbStepLong {αMin αMax : ℝ} {s y : H}
    (hlo : αMin ≤ bbStepLong s y) (hhi : bbStepLong s y ≤ αMax) :
    safeguardedBBStep αMin αMax s y = bbStepLong s y := by
  rw [safeguardedBBStep_def, min_eq_right hhi, max_eq_right hlo]

/-- Lower clamping identity: if `bbStepLong s y ≤ αMin`, then `safeguardedBBStep = αMin`. -/
theorem safeguardedBBStep_eq_min_of_le {αMin : ℝ} (αMax : ℝ) {s y : H}
    (h : bbStepLong s y ≤ αMin) :
    safeguardedBBStep αMin αMax s y = αMin := by
  rw [safeguardedBBStep_def]
  exact max_eq_left ((min_le_right _ _).trans h)

/-- Upper clamping identity: if `αMin ≤ αMax ≤ bbStepLong s y`, then
`safeguardedBBStep = αMax`. -/
theorem safeguardedBBStep_eq_max_of_le {αMin αMax : ℝ} {s y : H}
    (hα : αMin ≤ αMax) (h : αMax ≤ bbStepLong s y) :
    safeguardedBBStep αMin αMax s y = αMax := by
  rw [safeguardedBBStep_def, min_eq_left h, max_eq_right hα]

/-- On a `μ`-strongly convex (`0 < μ`), `L`-smooth potential with safeguard bracket
`[αMin, αMax]` containing `[1 / L, 1 / μ]`, `safeguardedBBStep` coincides with `bbStepLong` at
every pair of distinct points `x ≠ z`. -/
theorem safeguardedBBStep_eq_of_strongConvex_smooth {μ L αMin αMax : ℝ} {f : H → ℝ} {g : H → H}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hMin : αMin ≤ 1 / L) (hMax : 1 / μ ≤ αMax) {x z : H} (hxz : x ≠ z) :
    safeguardedBBStep αMin αMax (x - z) (g x - g z) = bbStepLong (x - z) (g x - g z) := by
  obtain ⟨_, _, hshort_lo, hord, hlong_hi⟩ := bbStep_mem_Icc hμ hf hsmooth hxz
  exact safeguardedBBStep_eq_bbStepLong (hMin.trans (hshort_lo.trans hord)) (hlong_hi.trans hMax)

/-- Smoothness lower bound `1 / L ≤ safeguardedBBStep αMin αMax (x - z) (g x - g z)` for convex
`L`-smooth potentials (`0 < L`) under strict curvature `0 < ⟪g x - g z, x - z⟫_ℝ` whenever
`1 / L ≤ αMax`. -/
theorem one_div_le_safeguardedBBStep {L αMin αMax : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hMax : 1 / L ≤ αMax) {x z : H} (hinner : 0 < ⟪g x - g z, x - z⟫_ℝ) :
    1 / L ≤ safeguardedBBStep αMin αMax (x - z) (g x - g z) := by
  rw [safeguardedBBStep_def]
  exact le_max_of_le_right (le_min hMax (one_div_le_bbStepLong hL hf hsmooth hinner))

/-- Strong-convexity upper bound `safeguardedBBStep αMin αMax (x - z) (g x - g z) ≤ 1 / μ` for
`μ`-strongly convex differentiable potentials (`0 < μ`) at distinct points `x ≠ z` whenever
`αMin ≤ 1 / μ`. -/
theorem safeguardedBBStep_le_one_div {μ αMin αMax : ℝ} {f : H → ℝ} {g : H → H}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : ∀ u : H, HasFDerivAt f (innerSL ℝ (g u)) u)
    (hMin : αMin ≤ 1 / μ) {x z : H} (hxz : x ≠ z) :
    safeguardedBBStep αMin αMax (x - z) (g x - g z) ≤ 1 / μ := by
  rw [safeguardedBBStep_def]
  exact max_le hMin ((min_le_right _ _).trans (bbStepLong_le_one_div hμ hf hd hxz))

/-- Comparison with the short BB step: whenever `0 ≤ ⟪s, y⟫_ℝ` and `bbStepShort s y ≤ αMax`,
`bbStepShort s y ≤ safeguardedBBStep αMin αMax s y`. -/
theorem bbStepShort_le_safeguardedBBStep {αMin αMax : ℝ} {s y : H}
    (hinner : 0 ≤ ⟪s, y⟫_ℝ) (hMax : bbStepShort s y ≤ αMax) :
    bbStepShort s y ≤ safeguardedBBStep αMin αMax s y := by
  rw [safeguardedBBStep_def]
  exact le_max_of_le_right (le_min hMax (bbStepShort_le_bbStepLong hinner))

/-- Combined short-BB comparison in the spectral bracket: for `μ`-strongly convex (`0 < μ`)
`L`-smooth potentials with `1 / μ ≤ αMax` and `x ≠ z`,
`1 / L ≤ bbStepShort (x - z) (g x - g z) ≤ safeguardedBBStep αMin αMax (x - z) (g x - g z)`. -/
theorem bbStepShort_le_safeguardedBBStep_of_strongConvex_smooth {μ L αMin αMax : ℝ}
    {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hMax : 1 / μ ≤ αMax) {x z : H} (hxz : x ≠ z) :
    1 / L ≤ bbStepShort (x - z) (g x - g z) ∧
      bbStepShort (x - z) (g x - g z) ≤
        safeguardedBBStep αMin αMax (x - z) (g x - g z) := by
  obtain ⟨hinner, _, hshort_lo, hord, hlong_hi⟩ := bbStep_mem_Icc hμ hf hsmooth hxz
  have hshort_le_max : bbStepShort (x - z) (g x - g z) ≤ αMax :=
    (hord.trans hlong_hi).trans hMax
  exact ⟨hshort_lo, bbStepShort_le_safeguardedBBStep (by rw [real_inner_comm]; exact hinner.le)
    hshort_le_max⟩

end SafeguardedBBStep

/-! ### 2. SPG Search Direction -/

section SPGDirection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spectral projected gradient (SPG) search direction `TauCeti.projGradStep P g α x - x`. -/
def spgDirection (P : H → H) (g : H → H) (α : ℝ) (x : H) : H :=
  TauCeti.projGradStep P g α x - x

/-- Definitional unfolding of `Optimization.spgDirection`. -/
theorem spgDirection_def (P : H → H) (g : H → H) (α : ℝ) (x : H) :
    spgDirection P g α x = TauCeti.projGradStep P g α x - x := by rfl

/-- Expanded evaluation of `Optimization.spgDirection`. -/
@[simp, grind =]
theorem spgDirection_apply (P : H → H) (g : H → H) (α : ℝ) (x : H) :
    spgDirection P g α x = P (x - α • g x) - x := by rfl

/-- Moving by unit step along `spgDirection` recovers `TauCeti.projGradStep`. -/
theorem add_spgDirection_eq_projGradStep (P : H → H) (g : H → H) (α : ℝ) (x : H) :
    x + spgDirection P g α x = TauCeti.projGradStep P g α x :=
  add_sub_cancel _ _

/-- Fixed-point characterization of a vanishing SPG direction. -/
theorem spgDirection_eq_zero_iff (P : H → H) (g : H → H) (α : ℝ) (x : H) :
    spgDirection P g α x = 0 ↔ TauCeti.projGradStep P g α x = x := by
  rw [spgDirection_def, sub_eq_zero]

/-- Unit step along `spgDirection` stays in `C` for any convex projection `P` onto `C`. -/
theorem add_spgDirection_mem {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P)
    (g : H → H) (α : ℝ) (x : H) :
    x + spgDirection P g α x ∈ C := by
  rw [spgDirection_apply, add_sub_cancel]
  exact hP.mem _

/-- Convexity feasibility along `[0, 1]` steps in direction `spgDirection P g α x`. -/
theorem add_smul_spgDirection_mem {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) (g : H → H) (α : ℝ) {x : H} (hx : x ∈ C)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    x + γ • spgDirection P g α x ∈ C := by
  have hp : P (x - α • g x) ∈ C := hP.mem _
  have hcomb : x + γ • spgDirection P g α x = (1 - γ) • x + γ • P (x - α • g x) := by
    rw [spgDirection_apply, smul_sub, sub_smul, one_smul]
    abel
  rw [hcomb]
  exact hC hx hp (sub_nonneg.mpr hγ₁) hγ₀ (sub_add_cancel 1 γ)

end SPGDirection

/-! ### 3. Descent, Stationarity, Armijo Backtracking, and Fejér Contraction -/

section SPGProperties

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Quadratic descent bound along `spgDirection`**: for `TauCeti.IsConvexProj C P`, `x ∈ C`,
and `0 < α`, `⟪g x, spgDirection P g α x⟫_ℝ ≤ -(1 / α) * ‖spgDirection P g α x‖ ^ 2`. -/
theorem inner_grad_spgDirection_le {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P)
    (g : H → H) {x : H} (hx : x ∈ C) {α : ℝ} (hα : 0 < α) :
    ⟪g x, spgDirection P g α x⟫_ℝ ≤ -(1 / α) * ‖spgDirection P g α x‖ ^ 2 := by
  set d : H := spgDirection P g α x
  have hvi : ⟪(x - α • g x) - P (x - α • g x), x - P (x - α • g x)⟫_ℝ ≤ 0 :=
    hP.inner_nonpos (x - α • g x) hx
  have hp : P (x - α • g x) = x + d := by
    dsimp only [d]
    rw [spgDirection_apply]
    abel
  rw [hp, show (x - α • g x) - (x + d) = -d - α • g x by abel,
    show x - (x + d) = -d by abel, inner_sub_left, inner_neg_left, inner_neg_right,
    inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, real_inner_smul_left] at hvi
  calc ⟪g x, d⟫_ℝ = (α * ⟪g x, d⟫_ℝ) / α := by field_simp [hα.ne']
    _ ≤ (-(‖d‖ ^ 2)) / α := div_le_div_of_nonneg_right (by linarith) hα.le
    _ = -(1 / α) * ‖d‖ ^ 2 := by ring

/-- Nonpositivity of the directional derivative along `spgDirection` for `0 < α`. -/
theorem inner_grad_spgDirection_nonpos {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P)
    (g : H → H) {x : H} (hx : x ∈ C) {α : ℝ} (hα : 0 < α) :
    ⟪g x, spgDirection P g α x⟫_ℝ ≤ 0 :=
  (inner_grad_spgDirection_le hP g hx hα).trans <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- **Strict descent direction** for Armijo line search: whenever `x ∈ C`, `0 < α`, and
`spgDirection P g α x ≠ 0`, `⟪g x, spgDirection P g α x⟫_ℝ < 0`. -/
theorem inner_grad_spgDirection_lt_zero {C : Set H} {P : H → H} (hP : TauCeti.IsConvexProj C P)
    (g : H → H) {x : H} (hx : x ∈ C) {α : ℝ} (hα : 0 < α)
    (hne : spgDirection P g α x ≠ 0) :
    ⟪g x, spgDirection P g α x⟫_ℝ < 0 := by
  have hnorm_pos : 0 < ‖spgDirection P g α x‖ := norm_pos_iff.mpr hne
  have hquad := inner_grad_spgDirection_le hP g hx hα
  have hrhs : -(1 / α) * ‖spgDirection P g α x‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr hα)) (sq_pos_of_pos hnorm_pos)
  exact lt_of_le_of_lt hquad hrhs

/-- **First-order constrained optimality equivalence** for `spgDirection`: when `C` is convex,
`hP : TauCeti.IsConvexProj C P`, `f` is convex on `Set.univ` with Fréchet derivative
`innerSL ℝ (g x)` at `x ∈ C`, and `0 < α`, `spgDirection P g α x = 0 ↔ IsMinOn f C x`. -/
theorem spgDirection_eq_zero_iff_isMinOn {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ Set.univ f)
    {x : H} (hx : x ∈ C) (hd : HasFDerivAt f (innerSL ℝ (g x)) x)
    {α : ℝ} (hα : 0 < α) :
    spgDirection P g α x = 0 ↔ IsMinOn f C x := by
  rw [spgDirection_eq_zero_iff]
  exact TauCeti.projGradStep_eq_self_iff_isMinOn hC hP hf hx hd hα

/-- Directional-derivative stationarity equivalence: under the hypotheses of
`spgDirection_eq_zero_iff_isMinOn`, `⟪g x, spgDirection P g α x⟫_ℝ = 0 ↔ IsMinOn f C x`. -/
theorem inner_grad_spgDirection_eq_zero_iff {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ Set.univ f)
    {x : H} (hx : x ∈ C) (hd : HasFDerivAt f (innerSL ℝ (g x)) x)
    {α : ℝ} (hα : 0 < α) :
    ⟪g x, spgDirection P g α x⟫_ℝ = 0 ↔ IsMinOn f C x := by
  rw [← spgDirection_eq_zero_iff_isMinOn hC hP hf hx hd hα]
  refine ⟨fun hzero ↦ ?_, fun h0 ↦ by rw [h0, inner_zero_right]⟩
  have hquad := inner_grad_spgDirection_le hP g hx hα
  rw [hzero] at hquad
  have hnorm_sq : ‖spgDirection P g α x‖ ^ 2 ≤ 0 := by
    have hpos : 0 < 1 / α := one_div_pos.mpr hα
    nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))

/-- **One-step Fejér contraction** for unit-step SPG updates with `0 < α < 2 / L` on globally
convex `L`-smooth objectives (`0 < L`), reusing `TauCeti.exists_fejer_contraction_projGradStep`. -/
theorem exists_fejer_contraction_spgDirection {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2 / L) :
    ∃ c > 0, ∀ (x xStar : H), xStar ∈ C → IsMinOn f C xStar →
      ‖(x + spgDirection P g α x) - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - c * ‖spgDirection P g α x‖ ^ 2 := by
  obtain ⟨c, hc_pos, hstep⟩ :=
    TauCeti.exists_fejer_contraction_projGradStep hC hP hL hf hLip hα_pos hα_lt
  refine ⟨c, hc_pos, fun x xStar hxStar hmin ↦ ?_⟩
  rw [add_spgDirection_eq_projGradStep, spgDirection_def]
  exact hstep x xStar hxStar hmin

/-- **One-step Fejér contraction for safeguarded BB steps** when `0 < αMin ≤ αMax < 2 / L`. -/
theorem exists_fejer_contraction_safeguardedBB {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) {L αMin αMax : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hLip : TauCeti.HasLipschitzGrad L f g)
    (hαMin : 0 < αMin) (hα : αMin ≤ αMax) (hαMax : αMax < 2 / L) (s y : H) :
    ∃ c > 0, ∀ (x xStar : H), xStar ∈ C → IsMinOn f C xStar →
      ‖(x + spgDirection P g (safeguardedBBStep αMin αMax s y) x) - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - c * ‖spgDirection P g (safeguardedBBStep αMin αMax s y) x‖ ^ 2 :=
  exists_fejer_contraction_spgDirection hC hP hL hf hLip (safeguardedBBStep_pos αMax hαMin s y)
    ((safeguardedBBStep_mem_Icc hα s y).2.trans_lt hαMax)

end InnerProduct

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The proof-irrelevant Hilbert metric projection `Optimization.metricProj C` onto any nonempty
closed convex set `C` satisfies `TauCeti.IsConvexProj C (metricProj C)`. -/
theorem isConvexProj_metricProj {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) : TauCeti.IsConvexProj C (metricProj C) :=
  fun z ↦ ⟨metricProj_mem hne hclosed hconv z,
    fun _ hy ↦ inner_sub_metricProj_le_zero hne hclosed hconv z hy⟩

/-- Metric-projection specialization of the SPG quadratic descent bound via
`isConvexProj_metricProj` and `inner_grad_spgDirection_le`. -/
theorem inner_grad_spgDirection_metricProj_le {C : Set H} (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (g : H → H) {x : H} (hx : x ∈ C) {α : ℝ} (hα : 0 < α) :
    ⟪g x, spgDirection (metricProj C) g α x⟫_ℝ ≤
      -(1 / α) * ‖spgDirection (metricProj C) g α x‖ ^ 2 :=
  inner_grad_spgDirection_le (isConvexProj_metricProj ⟨x, hx⟩ hclosed hconv) g hx hα

/-- **Armijo backtracking existence and convex feasibility along `spgDirection`**: when `C` is
convex, `hP : TauCeti.IsConvexProj C P`, `HasGradientAt f (g x) x` at `x ∈ C`, `0 < α`,
`spgDirection P g α x ≠ 0`, and `σ ∈ (0, 1)`, there exists `γBar ∈ (0, 1)` such that every step
`γ ∈ (0, γBar]` keeps `x + γ • spgDirection P g α x ∈ C` and achieves strict Armijo sufficient
decrease. -/
theorem exists_armijo_spgStep {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) {f : H → ℝ} {g : H → H} {x : H} (hx : x ∈ C)
    (hg : HasGradientAt f (g x) x) {α σ : ℝ} (hα : 0 < α)
    (hne : spgDirection P g α x ≠ 0) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γBar ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioc (0 : ℝ) γBar,
      x + γ • spgDirection P g α x ∈ C ∧
        f (x + γ • spgDirection P g α x) < f x + σ * γ * ⟪g x, spgDirection P g α x⟫_ℝ := by
  obtain ⟨γBar, hγBar, harm⟩ :=
    exists_armijo_threshold hσ hg (inner_grad_spgDirection_lt_zero hP g hx hα hne)
  refine ⟨γBar, hγBar, fun γ hγ ↦ ?_⟩
  exact ⟨add_smul_spgDirection_mem hC hP g α hx hγ.1.le (hγ.2.trans hγBar.2.le), harm γ hγ⟩

/-- **Dyadic Armijo backtracking along `spgDirection`**: the minimal dyadic exponent
`Optimization.armijoBacktrackExp` preserves feasibility in convex `C` and yields both strict Armijo
sufficient decrease and strict objective reduction
`f (x + 2 ^ (-j) • spgDirection P g α x) < f x`. -/
theorem armijoBacktrackExp_spgDirection_mem_and_lt {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : TauCeti.IsConvexProj C P) {f : H → ℝ} {g : H → H} {x : H} (hx : x ∈ C)
    (hg : HasGradientAt f (g x) x) {α σ : ℝ} (hα : 0 < α)
    (hne : spgDirection P g α x ≠ 0) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    let j := armijoBacktrackExp f (g x) x (spgDirection P g α x) σ hσ hg
      (inner_grad_spgDirection_lt_zero hP g hx hα hne)
    x + (2 : ℝ) ^ (-(j : ℤ)) • spgDirection P g α x ∈ C ∧
      f (x + (2 : ℝ) ^ (-(j : ℤ)) • spgDirection P g α x) <
        f x + σ * (2 : ℝ) ^ (-(j : ℤ)) * ⟪g x, spgDirection P g α x⟫_ℝ ∧
      f (x + (2 : ℝ) ^ (-(j : ℤ)) • spgDirection P g α x) < f x := by
  intro j
  refine ⟨?_, ?_, ?_⟩
  · rw [spgDirection_apply]
    exact armijoBacktrackStep_mem hC hx (hP.mem _) j
  · exact armijoBacktrackExp_spec f (g x) x (spgDirection P g α x) σ hσ hg
      (inner_grad_spgDirection_lt_zero hP g hx hα hne)
  · rw [spgDirection_apply]
    exact armijoBacktrack_lt_of_neg (z := P (x - α • g x)) hσ hg
      (by rw [← spgDirection_apply]; exact inner_grad_spgDirection_lt_zero hP g hx hα hne)

end CompleteHilbert

end SPGProperties

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq, sq, sq]

private lemma fin2_ext_ofLp {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> assumption

private lemma isClosed_unitBox : IsClosed unitBox :=
  isClosed_productSet fun _ ↦ isClosed_Icc

private lemma convex_unitBox : Convex ℝ unitBox :=
  convex_productSet fun _ ↦ convex_Icc (0 : ℝ) 1

private lemma nonempty_unitBox : unitBox.Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

open scoped MatrixOrder in
/-- **Concrete nontrivial box-constrained SPG descent witness** on `EuclideanSpace ℝ (Fin 2)`
with `C = Optimization.unitBox`: for the `1`-strongly convex, `9`-smooth quadratic
`f(q) = (1 / 2) * (q₀ ^ 2 + 9 * q₁ ^ 2) - (2 * q₀ + (9 / 2) * q₁)` and projection
`P = metricProj unitBox`:
1. At `z = (0, 1)` and `x = (1, 0)` in `unitBox`, the safeguarded BB step with `[1 / 10, 2]`
   equals `bbStepLong (x - z) (g x - g z) = 1 / 5`.
2. The unprojected step `x - (1 / 5) • g x = (6 / 5, 9 / 10)` leaves `unitBox`, while
   `P (x - (1 / 5) • g x) = (1, 9 / 10)` clamps coordinate `0` and gives
   `spgDirection P g (1 / 5) x = (0, 9 / 10) ≠ 0`.
3. `⟪g x, spgDirection P g (1 / 5) x⟫_ℝ = -81 / 20 < 0` saturates the quadratic descent bound,
   the full step `x + spgDirection P g (1 / 5) x ∈ unitBox` strictly decreases `f`, and `x` is
   not a constrained minimizer (`¬ IsMinOn f unitBox x`).
4. At the active boundary minimizer `xStar = (1, 1 / 2) ∈ unitBox`, `g xStar = (-1, 0) ≠ 0`, yet
   `spgDirection P g (1 / 5) xStar = 0` and `IsMinOn f unitBox xStar`. -/
theorem spg_box_descent_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
      (1 / 2 : ℝ) * (q.ofLp 0 ^ 2 + 9 * q.ofLp 1 ^ 2) - (2 * q.ofLp 0 + (9 / 2 : ℝ) * q.ofLp 1)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![q.ofLp 0 - 2, 9 * q.ofLp 1 - 9 / 2]
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := metricProj unitBox
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let α : ℝ := safeguardedBBStep (1 / 10) 2 (x - z) (g x - g z)
    TauCeti.IsConvexProj unitBox P ∧
      x ∈ unitBox ∧ z ∈ unitBox ∧ xStar ∈ unitBox ∧ x ≠ z ∧
      α = 1 / 5 ∧ α = bbStepLong (x - z) (g x - g z) ∧
      x - α • g x ∉ unitBox ∧
      spgDirection P g α x = WithLp.toLp 2 ![0, 9 / 10] ∧
      spgDirection P g α x ≠ 0 ∧
      ⟪g x, spgDirection P g α x⟫_ℝ = -(81 / 20 : ℝ) ∧
      ⟪g x, spgDirection P g α x⟫_ℝ < 0 ∧
      x + spgDirection P g α x ∈ unitBox ∧
      f (x + spgDirection P g α x) < f x ∧
      ¬ IsMinOn f unitBox x ∧
      g xStar ≠ 0 ∧
      spgDirection P g α xStar = 0 ∧
      IsMinOn f unitBox xStar := by
  intro f g P x z xStar α
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 9]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 9 / 2]
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h1A : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [Matrix.le_iff, show A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![0, 8] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA9 : A ≤ (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, show (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
      Matrix.diagonal ![8, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hf_eq : f = quadObj A b := by
    ext q
    rw [quadObj_def, fin2_inner_eq, fin2_inner_eq]
    simp [f, A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  have hg_eq : g = fun q ↦ A.toEuclideanLin q - b := by
    ext q i
    fin_cases i <;> simp [g, A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hf_sc : StrongConvexOn Set.univ 1 f := hf_eq ▸ strongConvexOn_quadObj h1A b
  have hf_conv : ConvexOn ℝ Set.univ f :=
    hf_sc.convexOn fun _ ↦ by positivity
  have hf_lip : TauCeti.HasLipschitzGrad 9 f g :=
    hf_eq ▸ hg_eq ▸ hasLipschitzGrad_quadObj (by norm_num) hA_pd.posSemidef hA9 b
  have hP : TauCeti.IsConvexProj unitBox P :=
    isConvexProj_metricProj nonempty_unitBox isClosed_unitBox convex_unitBox
  have hx_mem : x ∈ unitBox := fun i ↦ by fin_cases i <;> norm_num [x]
  have hz_mem : z ∈ unitBox := fun i ↦ by fin_cases i <;> norm_num [z]
  have hxStar_mem : xStar ∈ unitBox := fun i ↦ by fin_cases i <;> norm_num [xStar]
  have hxz : x ≠ z := fun h ↦ by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num [x, z] at h0
  have hbb_eq : bbStepLong (x - z) (g x - g z) = 1 / 5 := by
    rw [bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]
    simp [x, z, g]
    norm_num
  have hα_bb : α = bbStepLong (x - z) (g x - g z) :=
    safeguardedBBStep_eq_of_strongConvex_smooth (μ := 1) (L := 9) zero_lt_one hf_sc hf_lip
      (by norm_num) (by norm_num) hxz
  have hα_val : α = 1 / 5 := hα_bb.trans hbb_eq
  have hx_out : x - α • g x ∉ unitBox := by
    intro hmem
    have h0 := (hmem 0).2
    have hval : (x - α • g x).ofLp 0 = 6 / 5 := by
      simp [hα_val, x, g]; norm_num
    change (x - α • g x).ofLp 0 ≤ 1 at h0
    linarith
  have hproj_x : P (x - α • g x) = WithLp.toLp 2 ![1, 9 / 10] := by
    symm
    refine (eq_metricProj_iff nonempty_unitBox isClosed_unitBox convex_unitBox).mpr ⟨?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · intro y hy
      rw [fin2_inner_eq]
      have hy0 : y.ofLp 0 ≤ 1 := (hy 0).2
      have hcoord0 : (x - α • g x - WithLp.toLp 2 ![1, 9 / 10]).ofLp 0 = 1 / 5 := by
        simp [hα_val, x, g]; norm_num
      have hcoord1 : (x - α • g x - WithLp.toLp 2 ![1, 9 / 10]).ofLp 1 = 0 := by
        simp [hα_val, x, g]; norm_num
      change (x - α • g x - WithLp.toLp 2 ![1, 9 / 10]).ofLp 0 * (y.ofLp 0 - 1) +
        (x - α • g x - WithLp.toLp 2 ![1, 9 / 10]).ofLp 1 * (y.ofLp 1 - 9 / 10) ≤ 0
      rw [hcoord0, hcoord1]
      linarith
  have hdir_eq : spgDirection P g α x = WithLp.toLp 2 ![0, 9 / 10] := by
    rw [spgDirection_apply, hproj_x]
    refine fin2_ext_ofLp ?_ ?_ <;> simp [x]
  have hdir_ne : spgDirection P g α x ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) h0
    rw [hdir_eq] at h1
    norm_num at h1
  have hinner_eq : ⟪g x, spgDirection P g α x⟫_ℝ = -(81 / 20 : ℝ) := by
    rw [fin2_inner_eq, hdir_eq]
    simp [x, g]; norm_num
  have hinner_lt : ⟪g x, spgDirection P g α x⟫_ℝ < 0 :=
    inner_grad_spgDirection_lt_zero hP g hx_mem (hα_val ▸ by norm_num) hdir_ne
  have hstep_mem : x + spgDirection P g α x ∈ unitBox :=
    add_spgDirection_mem hP g α x
  have hstep_lt : f (x + spgDirection P g α x) < f x := by
    have hsum_eq : x + spgDirection P g α x = WithLp.toLp 2 ![1, 9 / 10] := by
      rw [hdir_eq]; refine fin2_ext_ofLp ?_ ?_ <;> simp [x]
    rw [hsum_eq]
    dsimp only [f]
    norm_num [x]
  have hnot_min : ¬ IsMinOn f unitBox x := fun hmin ↦
    not_le_of_gt hstep_lt (hmin hstep_mem)
  have hg_star_ne : g xStar ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0
    norm_num [xStar, g] at h0'
  have hproj_star : P (xStar - α • g xStar) = xStar := by
    symm
    refine (eq_metricProj_iff nonempty_unitBox isClosed_unitBox convex_unitBox).mpr
      ⟨hxStar_mem, fun y hy ↦ ?_⟩
    rw [fin2_inner_eq]
    have hy0 : y.ofLp 0 ≤ 1 := (hy 0).2
    have hcoord0 : (xStar - α • g xStar - xStar).ofLp 0 = 1 / 5 := by
      simp [hα_val, xStar, g]; norm_num
    have hcoord1 : (xStar - α • g xStar - xStar).ofLp 1 = 0 := by
      simp [hα_val, xStar, g]; norm_num
    change (xStar - α • g xStar - xStar).ofLp 0 * (y.ofLp 0 - xStar.ofLp 0) +
      (xStar - α • g xStar - xStar).ofLp 1 * (y.ofLp 1 - xStar.ofLp 1) ≤ 0
    rw [hcoord0, hcoord1]
    have hxStar0 : xStar.ofLp 0 = 1 := by simp [xStar]
    rw [hxStar0]
    linarith
  have hdir_star : spgDirection P g α xStar = 0 := by
    rw [spgDirection_apply, hproj_star, sub_self]
  have hstar_min : IsMinOn f unitBox xStar :=
    (spgDirection_eq_zero_iff_isMinOn convex_unitBox hP hf_conv hxStar_mem
      (hf_lip.hasFDerivAt xStar) (hα_val ▸ by norm_num)).mp hdir_star
  exact ⟨hP, hx_mem, hz_mem, hxStar_mem, hxz, hα_val, hα_bb, hx_out, hdir_eq, hdir_ne,
    hinner_eq, hinner_lt, hstep_mem, hstep_lt, hnot_min, hg_star_ne, hdir_star, hstar_min⟩

/-- **Sharpness of Barzilai–Borwein safeguarding**: on `EuclideanSpace ℝ (Fin 2)`, orthogonal
nonzero pairs `s = (1, 0)` and `y = (0, 1)` satisfy `⟪s, y⟫_ℝ = 0` so the raw long BB step
collapses to `bbStepLong s y = 0`, whereas `safeguardedBBStep αMin αMax s y = αMin > 0` for all
`0 < αMin ≤ αMax`; moreover, small positive curvature `y' = (1 / (2 * αMax)) • s` yields
`0 < ⟪s, y'⟫_ℝ` with `αMax < bbStepLong s y'` while `safeguardedBBStep αMin αMax s y' = αMax`. -/
theorem spg_unbounded_bb_sharpness :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ∀ {αMin αMax : ℝ}, 0 < αMin → αMin ≤ αMax →
      s ≠ 0 ∧ y ≠ 0 ∧ ⟪s, y⟫_ℝ = 0 ∧
      bbStepLong s y = 0 ∧
      safeguardedBBStep αMin αMax s y = αMin ∧
      0 < safeguardedBBStep αMin αMax s y ∧
      ∃ y' : EuclideanSpace ℝ (Fin 2),
        0 < ⟪s, y'⟫_ℝ ∧ αMax < bbStepLong s y' ∧
          safeguardedBBStep αMin αMax s y' = αMax := by
  intro s y αMin αMax hαMin hα
  have hs_ne : s ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num [s] at h0
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) h
    norm_num [y] at h1
  have hsy0 : ⟪s, y⟫_ℝ = 0 := by
    rw [fin2_inner_eq]; simp [s, y]
  have hbb0 : bbStepLong s y = 0 := by
    rw [bbStepLong_def, hsy0, div_zero]
  have hsafe_min : safeguardedBBStep αMin αMax s y = αMin :=
    safeguardedBBStep_eq_min_of_le αMax (hbb0 ▸ hαMin.le)
  have hsafe_pos : 0 < safeguardedBBStep αMin αMax s y :=
    safeguardedBBStep_pos αMax hαMin s y
  have hαMax_pos : 0 < αMax := hαMin.trans_le hα
  let y' : EuclideanSpace ℝ (Fin 2) := (1 / (2 * αMax)) • s
  have hsnorm : ‖s‖ ^ 2 = 1 := by
    rw [fin2_norm_sq_eq]; simp [s]
  have hsy'_pos : 0 < ⟪s, y'⟫_ℝ := by
    dsimp only [y']
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hsnorm, mul_one]
    positivity
  have hbb_gt : αMax < bbStepLong s y' := by
    dsimp only [y']
    rw [bbStepLong_def, real_inner_smul_right, real_inner_self_eq_norm_sq, hsnorm, mul_one,
      one_div_div, div_one]
    linarith
  have hsafe_max : safeguardedBBStep αMin αMax s y' = αMax :=
    safeguardedBBStep_eq_max_of_le hα hbb_gt.le
  exact ⟨hs_ne, hy_ne, hsy0, hbb0, hsafe_min, hsafe_pos, y', hsy'_pos, hbb_gt, hsafe_max⟩

end Witnesses

end Optimization
