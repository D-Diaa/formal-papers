module

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polyak–Łojasiewicz Quadratic Growth, Error Bounds, and Bounded-Gradient Trivialization

Smoothness-free variational quadratic growth and error-bound theory for Fréchet differentiable
functions satisfying the Polyak–Łojasiewicz inequality on real Hilbert spaces, parameter dominance
and bounded-gradient trivialization under Lipschitz gradients on arbitrary real inner-product
spaces, and sharpness and multi-dimensional nonconvex witnesses.

## Main declarations

- `Optimization.plMinimizerSet`, `Optimization.mem_plMinimizerSet_iff_isMinOn`,
  `Optimization.mem_plMinimizerSet_iff_grad_eq_zero`: closed optimal level set and equivalence of
  level attainment, global optimality, and first-order stationarity.
- `Optimization.nonempty_plMinimizerSet`, `Optimization.infDist_plMinimizerSet_sq_le`,
  `Optimization.mul_infDist_plMinimizerSet_le_norm_grad`,
  `Optimization.norm_sub_convexProj_plMinimizerSet_sq_le`,
  `Optimization.hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_convex`,
  `Optimization.hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_proper`: Ekeland variational
  optimal-set existence, `μ / 2`-quadratic growth, `μ`-error bound, and Hilbert quadratic growth.
- `Optimization.le_of_hasLipschitzGrad_isPolyakLojasiewicz`,
  `Optimization.eq_const_of_hasLipschitzGrad_isPolyakLojasiewicz_norm_grad_le`: `μ ≤ L` parameter
  dominance and discrete gradient-ascent trivialization under bounded gradients.
- `Optimization.not_forall_infDist_plMinimizerSet_sq_le_of_gt`, `Optimization.plNonconvexCoord`:
  sharpness of `μ / 2` and smooth nonconvex multi-dimensional witness with convex optimal set.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn hasQuadraticGrowthOn_iff
  convexProj convexProj_mem norm_convexProj_sub_sq_add_norm_sq_le)

section OptimalSet

variable {E : Type*}

/-- Level set `{x : E | f x = fStar}` of points attaining the optimal value `fStar`. -/
def plMinimizerSet (f : E → ℝ) (fStar : ℝ) : Set E := {x : E | f x = fStar}

/-- Defining formula for `Optimization.plMinimizerSet`. -/
theorem plMinimizerSet_def (f : E → ℝ) (fStar : ℝ) :
    plMinimizerSet f fStar = {x : E | f x = fStar} := by rfl

/-- Membership equivalence for `Optimization.plMinimizerSet`. -/
@[simp, grind =] theorem mem_plMinimizerSet_iff {f : E → ℝ} {fStar : ℝ} {x : E} :
    x ∈ plMinimizerSet f fStar ↔ f x = fStar := by rfl

/-- When `f : E → ℝ` is continuous, `plMinimizerSet f fStar` is closed. -/
theorem isClosed_plMinimizerSet [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f)
    (fStar : ℝ) : IsClosed (plMinimizerSet f fStar) := isClosed_eq hf continuous_const

/-- When `f : E → ℝ` has Riesz gradient `g` everywhere, `plMinimizerSet f fStar` is closed. -/
theorem isClosed_plMinimizerSet_of_hasFDerivAt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (fStar : ℝ) :
    IsClosed (plMinimizerSet f fStar) :=
  isClosed_plMinimizerSet (Differentiable.continuous fun x ↦ (hd x).differentiableAt) fStar

/-- Under `IsPolyakLojasiewicz μ fStar f g`, every `x ∈ plMinimizerSet f fStar` minimizes `f`. -/
theorem isMinOn_univ_of_mem_plMinimizerSet [SeminormedAddCommGroup E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) {x : E}
    (hx : x ∈ plMinimizerSet f fStar) : IsMinOn f univ x := fun y _ ↦
  (mem_plMinimizerSet_iff.mp hx).trans_le (hpl.le_apply y)

/-- Under `IsPolyakLojasiewicz μ fStar f g`, every stationary point `g x = 0` attains `fStar`. -/
theorem mem_plMinimizerSet_of_grad_eq_zero [SeminormedAddCommGroup E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) {x : E}
    (hgx : g x = 0) : x ∈ plMinimizerSet f fStar := by
  rw [mem_plMinimizerSet_iff]
  have h2 := hpl.two_mul_sub_le_norm_sq x
  rw [hgx, norm_zero, sq, mul_zero] at h2
  nlinarith [hpl.pos, hpl.le_apply x]

private theorem grad_eq_zero_of_hasFDerivAt_isMinOn [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x : E}
    (hdx : HasFDerivAt f (innerSL ℝ (g x)) x) (hmin : IsMinOn f univ x) : g x = 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • g x)
  have hloc : IsLocalMin φ 0 :=
    Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (x + t • g x))
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • g x) (g x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g x)).const_add x
  have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • g x) := by
    simpa only [zero_smul, add_zero] using hdx
  have hdφ : HasDerivAt φ (‖g x‖ ^ 2) 0 := by
    simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hloc.hasDerivAt_eq_zero hdφ))

/-- Under Fréchet differentiability and `IsPolyakLojasiewicz μ fStar f g`, membership in
`plMinimizerSet f fStar` is equivalent to global optimality on `Set.univ`. -/
theorem mem_plMinimizerSet_iff_isMinOn [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ fStar : ℝ} {f : E → ℝ} {g : E → E} (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) {x : E} :
    x ∈ plMinimizerSet f fStar ↔ IsMinOn f univ x :=
  ⟨isMinOn_univ_of_mem_plMinimizerSet hpl, fun hmin ↦
    mem_plMinimizerSet_of_grad_eq_zero hpl (grad_eq_zero_of_hasFDerivAt_isMinOn (hd x) hmin)⟩

/-- Under Fréchet differentiability and `IsPolyakLojasiewicz μ fStar f g`, membership in
`plMinimizerSet f fStar` is equivalent to stationarity `g x = 0`. -/
theorem mem_plMinimizerSet_iff_grad_eq_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ fStar : ℝ} {f : E → ℝ} {g : E → E} (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) {x : E} :
    x ∈ plMinimizerSet f fStar ↔ g x = 0 :=
  ⟨fun hx ↦ grad_eq_zero_of_hasFDerivAt_isMinOn (hd x)
    (isMinOn_univ_of_mem_plMinimizerSet hpl hx), mem_plMinimizerSet_of_grad_eq_zero hpl⟩

/-- Under Fréchet differentiability and `IsPolyakLojasiewicz μ fStar f g`, global optimality on
`Set.univ` is equivalent to stationarity `g x = 0`. -/
private theorem isMinOn_univ_iff_grad_eq_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ fStar : ℝ} {f : E → ℝ} {g : E → E} (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) {x : E} : IsMinOn f univ x ↔ g x = 0 :=
  (mem_plMinimizerSet_iff_isMinOn hd hpl).symm.trans (mem_plMinimizerSet_iff_grad_eq_zero hd hpl)

end OptimalSet

section QuadraticGrowthAndErrorBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_mem_plMinimizerSet_mul_dist_le [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (x₀ : E) {σ : ℝ} (hσ : 0 < σ)
    (hσ_lt : σ < Real.sqrt (μ / 2)) :
    ∃ y ∈ plMinimizerSet f fStar, σ * dist x₀ y ≤ Real.sqrt (f x₀ - fStar) := by
  rcases (hpl.le_apply x₀).eq_or_lt with h0 | hlt
  · exact ⟨x₀, mem_plMinimizerSet_iff.mpr h0.symm, by simp [← h0]⟩
  · let h : E → ℝ := fun x ↦ Real.sqrt (f x - fStar)
    have hcont_f : Continuous f := Differentiable.continuous fun x ↦ (hd x).differentiableAt
    have hlsc : LowerSemicontinuous h :=
      (Real.continuous_sqrt.comp (hcont_f.sub continuous_const)).lowerSemicontinuous
    have hbdd : BddBelow (range h) := ⟨0, by rintro _ ⟨x, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hε : 0 < h x₀ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hiInf : 0 ≤ ⨅ z, h z := Real.iInf_nonneg fun z ↦ Real.sqrt_nonneg _
    obtain ⟨y, hle, -, hstrict⟩ :=
      TauCeti.ekeland_two_param hlsc hbdd hε (div_pos hε hσ) (by linarith)
    rw [div_div_cancel₀ hε.ne'] at hle hstrict
    have hy_mem : y ∈ plMinimizerSet f fStar := by
      rw [mem_plMinimizerSet_iff]
      by_contra hne
      have hy_pos : 0 < f y - fStar :=
        lt_of_le_of_ne (hpl.sub_nonneg y) (sub_ne_zero.mpr hne).symm
      have hhy_pos : 0 < 2 * h y := mul_pos two_pos (Real.sqrt_pos.mpr hy_pos)
      have hd_h : HasFDerivAt h ((1 / (2 * h y)) • innerSL ℝ (g y)) y :=
        (Real.hasDerivAt_sqrt hy_pos.ne').comp_hasFDerivAt y ((hd y).sub_const fStar)
      have hnorm_le : ‖fderiv ℝ h y‖ ≤ σ :=
        TauCeti.norm_fderiv_le_of_forall_ne_le_add_mul_dist hd_h.differentiableAt hσ.le
          fun z hzy ↦ (hstrict z hzy).le
      have hnorm_eq : ‖fderiv ℝ h y‖ = ‖g y‖ / (2 * h y) := by
        rw [hd_h.fderiv, norm_smul, innerSL_apply_norm,
          Real.norm_of_nonneg (one_div_nonneg.mpr hhy_pos.le), one_div_mul_eq_div]
      have hgy_lt : ‖g y‖ < Real.sqrt (μ / 2) * (2 * h y) :=
        lt_of_le_of_lt ((div_le_iff₀ hhy_pos).mp (hnorm_eq ▸ hnorm_le))
          (mul_lt_mul_of_pos_right hσ_lt hhy_pos)
      have hrhs_pos : 0 < Real.sqrt (μ / 2) * (2 * h y) :=
        mul_pos (Real.sqrt_pos.mpr (half_pos hpl.pos)) hhy_pos
      have hsq_lt : ‖g y‖ ^ 2 < (Real.sqrt (μ / 2) * (2 * h y)) ^ 2 := by
        rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos hrhs_pos]; exact hgy_lt
      have hrhs : (Real.sqrt (μ / 2) * (2 * h y)) ^ 2 = 2 * μ * (f y - fStar) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (half_pos hpl.pos).le, Real.sq_sqrt hy_pos.le]; ring
      linarith [hpl.two_mul_sub_le_norm_sq y]
    have hy0 : h y = 0 := by simp [h, mem_plMinimizerSet_iff.mp hy_mem]
    exact ⟨y, hy_mem, by rw [dist_comm]; linarith⟩

/-- On a real Hilbert space, every everywhere Fréchet differentiable function satisfying
`IsPolyakLojasiewicz μ fStar f g` attains `fStar`. -/
theorem nonempty_plMinimizerSet [CompleteSpace E] {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) : (plMinimizerSet f fStar).Nonempty := by
  have hr : 0 < Real.sqrt (μ / 2) := Real.sqrt_pos.mpr (half_pos hpl.pos)
  obtain ⟨y, hy, -⟩ :=
    exists_mem_plMinimizerSet_mul_dist_le hd hpl 0 (half_pos hr) (half_lt_self hr)
  exact ⟨y, hy⟩

/-- On a real Hilbert space, if `f` has Riesz gradient `g` and satisfies
`IsPolyakLojasiewicz μ fStar f g`, then `⨅ x, f x = fStar`. -/
theorem iInf_eq_of_isPolyakLojasiewicz [CompleteSpace E] {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) : (⨅ x : E, f x) = fStar := by
  obtain ⟨xStar, hxStar⟩ := nonempty_plMinimizerSet hd hpl
  have hbdd : BddBelow (range f) := ⟨fStar, by rintro _ ⟨x, rfl⟩; exact hpl.le_apply x⟩
  exact le_antisymm ((ciInf_le hbdd xStar).trans_eq (mem_plMinimizerSet_iff.mp hxStar))
    (le_ciInf fun x ↦ hpl.le_apply x)

/-- **Smoothness-free Polyak–Łojasiewicz quadratic growth.** On any real Hilbert space, if `f` has
Riesz gradient `g` and satisfies `IsPolyakLojasiewicz μ fStar f g`, then
`μ / 2 * Metric.infDist x (plMinimizerSet f fStar) ^ 2 ≤ f x - fStar` for all `x : E`. -/
theorem infDist_plMinimizerSet_sq_le [CompleteSpace E] {μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (x : E) :
    μ / 2 * Metric.infDist x (plMinimizerSet f fStar) ^ 2 ≤ f x - fStar := by
  let d := Metric.infDist x (plMinimizerSet f fStar)
  let r := Real.sqrt (μ / 2)
  let a := Real.sqrt (f x - fStar)
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (half_pos hpl.pos)
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hsqrt_le : r * d ≤ a := by
    rcases hd_nonneg.eq_or_lt with hd0 | hd_pos
    · rw [← hd0, mul_zero]; exact ha_nonneg
    · by_contra hlt
      push Not at hlt
      have hdiv_lt : a / d < r := (div_lt_iff₀ hd_pos).mpr (by linarith)
      have hdiv_nonneg : 0 ≤ a / d := div_nonneg ha_nonneg hd_pos.le
      let σ := (a / d + r) / 2
      obtain ⟨y, hy, hy_dist⟩ := exists_mem_plMinimizerSet_mul_dist_le hd hpl x
        (by positivity : 0 < σ) (by dsimp [σ]; linarith)
      have hmul_le : σ * d ≤ a :=
        (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) (by positivity)).trans hy_dist
      have hσd : σ * d = (a + r * d) / 2 := by dsimp [σ]; field_simp [hd_pos.ne']
      linarith
  have hsq : (r * d) ^ 2 ≤ a ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg hr_pos.le hd_nonneg), abs_of_nonneg ha_nonneg]
    exact hsqrt_le
  rw [← Real.sq_sqrt (half_pos hpl.pos).le, ← mul_pow, ← Real.sq_sqrt (hpl.sub_nonneg x)]
  exact hsq

/-- **Smoothness-free Polyak–Łojasiewicz error bound.** On any real Hilbert space, if `f` has
Riesz gradient `g` and satisfies `IsPolyakLojasiewicz μ fStar f g`, then
`μ * Metric.infDist x (plMinimizerSet f fStar) ≤ ‖g x‖` for all `x : E`. -/
theorem mul_infDist_plMinimizerSet_le_norm_grad [CompleteSpace E] {μ fStar : ℝ} {f : E → ℝ}
    {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (x : E) :
    μ * Metric.infDist x (plMinimizerSet f fStar) ≤ ‖g x‖ := by
  have hsq : (μ * Metric.infDist x (plMinimizerSet f fStar)) ^ 2 ≤ ‖g x‖ ^ 2 := by
    nlinarith [hpl.pos, infDist_plMinimizerSet_sq_le hd hpl x, hpl.two_mul_sub_le_norm_sq x]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (g x))).2

/-- When `plMinimizerSet f fStar` is convex on a real Hilbert space, the distance from `x` to its
Euclidean projection `convexProj (plMinimizerSet f fStar) x` equals `Metric.infDist`. -/
theorem norm_sub_convexProj_plMinimizerSet_eq_infDist [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hconv : Convex ℝ (plMinimizerSet f fStar)) (x : E) :
    ‖x - convexProj (plMinimizerSet f fStar) x‖ = Metric.infDist x (plMinimizerSet f fStar) := by
  let S := plMinimizerSet f fStar
  have hne : S.Nonempty := nonempty_plMinimizerSet hd hpl
  have hcl : IsClosed S := isClosed_plMinimizerSet_of_hasFDerivAt hd fStar
  refine le_antisymm ((Metric.le_infDist hne).mpr fun z hz ↦ ?_) ?_
  · have hpyth := norm_convexProj_sub_sq_add_norm_sq_le hne hcl hconv x hz
    have hsq : ‖x - convexProj S x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      rw [norm_sub_rev x (convexProj S x)]; nlinarith [sq_nonneg ‖convexProj S x - z‖]
    exact dist_eq_norm x z ▸ (abs_le_of_sq_le_sq' hsq (norm_nonneg (x - z))).2
  · simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (convexProj_mem hne hcl hconv x)

/-- When `plMinimizerSet f fStar` is convex on a real Hilbert space, `convexProj` realizes an
optimal solution satisfying the `μ / 2`-quadratic growth bound. -/
theorem norm_sub_convexProj_plMinimizerSet_sq_le [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hconv : Convex ℝ (plMinimizerSet f fStar)) (x : E) :
    convexProj (plMinimizerSet f fStar) x ∈ plMinimizerSet f fStar ∧
      μ / 2 * ‖x - convexProj (plMinimizerSet f fStar) x‖ ^ 2 ≤ f x - fStar :=
  ⟨convexProj_mem (nonempty_plMinimizerSet hd hpl)
    (isClosed_plMinimizerSet_of_hasFDerivAt hd fStar) hconv x,
    (norm_sub_convexProj_plMinimizerSet_eq_infDist hd hpl hconv x).symm ▸
      infDist_plMinimizerSet_sq_le hd hpl x⟩

/-- On a real Hilbert space, if `f` has Riesz gradient `g`, satisfies
`IsPolyakLojasiewicz μ fStar f g`, and has convex optimal set, then `HasQuadraticGrowthOn f univ μ`
holds. -/
theorem hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_convex [CompleteSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hconv : Convex ℝ (plMinimizerSet f fStar)) : HasQuadraticGrowthOn f univ μ := by
  rw [hasQuadraticGrowthOn_iff]
  refine ⟨hpl.pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
  obtain ⟨hmem, hqg⟩ := norm_sub_convexProj_plMinimizerSet_sq_le hd hpl hconv x
  refine ⟨convexProj (plMinimizerSet f fStar) x, mem_univ _,
    fun y _ ↦ (mem_plMinimizerSet_iff.mp hmem).trans_le (hpl.le_apply y), ?_⟩
  rwa [mem_plMinimizerSet_iff.mp hmem]

/-- On a proper real Hilbert space, every function with Riesz gradient `g` satisfying
`IsPolyakLojasiewicz μ fStar f g` satisfies `HasQuadraticGrowthOn f univ μ` without assuming
convexity of the optimal set. -/
theorem hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_proper [ProperSpace E] {μ fStar : ℝ}
    {f : E → ℝ} {g : E → E} (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) : HasQuadraticGrowthOn f univ μ := by
  rw [hasQuadraticGrowthOn_iff]
  let S := plMinimizerSet f fStar
  have hne : S.Nonempty := nonempty_plMinimizerSet hd hpl
  have hcl : IsClosed S := isClosed_plMinimizerSet_of_hasFDerivAt hd fStar
  refine ⟨hpl.pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
  obtain ⟨xBar, hxBar_cl, hdist⟩ := Metric.exists_mem_closure_infDist_eq_dist hne x
  have hxBar_mem : xBar ∈ S := by rwa [hcl.closure_eq] at hxBar_cl
  have hxBar : f xBar = fStar := mem_plMinimizerSet_iff.mp hxBar_mem
  refine ⟨xBar, mem_univ _, fun y _ ↦ hxBar.trans_le (hpl.le_apply y), ?_⟩
  rw [hxBar, ← dist_eq_norm, ← hdist]
  exact infDist_plMinimizerSet_sq_le hd hpl x

end QuadraticGrowthAndErrorBound

section SmoothnessAndTrivialization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Self-bounding gradient inequality `‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for any `L`-smooth
function bounded below by `fStar` on a real inner-product space. -/
theorem norm_grad_sq_le_two_mul_sub_of_hasLipschitzGrad {L fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hlb : ∀ y : E, fStar ≤ f y) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  rcases hs.nonneg.eq_or_lt with hL0 | hLpos
  · have hg0 : ‖g x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖g x‖ ^ 2 := sq_pos_of_ne_zero hne
      let t := (f x - fStar) / ‖g x‖ ^ 2 + 1
      have hdesc := hs.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
      rw [sub_sub_cancel_left, ← hL0, zero_div, zero_mul, add_zero, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq] at hdesc
      have hmul : t * ‖g x‖ ^ 2 = f x - fStar + ‖g x‖ ^ 2 := by dsimp [t]; field_simp [hpos.ne']
      linarith [hlb (x - t • g x)]
    simp [hg0, ← hL0]
  · have hdesc := hs.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • g x)
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hdesc
    have halg : -(L⁻¹ * ‖g x‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖g x‖ ^ 2) = -(‖g x‖ ^ 2 / (2 * L)) := by
      field_simp [hLpos.ne']; ring
    have hdiv : ‖g x‖ ^ 2 / (2 * L) ≤ f x - fStar := by linarith [hlb (x - L⁻¹ • g x)]
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * L)).mp hdiv]

/-- For any nonconstant (`∃ x, f x ≠ fStar`) `L`-smooth function satisfying
`IsPolyakLojasiewicz μ fStar f g` on a real inner-product space, `μ ≤ L`. -/
theorem le_of_hasLipschitzGrad_isPolyakLojasiewicz {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hs : TauCeti.HasLipschitzGrad L f g) (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g)
    (hne : ∃ x : E, f x ≠ fStar) : μ ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hsub_pos : 0 < f x - fStar := lt_of_le_of_ne (hpl.sub_nonneg x) (sub_ne_zero.mpr hx).symm
  nlinarith [hpl.two_mul_sub_le_norm_sq x,
    norm_grad_sq_le_two_mul_sub_of_hasLipschitzGrad hs hpl.le_apply x]

/-- **Global bounded-gradient trivialization under `L`-smoothness and Polyak–Łojasiewicz.**
If `f : E → ℝ` has `L`-Lipschitz gradient `g`, satisfies `IsPolyakLojasiewicz μ fStar f g`, and has
uniformly bounded gradient `∀ x, ‖g x‖ ≤ M`, then `f x = fStar` and `g x = 0` for all `x : E`. -/
theorem eq_const_of_hasLipschitzGrad_isPolyakLojasiewicz_norm_grad_le {L μ fStar M : ℝ}
    {f : E → ℝ} {g : E → E} (hs : TauCeti.HasLipschitzGrad L f g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hbdd : ∀ x : E, ‖g x‖ ≤ M) (x₀ : E) :
    f x₀ = fStar ∧ g x₀ = 0 := by
  have hfx₀ : f x₀ = fStar := by
    by_contra hne
    have hμ : 0 < μ := hpl.pos
    have hsub_pos : 0 < f x₀ - fStar :=
      lt_of_le_of_ne (hpl.sub_nonneg x₀) (sub_ne_zero.mpr hne).symm
    have hLpos : 0 < L := lt_of_lt_of_le hμ
      (le_of_hasLipschitzGrad_isPolyakLojasiewicz hs hpl ⟨x₀, hne⟩)
    let step : E → E := fun z ↦ z + L⁻¹ • g z
    have hstep_ge : ∀ z : E, (1 + μ / L) * (f z - fStar) ≤ f (step z) - fStar := by
      intro z
      have h1 := (abs_le.mp (hs.abs_sub_sub_inner_le z (step z))).1
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at h1
      have h2 : L⁻¹ * ‖g z‖ ^ 2 - L / 2 * (L⁻¹ ^ 2 * ‖g z‖ ^ 2) = ‖g z‖ ^ 2 / (2 * L) := by
        field_simp [hLpos.ne']; ring
      have hdiv : (2 * μ * (f z - fStar)) / (2 * L) ≤ ‖g z‖ ^ 2 / (2 * L) :=
        div_le_div_of_nonneg_right (hpl.two_mul_sub_le_norm_sq z) (by positivity)
      have hlhs : (2 * μ * (f z - fStar)) / (2 * L) = (μ / L) * (f z - fStar) := by
        field_simp [hLpos.ne']
      linarith
    have hiter : ∀ k : ℕ, (1 + μ / L) ^ k * (f x₀ - fStar) ≤ f (step^[k] x₀) - fStar := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hstep_ge (step^[k] x₀))
    have hM_nonneg : 0 ≤ M := (norm_nonneg (g x₀)).trans (hbdd x₀)
    have hcap : ∀ k : ℕ, 2 * μ * ((1 + μ / L) ^ k * (f x₀ - fStar)) ≤ M ^ 2 := fun k ↦ by
      have hk1 := mul_le_mul_of_nonneg_left (hiter k) (by positivity : 0 ≤ 2 * μ)
      have hk3 : ‖g (step^[k] x₀)‖ ^ 2 ≤ M ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nonneg]
        exact hbdd (step^[k] x₀)
      exact (hk1.trans (hpl.two_mul_sub_le_norm_sq (step^[k] x₀))).trans hk3
    have hrate_pos : 0 < 2 * μ * (f x₀ - fStar) * (μ / L) := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt (M ^ 2 / (2 * μ * (f x₀ - fStar) * (μ / L)))
    have hk_gt : M ^ 2 < (k : ℝ) * (2 * μ * (f x₀ - fStar) * (μ / L)) :=
      (div_lt_iff₀ hrate_pos).mp hk
    have hμL_nonneg : 0 ≤ μ / L := by positivity
    have hbern : 1 + (k : ℝ) * (μ / L) ≤ (1 + μ / L) ^ k :=
      one_add_mul_le_pow (by linarith : -2 ≤ μ / L) k
    have hlow : 2 * μ * ((1 + (k : ℝ) * (μ / L)) * (f x₀ - fStar)) ≤
        2 * μ * ((1 + μ / L) ^ k * (f x₀ - fStar)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbern hsub_pos.le) (by positivity)
    have hexp : 2 * μ * ((1 + (k : ℝ) * (μ / L)) * (f x₀ - fStar)) =
        2 * μ * (f x₀ - fStar) + (k : ℝ) * (2 * μ * (f x₀ - fStar) * (μ / L)) := by ring
    have hbase_pos : 0 < 2 * μ * (f x₀ - fStar) := by positivity
    linarith [hcap k]
  have hg_sq := norm_grad_sq_le_two_mul_sub_of_hasLipschitzGrad hs hpl.le_apply x₀
  rw [hfx₀, sub_self, mul_zero] at hg_sq
  exact ⟨hfx₀, norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hg_sq (sq_nonneg _)))⟩

end SmoothnessAndTrivialization

section SharpnessAndWitnesses

/-- The scaled isotropic quadratic `x ↦ (μ / 2) * ‖x‖ ^ 2` (`0 ≤ μ`) has `μ`-Lipschitz gradient
`x ↦ μ • x`. -/
theorem hasLipschitzGrad_mul_div_two_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} (hμ : 0 ≤ μ) :
    TauCeti.HasLipschitzGrad μ (fun x : E ↦ μ / 2 * ‖x‖ ^ 2) (fun x : E ↦ μ • x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hμ, fun x ↦ ?_, fun x y ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ]⟩
  have hscale := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_mul μ
  have hfn : (fun z : E ↦ μ * (‖z‖ ^ 2 / 2)) = (fun z : E ↦ μ / 2 * ‖z‖ ^ 2) := by ext z; ring
  have hlin : μ • innerSL ℝ (id x) = innerSL ℝ (μ • x) := by ext v; simp
  rwa [hfn, hlin] at hscale

/-- For `0 < μ`, `x ↦ (μ / 2) * ‖x‖ ^ 2` satisfies `IsPolyakLojasiewicz μ 0` with gradient
`x ↦ μ • x`. -/
theorem isPolyakLojasiewicz_mul_div_two_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} (hμ : 0 < μ) :
    TauCeti.IsPolyakLojasiewicz μ 0 (fun x : E ↦ μ / 2 * ‖x‖ ^ 2) (fun x : E ↦ μ • x) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hμ, fun x ↦ ⟨by positivity, ?_⟩⟩
  rw [norm_smul, Real.norm_of_nonneg hμ.le]; linarith

/-- For `0 < μ`, the optimal set of `x ↦ (μ / 2) * ‖x‖ ^ 2` at value `0` is `{0}`. -/
theorem plMinimizerSet_mul_div_two_norm_sq {E : Type*} [NormedAddCommGroup E] {μ : ℝ}
    (hμ : 0 < μ) : plMinimizerSet (fun x : E ↦ μ / 2 * ‖x‖ ^ 2) 0 = {0} := by
  ext x
  rw [mem_plMinimizerSet_iff, mem_singleton_iff, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (half_pos hμ).ne', Or.inr⟩

/-- Equality in the `μ / 2`-quadratic growth bound holds at every `x : E` for
`x ↦ (μ / 2) * ‖x‖ ^ 2` (`0 < μ`). -/
theorem infDist_plMinimizerSet_mul_div_two_norm_sq_eq {E : Type*} [NormedAddCommGroup E] {μ : ℝ}
    (hμ : 0 < μ) (x : E) :
    μ / 2 * Metric.infDist x (plMinimizerSet (fun z : E ↦ μ / 2 * ‖z‖ ^ 2) 0) ^ 2 =
      μ / 2 * ‖x‖ ^ 2 - 0 := by
  rw [plMinimizerSet_mul_div_two_norm_sq hμ, Metric.infDist_singleton, dist_zero_right, sub_zero]

/-- **Sharpness of the `μ / 2` quadratic growth constant.** On any nontrivial normed group `E`, no
constant `c > μ / 2` satisfies the quadratic growth bound for `x ↦ (μ / 2) * ‖x‖ ^ 2`. -/
theorem not_forall_infDist_plMinimizerSet_sq_le_of_gt {E : Type*} [NormedAddCommGroup E]
    [Nontrivial E] {μ c : ℝ} (hμ : 0 < μ) (hc : μ / 2 < c) :
    ¬ ∀ x : E, c * Metric.infDist x (plMinimizerSet (fun z : E ↦ μ / 2 * ‖z‖ ^ 2) 0) ^ 2 ≤
      μ / 2 * ‖x‖ ^ 2 - 0 := by
  intro hall
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hx_le := hall x
  rw [plMinimizerSet_mul_div_two_norm_sq hμ, Metric.infDist_singleton, dist_zero_right,
    sub_zero] at hx_le
  nlinarith

/-- Multi-dimensional smooth nonconvex Polyak–Łojasiewicz objective
`x ↦ (x 0) ^ 2 + 3 * sin (x 0) ^ 2` on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
def plNonconvexCoord {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.plNonconvexWitness (x 0)

/-- Unapplied defining formula for `Optimization.plNonconvexCoord`. -/
theorem plNonconvexCoord_def {d : ℕ} [NeZero d] :
    plNonconvexCoord (d := d) = fun x ↦ TauCeti.plNonconvexWitness (x 0) := by rfl

/-- Evaluation formula for `Optimization.plNonconvexCoord`. -/
@[simp, grind =] theorem plNonconvexCoord_apply {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    plNonconvexCoord x = TauCeti.plNonconvexWitness (x 0) := by rfl

/-- Riesz gradient `(2 * x 0 + 3 * sin (2 * x 0)) • e₀` of `Optimization.plNonconvexCoord`. -/
def plNonconvexCoordGrad {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * x 0 + 3 * Real.sin (2 * x 0)) • EuclideanSpace.single (0 : Fin d) 1

/-- Unapplied defining formula for `Optimization.plNonconvexCoordGrad`. -/
theorem plNonconvexCoordGrad_def {d : ℕ} [NeZero d] :
    plNonconvexCoordGrad (d := d) =
      fun x ↦ (2 * x 0 + 3 * Real.sin (2 * x 0)) • EuclideanSpace.single (0 : Fin d) 1 := by rfl

/-- Evaluation formula for `Optimization.plNonconvexCoordGrad`. -/
@[simp, grind =]
theorem plNonconvexCoordGrad_apply {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    plNonconvexCoordGrad x =
      (2 * x 0 + 3 * Real.sin (2 * x 0)) • EuclideanSpace.single (0 : Fin d) 1 := by rfl

/-- `plNonconvexCoord` is not convex on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem not_convexOn_plNonconvexCoord {d : ℕ} [NeZero d] :
    ¬ ConvexOn ℝ univ (plNonconvexCoord (d := d)) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) 1
  let ι : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.toSpanSingleton ℝ _ e₀
  have hfn : plNonconvexCoord ∘ ι = TauCeti.plNonconvexWitness := by
    ext t; simp [ι, e₀, LinearMap.toSpanSingleton_apply]
  exact TauCeti.not_convexOn_plNonconvexWitness
    (by simpa only [preimage_univ, hfn] using hconv.comp_linearMap ι)

/-- `plNonconvexCoord` has globally `8`-Lipschitz gradient `plNonconvexCoordGrad`. -/
theorem hasLipschitzGrad_plNonconvexCoord {d : ℕ} [NeZero d] :
    TauCeti.HasLipschitzGrad 8 (plNonconvexCoord (d := d)) plNonconvexCoordGrad := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hproj_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ z 0) = ⇑(innerSL ℝ e₀) := by
      ext z; rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z 0) (innerSL ℝ e₀) x :=
      hproj_eq ▸ (innerSL ℝ e₀).hasFDerivAt
    have hcomp := (TauCeti.hasDerivAt_plNonconvexWitness (x 0)).comp_hasFDerivAt x hproj
    have hlin : (2 * x 0 + 3 * Real.sin (2 * x 0)) • innerSL ℝ e₀ =
        innerSL ℝ (plNonconvexCoordGrad x) := by ext v; simp [plNonconvexCoordGrad_apply, e₀]
    simpa only [Function.comp_def, ← plNonconvexCoord_apply, hlin] using hcomp
  · rw [plNonconvexCoordGrad_apply, plNonconvexCoordGrad_apply, ← sub_smul, norm_smul,
      he₀_norm, mul_one, Real.norm_eq_abs]
    have hsin : |Real.sin (2 * x 0) - Real.sin (2 * y 0)| ≤ 2 * |x 0 - y 0| := by
      have h1 := Real.abs_sin_sub_sin_le (2 * x 0) (2 * y 0)
      have h2 : |2 * x 0 - 2 * y 0| = 2 * |x 0 - y 0| := by
        rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rwa [h2] at h1
    have htri : |(2 * x 0 + 3 * Real.sin (2 * x 0)) - (2 * y 0 + 3 * Real.sin (2 * y 0))| ≤
        8 * |x 0 - y 0| := by
      have hsplit : (2 * x 0 + 3 * Real.sin (2 * x 0)) - (2 * y 0 + 3 * Real.sin (2 * y 0)) =
          2 * (x 0 - y 0) + 3 * (Real.sin (2 * x 0) - Real.sin (2 * y 0)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin d)
    exact htri.trans (mul_le_mul_of_nonneg_left hcoord (by norm_num))

/-- `plNonconvexCoord` satisfies `IsPolyakLojasiewicz (1 / 32) 0` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isPolyakLojasiewicz_plNonconvexCoord {d : ℕ} [NeZero d] :
    TauCeti.IsPolyakLojasiewicz (1 / 32) 0 (plNonconvexCoord (d := d)) plNonconvexCoordGrad := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  have h1d := TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  refine ⟨by norm_num, fun x ↦
    ⟨by simpa only [plNonconvexCoord_apply] using h1d.le_apply (x 0), ?_⟩⟩
  have hnorm : ‖plNonconvexCoordGrad x‖ ^ 2 = (2 * x 0 + 3 * Real.sin (2 * x 0)) ^ 2 := by
    rw [plNonconvexCoordGrad_apply, norm_smul, Real.norm_eq_abs]
    have he : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by simp
    rw [he, mul_one, sq_abs]
  rw [plNonconvexCoord_apply, hnorm]
  simpa only [Real.norm_eq_abs, sq_abs] using h1d.two_mul_sub_le_norm_sq (x 0)

/-- The optimal set `plMinimizerSet plNonconvexCoord 0` is `{x | x 0 = 0}`. -/
theorem plMinimizerSet_plNonconvexCoord {d : ℕ} [NeZero d] :
    plMinimizerSet (plNonconvexCoord (d := d)) 0 =
      {x : EuclideanSpace ℝ (Fin d) | x 0 = 0} := by
  ext x
  rw [mem_plMinimizerSet_iff, mem_ofPred, plNonconvexCoord_apply, TauCeti.plNonconvexWitness_def]
  refine ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (Real.sin (x 0))])
    (sq_nonneg _)), fun hx0 ↦ by simp [hx0]⟩

/-- The optimal set `plMinimizerSet plNonconvexCoord 0` is convex despite `plNonconvexCoord`
being nonconvex. -/
theorem convex_plMinimizerSet_plNonconvexCoord {d : ℕ} [NeZero d] :
    Convex ℝ (plMinimizerSet (plNonconvexCoord (d := d)) 0) := by
  rw [plMinimizerSet_plNonconvexCoord]
  intro x hx y hy a b _ _ _
  simp only [mem_ofPred, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy, mul_zero, mul_zero, add_zero]

/-- `plNonconvexCoord` satisfies `HasQuadraticGrowthOn plNonconvexCoord Set.univ (1 / 32)` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasQuadraticGrowthOn_plNonconvexCoord {d : ℕ} [NeZero d] :
    HasQuadraticGrowthOn (plNonconvexCoord (d := d)) univ (1 / 32) :=
  hasQuadraticGrowthOn_univ_of_isPolyakLojasiewicz_convex
    hasLipschitzGrad_plNonconvexCoord.hasFDerivAt isPolyakLojasiewicz_plNonconvexCoord
    convex_plMinimizerSet_plNonconvexCoord

/-- In dimension `d ≥ 2`, the optimal hyperplane `plMinimizerSet plNonconvexCoord 0` is infinite. -/
theorem infinite_plMinimizerSet_plNonconvexCoord {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (plMinimizerSet (plNonconvexCoord (d := d)) 0).Infinite := by
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁_ne : (0 : Fin d) ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by simp [i₁])
  let φ : ℝ → plMinimizerSet (plNonconvexCoord (d := d)) 0 := fun t ↦
    ⟨t • EuclideanSpace.single i₁ 1, by
      rw [plMinimizerSet_plNonconvexCoord, mem_ofPred]; simp [hi₁_ne]⟩
  have hinj : Function.Injective φ := fun s t hst ↦ by
    have hval := congrArg (fun u : plMinimizerSet (plNonconvexCoord (d := d)) 0 ↦ u.1 i₁) hst
    simpa only [φ, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one] using hval
  exact Set.infinite_coe_iff.mp (Infinite.of_injective φ hinj)

end SharpnessAndWitnesses

end Optimization
