module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Continuous

/-!
# Scarf $K$-Convexity, $(s, S)$ Minimizers, and Bellman Dynamic Programming

Pure 1D real analysis of Scarf $K$-convexity, $(s, S)$ threshold minimizers, finite-horizon
$K$-convex Bellman dynamic programming, and discounted infinite-horizon $(s, S)$ optimality:

- **Scarf $K$-convexity (`Optimization.InventoryControl.IsKConvex`)**: division-free 3-point
  formulation, equivalence to Scarf's secant-slope formulation (`isKConvex_iff_scarf`),
  `0`-convexity as convexity (`isKConvex_zero_iff_convexOn`), and closure under monotonicity,
  addition, nonnegative scaling, translation, limits, and probability integrals.
- **Scarf $(s, S)$ minimizers (`Optimization.InventoryControl.scarfThreshold`,
  `Optimization.InventoryControl.isKConvex_sS_value`)**: global minimizer `S` and threshold
  `s := sInf {x ≤ S | g x ≤ g S + K}` attaining `sInf_{y ≥ x} ((if x < y then K else 0) + g y)`,
  with preservation of $K$-convexity, continuity, lower boundedness, and right-tail coercivity.
- **Finite-horizon Bellman DP (`Optimization.InventoryControl.bellmanStep`,
  `Optimization.InventoryControl.bellmanVal`)**: backward recursion over convex coercive stage
  costs and bounded-support demands, establishing $K$-convexity, continuity, nonnegativity, and
  period-wise $(s_k, S_k)$ optimality for `m ≥ 0` and `m = 0`.
- **Infinite-horizon discounted DP (`Optimization.InventoryControl.discBellmanVal`)**: for
  stationary `m = 0` data with `β ∈ [0, 1)`, monotone pointwise convergence, uniform geometric
  convergence on `(-∞, B]`, continuity, $K$-convexity, exact Bellman equation, and stationary
  $(s, S)$ optimality, illustrated on `K = 1`, `L y = y ^ 2`, `ν = Measure.dirac 1`.

## Main declarations

- `IsKConvex`, `isKConvex_def`, `isKConvex_iff`, `isKConvex_iff_scarf`,
  `isKConvex_zero_iff_convexOn`, `IsKConvex.mono`, `IsKConvex.add`, `IsKConvex.smul_nonneg`,
  `IsKConvex.translate`, `IsKConvex.integral`, `IsKConvex.of_tendsto`.
- `scarfThreshold`, `scarfThreshold_le`, `apply_scarfThreshold`,
  `lt_apply_of_lt_scarfThreshold`, `le_add_of_scarfThreshold_le`, `sS_value_eq_sInf`,
  `sS_value_attained`, `isKConvex_sS_value`, `continuous_sS_value`, `exists_sS_minimizers`.
- `bellmanStep`, `bellmanRem`, `bellmanVal`, `bellmanVal_finite_horizon_sS_optimality`,
  `bellmanVal_isKConvex`, `bellmanVal_continuous`, `bellmanVal_nonneg`,
  `bellmanVal_sS_optimal`, `bellmanVal_zero_isKConvex`, `bellmanVal_zero_sS_optimal`.
- `discBellmanVal`, `bellmanVal_stationary_mono`, `bellmanVal_stationary_le_upperBound`,
  `tendsto_bellmanVal_stationary`, `discBellmanVal_isKConvex`, `discBellmanVal_continuous`,
  `discBellmanVal_bellman_eq`, `discBellmanVal_sS_optimal`.
- `oneStepSqVal`, `bellmanVal_one_sq_dirac`, `isKConvex_one_oneStepSqVal`,
  `not_isKConvex_zero_oneStepSqVal`, `discBellmanVal_witness_sq_dirac`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Optimization.InventoryControl

/-! ### Scarf $K$-convexity -/

section KConvex

/-- A real function `f : ℝ → ℝ` is `K`-convex (Scarf) if `0 ≤ K` and for all `x ≤ y ≤ z`,
`(z - x) * f y ≤ (z - y) * f x + (y - x) * f z + (y - x) * K`. -/
def IsKConvex (K : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ K ∧ ∀ ⦃x y z : ℝ⦄, x ≤ y → y ≤ z →
    (z - x) * f y ≤ (z - y) * f x + (y - x) * f z + (y - x) * K

/-- Definitional unfolding of `IsKConvex`. -/
theorem isKConvex_def (K : ℝ) (f : ℝ → ℝ) :
    IsKConvex K f ↔
      0 ≤ K ∧ ∀ ⦃x y z : ℝ⦄, x ≤ y → y ≤ z →
        (z - x) * f y ≤ (z - y) * f x + (y - x) * f z + (y - x) * K :=
  Iff.rfl

@[simp, grind =]
theorem isKConvex_iff {K : ℝ} {f : ℝ → ℝ} :
    IsKConvex K f ↔
      0 ≤ K ∧ ∀ ⦃x y z : ℝ⦄, x ≤ y → y ≤ z →
        (z - x) * f y ≤ (z - y) * f x + (y - x) * f z + (y - x) * K :=
  Iff.rfl

/-- Nonnegativity of the parameter `K` from `IsKConvex K f`. -/
theorem IsKConvex.nonneg {K : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) : 0 ≤ K :=
  hf.1

/-- Three-point inequality of `IsKConvex K f`. -/
theorem IsKConvex.ineq {K : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - x) * f y ≤ (z - y) * f x + (y - x) * f z + (y - x) * K :=
  hf.2 hxy hyz

/-- Equivalence between `IsKConvex` and Scarf's classical secant-slope inequality
`0 ≤ f (y + a) - f y - a / (y - x) * (f y - f x) + K` for `0 ≤ a` and `x < y`. -/
theorem isKConvex_iff_scarf {K : ℝ} {f : ℝ → ℝ} :
    IsKConvex K f ↔
      0 ≤ K ∧ ∀ ⦃x y a : ℝ⦄, 0 ≤ a → x < y →
        0 ≤ f (y + a) - f y - a / (y - x) * (f y - f x) + K := by
  constructor
  · rintro ⟨hK, hf⟩
    refine ⟨hK, fun x y a ha hxy ↦ ?_⟩
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hdiv : (y - x) * (a / (y - x)) = a := mul_div_cancel₀ a hyx.ne'
    have hmul : 0 ≤ (y - x) * (f (y + a) - f y - a / (y - x) * (f y - f x) + K) := by
      have hineq := sub_nonneg.mpr (hf hxy.le (le_add_of_nonneg_right ha))
      calc 0 ≤ (y - x) * f (y + a) - (y - x) * f y - a * (f y - f x) + (y - x) * K := by
            linarith
        _ = (y - x) * (f (y + a) - f y - a / (y - x) * (f y - f x) + K) := by
            rw [mul_add, mul_sub, mul_sub, ← mul_assoc, hdiv]; ring
    exact nonneg_of_mul_nonneg_right hmul hyx
  · rintro ⟨hK, hf⟩
    refine ⟨hK, fun x y z hxy hyz ↦ ?_⟩
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · ring_nf; exact le_rfl
    · have hyx : 0 < y - x := sub_pos.mpr hxy_lt
      have hmul := mul_nonneg hyx.le (hf (sub_nonneg.mpr hyz) hxy_lt)
      have hdiv : (y - x) * ((z - y) / (y - x)) = z - y := mul_div_cancel₀ (z - y) hyx.ne'
      rw [add_sub_cancel] at hmul
      have hmul' :
          0 ≤ (y - x) * f z - (y - x) * f y - (z - y) * (f y - f x) + (y - x) * K := by
        calc 0 ≤ (y - x) * (f z - f y - (z - y) / (y - x) * (f y - f x) + K) := hmul
          _ = (y - x) * f z - (y - x) * f y - (y - x) * ((z - y) / (y - x)) * (f y - f x) +
              (y - x) * K := by ring
          _ = _ := by rw [hdiv]
      linarith

/-- A function is `0`-convex if and only if it is globally convex on `ℝ`. -/
theorem isKConvex_zero_iff_convexOn {f : ℝ → ℝ} :
    IsKConvex 0 f ↔ ConvexOn ℝ Set.univ f := by
  constructor
  · rintro ⟨_, hf⟩
    refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
    have hineq := hf hxy.le hyz.le
    rw [mul_zero, add_zero] at hineq
    rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
    linarith
  · intro hf
    refine ⟨le_rfl, fun x y z hxy hyz ↦ ?_⟩
    rw [mul_zero, add_zero]
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · ring_nf; exact le_rfl
    · rcases eq_or_lt_of_le hyz with rfl | hyz_lt
      · ring_nf; exact le_rfl
      · exact hf.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ z) hxy_lt hyz_lt

/-- Monotonicity of `IsKConvex` in the parameter `K`. -/
theorem IsKConvex.mono {K₁ K₂ : ℝ} {f : ℝ → ℝ} (hK : K₁ ≤ K₂) (hf : IsKConvex K₁ f) :
    IsKConvex K₂ f := by
  refine ⟨hf.1.trans hK, fun x y z hxy hyz ↦ ?_⟩
  have h0 : 0 ≤ y - x := sub_nonneg.mpr hxy
  exact (hf.2 hxy hyz).trans (by gcongr)

/-- Sum of a `K₁`-convex function and a `K₂`-convex function is `(K₁ + K₂)`-convex. -/
theorem IsKConvex.add {K₁ K₂ : ℝ} {f g : ℝ → ℝ} (hf : IsKConvex K₁ f) (hg : IsKConvex K₂ g) :
    IsKConvex (K₁ + K₂) (f + g) := by
  refine ⟨add_nonneg hf.1 hg.1, fun x y z hxy hyz ↦ ?_⟩
  simp only [Pi.add_apply]; linarith [hf.2 hxy hyz, hg.2 hxy hyz]

/-- Nonnegative scaling of a `K`-convex function yields a `(c * K)`-convex function. -/
theorem IsKConvex.smul_nonneg {K c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hf : IsKConvex K f) :
    IsKConvex (c * K) (fun x ↦ c * f x) :=
  ⟨mul_nonneg hc hf.1, fun x y z hxy hyz ↦ by
    linarith [mul_le_mul_of_nonneg_left (hf.2 hxy hyz) hc]⟩

/-- Constant functions are `K`-convex for any `K ≥ 0`. -/
theorem IsKConvex.const {K : ℝ} (hK : 0 ≤ K) (c : ℝ) : IsKConvex K (fun _ ↦ c) :=
  ⟨hK, fun x y z hxy _ ↦ by linarith [mul_nonneg (sub_nonneg.mpr hxy) hK]⟩

/-- Adding a constant preserves `K`-convexity. -/
theorem IsKConvex.add_const {K : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) (c : ℝ) :
    IsKConvex K (fun x ↦ f x + c) := by
  simpa using hf.add (IsKConvex.const le_rfl c)

/-- Backward translation `x ↦ f (x - w)` preserves `K`-convexity. -/
theorem IsKConvex.translate {K : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) (w : ℝ) :
    IsKConvex K (fun x ↦ f (x - w)) := by
  refine ⟨hf.1, fun x y z hxy hyz ↦ ?_⟩
  have hineq := hf.2 (sub_le_sub_right hxy w) (sub_le_sub_right hyz w)
  linarith

/-- Forward translation `x ↦ f (x + w)` preserves `K`-convexity. -/
theorem IsKConvex.translate_add {K : ℝ} {f : ℝ → ℝ} (hf : IsKConvex K f) (w : ℝ) :
    IsKConvex K (fun x ↦ f (x + w)) := by
  simpa [sub_neg_eq_add] using hf.translate (-w)

/-- Pointwise limits along a nontrivial filter preserve `K`-convexity. -/
theorem IsKConvex.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {K : ℝ}
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} (hF : ∀ i, IsKConvex K (F i))
    (htend : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (g x))) :
    IsKConvex K g := by
  have hK : 0 ≤ K := by
    obtain ⟨_, hi⟩ := (Eventually.of_forall (f := l) fun i ↦ (hF i).1).exists
    exact hi
  refine ⟨hK, fun x y z hxy hyz ↦ ?_⟩
  have hlhs : Tendsto (fun i ↦ (z - x) * F i y) l (𝓝 ((z - x) * g y)) :=
    tendsto_const_nhds.mul (htend y)
  have hrhs : Tendsto (fun i ↦ (z - y) * F i x + (y - x) * F i z + (y - x) * K) l
      (𝓝 ((z - y) * g x + (y - x) * g z + (y - x) * K)) :=
    ((tendsto_const_nhds.mul (htend x)).add (tendsto_const_nhds.mul (htend z))).add
      tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun i ↦ (hF i).2 hxy hyz

/-- Expectation of a `K`-convex function shifted by nonnegative demand against a probability
measure `ν : Measure ℝ≥0` remains `K`-convex whenever all shifted evaluations are integrable. -/
theorem IsKConvex.integral {K : ℝ} {f : ℝ → ℝ} (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hf : IsKConvex K f) (hint : ∀ x : ℝ, Integrable (fun w : ℝ≥0 ↦ f (x - (w : ℝ))) ν) :
    IsKConvex K (fun x ↦ ∫ w : ℝ≥0, f (x - (w : ℝ)) ∂ν) := by
  refine ⟨hf.1, fun x y z hxy hyz ↦ ?_⟩
  have hL : Integrable (fun w : ℝ≥0 ↦ (z - x) * f (y - (w : ℝ))) ν := (hint y).const_mul _
  have hR1 : Integrable (fun w : ℝ≥0 ↦ (z - y) * f (x - (w : ℝ))) ν := (hint x).const_mul _
  have hR2 : Integrable (fun w : ℝ≥0 ↦ (y - x) * f (z - (w : ℝ))) ν := (hint z).const_mul _
  have hint_le := integral_mono hL ((hR1.add hR2).add (integrable_const ((y - x) * K)))
    fun w ↦ (hf.translate (w : ℝ)).2 hxy hyz
  have hadd1 := integral_add hR1 hR2
  have hadd2 := integral_add (hR1.add hR2) (integrable_const ((y - x) * K))
  simp only [Pi.add_apply] at hint_le hadd1 hadd2
  rw [integral_const_mul, hadd2, hadd1, integral_const_mul, integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_le
  exact hint_le

/-- A continuous function shifted by a bounded-support nonnegative random variable is integrable
against any finite measure `ν : Measure ℝ≥0`. -/
theorem integrable_sub_of_continuous {f : ℝ → ℝ} (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (hf : Continuous f) (hν : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    Integrable (fun w : ℝ≥0 ↦ f (x - (w : ℝ))) ν := by
  obtain ⟨M, hM⟩ := hν
  have hcont : Continuous (fun w : ℝ≥0 ↦ f (x - (w : ℝ))) :=
    hf.comp (continuous_const.sub continuous_subtype_val)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x - (M : ℝ)) (b := x)).bddAbove_image
    hf.abs.continuousOn
  refine (integrable_const B).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hM] with w hw
  have hmem : x - (w : ℝ) ∈ Set.Icc (x - (M : ℝ)) x :=
    ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr hw) x, sub_le_self x w.coe_nonneg⟩
  simpa [Real.norm_eq_abs] using hB (Set.mem_image_of_mem (fun t ↦ |f t|) hmem)

/-- Convolution with a bounded-support finite measure on `ℝ≥0` preserves continuity. -/
theorem continuous_integral_sub {f : ℝ → ℝ} (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (hf : Continuous f) (hν : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) :
    Continuous (fun x ↦ ∫ w : ℝ≥0, f (x - (w : ℝ)) ∂ν) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := hν
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x₀ - 1 - (M : ℝ)) (b := x₀ + 1)).bddAbove_image
    hf.abs.continuousOn
  refine continuousAt_of_dominated
    (Eventually.of_forall fun x ↦
      (hf.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable)
    ?_ (integrable_const B) ?_
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards [hM] with w hw
    have hx_bounds := abs_lt.mp (by simpa [Real.dist_eq] using hx)
    have hw_coe : (w : ℝ) ≤ (M : ℝ) := NNReal.coe_le_coe.mpr hw
    have hmem : x - (w : ℝ) ∈ Set.Icc (x₀ - 1 - (M : ℝ)) (x₀ + 1) :=
      ⟨by linarith [hx_bounds.1], by linarith [hx_bounds.2, w.coe_nonneg]⟩
    simpa [Real.norm_eq_abs] using hB (Set.mem_image_of_mem (fun t ↦ |f t|) hmem)
  · exact Eventually.of_forall fun w ↦
      (hf.comp (continuous_id.sub continuous_const)).continuousAt

/-- Convolution with a bounded-support probability measure on `ℝ≥0` preserves radial coercivity. -/
theorem tendsto_integral_sub_cocompact {f : ℝ → ℝ} (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hf : Continuous f) (hν : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M)
    (hlim : Tendsto f (cocompact ℝ) atTop) :
    Tendsto (fun x ↦ ∫ w : ℝ≥0, f (x - (w : ℝ)) ∂ν) (cocompact ℝ) atTop := by
  obtain ⟨M, hM⟩ := hν
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · rw [tendsto_atTop]
    intro A
    obtain ⟨R, hR⟩ := eventually_atBot.mp
      ((hlim.mono_left atBot_le_cocompact).eventually (eventually_ge_atTop A))
    refine eventually_atBot.mpr ⟨R, fun x hx ↦ ?_⟩
    have hle : (∫ _ : ℝ≥0, A ∂ν) ≤ ∫ w : ℝ≥0, f (x - (w : ℝ)) ∂ν :=
      integral_mono (integrable_const A) (integrable_sub_of_continuous ν hf ⟨M, hM⟩ x)
        fun w ↦ hR _ (by linarith [w.coe_nonneg])
    simpa using hle
  · rw [tendsto_atTop]
    intro A
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((hlim.mono_left atTop_le_cocompact).eventually (eventually_ge_atTop A))
    refine eventually_atTop.mpr ⟨R + (M : ℝ), fun x hx ↦ ?_⟩
    have hle : (∫ _ : ℝ≥0, A ∂ν) ≤ ∫ w : ℝ≥0, f (x - (w : ℝ)) ∂ν := by
      refine integral_mono_ae (integrable_const A)
        (integrable_sub_of_continuous ν hf ⟨M, hM⟩ x) ?_
      filter_upwards [hM] with w hw
      exact hR _ (by linarith [NNReal.coe_le_coe.mpr hw])
    simpa using hle

end KConvex

/-! ### Scarf $(s, S)$ minimizers and preservation theorem -/

section ScarfThreshold

/-- Canonical reorder threshold `s := sInf {x ≤ S | g x ≤ g S + K}` associated with setup cost
`K`, expected cost-to-go `g`, and global minimizer `S`. -/
noncomputable def scarfThreshold (K : ℝ) (g : ℝ → ℝ) (S : ℝ) : ℝ :=
  sInf { x : ℝ | x ≤ S ∧ g x ≤ g S + K }

/-- Definitional unfolding of `scarfThreshold`. -/
theorem scarfThreshold_def (K : ℝ) (g : ℝ → ℝ) (S : ℝ) :
    scarfThreshold K g S = sInf { x : ℝ | x ≤ S ∧ g x ≤ g S + K } :=
  rfl

private lemma scarfSet_nonempty {K : ℝ} {g : ℝ → ℝ} {S : ℝ} (hK : 0 ≤ K) :
    ({ x : ℝ | x ≤ S ∧ g x ≤ g S + K } : Set ℝ).Nonempty :=
  ⟨S, le_rfl, le_add_of_nonneg_right hK⟩

private lemma scarfSet_bddBelow {K : ℝ} {g : ℝ → ℝ} (S : ℝ)
    (hgLim : Tendsto g (cocompact ℝ) atTop) :
    BddBelow { x : ℝ | x ≤ S ∧ g x ≤ g S + K } := by
  obtain ⟨R, hR⟩ := eventually_atBot.mp
    ((hgLim.mono_left atBot_le_cocompact).eventually (eventually_ge_atTop (g S + K + 1)))
  exact ⟨R, fun x hx ↦ by_contra fun hlt ↦ by linarith [hR x (le_of_not_ge hlt), hx.2]⟩

private lemma scarfSet_isClosed {K : ℝ} {g : ℝ → ℝ} (S : ℝ) (hgC : Continuous g) :
    IsClosed { x : ℝ | x ≤ S ∧ g x ≤ g S + K } := by
  have heq : { x : ℝ | x ≤ S ∧ g x ≤ g S + K } = Set.Iic S ∩ g ⁻¹' Set.Iic (g S + K) := by
    ext x; simp
  rw [heq]; exact isClosed_Iic.inter (isClosed_Iic.preimage hgC)

/-- The canonical reorder threshold `scarfThreshold K g S` satisfies `s ≤ S`. -/
theorem scarfThreshold_le {K : ℝ} {g : ℝ → ℝ} {S : ℝ} (hK : 0 ≤ K)
    (hgLim : Tendsto g (cocompact ℝ) atTop) :
    scarfThreshold K g S ≤ S :=
  csInf_le (scarfSet_bddBelow S hgLim) ⟨le_rfl, le_add_of_nonneg_right hK⟩

private lemma scarfThreshold_mem {K : ℝ} {g : ℝ → ℝ} (S : ℝ) (hK : 0 ≤ K)
    (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop) :
    scarfThreshold K g S ∈ { x : ℝ | x ≤ S ∧ g x ≤ g S + K } :=
  (scarfSet_isClosed S hgC).csInf_mem (scarfSet_nonempty hK) (scarfSet_bddBelow S hgLim)

/-- Strictly below `s := scarfThreshold K g S`, `g x` strictly exceeds `g S + K`. -/
theorem lt_apply_of_lt_scarfThreshold {K : ℝ} {g : ℝ → ℝ} {S x : ℝ} (hK : 0 ≤ K)
    (hgLim : Tendsto g (cocompact ℝ) atTop) (hx : x < scarfThreshold K g S) :
    g S + K < g x := by
  by_contra hle
  exact hx.not_ge (csInf_le (scarfSet_bddBelow S hgLim)
    ⟨hx.le.trans (scarfThreshold_le hK hgLim), le_of_not_gt hle⟩)

/-- At `s := scarfThreshold K g S`, continuity gives `g s = g S + K`. -/
theorem apply_scarfThreshold {K : ℝ} {g : ℝ → ℝ} {S : ℝ} (hK : 0 ≤ K)
    (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop) :
    g (scarfThreshold K g S) = g S + K := by
  refine le_antisymm (scarfThreshold_mem S hK hgC hgLim).2 ?_
  by_contra hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hgC.continuousAt.eventually (Iio_mem_nhds (lt_of_not_ge hlt)))
  let x := scarfThreshold K g S - δ / 2
  have hx_dist : dist x (scarfThreshold K g S) < δ := by
    simp only [x, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hx_lt_s : x < scarfThreshold K g S := by dsimp [x]; linarith
  linarith [hδ hx_dist, lt_apply_of_lt_scarfThreshold hK hgLim hx_lt_s]

/-- Scarf's key inequality: for `s := scarfThreshold K g S`, `g x ≤ g y + K` whenever
`s ≤ x ≤ y`. -/
theorem le_add_of_scarfThreshold_le {K : ℝ} {g : ℝ → ℝ} {S x y : ℝ}
    (hgK : IsKConvex K g) (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop)
    (hS : IsMinOn g Set.univ S) (hsx : scarfThreshold K g S ≤ x) (hxy : x ≤ y) :
    g x ≤ g y + K := by
  let s := scarfThreshold K g S
  have hs_val : g s = g S + K := apply_scarfThreshold hgK.1 hgC hgLim
  have hSy : g S ≤ g y := hS (Set.mem_univ y)
  rcases le_or_gt x S with hxS | hSx
  · rcases eq_or_lt_of_le hsx with rfl | hsx_lt
    · linarith
    · rcases eq_or_lt_of_le hxS with rfl | hxS_lt
      · linarith [hgK.1]
      · have hmul : (S - s) * g x ≤ (S - s) * (g S + K) := by
          calc (S - s) * g x ≤ (S - x) * g s + (x - s) * g S + (x - s) * K :=
              hgK.2 hsx_lt.le hxS_lt.le
            _ = (S - s) * (g S + K) := by rw [hs_val]; ring
        linarith [le_of_mul_le_mul_left hmul (sub_pos.mpr (hsx_lt.trans hxS_lt))]
  · have hK_le : (x - S) * K ≤ (y - S) * K := mul_le_mul_of_nonneg_right (by linarith) hgK.1
    have hS_le : (y - x) * g S ≤ (y - x) * g y := mul_le_mul_of_nonneg_left hSy (sub_nonneg.mpr hxy)
    have hmul : (y - S) * g x ≤ (y - S) * (g y + K) := by
      calc (y - S) * g x ≤ (y - x) * g S + (x - S) * g y + (x - S) * K := hgK.2 hSx.le hxy
        _ ≤ (y - x) * g y + (x - S) * g y + (y - S) * K := by linarith
        _ = (y - S) * (g y + K) := by ring
    exact le_of_mul_le_mul_left hmul (sub_pos.mpr (hSx.trans_le hxy))

/-- The $(s, S)$ value function `if x < s then K + g S else g x` is the least element of
`{(if x < y then K else 0) + g y | y ≥ x}`. -/
theorem sS_value_isLeast {K : ℝ} {g : ℝ → ℝ} {S : ℝ}
    (hgK : IsKConvex K g) (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop)
    (hS : IsMinOn g Set.univ S) (x : ℝ) :
    IsLeast ((fun y ↦ (if x < y then K else 0) + g y) '' Set.Ici x)
      (if x < scarfThreshold K g S then K + g S else g x) := by
  set s := scarfThreshold K g S
  have hsS : s ≤ S := scarfThreshold_le hgK.1 hgLim
  refine ⟨?_, ?_⟩
  · by_cases hxs : x < s
    · have hxS : x < S := hxs.trans_le hsS
      exact ⟨S, hxS.le, by simp [hxs, hxS]⟩
    · exact ⟨x, le_rfl, by simp [hxs]⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : x ≤ y := hy
    dsimp only
    by_cases hxs : x < s
    · have hxS : g S + K < g x := lt_apply_of_lt_scarfThreshold hgK.1 hgLim hxs
      by_cases hxy : x < y
      · have hyS : g S ≤ g y := hS (Set.mem_univ y)
        split_ifs; linarith
      · have hyx : y = x := le_antisymm (le_of_not_gt hxy) hy'
        subst hyx; split_ifs; linarith
    · have hsx : s ≤ x := le_of_not_gt hxs
      by_cases hxy : x < y
      · have hle := le_add_of_scarfThreshold_le hgK hgC hgLim hS hsx hy'
        split_ifs; linarith
      · have hyx : y = x := le_antisymm (le_of_not_gt hxy) hy'
        subst hyx; split_ifs; linarith

/-- The $(s, S)$ value function equals the constrained infimum
`sInf ((fun y ↦ (if x < y then K else 0) + g y) '' Set.Ici x)`. -/
theorem sS_value_eq_sInf {K : ℝ} {g : ℝ → ℝ} {S : ℝ}
    (hgK : IsKConvex K g) (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop)
    (hS : IsMinOn g Set.univ S) (x : ℝ) :
    (if x < scarfThreshold K g S then K + g S else g x) =
      sInf ((fun y ↦ (if x < y then K else 0) + g y) '' Set.Ici x) :=
  (sS_value_isLeast hgK hgC hgLim hS x).csInf_eq.symm

/-- Attainment of the $(s, S)$ Bellman minimum at `y := if x < s then S else x`. -/
theorem sS_value_attained {K : ℝ} {g : ℝ → ℝ} {S : ℝ}
    (hgK : IsKConvex K g) (hgLim : Tendsto g (cocompact ℝ) atTop) (x : ℝ) :
    let s := scarfThreshold K g S
    let y := if x < s then S else x
    x ≤ y ∧ (if x < y then K else 0) + g y = if x < s then K + g S else g x := by
  intro s y
  have hsS : s ≤ S := scarfThreshold_le hgK.1 hgLim
  by_cases hxs : x < s
  · have hxS : x < S := hxs.trans_le hsS
    simp [y, hxs, hxS, hxS.le]
  · simp [y, hxs]

/-- Scarf's preservation theorem: `fun x ↦ if x < s then K + g S else g x` is `K`-convex. -/
theorem isKConvex_sS_value {K : ℝ} {g : ℝ → ℝ} {S : ℝ}
    (hgK : IsKConvex K g) (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop)
    (hS : IsMinOn g Set.univ S) :
    IsKConvex K (fun x ↦ if x < scarfThreshold K g S then K + g S else g x) := by
  set s := scarfThreshold K g S
  let V : ℝ → ℝ := fun t ↦ if t < s then K + g S else g t
  have hV_lt : ∀ {t}, t < s → V t = K + g S := fun ht ↦ by dsimp [V]; split_ifs; rfl
  have hV_ge : ∀ {t}, s ≤ t → V t = g t := fun ht ↦ by
    dsimp [V]; split_ifs with h
    · exact absurd h ht.not_gt
    · rfl
  have hs_val : g s = g S + K := apply_scarfThreshold hgK.1 hgC hgLim
  refine ⟨hgK.1, fun x y z hxy hyz ↦ ?_⟩
  change (z - x) * V y ≤ (z - y) * V x + (y - x) * V z + (y - x) * K
  rcases lt_or_ge z s with hzs | hsz
  · rw [hV_lt (hyz.trans_lt hzs), hV_lt (hxy.trans_lt (hyz.trans_lt hzs)), hV_lt hzs]
    linarith [mul_nonneg (sub_nonneg.mpr hxy) hgK.1]
  · rcases lt_or_ge y s with hys | hsy
    · rw [hV_lt hys, hV_lt (hxy.trans_lt hys), hV_ge hsz]
      have h0 : 0 ≤ (y - x) * (g z - g S) :=
        mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr (hS (Set.mem_univ z)))
      linarith
    · rcases lt_or_ge x s with hxs | hsx
      · rw [hV_ge hsy, hV_lt hxs, hV_ge hsz]
        have hsyz := hgK.2 hsy hyz
        have hyz_K := le_add_of_scarfThreshold_le hgK hgC hgLim hS hsy hyz
        have hprod := mul_le_mul_of_nonneg_left hyz_K (sub_nonneg.mpr hxs.le)
        rw [hs_val] at hsyz
        linarith
      · rw [hV_ge hsy, hV_ge hsx, hV_ge hsz]
        exact hgK.2 hxy hyz

/-- Continuity of the $(s, S)$ value function `fun x ↦ if x < s then K + g S else g x`. -/
theorem continuous_sS_value {K : ℝ} {g : ℝ → ℝ} {S : ℝ}
    (hgK : IsKConvex K g) (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop) :
    Continuous (fun x ↦ if x < scarfThreshold K g S then K + g S else g x) := by
  let s := scarfThreshold K g S
  have hs_val : g s = g S + K := apply_scarfThreshold hgK.1 hgC hgLim
  have heq : (fun x ↦ if x < s then K + g S else g x) =
      (fun x ↦ if x ≤ s then K + g S else g x) := by
    ext x
    rcases lt_trichotomy x s with hlt | rfl | hgt
    · simp [hlt, hlt.le]
    · simp [hs_val, add_comm]
    · simp [hgt.not_gt, hgt.not_ge]
  rw [heq]
  exact Continuous.if_le continuous_const hgC continuous_id continuous_const fun _ h ↦ by
    simp [h, hs_val, add_comm]

/-- Global lower bound of the $(s, S)$ value function by `g S`. -/
theorem le_sS_value {K : ℝ} {g : ℝ → ℝ} {S : ℝ} (hK : 0 ≤ K)
    (hS : IsMinOn g Set.univ S) (x : ℝ) :
    g S ≤ if x < scarfThreshold K g S then K + g S else g x := by
  split_ifs
  · linarith
  · exact hS (Set.mem_univ x)

/-- Right-tail coercivity of the $(s, S)$ value function as `x → +∞`. -/
theorem tendsto_sS_value_atTop {K : ℝ} {g : ℝ → ℝ} {S : ℝ}
    (hgLim : Tendsto g (cocompact ℝ) atTop) :
    Tendsto (fun x ↦ if x < scarfThreshold K g S then K + g S else g x) atTop atTop := by
  refine (hgLim.mono_left atTop_le_cocompact).congr' ?_
  filter_upwards [eventually_ge_atTop (scarfThreshold K g S)] with x hx
  simp [hx.not_gt]

/-- Existence of Scarf $(s, S)$ minimizers and full optimality and $K$-convexity preservation
for any continuous, radially coercive, $K$-convex function `g : ℝ → ℝ`. -/
theorem exists_sS_minimizers {K : ℝ} {g : ℝ → ℝ}
    (hgK : IsKConvex K g) (hgC : Continuous g) (hgLim : Tendsto g (cocompact ℝ) atTop) :
    ∃ s S : ℝ, s ≤ S ∧ IsMinOn g Set.univ S ∧ g s = g S + K ∧
      (∀ x < s, g S + K < g x) ∧
      (∀ x y, s ≤ x → x ≤ y → g x ≤ g y + K) ∧
      (∀ x, (if x < s then K + g S else g x) =
        sInf ((fun y ↦ (if x < y then K else 0) + g y) '' Set.Ici x)) ∧
      IsKConvex K (fun x ↦ if x < s then K + g S else g x) ∧
      Continuous (fun x ↦ if x < s then K + g S else g x) ∧
      (∀ x, g S ≤ if x < s then K + g S else g x) ∧
      Tendsto (fun x ↦ if x < s then K + g S else g x) atTop atTop := by
  obtain ⟨S, hS_min⟩ := hgC.exists_forall_le hgLim
  have hS : IsMinOn g Set.univ S := fun x _ ↦ hS_min x
  refine ⟨scarfThreshold K g S, S, scarfThreshold_le hgK.1 hgLim, hS,
    apply_scarfThreshold hgK.1 hgC hgLim,
    fun x hx ↦ lt_apply_of_lt_scarfThreshold hgK.1 hgLim hx,
    fun x y hsx hxy ↦ le_add_of_scarfThreshold_le hgK hgC hgLim hS hsx hxy,
    fun x ↦ sS_value_eq_sInf hgK hgC hgLim hS x,
    isKConvex_sS_value hgK hgC hgLim hS,
    continuous_sS_value hgK hgC hgLim,
    fun x ↦ le_sS_value hgK.1 hS x,
    tendsto_sS_value_atTop hgLim⟩

end ScarfThreshold

/-! ### Finite-horizon $K$-convex Bellman dynamic programming -/

section FiniteHorizonBellman

/-- Single-step inventory Bellman operator with setup cost `K`, unit cost `m`, discount `β`,
stage cost `L`, demand distribution `ν : Measure ℝ≥0`, and continuation value `v`. -/
noncomputable def bellmanStep (K m β : ℝ) (L : ℝ → ℝ) (ν : Measure ℝ≥0)
    (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y ↦ (if x < y then K else 0) + m * (y - x) + L y +
    β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν) '' Set.Ici x)

/-- Definitional unfolding of `bellmanStep`. -/
theorem bellmanStep_def (K m β : ℝ) (L : ℝ → ℝ) (ν : Measure ℝ≥0)
    (v : ℝ → ℝ) (x : ℝ) :
    bellmanStep K m β L ν v x =
      sInf ((fun y ↦ (if x < y then K else 0) + m * (y - x) + L y +
        β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν) '' Set.Ici x) :=
  rfl

/-- Backward Bellman value function indexed by remaining periods `r` starting at period `k`. -/
noncomputable def bellmanRem (K m β : ℝ) (L : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ≥0) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | r + 1, k, x =>
      bellmanStep K m β (L k) (ν k) (bellmanRem K m β L ν r (k + 1)) x

/-- Finite-horizon Bellman value function from period `k` to horizon `N`. -/
noncomputable def bellmanVal (K m β : ℝ) (L : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ≥0)
    (N k : ℕ) (x : ℝ) : ℝ :=
  bellmanRem K m β L ν (N - k) k x

/-- Definitional unfolding of `bellmanVal`. -/
theorem bellmanVal_def (K m β : ℝ) (L : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ≥0)
    (N k : ℕ) (x : ℝ) :
    bellmanVal K m β L ν N k x = bellmanRem K m β L ν (N - k) k x :=
  rfl

@[simp]
theorem bellmanVal_of_le (K m β : ℝ) (L : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ≥0)
    {N k : ℕ} (hk : N ≤ k) (x : ℝ) :
    bellmanVal K m β L ν N k x = 0 := by
  simp [bellmanVal, Nat.sub_eq_zero_of_le hk, bellmanRem]

/-- Base-case specialization of `bellmanVal_of_le` at `k = N`. -/
theorem bellmanVal_base (K m β : ℝ) (L : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ≥0)
    (N : ℕ) (x : ℝ) :
    bellmanVal K m β L ν N N x = 0 :=
  bellmanVal_of_le K m β L ν le_rfl x

/-- One-step Bellman recursion identity for `bellmanVal` when `k < N`. -/
theorem bellmanVal_succ (K m β : ℝ) (L : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ≥0)
    {N k : ℕ} (hk : k < N) (x : ℝ) :
    bellmanVal K m β L ν N k x =
      bellmanStep K m β (L k) (ν k) (bellmanVal K m β L ν N (k + 1)) x := by
  have hsub : N - k = (N - (k + 1)) + 1 := by omega
  simp only [bellmanVal, hsub, bellmanRem]
  rfl

private lemma bellmanRem_stationary (K m β : ℝ) (L : ℝ → ℝ) (ν : Measure ℝ≥0) :
    ∀ r k x, bellmanRem K m β (fun _ ↦ L) (fun _ ↦ ν) r k x =
      (bellmanStep K m β L ν)^[r] 0 x
  | 0, _, _ => rfl
  | r + 1, k, x => by
    rw [bellmanRem, Function.iterate_succ_apply']
    congr 1
    funext z
    exact bellmanRem_stationary K m β L ν r (k + 1) z

/-- Function-level identification of stationary finite-horizon `bellmanVal` with iterates of
`bellmanStep`. -/
theorem bellmanVal_stationary_eq_iterate (K m β : ℝ) (L : ℝ → ℝ) (ν : Measure ℝ≥0) (n : ℕ) :
    bellmanVal K m β (fun _ ↦ L) (fun _ ↦ ν) n 0 = (bellmanStep K m β L ν)^[n] 0 := by
  ext x
  simpa [bellmanVal] using bellmanRem_stationary K m β L ν n 0 x

private lemma tendsto_add_of_nonneg_of_tendsto {f h : ℝ → ℝ}
    (hf : Tendsto f (cocompact ℝ) atTop) (hh : ∀ y, 0 ≤ h y) :
    Tendsto (fun y ↦ f y + h y) (cocompact ℝ) atTop := by
  rw [tendsto_atTop] at hf ⊢
  exact fun b ↦ (hf b).mono fun y hy ↦ by linarith [hh y]

private lemma linear_isKConvex_zero (c : ℝ) : IsKConvex 0 (fun y : ℝ ↦ c * y) := by
  refine isKConvex_zero_iff_convexOn.mpr ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul]; linarith [show a * (c * x) + b * (c * y) = c * (a * x + b * y) by ring]

private lemma bellmanStep_bddBelow_zero {K β : ℝ} {L v : ℝ → ℝ} {ν : Measure ℝ≥0}
    (hK : 0 ≤ K) (hβ : 0 ≤ β) (hL_nonneg : ∀ y, 0 ≤ L y) (hv_nn : ∀ z, 0 ≤ v z) (x : ℝ) :
    BddBelow ((fun y ↦ (if x < y then K else 0) + 0 * (y - x) + L y +
      β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν) '' Set.Ici x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  have h1 : 0 ≤ (if x < y then K else 0) := by split_ifs <;> [exact hK; exact le_rfl]
  have h2 : 0 ≤ β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν :=
    mul_nonneg hβ (integral_nonneg fun w ↦ hv_nn _)
  linarith [hL_nonneg y]

private lemma bellmanStep_isLeast_sub {K m β : ℝ} {L v : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Icc 0 1)
    (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto (fun y ↦ m * y + L y) (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M)
    (hvK : IsKConvex K v) (hvC : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z) :
    let g : ℝ → ℝ := fun y ↦ m * y + L y + β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν
    IsKConvex K g ∧ Continuous g ∧ Tendsto g (cocompact ℝ) atTop := by
  intro g
  have hβIv_K := ((hvK.integral ν (integrable_sub_of_continuous ν hvC hν_bdd)).smul_nonneg
    hβ.1).mono (mul_le_of_le_one_left hK hβ.2)
  have hgK : IsKConvex K g := by
    have hsum : g = ((fun y ↦ m * y) + L) + (fun y ↦ β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν) := rfl
    rw [hsum]
    simpa using ((linear_isKConvex_zero m).add (isKConvex_zero_iff_convexOn.mpr hL_conv)).add
      hβIv_K
  have hgC : Continuous g :=
    ((continuous_const.mul continuous_id).add hL_conv.locallyLipschitz.continuous).add
      (continuous_const.mul (continuous_integral_sub ν hvC hν_bdd))
  exact ⟨hgK, hgC, tendsto_add_of_nonneg_of_tendsto hL_coercive fun y ↦
    mul_nonneg hβ.1 (integral_nonneg fun w ↦ hv_nonneg _)⟩

/-- One-step propagation of `K`-convexity, continuity, nonnegativity, and `(s, S)` optimality
under `bellmanStep`. -/
theorem bellmanStep_sS_properties {K m β : ℝ} {L v : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto (fun y ↦ m * y + L y) (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M)
    (hvK : IsKConvex K v) (hvC : Continuous v) (hv_nonneg : ∀ z, 0 ≤ v z) :
    IsKConvex K (bellmanStep K m β L ν v) ∧
      Continuous (bellmanStep K m β L ν v) ∧
      (∀ x, 0 ≤ bellmanStep K m β L ν v x) ∧
      ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ,
        (let y := if x < s then S else x
        x ≤ y ∧
          bellmanStep K m β L ν v x =
            (if x < y then K else 0) + m * (y - x) + L y +
              β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν ∧
          ∀ z ≥ x, bellmanStep K m β L ν v x ≤
            (if x < z then K else 0) + m * (z - x) + L z +
              β * ∫ w : ℝ≥0, v (z - (w : ℝ)) ∂ν) := by
  let g : ℝ → ℝ := fun y ↦ m * y + L y + β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν
  obtain ⟨hgK, hgC, hgLim⟩ :=
    bellmanStep_isLeast_sub hK hβ hL_conv hL_coercive hν_bdd hvK hvC hv_nonneg
  obtain ⟨S, hS_min⟩ := hgC.exists_forall_le hgLim
  have hS : IsMinOn g Set.univ S := fun x _ ↦ hS_min x
  let s := scarfThreshold K g S
  have halg : ∀ x y : ℝ, (if x < y then K else 0) + m * (y - x) + L y +
      β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν = ((if x < y then K else 0) + g y) - m * x := fun _ _ ↦ by
    dsimp [g]; ring
  have h_isLeast : ∀ x, IsLeast ((fun y ↦ (if x < y then K else 0) + m * (y - x) + L y +
      β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν) '' Set.Ici x)
      ((if x < s then K + g S else g x) - m * x) := by
    intro x
    have hbase := sS_value_isLeast hgK hgC hgLim hS x
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hyx, hy⟩ := hbase.1
      refine ⟨y, hyx, ?_⟩
      dsimp only; rw [halg x y]
      have hy' : (if x < y then K else 0) + g y = if x < s then K + g S else g x := hy
      rw [hy']
    · rintro _ ⟨z, hz, rfl⟩
      have hle : (if x < s then K + g S else g x) ≤ (if x < z then K else 0) + g z :=
        hbase.2 (Set.mem_image_of_mem _ hz)
      dsimp only; rw [halg x z]; linarith
  have hstep_eq : ∀ x, bellmanStep K m β L ν v x = (if x < s then K + g S else g x) - m * x :=
    fun x ↦ (h_isLeast x).csInf_eq
  have hfun_eq : bellmanStep K m β L ν v =
      (fun x ↦ if x < s then K + g S else g x) + (fun x ↦ -m * x) := by
    ext x; rw [hstep_eq x, Pi.add_apply]; ring
  have hstep_K : IsKConvex K (bellmanStep K m β L ν v) := by
    rw [hfun_eq]; simpa using (isKConvex_sS_value hgK hgC hgLim hS).add (linear_isKConvex_zero (-m))
  have hstep_C : Continuous (bellmanStep K m β L ν v) := by
    rw [hfun_eq]; exact (continuous_sS_value hgK hgC hgLim).add (continuous_const.mul continuous_id)
  have hstep_att : ∀ x, let y := if x < s then S else x
      x ≤ y ∧ bellmanStep K m β L ν v x = (if x < y then K else 0) + m * (y - x) + L y +
        β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν ∧
      ∀ z ≥ x, bellmanStep K m β L ν v x ≤ (if x < z then K else 0) + m * (z - x) + L z +
        β * ∫ w : ℝ≥0, v (z - (w : ℝ)) ∂ν := by
    intro x y
    obtain ⟨hyx, hy_eq⟩ := sS_value_attained hgK hgLim x
    refine ⟨hyx, ?_, fun z hz ↦ ?_⟩
    · rw [hstep_eq x, halg x y]
      have hy_eq' : (if x < y then K else 0) + g y = if x < s then K + g S else g x := hy_eq
      rw [hy_eq']
    · rw [hstep_eq x]; exact (h_isLeast x).2 (Set.mem_image_of_mem _ hz)
  have hstep_nonneg : ∀ x, 0 ≤ bellmanStep K m β L ν v x := fun x ↦ by
    obtain ⟨hyx, hy_eq, _⟩ := hstep_att x
    rw [hy_eq]
    have h1 : 0 ≤ (if x < (if x < s then S else x) then K else 0) := by
      by_cases h : x < (if x < s then S else x) <;> simp [h, hK]
    have h2 : 0 ≤ m * ((if x < s then S else x) - x) := mul_nonneg hm (sub_nonneg.mpr hyx)
    have h4 : 0 ≤ β * ∫ w : ℝ≥0, v ((if x < s then S else x) - (w : ℝ)) ∂ν :=
      mul_nonneg hβ.1 (integral_nonneg fun w ↦ hv_nonneg _)
    linarith [hL_nonneg (if x < s then S else x)]
  exact ⟨hstep_K, hstep_C, hstep_nonneg, s, S, scarfThreshold_le hK hgLim, hstep_att⟩

private lemma bellmanRem_sS_properties {K m β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1) :
    ∀ r k : ℕ,
      (∀ j, k ≤ j → j < k + r → ∀ y, 0 ≤ L j y) →
      (∀ j, k ≤ j → j < k + r → ConvexOn ℝ Set.univ (L j)) →
      (∀ j, k ≤ j → j < k + r → Tendsto (fun y ↦ m * y + L j y) (cocompact ℝ) atTop) →
      (∀ j, k ≤ j → j < k + r → IsProbabilityMeasure (ν j)) →
      (∀ j, k ≤ j → j < k + r → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) →
      IsKConvex K (bellmanRem K m β L ν r k) ∧
        Continuous (bellmanRem K m β L ν r k) ∧ (∀ x, 0 ≤ bellmanRem K m β L ν r k x) := by
  intro r
  induction r with
  | zero => intro k _ _ _ _ _; exact ⟨IsKConvex.const hK 0, continuous_const, fun _ ↦ le_rfl⟩
  | succ r ih =>
    intro k hL_nn hL_cv hL_co hν_pr hν_bd
    have hk_lt : k < k + (r + 1) := by omega
    have h_ih := ih (k + 1) (fun j hj1 hj2 ↦ hL_nn j (by omega) (by omega))
      (fun j hj1 hj2 ↦ hL_cv j (by omega) (by omega))
      (fun j hj1 hj2 ↦ hL_co j (by omega) (by omega))
      (fun j hj1 hj2 ↦ hν_pr j (by omega) (by omega))
      (fun j hj1 hj2 ↦ hν_bd j (by omega) (by omega))
    have hprob : IsProbabilityMeasure (ν k) := hν_pr k le_rfl hk_lt
    obtain ⟨hK', hC', hnn', _⟩ := bellmanStep_sS_properties hK hm hβ
      (hL_nn k le_rfl hk_lt) (hL_cv k le_rfl hk_lt) (hL_co k le_rfl hk_lt)
      (hν_bd k le_rfl hk_lt) h_ih.1 h_ih.2.1 h_ih.2.2
    exact ⟨hK', hC', hnn'⟩

/-- Main finite-horizon Bellman DP theorem: for all periods `k ≤ N`, `bellmanVal` is `K`-convex,
continuous, and nonnegative, and for every `k < N` admits an optimal `(s, S)` threshold policy. -/
theorem bellmanVal_finite_horizon_sS_optimality {K m β : ℝ} {L : ℕ → ℝ → ℝ}
    {ν : ℕ → Measure ℝ≥0} {N : ℕ}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ k, k < N → ∀ y, 0 ≤ L k y)
    (hL_conv : ∀ k, k < N → ConvexOn ℝ Set.univ (L k))
    (hL_coercive : ∀ k, k < N → Tendsto (fun y ↦ m * y + L k y) (cocompact ℝ) atTop)
    (hν_prob : ∀ k, k < N → IsProbabilityMeasure (ν k))
    (hν_bdd : ∀ k, k < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν k), w ≤ M) :
    (∀ k, k ≤ N → IsKConvex K (bellmanVal K m β L ν N k)) ∧
      (∀ k, k ≤ N → Continuous (bellmanVal K m β L ν N k)) ∧
      (∀ k, k ≤ N → ∀ x, 0 ≤ bellmanVal K m β L ν N k x) ∧
      (∀ k, k < N →
        ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ,
          (let y := if x < s then S else x
          x ≤ y ∧
            bellmanVal K m β L ν N k x =
              (if x < y then K else 0) + m * (y - x) + L k y +
                β * ∫ w : ℝ≥0, bellmanVal K m β L ν N (k + 1) (y - (w : ℝ)) ∂(ν k) ∧
            ∀ z ≥ x, bellmanVal K m β L ν N k x ≤
              (if x < z then K else 0) + m * (z - x) + L k z +
                β * ∫ w : ℝ≥0, bellmanVal K m β L ν N (k + 1) (z - (w : ℝ)) ∂(ν k))) := by
  have hprop : ∀ k, k ≤ N → IsKConvex K (bellmanVal K m β L ν N k) ∧
      Continuous (bellmanVal K m β L ν N k) ∧ (∀ x, 0 ≤ bellmanVal K m β L ν N k x) := fun k _ ↦
    bellmanRem_sS_properties hK hm hβ (N - k) k
      (fun j hj1 hj2 ↦ hL_nonneg j (by omega)) (fun j hj1 hj2 ↦ hL_conv j (by omega))
      (fun j hj1 hj2 ↦ hL_coercive j (by omega)) (fun j hj1 hj2 ↦ hν_prob j (by omega))
      (fun j hj1 hj2 ↦ hν_bdd j (by omega))
  refine ⟨fun k hk ↦ (hprop k hk).1, fun k hk ↦ (hprop k hk).2.1,
    fun k hk ↦ (hprop k hk).2.2, fun k hk ↦ ?_⟩
  have hprob : IsProbabilityMeasure (ν k) := hν_prob k hk
  have h_next := hprop (k + 1) (by omega)
  obtain ⟨_, _, _, hs⟩ := bellmanStep_sS_properties hK hm hβ
    (hL_nonneg k hk) (hL_conv k hk) (hL_coercive k hk) (hν_bdd k hk)
    h_next.1 h_next.2.1 h_next.2.2
  simpa [bellmanVal_succ K m β L ν hk] using hs

/-- `K`-convexity of the finite-horizon Bellman value function `bellmanVal`. -/
theorem bellmanVal_isKConvex {K m β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0} {N k : ℕ}
    (hk : k ≤ N) (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ j, j < N → ∀ y, 0 ≤ L j y) (hL_conv : ∀ j, j < N → ConvexOn ℝ Set.univ (L j))
    (hL_coercive : ∀ j, j < N → Tendsto (fun y ↦ m * y + L j y) (cocompact ℝ) atTop)
    (hν_prob : ∀ j, j < N → IsProbabilityMeasure (ν j))
    (hν_bdd : ∀ j, j < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) :
    IsKConvex K (bellmanVal K m β L ν N k) :=
  (bellmanVal_finite_horizon_sS_optimality hK hm hβ hL_nonneg hL_conv hL_coercive
    hν_prob hν_bdd).1 k hk

/-- Continuity of the finite-horizon Bellman value function `bellmanVal`. -/
theorem bellmanVal_continuous {K m β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0} {N k : ℕ}
    (hk : k ≤ N) (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ j, j < N → ∀ y, 0 ≤ L j y) (hL_conv : ∀ j, j < N → ConvexOn ℝ Set.univ (L j))
    (hL_coercive : ∀ j, j < N → Tendsto (fun y ↦ m * y + L j y) (cocompact ℝ) atTop)
    (hν_prob : ∀ j, j < N → IsProbabilityMeasure (ν j))
    (hν_bdd : ∀ j, j < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) :
    Continuous (bellmanVal K m β L ν N k) :=
  (bellmanVal_finite_horizon_sS_optimality hK hm hβ hL_nonneg hL_conv hL_coercive
    hν_prob hν_bdd).2.1 k hk

/-- Nonnegativity of the finite-horizon Bellman value function `bellmanVal`. -/
theorem bellmanVal_nonneg {K m β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0} {N k : ℕ}
    (hk : k ≤ N) (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ j, j < N → ∀ y, 0 ≤ L j y) (hL_conv : ∀ j, j < N → ConvexOn ℝ Set.univ (L j))
    (hL_coercive : ∀ j, j < N → Tendsto (fun y ↦ m * y + L j y) (cocompact ℝ) atTop)
    (hν_prob : ∀ j, j < N → IsProbabilityMeasure (ν j))
    (hν_bdd : ∀ j, j < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) (x : ℝ) :
    0 ≤ bellmanVal K m β L ν N k x :=
  (bellmanVal_finite_horizon_sS_optimality hK hm hβ hL_nonneg hL_conv hL_coercive
    hν_prob hν_bdd).2.2.1 k hk x

/-- Period-wise `(s, S)` optimal policy existence for `bellmanVal` when `k < N`. -/
theorem bellmanVal_sS_optimal {K m β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0} {N k : ℕ}
    (hk : k < N) (hK : 0 ≤ K) (hm : 0 ≤ m) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ j, j < N → ∀ y, 0 ≤ L j y) (hL_conv : ∀ j, j < N → ConvexOn ℝ Set.univ (L j))
    (hL_coercive : ∀ j, j < N → Tendsto (fun y ↦ m * y + L j y) (cocompact ℝ) atTop)
    (hν_prob : ∀ j, j < N → IsProbabilityMeasure (ν j))
    (hν_bdd : ∀ j, j < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) :
    ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ, (let y := if x < s then S else x
      x ≤ y ∧ bellmanVal K m β L ν N k x = (if x < y then K else 0) + m * (y - x) + L k y +
          β * ∫ w : ℝ≥0, bellmanVal K m β L ν N (k + 1) (y - (w : ℝ)) ∂(ν k) ∧
        ∀ z ≥ x, bellmanVal K m β L ν N k x ≤ (if x < z then K else 0) + m * (z - x) + L k z +
          β * ∫ w : ℝ≥0, bellmanVal K m β L ν N (k + 1) (z - (w : ℝ)) ∂(ν k)) :=
  (bellmanVal_finite_horizon_sS_optimality hK hm hβ hL_nonneg hL_conv hL_coercive
    hν_prob hν_bdd).2.2.2 k hk

/-- Specialization of `bellmanVal_isKConvex` to zero unit ordering cost `m = 0`. -/
theorem bellmanVal_zero_isKConvex {K β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0} {N k : ℕ}
    (hk : k ≤ N) (hK : 0 ≤ K) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ j, j < N → ∀ y, 0 ≤ L j y) (hL_conv : ∀ j, j < N → ConvexOn ℝ Set.univ (L j))
    (hL_coercive : ∀ j, j < N → Tendsto (L j) (cocompact ℝ) atTop)
    (hν_prob : ∀ j, j < N → IsProbabilityMeasure (ν j))
    (hν_bdd : ∀ j, j < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) :
    IsKConvex K (bellmanVal K 0 β L ν N k) :=
  bellmanVal_isKConvex hk hK le_rfl hβ hL_nonneg hL_conv
    (fun j hj ↦ by simpa using hL_coercive j hj) hν_prob hν_bdd

/-- Specialization of `bellmanVal_sS_optimal` to zero unit ordering cost `m = 0`. -/
theorem bellmanVal_zero_sS_optimal {K β : ℝ} {L : ℕ → ℝ → ℝ} {ν : ℕ → Measure ℝ≥0} {N k : ℕ}
    (hk : k < N) (hK : 0 ≤ K) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ j, j < N → ∀ y, 0 ≤ L j y) (hL_conv : ∀ j, j < N → ConvexOn ℝ Set.univ (L j))
    (hL_coercive : ∀ j, j < N → Tendsto (L j) (cocompact ℝ) atTop)
    (hν_prob : ∀ j, j < N → IsProbabilityMeasure (ν j))
    (hν_bdd : ∀ j, j < N → ∃ M : ℝ≥0, ∀ᵐ w ∂(ν j), w ≤ M) :
    ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ, (let y := if x < s then S else x
      x ≤ y ∧ bellmanVal K 0 β L ν N k x = (if x < y then K else 0) + L k y +
          β * ∫ w : ℝ≥0, bellmanVal K 0 β L ν N (k + 1) (y - (w : ℝ)) ∂(ν k) ∧
        ∀ z ≥ x, bellmanVal K 0 β L ν N k x ≤ (if x < z then K else 0) + L k z +
          β * ∫ w : ℝ≥0, bellmanVal K 0 β L ν N (k + 1) (z - (w : ℝ)) ∂(ν k)) := by
  simpa using bellmanVal_sS_optimal hk hK le_rfl hβ hL_nonneg hL_conv
    (fun j hj ↦ by simpa using hL_coercive j hj) hν_prob hν_bdd

end FiniteHorizonBellman

/-! ### Infinite-horizon discounted Bellman recursion -/

section InfiniteHorizonDiscounted

/-- Infinite-horizon discounted Bellman value function for stationary cost `L`, demand
distribution `ν`, setup cost `K`, zero unit cost, and discount factor `β ∈ [0, 1)`. -/
noncomputable def discBellmanVal (K β : ℝ) (L : ℝ → ℝ) (ν : Measure ℝ≥0) (x : ℝ) : ℝ :=
  ⨆ n : ℕ, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x

/-- Definitional unfolding of `discBellmanVal`. -/
theorem discBellmanVal_def (K β : ℝ) (L : ℝ → ℝ) (ν : Measure ℝ≥0) (x : ℝ) :
    discBellmanVal K β L ν x =
      ⨆ n : ℕ, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x :=
  rfl

private lemma stationary_bellman_props {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (n : ℕ) :
    IsKConvex K (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0) ∧
      Continuous (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0) ∧
      (∀ z, 0 ≤ bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 z) :=
  ⟨bellmanVal_zero_isKConvex (Nat.zero_le n) hK hβ (fun _ _ ↦ hL_nonneg) (fun _ _ ↦ hL_conv)
    (fun _ _ ↦ hL_coercive) (fun _ _ ↦ ‹_›) (fun _ _ ↦ hν_bdd),
   bellmanVal_continuous (Nat.zero_le n) hK le_rfl hβ (fun _ _ ↦ hL_nonneg) (fun _ _ ↦ hL_conv)
    (fun _ _ ↦ by simpa using hL_coercive) (fun _ _ ↦ ‹_›) (fun _ _ ↦ hν_bdd),
   bellmanVal_nonneg (Nat.zero_le n) hK le_rfl hβ (fun _ _ ↦ hL_nonneg) (fun _ _ ↦ hL_conv)
    (fun _ _ ↦ by simpa using hL_coercive) (fun _ _ ↦ ‹_›) (fun _ _ ↦ hν_bdd)⟩

private lemma bellmanStep_mono {K β : ℝ} {L u v : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : 0 ≤ β) (hL_nonneg : ∀ y, 0 ≤ L y)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (huC : Continuous u) (hvC : Continuous v)
    (hu_nn : ∀ z, 0 ≤ u z) (huv : ∀ z, u z ≤ v z) (x : ℝ) :
    bellmanStep K 0 β L ν u x ≤ bellmanStep K 0 β L ν v x := by
  have hne : ((fun y ↦ (if x < y then K else 0) + 0 * (y - x) + L y +
      β * ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν) '' Set.Ici x).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ Set.self_mem_Ici⟩
  refine le_csInf hne ?_
  rintro _ ⟨y, hy, rfl⟩
  have hint_le : ∫ w : ℝ≥0, u (y - (w : ℝ)) ∂ν ≤ ∫ w : ℝ≥0, v (y - (w : ℝ)) ∂ν :=
    integral_mono (integrable_sub_of_continuous ν huC hν_bdd y)
      (integrable_sub_of_continuous ν hvC hν_bdd y) (fun w ↦ huv _)
  have hstep_le : bellmanStep K 0 β L ν u x ≤ (if x < y then K else 0) + 0 * (y - x) + L y +
      β * ∫ w : ℝ≥0, u (y - (w : ℝ)) ∂ν :=
    csInf_le (bellmanStep_bddBelow_zero hK hβ hL_nonneg hu_nn x) (Set.mem_image_of_mem _ hy)
  nlinarith

/-- Monotonicity of the stationary finite-horizon approximations in the horizon `n`. -/
theorem bellmanVal_stationary_mono {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Icc 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    Monotone (fun n ↦ bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x) := by
  have hprop := stationary_bellman_props hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
  have hle : ∀ n z, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 z ≤
      bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 z := by
    intro n
    induction n with
    | zero => intro z; simpa using (hprop 1).2.2 z
    | succ n ih =>
      intro z
      rw [bellmanVal_stationary_eq_iterate, bellmanVal_stationary_eq_iterate,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine bellmanStep_mono hK hβ.1 hL_nonneg hν_bdd ?_ ?_ ?_ ?_ z
      · rw [← bellmanVal_stationary_eq_iterate]; exact (hprop n).2.1
      · rw [← bellmanVal_stationary_eq_iterate]; exact (hprop (n + 1)).2.1
      · intro w; rw [← bellmanVal_stationary_eq_iterate]; exact (hprop n).2.2 w
      · intro w
        rw [← bellmanVal_stationary_eq_iterate, ← bellmanVal_stationary_eq_iterate]
        exact ih w
  exact monotone_nat_of_le_succ fun n ↦ hle n x

private lemma convex_le_max_endpoints {L : ℝ → ℝ} (hL : ConvexOn ℝ Set.univ L)
    {b t : ℝ} (ht0 : 0 ≤ t) (htb : t ≤ b) :
    L t ≤ max (L 0) (L b) := by
  rcases eq_or_lt_of_le (ht0.trans htb) with h0b | hb_pos
  · have ht : t = 0 := by linarith
    subst ht; exact le_max_left _ _
  · have ha : 0 ≤ 1 - t / b := sub_nonneg.mpr ((div_le_one hb_pos).mpr htb)
    have hpt : (1 - t / b) • (0 : ℝ) + (t / b) • b = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ t hb_pos.ne'
    have hconv := hL.2 (Set.mem_univ 0) (Set.mem_univ b) ha (div_nonneg ht0 hb_pos.le)
      (by ring)
    rw [hpt] at hconv
    simp only [smul_eq_mul] at hconv
    calc
      L t ≤ (1 - t / b) * L 0 + (t / b) * L b := hconv
      _ ≤ (1 - t / b) * max (L 0) (L b) + (t / b) * max (L 0) (L b) := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max (L 0) (L b) := by ring

/-- Explicit continuous upper bound on the stationary finite-horizon Bellman values for `β < 1`. -/
theorem bellmanVal_stationary_le_upperBound {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (n : ℕ) (x : ℝ) :
    bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x ≤
      (K + max (L 0) (L (max x 0))) / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hprop := stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd
  induction n generalizing x with
  | zero =>
    simp only [bellmanVal_base]
    exact div_nonneg (add_nonneg hK (le_trans (hL_nonneg 0) (le_max_left _ _))) h1β.le
  | succ n ih =>
    rw [bellmanVal_stationary_eq_iterate, Function.iterate_succ_apply']
    have hVnC : Continuous (fun z ↦ (bellmanStep K 0 β L ν)^[n] 0 z) := by
      rw [← bellmanVal_stationary_eq_iterate]; exact (hprop n).2.1
    have hVn_nn : ∀ z, 0 ≤ (bellmanStep K 0 β L ν)^[n] 0 z := by
      intro z; rw [← bellmanVal_stationary_eq_iterate]; exact (hprop n).2.2 z
    let y := max x 0
    have hstep_le : bellmanStep K 0 β L ν ((bellmanStep K 0 β L ν)^[n] 0) x ≤
        (if x < y then K else 0) + 0 * (y - x) + L y +
          β * ∫ w : ℝ≥0, (bellmanStep K 0 β L ν)^[n] 0 (y - (w : ℝ)) ∂ν :=
      csInf_le (bellmanStep_bddBelow_zero hK hβ.1 hL_nonneg hVn_nn x)
        (Set.mem_image_of_mem _ (le_max_left x 0))
    have h_if : (if x < y then K else 0) ≤ K := by
      by_cases h : x < y <;> simp [h, hK]
    have h_int_ub : ∀ w : ℝ≥0, (bellmanStep K 0 β L ν)^[n] 0 (y - (w : ℝ)) ≤
        (K + max (L 0) (L (max x 0))) / (1 - β) := by
      intro w
      have h_ih := ih (y - (w : ℝ))
      rw [bellmanVal_stationary_eq_iterate] at h_ih
      have hL_max : L (max (y - (w : ℝ)) 0) ≤ max (L 0) (L (max x 0)) :=
        convex_le_max_endpoints hL_conv (le_max_right _ _)
          (max_le (by linarith [w.coe_nonneg, le_max_left x 0]) (le_max_right x 0))
      exact h_ih.trans (div_le_div_of_nonneg_right
        (add_le_add le_rfl (max_le (le_max_left _ _) hL_max)) h1β.le)
    have hint : ∫ w : ℝ≥0, (bellmanStep K 0 β L ν)^[n] 0 (y - (w : ℝ)) ∂ν ≤
        (K + max (L 0) (L (max x 0))) / (1 - β) := by
      simpa using integral_mono (integrable_sub_of_continuous ν hVnC hν_bdd y)
        (integrable_const _) h_int_ub
    have halg : K + max (L 0) (L (max x 0)) +
        β * ((K + max (L 0) (L (max x 0))) / (1 - β)) =
        (K + max (L 0) (L (max x 0))) / (1 - β) := by
      field_simp [h1β.ne']; ring
    calc
      bellmanStep K 0 β L ν ((bellmanStep K 0 β L ν)^[n] 0) x
          ≤ (if x < y then K else 0) + 0 * (y - x) + L y +
              β * ∫ w : ℝ≥0, (bellmanStep K 0 β L ν)^[n] 0 (y - (w : ℝ)) ∂ν := hstep_le
      _ ≤ K + 0 + max (L 0) (L (max x 0)) +
            β * ((K + max (L 0) (L (max x 0))) / (1 - β)) := by
          gcongr <;> [simp; exact le_max_right _ _; exact hβ.1]
      _ = (K + max (L 0) (L (max x 0))) / (1 - β) := by linarith [halg]

private lemma stationary_bddAbove {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    BddAbove (Set.range fun n ↦ bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x) := by
  refine ⟨(K + max (L 0) (L (max x 0))) / (1 - β), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact bellmanVal_stationary_le_upperBound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd n x

/-- Pointwise convergence of the stationary finite-horizon Bellman sequence to `discBellmanVal`. -/
theorem tendsto_bellmanVal_stationary {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    Tendsto (fun n ↦ bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x)
      atTop (𝓝 (discBellmanVal K β L ν x)) :=
  tendsto_atTop_ciSup
    (bellmanVal_stationary_mono hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd x)
    (stationary_bddAbove hK hβ hL_nonneg hL_conv hL_coercive hν_bdd x)

/-- Nonnegativity of `discBellmanVal`. -/
theorem discBellmanVal_nonneg {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    0 ≤ discBellmanVal K β L ν x := by
  rw [discBellmanVal_def, ← bellmanVal_base K 0 β (fun _ ↦ L) (fun _ ↦ ν) 0 x]
  exact le_ciSup (stationary_bddAbove hK hβ hL_nonneg hL_conv hL_coercive hν_bdd x) 0

/-- Upper bound on `discBellmanVal` by `(K + max (L 0) (L (max x 0))) / (1 - β)`. -/
theorem discBellmanVal_le_upperBound {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    discBellmanVal K β L ν x ≤ (K + max (L 0) (L (max x 0))) / (1 - β) :=
  ciSup_le fun n ↦
    bellmanVal_stationary_le_upperBound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd n x

/-- `K`-convexity of the infinite-horizon discounted Bellman value function `discBellmanVal`. -/
theorem discBellmanVal_isKConvex {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) :
    IsKConvex K (discBellmanVal K β L ν) :=
  IsKConvex.of_tendsto (l := atTop)
    (fun n ↦ (stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd n).1)
    (tendsto_bellmanVal_stationary hK hβ hL_nonneg hL_conv hL_coercive hν_bdd)

private lemma discBellmanVal_integrable_sub {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (y : ℝ) :
    Integrable (fun w : ℝ≥0 ↦ discBellmanVal K β L ν (y - (w : ℝ))) ν := by
  obtain ⟨M, hM⟩ := hν_bdd
  have hprop := stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive ⟨M, hM⟩
  have h_meas : AEStronglyMeasurable (fun w : ℝ≥0 ↦ discBellmanVal K β L ν (y - (w : ℝ))) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦
        ((hprop n).2.1.comp (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦
        tendsto_bellmanVal_stationary hK hβ hL_nonneg hL_conv hL_coercive ⟨M, hM⟩ (y - (w : ℝ)))
  have hUC : Continuous (fun z ↦ (K + max (L 0) (L (max z 0))) / (1 - β)) :=
    (continuous_const.add (continuous_const.max
      (hL_conv.locallyLipschitz.continuous.comp (continuous_id.max continuous_const)))).div_const
      (1 - β)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := y - (M : ℝ)) (b := y)).bddAbove_image hUC.continuousOn
  refine (integrable_const (max B 0)).mono' h_meas ?_
  filter_upwards [hM] with w hw
  have hmem : y - (w : ℝ) ∈ Set.Icc (y - (M : ℝ)) y :=
    ⟨sub_le_sub_left (NNReal.coe_le_coe.mpr hw) y, sub_le_self y w.coe_nonneg⟩
  have h_nn := discBellmanVal_nonneg hK hβ hL_nonneg hL_conv hL_coercive ⟨M, hM⟩ (y - (w : ℝ))
  have h_ub := (discBellmanVal_le_upperBound hK hβ hL_nonneg hL_conv hL_coercive ⟨M, hM⟩
    (y - (w : ℝ))).trans (hB (Set.mem_image_of_mem _ hmem))
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
  exact h_ub.trans (le_max_left B 0)

private lemma integral_sub_discBellmanVal_le {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M)
    {n : ℕ} {y C : ℝ} (hpt : ∀ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) -
      bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ≤ C) :
    (∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν) -
      (∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν) ≤ C := by
  have hVnC := (stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive
    hν_bdd n).2.1
  have hint1 := discBellmanVal_integrable_sub hK hβ hL_nonneg hL_conv hL_coercive hν_bdd y
  have hint2 := integrable_sub_of_continuous ν hVnC hν_bdd y
  rw [← integral_sub hint1 hint2]
  simpa using integral_mono (hint1.sub hint2) (integrable_const C) hpt

private lemma discBellmanVal_le_action {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) {x y : ℝ} (hyx : x ≤ y) :
    discBellmanVal K β L ν x ≤
      (if x < y then K else 0) + L y +
        β * ∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν := by
  have hprop := stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd
  have h1 : ∀ n : ℕ, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x ≤
      (if x < y then K else 0) + L y +
        β * ∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν := by
    intro n
    have hstep : bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x ≤
        (if x < y then K else 0) + L y +
          β * ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν := by
      have hVn_nn : ∀ z, 0 ≤ (bellmanStep K 0 β L ν)^[n] 0 z := fun z ↦ by
        rw [← bellmanVal_stationary_eq_iterate]; exact (hprop n).2.2 z
      have hcs : bellmanStep K 0 β L ν ((bellmanStep K 0 β L ν)^[n] 0) x ≤
          (if x < y then K else 0) + 0 * (y - x) + L y +
            β * ∫ w : ℝ≥0, (bellmanStep K 0 β L ν)^[n] 0 (y - (w : ℝ)) ∂ν :=
        csInf_le (bellmanStep_bddBelow_zero hK hβ.1 hL_nonneg hVn_nn x)
          (Set.mem_image_of_mem _ hyx)
      rw [bellmanVal_stationary_eq_iterate, Function.iterate_succ_apply']
      simpa only [zero_mul, add_zero, ← bellmanVal_stationary_eq_iterate] using hcs
    have hint_le : ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν ≤
        ∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν :=
      integral_mono (integrable_sub_of_continuous ν (hprop n).2.1 hν_bdd y)
        (discBellmanVal_integrable_sub hK hβ hL_nonneg hL_conv hL_coercive hν_bdd y)
        fun w ↦ le_ciSup (stationary_bddAbove hK hβ hL_nonneg hL_conv hL_coercive hν_bdd _) n
    nlinarith [hβ.1, hint_le]
  refine ciSup_le fun n ↦ ?_
  exact (bellmanVal_stationary_mono hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd x
    (Nat.le_succ n)).trans (h1 n)

private lemma stationary_threshold_bound {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∃ s S : ℝ, s ≤ S ∧ S ≤ R ∧ ∀ x : ℝ,
      (let y := if x < s then S else x
      x ≤ y ∧
        bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x =
          (if x < y then K else 0) + L y +
            β * ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν) := by
  let C₀ := (L 0 + β * K) / (1 - β)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((hL_coercive.mono_left atTop_le_cocompact).eventually (eventually_ge_atTop (C₀ + 1)))
  let R := max R₀ 0
  have hprop := stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd
  refine ⟨R, le_max_right _ _, fun n ↦ ?_⟩
  let g : ℝ → ℝ := fun y ↦
    L y + β * ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν
  have hgK : IsKConvex K g := by
    have hIvK := (hprop n).1.integral ν (integrable_sub_of_continuous ν (hprop n).2.1 hν_bdd)
    simpa [g] using (isKConvex_zero_iff_convexOn.mpr hL_conv).add
      ((hIvK.smul_nonneg hβ.1).mono (mul_le_of_le_one_left hK hβ.2.le))
  have hgC : Continuous g := hL_conv.locallyLipschitz.continuous.add
    (continuous_const.mul (continuous_integral_sub ν (hprop n).2.1 hν_bdd))
  have hgLim : Tendsto g (cocompact ℝ) atTop :=
    tendsto_add_of_nonneg_of_tendsto hL_coercive fun y ↦
      mul_nonneg hβ.1 (integral_nonneg fun w ↦ (hprop n).2.2 _)
  obtain ⟨S, hS_min⟩ := hgC.exists_forall_le hgLim
  have hS : IsMinOn g Set.univ S := fun z _ ↦ hS_min z
  let s := scarfThreshold K g S
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hg0 : g 0 ≤ C₀ := by
    have hint0 : ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (0 - (w : ℝ)) ∂ν ≤
        (K + L 0) / (1 - β) := by
      simpa using integral_mono (integrable_sub_of_continuous ν (hprop n).2.1 hν_bdd 0)
        (integrable_const ((K + L 0) / (1 - β))) fun w ↦ by
          simpa [max_eq_right (by linarith [w.coe_nonneg] : 0 - (w : ℝ) ≤ 0)] using
            bellmanVal_stationary_le_upperBound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd n
              (0 - (w : ℝ))
    have halg : L 0 + β * ((K + L 0) / (1 - β)) = C₀ := by
      simp only [C₀]; field_simp [h1β.ne']; ring
    calc
      g 0 = L 0 + β * ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (0 - (w : ℝ)) ∂ν :=
        rfl
      _ ≤ L 0 + β * ((K + L 0) / (1 - β)) := by gcongr; exact hβ.1
      _ = C₀ := halg
  have hLS : L S ≤ C₀ := by
    have hnn : 0 ≤ β * ∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (S - (w : ℝ)) ∂ν :=
      mul_nonneg hβ.1 (integral_nonneg fun w ↦ (hprop n).2.2 _)
    linarith [hS_min 0, hg0]
  have hSR : S ≤ R := by
    by_contra hgt
    linarith [hR₀ S ((le_max_left R₀ 0).trans (le_of_not_ge hgt)), hLS]
  refine ⟨s, S, scarfThreshold_le hK hgLim, hSR, fun x ↦ ?_⟩
  obtain ⟨hyx, hy_eq⟩ := sS_value_attained hgK hgLim x
  refine ⟨hyx, ?_⟩
  have hV_eq : bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x =
      if x < s then K + g S else g x := by
    rw [bellmanVal_stationary_eq_iterate, Function.iterate_succ_apply', bellmanStep]
    have hfn : (fun y ↦ (if x < y then K else 0) + 0 * (y - x) + L y +
        β * ∫ w : ℝ≥0, (bellmanStep K 0 β L ν)^[n] 0 (y - (w : ℝ)) ∂ν) =
        (fun y ↦ (if x < y then K else 0) + g y) := by
      ext y; simp [g, ← bellmanVal_stationary_eq_iterate, add_assoc]
    rw [hfn, ← sS_value_eq_sInf hgK hgC hgLim hS x]
  have hy_eq' : (if x < s then K + g S else g x) =
      (if x < if x < s then S else x then K else 0) + g (if x < s then S else x) := hy_eq.symm
  rw [hV_eq, hy_eq']
  dsimp only [g]
  ring

/-- Geometric uniform error bound for stationary finite-horizon Bellman values on `(-∞, B]`. -/
theorem bellmanVal_stationary_uniform_bound {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ B : ℝ, R ≤ B → ∀ n : ℕ, ∀ x ≤ B,
      discBellmanVal K β L ν x - bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x ≤
        β ^ n * ((K + max (L 0) (L B)) / (1 - β)) := by
  obtain ⟨R, hR0, hthresh⟩ :=
    stationary_threshold_bound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
  refine ⟨R, hR0, fun B hRB n ↦ ?_⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  induction n with
  | zero =>
    intro x hxB
    simp only [bellmanVal_base, sub_zero, pow_zero, one_mul]
    have hle := discBellmanVal_le_upperBound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd x
    have hLx := convex_le_max_endpoints hL_conv (le_max_right _ _) (max_le hxB (hR0.trans hRB))
    exact hle.trans (div_le_div_of_nonneg_right
      (by linarith [max_le (le_max_left (L 0) (L B)) hLx]) h1β.le)
  | succ n ih =>
    intro x hxB
    obtain ⟨s, S, _, hSR, hatt⟩ := hthresh n
    obtain ⟨hyx, hy_eq⟩ := hatt x
    let y := if x < s then S else x
    have hyB : y ≤ B := by
      dsimp [y]; split_ifs
      · exact hSR.trans hRB
      · exact hxB
    have hinf_ub := discBellmanVal_le_action hK hβ hL_nonneg hL_conv hL_coercive hν_bdd hyx
    have hint_sub := integral_sub_discBellmanVal_le hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
      (n := n) (y := y) fun w ↦ ih (y - (w : ℝ)) (by linarith [w.coe_nonneg, hyB])
    calc
      discBellmanVal K β L ν x - bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x
          ≤ β * ((∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν) -
              (∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν)) :=
            by linarith [hinf_ub, hy_eq]
      _ ≤ β * (β ^ n * ((K + max (L 0) (L B)) / (1 - β))) :=
            mul_le_mul_of_nonneg_left hint_sub hβ.1
      _ = β ^ (n + 1) * ((K + max (L 0) (L B)) / (1 - β)) := by rw [pow_succ']; ring

/-- Continuity of the infinite-horizon discounted Bellman value function `discBellmanVal`. -/
theorem discBellmanVal_continuous {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop)
    (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) :
    Continuous (discBellmanVal K β L ν) := by
  obtain ⟨R, _, hbound⟩ :=
    bellmanVal_stationary_uniform_bound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
  have hprop := stationary_bellman_props hK ⟨hβ.1, hβ.2.le⟩ hL_nonneg hL_conv hL_coercive hν_bdd
  rw [continuous_iff_continuousAt]
  intro x₀
  let B := max R (x₀ + 1)
  have hunif : TendstoUniformlyOn
      (fun n x ↦ bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x)
      (discBellmanVal K β L ν) atTop (Set.Iio B) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let M := (K + max (L 0) (L B)) / (1 - β)
    have hpow : Tendsto (fun n : ℕ ↦ β ^ n * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1 hβ.2).mul_const M
    rw [zero_mul] at hpow
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn x hx
    have hle_V : bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 x ≤ discBellmanVal K β L ν x :=
      le_ciSup (stationary_bddAbove hK hβ hL_nonneg hL_conv hL_coercive hν_bdd x) n
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_V)]
    exact (hbound B (le_max_left _ _) n x hx.le).trans_lt hn
  exact (hunif.continuousOn (Frequently.of_forall fun n ↦ (hprop n).2.1.continuousOn)).continuousAt
    (isOpen_Iio.mem_nhds (lt_of_lt_of_le (lt_add_one x₀) (le_max_right _ _)))

/-- Exact discounted Bellman fixed-point equation for `discBellmanVal`. -/
theorem discBellmanVal_bellman_eq {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) (x : ℝ) :
    discBellmanVal K β L ν x = bellmanStep K 0 β L ν (discBellmanVal K β L ν) x := by
  have hle : discBellmanVal K β L ν x ≤ bellmanStep K 0 β L ν (discBellmanVal K β L ν) x := by
    refine le_csInf ⟨_, Set.mem_image_of_mem _ Set.self_mem_Ici⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa using discBellmanVal_le_action hK hβ hL_nonneg hL_conv hL_coercive hν_bdd hy
  have hge : bellmanStep K 0 β L ν (discBellmanVal K β L ν) x ≤ discBellmanVal K β L ν x := by
    obtain ⟨R, _, hthresh⟩ :=
      stationary_threshold_bound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
    obtain ⟨R', _, hbound⟩ :=
      bellmanVal_stationary_uniform_bound hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
    let B := max (max R R') x
    let M := (K + max (L 0) (L B)) / (1 - β)
    have h_step_le : ∀ n : ℕ, bellmanStep K 0 β L ν (discBellmanVal K β L ν) x ≤
        discBellmanVal K β L ν x + β ^ (n + 1) * M := fun n ↦ by
      obtain ⟨s, S, _, hSR, hatt⟩ := hthresh n
      obtain ⟨hyx, hy_eq⟩ := hatt x
      let y := if x < s then S else x
      have hyB : y ≤ B := by
        dsimp [y]; split_ifs
        · exact hSR.trans ((le_max_left R R').trans (le_max_left _ x))
        · exact le_max_right _ x
      have hcs : bellmanStep K 0 β L ν (discBellmanVal K β L ν) x ≤ (if x < y then K else 0) +
          0 * (y - x) + L y + β * ∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν :=
        csInf_le (bellmanStep_bddBelow_zero hK hβ.1 hL_nonneg
          (discBellmanVal_nonneg hK hβ hL_nonneg hL_conv hL_coercive hν_bdd) x)
          (Set.mem_image_of_mem _ hyx)
      have hsInf_le : bellmanStep K 0 β L ν (discBellmanVal K β L ν) x ≤
          (if x < y then K else 0) + L y +
            β * ∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν := by
        simpa only [zero_mul, add_zero] using hcs
      have hint_sub := integral_sub_discBellmanVal_le hK hβ hL_nonneg hL_conv hL_coercive hν_bdd
        (n := n) (y := y) fun w ↦ hbound B ((le_max_right R R').trans (le_max_left _ x)) n
          (y - (w : ℝ)) (by linarith [w.coe_nonneg, hyB])
      have hVn_le : bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x ≤
          discBellmanVal K β L ν x :=
        le_ciSup (stationary_bddAbove hK hβ hL_nonneg hL_conv hL_coercive hν_bdd x) (n + 1)
      have hdiff_step : bellmanStep K 0 β L ν (discBellmanVal K β L ν) x -
          bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x ≤ β ^ (n + 1) * M := by
        calc bellmanStep K 0 β L ν (discBellmanVal K β L ν) x -
              bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) (n + 1) 0 x
              ≤ β * ((∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν) -
                  (∫ w : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) n 0 (y - (w : ℝ)) ∂ν)) :=
                by linarith [hsInf_le, hy_eq]
          _ ≤ β * (β ^ n * M) := mul_le_mul_of_nonneg_left hint_sub hβ.1
          _ = β ^ (n + 1) * M := by rw [pow_succ']; ring
      linarith
    have hpow : Tendsto (fun n : ℕ ↦ discBellmanVal K β L ν x + β ^ (n + 1) * M)
        atTop (𝓝 (discBellmanVal K β L ν x + 0 * M)) :=
      tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1 hβ.2).comp
        (tendsto_add_atTop_nat 1)).mul_const M)
    rw [zero_mul, add_zero] at hpow
    exact ge_of_tendsto hpow (Eventually.of_forall h_step_le)
  exact le_antisymm hle hge

/-- Stationary `(s, S)` optimality for the infinite-horizon discounted Bellman value function
`discBellmanVal`. -/
theorem discBellmanVal_sS_optimal {K β : ℝ} {L : ℝ → ℝ} {ν : Measure ℝ≥0}
    [IsProbabilityMeasure ν] (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (hL_nonneg : ∀ y, 0 ≤ L y) (hL_conv : ConvexOn ℝ Set.univ L)
    (hL_coercive : Tendsto L (cocompact ℝ) atTop) (hν_bdd : ∃ M : ℝ≥0, ∀ᵐ w ∂ν, w ≤ M) :
    ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ, (let y := if x < s then S else x
      x ≤ y ∧ discBellmanVal K β L ν x = (if x < y then K else 0) + L y +
          β * ∫ w : ℝ≥0, discBellmanVal K β L ν (y - (w : ℝ)) ∂ν ∧
        ∀ z ≥ x, discBellmanVal K β L ν x ≤ (if x < z then K else 0) + L z +
          β * ∫ w : ℝ≥0, discBellmanVal K β L ν (z - (w : ℝ)) ∂ν) := by
  obtain ⟨_, _, _, s, S, hsS, hatt⟩ := bellmanStep_sS_properties hK le_rfl ⟨hβ.1, hβ.2.le⟩
    hL_nonneg hL_conv (by simpa using hL_coercive) hν_bdd
    (discBellmanVal_isKConvex hK hβ hL_nonneg hL_conv hL_coercive hν_bdd)
    (discBellmanVal_continuous hK hβ hL_nonneg hL_conv hL_coercive hν_bdd)
    (discBellmanVal_nonneg hK hβ hL_nonneg hL_conv hL_coercive hν_bdd)
  refine ⟨s, S, hsS, fun x ↦ ?_⟩
  have h_eq := discBellmanVal_bellman_eq hK hβ hL_nonneg hL_conv hL_coercive hν_bdd x
  simpa [h_eq] using hatt x

end InfiniteHorizonDiscounted

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma sq_convexOn : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2) :=
  isKConvex_zero_iff_convexOn.mp ⟨le_rfl, fun x y z hxy hyz ↦ by
    have h0 : 0 ≤ (y - x) * (z - y) * (z - x) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz))
        (sub_nonneg.mpr (hxy.trans hyz))
    linarith [show (z - y) * x ^ 2 + (y - x) * z ^ 2 + (y - x) * 0 - (z - x) * y ^ 2 =
      (y - x) * (z - y) * (z - x) by ring]⟩

private lemma sq_tendsto_cocompact : Tendsto (fun y : ℝ ↦ y ^ 2) (cocompact ℝ) atTop :=
  ((tendsto_norm_cocompact_atTop (E := ℝ)).atTop_mul_atTop₀
    (tendsto_norm_cocompact_atTop (E := ℝ))).congr fun y ↦ by simp [Real.norm_eq_abs, sq]

/-- One-step `(s, S) = (-1, 0)` value function for `K = 1` and quadratic cost `L y = y ^ 2`. -/
noncomputable def oneStepSqVal (x : ℝ) : ℝ :=
  if x < -1 then 1 else x ^ 2

/-- Definitional unfolding of `oneStepSqVal`. -/
theorem oneStepSqVal_def (x : ℝ) : oneStepSqVal x = if x < -1 then 1 else x ^ 2 := rfl

/-- Exact computation of the 1-step Bellman value function for `K = 1`, `m = 0`, `β = 1/2`,
`L y = y ^ 2`, and `ν = Measure.dirac 1`. -/
theorem bellmanVal_one_sq_dirac (x : ℝ) :
    bellmanVal 1 0 (1 / 2) (fun _ y ↦ y ^ 2) (fun _ ↦ Measure.dirac (1 : ℝ≥0)) 1 0 x =
      oneStepSqVal x := by
  have hgK := (isKConvex_zero_iff_convexOn.mpr sq_convexOn).mono zero_le_one
  have hS : IsMinOn (fun y : ℝ ↦ y ^ 2) Set.univ 0 := fun y _ ↦ by
    simp only [Set.mem_ofPred_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg y
  have hs_eq : scarfThreshold 1 (fun y : ℝ ↦ y ^ 2) 0 = -1 := by
    refine le_antisymm (csInf_le (scarfSet_bddBelow 0 sq_tendsto_cocompact) (by norm_num))
      (le_csInf (scarfSet_nonempty zero_le_one) fun y ⟨hy0, hy2⟩ ↦ by nlinarith)
  have hval := sS_value_eq_sInf hgK (continuous_pow 2) sq_tendsto_cocompact hS x
  rw [hs_eq] at hval
  simp only [bellmanVal_succ 1 0 (1 / 2) _ _ Nat.zero_lt_one, bellmanVal_base, bellmanStep,
    integral_zero, mul_zero, add_zero, zero_mul]
  simpa [oneStepSqVal] using hval.symm

/-- `oneStepSqVal` is `1`-convex. -/
theorem isKConvex_one_oneStepSqVal : IsKConvex 1 oneStepSqVal := by
  have hconv := bellmanVal_zero_isKConvex (K := 1) (β := 1 / 2)
    (L := fun _ y ↦ y ^ 2) (ν := fun _ ↦ Measure.dirac (1 : ℝ≥0)) (N := 1) (k := 0)
    (Nat.zero_le 1) zero_le_one (by norm_num) (fun _ _ y ↦ sq_nonneg y)
    (fun _ _ ↦ sq_convexOn) (fun _ _ ↦ sq_tendsto_cocompact)
    (fun _ _ ↦ Measure.dirac.isProbabilityMeasure)
    (fun _ _ ↦ ⟨1, (ae_dirac_iff (measurableSet_le measurable_id measurable_const)).mpr le_rfl⟩)
  have heq : bellmanVal 1 0 (1 / 2) (fun _ y ↦ y ^ 2) (fun _ ↦ Measure.dirac (1 : ℝ≥0)) 1 0 =
      oneStepSqVal := funext bellmanVal_one_sq_dirac
  rwa [heq] at hconv

/-- `oneStepSqVal` is not `0`-convex, separating `1`-convexity from ordinary convexity. -/
theorem not_isKConvex_zero_oneStepSqVal : ¬ IsKConvex 0 oneStepSqVal := fun h ↦ by
  have hineq := h.ineq (x := -2) (y := -1) (z := 0) (by norm_num) (by norm_num)
  norm_num [oneStepSqVal] at hineq

/-- Non-vacuity witness for infinite-horizon discounted `(s, S)` optimality with `K = 1`,
`β = 1/2`, `L y = y ^ 2`, and `ν = Measure.dirac 1`. -/
theorem discBellmanVal_witness_sq_dirac :
    IsKConvex 1 (discBellmanVal 1 (1 / 2) (fun y ↦ y ^ 2) (Measure.dirac (1 : ℝ≥0))) ∧
      Continuous (discBellmanVal 1 (1 / 2) (fun y ↦ y ^ 2) (Measure.dirac (1 : ℝ≥0))) ∧
      (∀ x, discBellmanVal 1 (1 / 2) (fun y ↦ y ^ 2) (Measure.dirac (1 : ℝ≥0)) x =
        bellmanStep 1 0 (1 / 2) (fun y ↦ y ^ 2) (Measure.dirac (1 : ℝ≥0))
          (discBellmanVal 1 (1 / 2) (fun y ↦ y ^ 2) (Measure.dirac (1 : ℝ≥0))) x) ∧
      ∃ s S : ℝ, s ≤ S ∧ ∀ x : ℝ,
        (let y := if x < s then S else x
        x ≤ y ∧
          discBellmanVal 1 (1 / 2) (fun y ↦ y ^ 2) (Measure.dirac (1 : ℝ≥0)) x =
            (if x < y then 1 else 0) + y ^ 2 +
              (1 / 2) * ∫ w : ℝ≥0, discBellmanVal 1 (1 / 2) (fun y ↦ y ^ 2)
                (Measure.dirac (1 : ℝ≥0)) (y - (w : ℝ)) ∂(Measure.dirac (1 : ℝ≥0))) := by
  have hβ : (1 / 2 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hν : ∃ M : ℝ≥0, ∀ᵐ w ∂(Measure.dirac (1 : ℝ≥0)), w ≤ M :=
    ⟨1, (ae_dirac_iff (measurableSet_le measurable_id measurable_const)).mpr le_rfl⟩
  obtain ⟨s, S, hsS, hopt⟩ := discBellmanVal_sS_optimal (K := 1) (β := 1 / 2)
    (L := fun y : ℝ ↦ y ^ 2) (ν := Measure.dirac (1 : ℝ≥0))
    zero_le_one hβ sq_nonneg sq_convexOn sq_tendsto_cocompact hν
  exact ⟨discBellmanVal_isKConvex zero_le_one hβ sq_nonneg sq_convexOn sq_tendsto_cocompact hν,
    discBellmanVal_continuous zero_le_one hβ sq_nonneg sq_convexOn sq_tendsto_cocompact hν,
    discBellmanVal_bellman_eq zero_le_one hβ sq_nonneg sq_convexOn sq_tendsto_cocompact hν,
    s, S, hsS, fun x ↦ ⟨(hopt x).1, (hopt x).2.1⟩⟩

end Witnesses

end Optimization.InventoryControl
