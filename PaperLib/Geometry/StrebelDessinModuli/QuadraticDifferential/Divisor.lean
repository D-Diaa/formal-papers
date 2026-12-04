module

public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Defs
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Meromorphy, Order Calculus, and Weil Divisors of Quadratic Differentials

Chart-independent meromorphy, holomorphy, and meromorphic order (`MeromorphicAt`, `HolomorphicAt`,
`order`) for quadratic differentials on Riemann surfaces, the global holomorphic space
`holomorphicQuadraticDifferentials`, the pullback order formula `m • ord + 2(m - 1)`, Weil divisors
and canonical degree `deg div(q) = 2 * deg K`, and vanishing of holomorphic quadratic differentials
on `OnePoint ℂ`.

## Main declarations

* `TauCeti.RiemannSurface.QuadraticDifferential.MeromorphicAt`,
  `TauCeti.RiemannSurface.QuadraticDifferential.HolomorphicAt`,
  `TauCeti.RiemannSurface.QuadraticDifferential.order`,
  `TauCeti.RiemannSurface.holomorphicQuadraticDifferentials`.
* `TauCeti.RiemannSurface.QuadraticDifferential.order_pullback`,
  `TauCeti.RiemannSurface.QuadraticDifferential.divisor`,
  `TauCeti.RiemannSurface.QuadraticDifferential.poleFinset`,
  `TauCeti.RiemannSurface.QuadraticDifferential.zeroFinset`,
  `TauCeti.RiemannSurface.QuadraticDifferential.zeroOrders`,
  `TauCeti.RiemannSurface.QuadraticDifferential.degree_divisor_eq_two_mul_canonical`,
  `TauCeti.RiemannSurface.QuadraticDifferential.degree_divisor_sphere`,
  `TauCeti.RiemannSurface.holomorphicQuadraticDifferentials_sphere_eq_bot`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open AlgebraicGeometry WeilDivisor

/-! ### Meromorphy, holomorphy, and order calculus -/

namespace QuadraticDifferential

section MeromorphyAndOrder

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {q q₁ q₂ : QuadraticDifferential X} {e e' : OpenPartialHomeomorph X ℂ} {x : X}

omit [ChartedSpace ℂ X] in
private theorem transition_apply (hx' : x ∈ e'.source) : (e ∘ e'.symm) (e' x) = e x := by
  simp [e'.left_inv hx']

private theorem meromorphicAt_coeff_of_meromorphicAt
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : _root_.MeromorphicAt (q.coeff e) (e x)) :
    _root_.MeromorphicAt (q.coeff e') (e' x) := by
  have hψ := TauCeti.analyticAt_symm_trans he' he hx' hx
  rw [← transition_apply hx'] at h
  exact ((h.comp_analyticAt hψ).mul (hψ.deriv.pow 2).meromorphicAt).congr
    ((q.coeff_eventuallyEq he he' hx hx').symm.filter_mono nhdsWithin_le_nhds)

private theorem analyticAt_coeff_of_analyticAt
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (h : AnalyticAt ℂ (q.coeff e) (e x)) :
    AnalyticAt ℂ (q.coeff e') (e' x) := by
  have hψ := TauCeti.analyticAt_symm_trans he' he hx' hx
  rw [← transition_apply hx'] at h
  exact ((h.comp hψ).mul (hψ.deriv.pow 2)).congr (q.coeff_eventuallyEq he he' hx hx').symm

private theorem meromorphicOrderAt_coeff_eq (q : QuadraticDifferential X)
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (he' : e' ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    _root_.meromorphicOrderAt (q.coeff e') (e' x) =
      _root_.meromorphicOrderAt (q.coeff e) (e x) := by
  by_cases h : _root_.MeromorphicAt (q.coeff e) (e x)
  · have hψ := TauCeti.analyticAt_symm_trans he' he hx' hx
    have hψ' := TauCeti.deriv_symm_trans_ne_zero he' he hx' hx
    have hψ2 : AnalyticAt ℂ ((deriv (e ∘ e'.symm)) ^ 2) (e' x) := hψ.deriv.pow 2
    rw [← transition_apply hx'] at h
    rw [_root_.meromorphicOrderAt_congr
        ((q.coeff_eventuallyEq he he' hx hx').filter_mono nhdsWithin_le_nhds),
      _root_.meromorphicOrderAt_mul (h.comp_analyticAt hψ) hψ2.meromorphicAt,
      meromorphicOrderAt_comp_of_deriv_ne_zero hψ hψ', hψ2.meromorphicOrderAt_eq,
      analyticOrderAt_eq_zero.2
        (Or.inr (show ((deriv (e ∘ e'.symm)) ^ 2) (e' x) ≠ 0 from pow_ne_zero 2 hψ')),
      transition_apply hx']
    simp
  · rw [_root_.meromorphicOrderAt_of_not_meromorphicAt h,
      _root_.meromorphicOrderAt_of_not_meromorphicAt
        fun h' ↦ h (meromorphicAt_coeff_of_meromorphicAt he' he hx' hx h')]

/-- A quadratic differential `q` is **meromorphic at `x`** if its preferred-chart coefficient is
meromorphic at `chartAt ℂ x x`. -/
def MeromorphicAt (q : QuadraticDifferential X) (x : X) : Prop :=
  _root_.MeromorphicAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x)

/-- A quadratic differential `q` is **holomorphic at `x`** if its preferred-chart coefficient is
complex analytic at `chartAt ℂ x x`. -/
def HolomorphicAt (q : QuadraticDifferential X) (x : X) : Prop :=
  AnalyticAt ℂ (q.coeff (chartAt ℂ x)) (chartAt ℂ x x)

/-- The **meromorphic order** `ord_x(q) ∈ WithTop ℤ` of a quadratic differential `q` at `x`. -/
def order (q : QuadraticDifferential X) (x : X) : WithTop ℤ :=
  _root_.meromorphicOrderAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x)

/-- Definitional characterization of `QuadraticDifferential.MeromorphicAt`. -/
theorem meromorphicAt_def (q : QuadraticDifferential X) (x : X) :
    q.MeromorphicAt x ↔ _root_.MeromorphicAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) := Iff.rfl

/-- Definitional characterization of `QuadraticDifferential.HolomorphicAt`. -/
theorem holomorphicAt_def (q : QuadraticDifferential X) (x : X) :
    q.HolomorphicAt x ↔ AnalyticAt ℂ (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) := Iff.rfl

/-- Definitional formula for `QuadraticDifferential.order`. -/
theorem order_def (q : QuadraticDifferential X) (x : X) :
    q.order x = _root_.meromorphicOrderAt (q.coeff (chartAt ℂ x)) (chartAt ℂ x x) := rfl

/-- **Chart independence of meromorphy.** -/
theorem meromorphicAt_iff_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    q.MeromorphicAt x ↔ _root_.MeromorphicAt (q.coeff e) (e x) :=
  ⟨meromorphicAt_coeff_of_meromorphicAt (chart_mem_maximalAtlas x) he (mem_chart_source ℂ x) hx,
    meromorphicAt_coeff_of_meromorphicAt he (chart_mem_maximalAtlas x) hx (mem_chart_source ℂ x)⟩

/-- **Chart independence of holomorphy.** -/
theorem holomorphicAt_iff_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    q.HolomorphicAt x ↔ AnalyticAt ℂ (q.coeff e) (e x) :=
  ⟨analyticAt_coeff_of_analyticAt (chart_mem_maximalAtlas x) he (mem_chart_source ℂ x) hx,
    analyticAt_coeff_of_analyticAt he (chart_mem_maximalAtlas x) hx (mem_chart_source ℂ x)⟩

/-- **Chart independence of the order.** -/
theorem order_eq_of_mem_maximalAtlas [IsManifold 𝓘(ℂ) 1 X]
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    q.order x = _root_.meromorphicOrderAt (q.coeff e) (e x) :=
  (meromorphicOrderAt_coeff_eq q (chart_mem_maximalAtlas x) he (mem_chart_source ℂ x) hx).symm

/-- Every holomorphic quadratic differential at `x` is meromorphic at `x`. -/
theorem HolomorphicAt.meromorphicAt (h : q.HolomorphicAt x) : q.MeromorphicAt x :=
  AnalyticAt.meromorphicAt h

/-- Every holomorphic quadratic differential at `x` has nonnegative order at `x`. -/
theorem HolomorphicAt.order_nonneg (h : q.HolomorphicAt x) : 0 ≤ q.order x :=
  AnalyticAt.meromorphicOrderAt_nonneg h

/-- Quadratic differentials agreeing on a punctured neighbourhood of `x` have preferred-chart
coefficients agreeing on a punctured neighbourhood of `chartAt ℂ x x`. -/
theorem coeff_chartAt_eventuallyEq (h : ∀ᶠ y in 𝓝[≠] x, q₁ y = q₂ y) :
    q₁.coeff (chartAt ℂ x) =ᶠ[𝓝[≠] (chartAt ℂ x x)] q₂.coeff (chartAt ℂ x) :=
  ((TauCeti.tendsto_chartAt_symm_nhdsNE x).eventually h).mono fun z hz ↦ by
    rw [coeff_def, coeff_def, hz]

/-- Meromorphy at `x` is preserved under agreement on a punctured neighbourhood of `x`. -/
theorem MeromorphicAt.congr (hq : q₁.MeromorphicAt x) (h : ∀ᶠ y in 𝓝[≠] x, q₁ y = q₂ y) :
    q₂.MeromorphicAt x := _root_.MeromorphicAt.congr hq (coeff_chartAt_eventuallyEq h)

/-- Meromorphic order at `x` depends only on the germ of `q` on a punctured neighbourhood of
`x`. -/
theorem order_congr (h : ∀ᶠ y in 𝓝[≠] x, q₁ y = q₂ y) : q₁.order x = q₂.order x :=
  _root_.meromorphicOrderAt_congr (coeff_chartAt_eventuallyEq h)

/-- Holomorphy at `x` is preserved under agreement on a neighbourhood of `x`. -/
theorem HolomorphicAt.congr (hq : q₁.HolomorphicAt x) (h : ∀ᶠ y in 𝓝 x, q₁ y = q₂ y) :
    q₂.HolomorphicAt x :=
  AnalyticAt.congr hq ((((chartAt ℂ x).continuousAt_symm
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).eventually
      (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).mono
    fun z hz ↦ by rw [coeff_def, coeff_def, hz])

/-- By convention, a quadratic differential that is not meromorphic at `x` has order `0` at
`x`. -/
theorem order_of_not_meromorphicAt (hq : ¬ q.MeromorphicAt x) : q.order x = 0 :=
  _root_.meromorphicOrderAt_of_not_meromorphicAt hq

/-- The zero quadratic differential is holomorphic at every point `x`. -/
@[simp]
theorem holomorphicAt_zero (x : X) : (0 : QuadraticDifferential X).HolomorphicAt x := by
  rw [holomorphicAt_def, coeff_zero]; exact analyticAt_const

/-- The zero quadratic differential has order `⊤` at every point `x`. -/
@[simp, grind =]
theorem order_zero (x : X) : (0 : QuadraticDifferential X).order x = ⊤ := by
  rw [order_def, coeff_zero]
  exact _root_.meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ ↦ rfl)

/-- The zero quadratic differential is meromorphic at every point `x`. -/
@[simp]
theorem meromorphicAt_zero (x : X) : (0 : QuadraticDifferential X).MeromorphicAt x :=
  (holomorphicAt_zero x).meromorphicAt

/-- The sum of two meromorphic quadratic differentials at `x` is meromorphic at `x`. -/
theorem MeromorphicAt.add (hq₁ : q₁.MeromorphicAt x) (hq₂ : q₂.MeromorphicAt x) :
    (q₁ + q₂).MeromorphicAt x := _root_.MeromorphicAt.add hq₁ hq₂

/-- The negation of a meromorphic quadratic differential at `x` is meromorphic at `x`. -/
theorem MeromorphicAt.neg (hq : q.MeromorphicAt x) : (-q).MeromorphicAt x :=
  _root_.MeromorphicAt.neg hq

/-- The difference of two meromorphic quadratic differentials at `x` is meromorphic at `x`. -/
theorem MeromorphicAt.sub (hq₁ : q₁.MeromorphicAt x) (hq₂ : q₂.MeromorphicAt x) :
    (q₁ - q₂).MeromorphicAt x := _root_.MeromorphicAt.sub hq₁ hq₂

/-- Constant complex scalar multiplication preserves meromorphy at `x`. -/
theorem MeromorphicAt.const_smul (hq : q.MeromorphicAt x) (c : ℂ) :
    (c • q).MeromorphicAt x := _root_.MeromorphicAt.const_smul hq c

/-- Scaling a meromorphic quadratic differential by a meromorphic function preserves meromorphy. -/
theorem MeromorphicAt.smul {f : X → ℂ} (hf : RiemannSurface.MeromorphicAt f x)
    (hq : q.MeromorphicAt x) : (f • q).MeromorphicAt x := by
  rw [meromorphicAt_def, coeff_smul]
  exact ((RiemannSurface.meromorphicAt_def f x).1 hf).mul hq

/-- The sum of two holomorphic quadratic differentials at `x` is holomorphic at `x`. -/
theorem HolomorphicAt.add (hq₁ : q₁.HolomorphicAt x) (hq₂ : q₂.HolomorphicAt x) :
    (q₁ + q₂).HolomorphicAt x := AnalyticAt.add hq₁ hq₂

/-- The negation of a holomorphic quadratic differential at `x` is holomorphic at `x`. -/
theorem HolomorphicAt.neg (hq : q.HolomorphicAt x) : (-q).HolomorphicAt x := AnalyticAt.neg hq

/-- The difference of two holomorphic quadratic differentials at `x` is holomorphic at `x`. -/
theorem HolomorphicAt.sub (hq₁ : q₁.HolomorphicAt x) (hq₂ : q₂.HolomorphicAt x) :
    (q₁ - q₂).HolomorphicAt x := AnalyticAt.sub hq₁ hq₂

/-- Constant complex scalar multiplication preserves holomorphy at `x`. -/
theorem HolomorphicAt.const_smul (hq : q.HolomorphicAt x) (c : ℂ) :
    (c • q).HolomorphicAt x := by
  rw [holomorphicAt_def, coeff_const_smul]; exact AnalyticAt.const_smul hq

/-- The tensor product of meromorphic `1`-forms is meromorphic. -/
theorem meromorphicAt_tensorProd {ω η : OneForm X}
    (hω : ω.MeromorphicAt x) (hη : η.MeromorphicAt x) :
    (ω.tensorProd η).MeromorphicAt x := by
  rw [meromorphicAt_def, coeff_tensorProd]
  exact ((OneForm.meromorphicAt_def ω x).1 hω).mul ((OneForm.meromorphicAt_def η x).1 hη)

/-- The quadratic square of a meromorphic `1`-form is meromorphic. -/
theorem meromorphicAt_sq {ω : OneForm X} (hω : ω.MeromorphicAt x) : ω.sq.MeromorphicAt x :=
  meromorphicAt_tensorProd hω hω

/-- Ultrametric inequality for meromorphic order:
`min (q₁.order x) (q₂.order x) ≤ (q₁ + q₂).order x`. -/
theorem order_add (hq₁ : q₁.MeromorphicAt x) (hq₂ : q₂.MeromorphicAt x) :
    min (q₁.order x) (q₂.order x) ≤ (q₁ + q₂).order x :=
  _root_.meromorphicOrderAt_add hq₁ hq₂

/-- Negating a quadratic differential leaves its meromorphic order at `x` unchanged. -/
@[simp, grind =]
theorem order_neg : (-q).order x = q.order x := (_root_.meromorphicOrderAt_neg).symm

/-- Multiplying by a nonzero complex constant leaves the order unchanged. -/
theorem order_const_smul {c : ℂ} (hc : c ≠ 0) : (c • q).order x = q.order x :=
  _root_.meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc

/-- **`ord_x(f • q) = ord_x(f) + ord_x(q)`.** -/
theorem order_smul {f : X → ℂ} (hf : RiemannSurface.MeromorphicAt f x)
    (hq : q.MeromorphicAt x) :
    (f • q).order x = RiemannSurface.meromorphicOrderAt f x + q.order x := by
  rw [order_def, coeff_smul,
    _root_.meromorphicOrderAt_mul ((RiemannSurface.meromorphicAt_def f x).1 hf) hq,
    RiemannSurface.meromorphicOrderAt_def, order_def]

/-- **`ord_x(ω ⊗ η) = ord_x(ω) + ord_x(η)`.** -/
theorem order_tensorProd {ω η : OneForm X}
    (hω : ω.MeromorphicAt x) (hη : η.MeromorphicAt x) :
    (ω.tensorProd η).order x = ω.order x + η.order x := by
  rw [order_def, coeff_tensorProd,
    _root_.meromorphicOrderAt_mul ((OneForm.meromorphicAt_def ω x).1 hω)
      ((OneForm.meromorphicAt_def η x).1 hη),
    OneForm.order_def, OneForm.order_def]

/-- **`ord_x(ω^{\otimes 2}) = 2 • ord_x(ω)`.** -/
theorem order_sq {ω : OneForm X} (hω : ω.MeromorphicAt x) :
    ω.sq.order x = 2 • ω.order x := by
  rw [OneForm.sq_def, order_tensorProd hω hω, two_nsmul]

/-- The quadratic square of a meromorphic `1`-form of finite order at `x` has finite order at
`x`. -/
theorem order_sq_ne_top {ω : OneForm X} (hω : ω.MeromorphicAt x) (hx : ω.order x ≠ ⊤) :
    ω.sq.order x ≠ ⊤ := by
  rw [order_sq hω, two_nsmul]; exact WithTop.add_ne_top.2 ⟨hx, hx⟩

private theorem apply_eq_zero_of_coeff_eq_zero (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {y : X}
    (hy : y ∈ e.source) (hc : q.coeff e (e y) = 0) : q y = 0 := by
  have h0 := (coeff_eq_iff q he hy).1 hc
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simpa using (congrArg (fun B ↦ B v w) h0).symm

/-- A quadratic differential of infinite order at `x` vanishes on a punctured neighbourhood. -/
theorem eventually_apply_eq_zero_of_order_eq_top [IsManifold 𝓘(ℂ) 1 X] (hx : q.order x = ⊤) :
    ∀ᶠ y in 𝓝[≠] x, q y = 0 := by
  filter_upwards [(TauCeti.tendsto_chartAt_nhdsNE x).eventually (meromorphicOrderAt_eq_top_iff.1
      (by rwa [order_def] at hx)),
    nhdsWithin_le_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
    with y hy hys
  exact apply_eq_zero_of_coeff_eq_zero (chart_mem_maximalAtlas x) hys hy

private theorem apply_eq_zero_of_holomorphicAt_of_order_eq_top [IsManifold 𝓘(ℂ) 1 X]
    {z : X} (hqz : q.HolomorphicAt z) (hz : q.order z = ⊤) : q z = 0 :=
  apply_eq_zero_of_coeff_eq_zero (chart_mem_maximalAtlas z) (mem_chart_source ℂ z)
    (tendsto_nhds_unique_of_eventuallyEq
      (hqz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.mono_left nhdsWithin_le_nhds)
      (coeff_chartAt_eventuallyEq (q₂ := 0) (eventually_apply_eq_zero_of_order_eq_top hz)))

/-- On a connected Riemann surface, a nonzero global holomorphic quadratic differential has finite
order at every point. -/
theorem order_ne_top_of_forall_holomorphicAt_of_ne_zero [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    (hq : ∀ y, q.HolomorphicAt y) (hne : q ≠ 0) (x : X) : q.order x ≠ ⊤ := by
  intro htop; apply hne; funext y
  have hclopen : IsClopen {z : X | q.order z = ⊤} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_),
      isOpen_iff_mem_nhds.2 fun z hz ↦ ?_⟩
    · have han : AnalyticAt ℂ (q.coeff (chartAt ℂ z)) (chartAt ℂ z z) := hq z
      have hev_ne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero han.meromorphicAt).mp
        (by rwa [← order_def])
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 han.eventually_analyticAt
      have hb_mem := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := chartAt ℂ z z) hr)
      have han_on : AnalyticOnNhd ℂ (q.coeff (chartAt ℂ z)) (Metric.ball (chartAt ℂ z z) r) :=
        fun w hw ↦ hball (Metric.mem_ball.1 hw)
      filter_upwards [((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).eventually hb_mem,
        (chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)] with z' hz'B hz's htop'
      have htop'' : q.order z' = ⊤ := htop'
      rw [order_eq_of_mem_maximalAtlas (chart_mem_maximalAtlas z) hz's,
        meromorphicOrderAt_eq_top_iff] at htop''
      have heq0 := ((han_on _ hz'B).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        continuousAt_const).mp htop''
      have hall0 := han_on.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        Metric.isPreconnected_ball hz'B heq0
      obtain ⟨w, hw⟩ := (hev_ne.and (nhdsWithin_le_nhds hb_mem)).exists
      exact hw.1 (hall0 hw.2)
    · have hev0 := eventually_apply_eq_zero_of_order_eq_top hz
      have h0at := apply_eq_zero_of_holomorphicAt_of_order_eq_top (hq z) hz
      have hev_nhds : ∀ᶠ y' in 𝓝 z, q y' = 0 := by
        rw [eventually_nhdsWithin_iff] at hev0
        filter_upwards [hev0] with y' hy'
        rcases eq_or_ne y' z with rfl | hne'
        · exact h0at
        · exact hy' hne'
      filter_upwards [hev_nhds.eventually_nhds] with z' hz'
      exact (order_congr (q₂ := 0) (hz'.filter_mono nhdsWithin_le_nhds)).trans (order_zero z')
  exact apply_eq_zero_of_holomorphicAt_of_order_eq_top (hq y)
    (eq_univ_iff_forall.1 (hclopen.eq_univ ⟨x, htop⟩) y)

end MeromorphyAndOrder

end QuadraticDifferential

/-- The complex vector space $H^0(X, K_X^{\otimes 2})$ of global **holomorphic quadratic
differentials** on a Riemann surface `X`. -/
def holomorphicQuadraticDifferentials (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    Submodule ℂ (QuadraticDifferential X) where
  carrier := {q | ∀ x, q.HolomorphicAt x}
  zero_mem' := QuadraticDifferential.holomorphicAt_zero
  add_mem' hq₁ hq₂ x := (hq₁ x).add (hq₂ x)
  smul_mem' c _ hq x := (hq x).const_smul c

/-- Membership characterization for `holomorphicQuadraticDifferentials`. -/
@[simp]
theorem mem_holomorphicQuadraticDifferentials {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {q : QuadraticDifferential X} :
    q ∈ holomorphicQuadraticDifferentials X ↔ ∀ x, q.HolomorphicAt x := Iff.rfl

/-! ### Pullback order formula, Weil divisors, and canonical degree -/

namespace QuadraticDifferential

section PullbackOrder

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
private theorem meromorphicAt_coeff_chartRepresentative {q : QuadraticDifferential Y}
    {φ : X → Y} {x : X} (hq : q.MeromorphicAt (φ x)) :
    _root_.MeromorphicAt (q.coeff (chartAt ℂ (φ x)))
      (((chartAt ℂ (φ x) ∘ φ) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
  simpa only [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using
    (meromorphicAt_def q (φ x)).mp hq

/-- Pullback along a map holomorphic near `x` preserves meromorphy of a quadratic differential. -/
theorem MeromorphicAt.pullback {q : QuadraticDifferential Y} {φ : X → Y} {x : X}
    (hq : q.MeromorphicAt (φ x)) (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) :
    (q.pullback φ).MeromorphicAt x := by
  have hg := analyticAt_chartAt_comp_comp_chartAt_symm hf
  exact (meromorphicAt_def _ x).mpr <|
    (((meromorphicAt_coeff_chartRepresentative hq).comp_analyticAt hg).mul
      (hg.deriv.pow 2).meromorphicAt).congr
        ((q.coeff_pullback_eventuallyEq hf).symm.filter_mono nhdsWithin_le_nhds)

private theorem nsmul_eq_mul_natCast {m : ℕ} {a : WithTop ℤ} (hm : m ≠ 0) :
    m • a = a * (m : WithTop ℤ) := by
  cases a with
  | top =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hm)
    rw [succ_nsmul, WithTop.add_top, WithTop.top_mul (by exact_mod_cast hm)]
  | coe z =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_natCast, ← WithTop.coe_mul, nsmul_eq_mul, mul_comm]

/-- **Pullback order formula for quadratic differentials.** If `φ : X → Y` is holomorphic and
nonconstant near `x` with local multiplicity `m = localMultiplicity φ x`, and `q` is meromorphic at
`φ x`, then `(q.pullback φ).order x = m • q.order (φ x) + ↑(2 * (m : ℤ) - 2)`. -/
theorem order_pullback {q : QuadraticDifferential Y} {φ : X → Y} {x : X}
    (hq : q.MeromorphicAt (φ x)) (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hnc : ¬ EventuallyConst φ (𝓝 x)) :
    (q.pullback φ).order x =
      localMultiplicity φ x • q.order (φ x) + ↑(2 * (localMultiplicity φ x : ℤ) - 2) := by
  let g := (chartAt ℂ (φ x) ∘ φ) ∘ (chartAt ℂ x).symm
  have hg : AnalyticAt ℂ g (chartAt ℂ x x) := analyticAt_chartAt_comp_comp_chartAt_symm hf
  have hm_ne : localMultiplicity φ x ≠ 0 :=
    Nat.pos_iff_ne_zero.1 ((localMultiplicity_pos_iff hf).2 hnc)
  have hpos : (localMultiplicity φ x : ℤ) ≠ 0 := by exact_mod_cast hm_ne
  have hgorder : _root_.meromorphicOrderAt (fun z ↦ g z - g (chartAt ℂ x x))
      (chartAt ℂ x x) = (localMultiplicity φ x : ℤ) := by
    have hgsub : AnalyticAt ℂ (fun z ↦ g z - g (chartAt ℂ x x)) (chartAt ℂ x x) :=
      hg.sub analyticAt_const
    rw [hgsub.meromorphicOrderAt_eq]
    simp only [g, comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x),
      ← natCast_localMultiplicity hf.self_of_nhds.continuousAt hnc, ENat.map_natCast]
  have hgnc := not_eventuallyConst_chartAt_comp_comp_chartAt_symm hf hnc
  have hq' := meromorphicAt_coeff_chartRepresentative hq
  have hderiv : _root_.meromorphicOrderAt (deriv g) (chartAt ℂ x x) =
      (((localMultiplicity φ x : ℤ) - 1 : ℤ) : WithTop ℤ) := by
    have hd : deriv (fun z ↦ g z - g (chartAt ℂ x x)) = deriv g :=
      funext fun _ ↦ deriv_sub_const _
    rw [← hd]; exact _root_.meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hpos) hgorder
  have hderiv_sq : _root_.meromorphicOrderAt ((deriv g) ^ 2) (chartAt ℂ x x) =
      ↑(2 * (localMultiplicity φ x : ℤ) - 2) := by
    rw [sq (deriv g), _root_.meromorphicOrderAt_mul hg.deriv.meromorphicAt hg.deriv.meromorphicAt,
      hderiv, ← WithTop.coe_add]; congr 1; ring
  rw [order_def, _root_.meromorphicOrderAt_congr
      ((q.coeff_pullback_eventuallyEq hf).filter_mono nhdsWithin_le_nhds),
    _root_.meromorphicOrderAt_mul (hq'.comp_analyticAt hg) (hg.deriv.pow 2).meromorphicAt,
    hq'.meromorphicOrderAt_comp hg hgnc, hderiv_sq, nsmul_eq_mul_natCast hm_ne]
  simp only [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x),
    ← natCast_localMultiplicity hf.self_of_nhds.continuousAt hnc, ENat.map_natCast,
    WithTop.coe_natCast, order_def]

/-- Integer-valued specialization of `order_pullback` when `q.order (φ x) = (k : ℤ)`. -/
theorem order_pullback_of_eq_int {q : QuadraticDifferential Y} {φ : X → Y} {x : X} {k : ℤ}
    (hq : q.MeromorphicAt (φ x)) (hk : q.order (φ x) = (k : ℤ))
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) (hnc : ¬ EventuallyConst φ (𝓝 x)) :
    (q.pullback φ).order x =
      (((localMultiplicity φ x : ℤ) * k + (2 * (localMultiplicity φ x : ℤ) - 2) : ℤ) :
        WithTop ℤ) := by
  rw [order_pullback hq hf hnc, hk, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add]

/-- Pulling back a finite-order meromorphic quadratic differential along a locally nonconstant
holomorphic map yields finite order. -/
theorem order_pullback_ne_top {q : QuadraticDifferential Y} {φ : X → Y} {x : X}
    (hq : q.MeromorphicAt (φ x)) (hq₀ : q.order (φ x) ≠ ⊤)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y)
    (hnc : ¬ EventuallyConst φ (𝓝 x)) : (q.pullback φ).order x ≠ ⊤ := by
  lift q.order (φ x) to ℤ using hq₀ with k hk
  rw [order_pullback_of_eq_int hq hk.symm hf hnc]; exact WithTop.coe_ne_top

end PullbackOrder

section RatioAndDivisor

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {q q₁ q₂ : QuadraticDifferential X} {e : OpenPartialHomeomorph X ℂ} {x : X}

private def ratio (q₁ q₂ : QuadraticDifferential X) (x : X) : ℂ :=
  q₁.coeff (chartAt ℂ x) (chartAt ℂ x x) / q₂.coeff (chartAt ℂ x) (chartAt ℂ x x)

private theorem ratio_comp_chartAt_symm_eventuallyEq [IsManifold 𝓘(ℂ) 1 X] :
    ratio q₁ q₂ ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)]
      q₁.coeff (chartAt ℂ x) / q₂.coeff (chartAt ℂ x) := by
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds
    ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
  have hy := (chartAt ℂ x).map_target hz
  have hcy := mem_chart_source ℂ ((chartAt ℂ x).symm z)
  rw [comp_apply, ratio, q₁.coeff_eq_coeff_mul_deriv_sq (chart_mem_maximalAtlas x)
      (chart_mem_maximalAtlas _) hy hcy,
    q₂.coeff_eq_coeff_mul_deriv_sq (chart_mem_maximalAtlas x) (chart_mem_maximalAtlas _) hy hcy,
    mul_div_mul_right _ _ (pow_ne_zero 2 (TauCeti.deriv_symm_trans_ne_zero
      (chart_mem_maximalAtlas _) (chart_mem_maximalAtlas x) hcy hy)),
    (chartAt ℂ x).right_inv hz, Pi.div_apply]

private theorem meromorphicAt_ratio [IsManifold 𝓘(ℂ) 1 X]
    (hq₁ : q₁.MeromorphicAt x) (hq₂ : q₂.MeromorphicAt x) :
    RiemannSurface.MeromorphicAt (ratio q₁ q₂) x :=
  (RiemannSurface.meromorphicAt_def _ x).mpr <|
    (((meromorphicAt_def q₁ x).1 hq₁).div ((meromorphicAt_def q₂ x).1 hq₂)).congr
      (ratio_comp_chartAt_symm_eventuallyEq.symm.filter_mono nhdsWithin_le_nhds)

private theorem meromorphicOrderAt_ratio_add_order [IsManifold 𝓘(ℂ) 1 X]
    (hq₁ : q₁.MeromorphicAt x) (hq₂ : q₂.MeromorphicAt x) (hq₂₀ : q₂.order x ≠ ⊤) :
    RiemannSurface.meromorphicOrderAt (ratio q₁ q₂) x + q₂.order x = q₁.order x := by
  rw [RiemannSurface.meromorphicOrderAt_def, _root_.meromorphicOrderAt_congr
      (ratio_comp_chartAt_symm_eventuallyEq.filter_mono nhdsWithin_le_nhds),
    _root_.meromorphicOrderAt_div ((meromorphicAt_def q₁ x).1 hq₁)
      ((meromorphicAt_def q₂ x).1 hq₂), ← order_def, ← order_def]
  generalize q₁.order x = a at *; lift q₂.order x to ℤ using hq₂₀ with b
  cases a with
  | top => simp
  | coe a => norm_cast; simp

/-- Near a point where it is meromorphic, a quadratic differential has order `0` or `⊤` on a
punctured neighbourhood. -/
theorem MeromorphicAt.eventually_order_eq_zero_or_top [IsManifold 𝓘(ℂ) 1 X]
    (hq : q.MeromorphicAt x) : ∀ᶠ y in 𝓝[≠] x, q.order y = 0 ∨ q.order y = ⊤ := by
  set c := chartAt ℂ x
  have hcx := mem_chart_source ℂ x
  obtain ⟨U, hU, hpU, hUo⟩ : ∃ U : Set ℂ, MeromorphicOn (q.coeff c) U ∧ c x ∈ U ∧ IsOpen U := by
    obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1
      (eventually_nhdsWithin_iff.1 ((meromorphicAt_def q x).1 hq).eventually_analyticAt)
    refine ⟨V, fun z hz ↦ ?_, hpV, hVo⟩
    rcases eq_or_ne z (c x) with rfl | hne
    · exact (meromorphicAt_def q x).1 hq
    · exact (hV hz hne).meromorphicAt
  have hS := mem_codiscreteWithin.1
    hU.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top (c x) hpU
  rw [disjoint_principal_right] at hS
  have hev : ∀ᶠ z in 𝓝[≠] c x, _root_.meromorphicOrderAt (q.coeff c) z = 0 ∨
      _root_.meromorphicOrderAt (q.coeff c) z = ⊤ := by
    filter_upwards [hS, nhdsWithin_le_nhds (hUo.mem_nhds hpU)] with z hz hzU
    simpa [hzU, or_iff_not_imp_left] using hz
  filter_upwards [(TauCeti.tendsto_chartAt_nhdsNE x).eventually hev,
    nhdsWithin_le_nhds (c.open_source.mem_nhds hcx)] with y hy hys
  rwa [order_eq_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hys]

/-- For an everywhere-meromorphic quadratic differential `q`, the set of points where `q.order`
is `0` or `⊤` belongs to `codiscrete X`. -/
theorem setOf_order_eq_zero_or_top_mem_codiscrete [IsManifold 𝓘(ℂ) 1 X]
    (hq : ∀ x, q.MeromorphicAt x) : {y | q.order y = 0 ∨ q.order y = ⊤} ∈ codiscrete X :=
  mem_codiscrete_iff_forall_mem_nhdsNE.2 fun x ↦ (hq x).eventually_order_eq_zero_or_top

section Compact

variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]

/-- On a compact Riemann surface, the finite nonzero orders of an everywhere-meromorphic quadratic
differential have finite support. -/
theorem finite_support_untop₀_order (hq : ∀ x, q.MeromorphicAt x) :
    (support fun x ↦ (q.order x).untop₀).Finite := by
  refine (mem_cofinite.1 (cofinite_le_codiscrete
    (setOf_order_eq_zero_or_top_mem_codiscrete hq))).subset fun y hy ↦ ?_
  simpa [WithTop.untop₀_eq_zero] using hy

/-- The **Weil divisor** `div(q) = ∑_x ord_x(q) · [x]` of a quadratic differential on a compact
Riemann surface (taking the junk value `0` when `q` is not meromorphic everywhere, and assigning
coefficient `0` to points of order `⊤`). -/
def divisor (q : QuadraticDifferential X) : WeilDivisor X := by
  classical
  exact if hq : ∀ x, q.MeromorphicAt x then
    Finsupp.ofSupportFinite (fun x ↦ (q.order x).untop₀) (finite_support_untop₀_order hq)
  else 0

/-- For an everywhere-meromorphic quadratic differential `q`, the coefficient of `q.divisor` at `x`
is `(q.order x).untop₀`. -/
theorem coeff_divisor (hq : ∀ x, q.MeromorphicAt x) (x : X) :
    WeilDivisor.coeff q.divisor x = (q.order x).untop₀ := by
  classical rw [divisor, dite_eq_left hq]; rfl

/-- When `q` is everywhere meromorphic and has finite order at `x`, the integer coefficient of
`q.divisor` at `x` coerces to `q.order x`. -/
theorem coe_coeff_divisor (hq : ∀ x, q.MeromorphicAt x) (hx : q.order x ≠ ⊤) :
    (WeilDivisor.coeff q.divisor x : WithTop ℤ) = q.order x := by
  rw [coeff_divisor hq, WithTop.coe_untop₀_of_ne_top hx]

/-- Totalized guard: `q.divisor = 0` when `q` fails to be meromorphic everywhere on `X`. -/
theorem divisor_of_not_forall_meromorphicAt (hq : ¬ ∀ x, q.MeromorphicAt x) :
    q.divisor = 0 := by classical rw [divisor]; simp [hq]

/-- The divisor of a global holomorphic quadratic differential is effective. -/
theorem divisor_nonneg (hq : ∀ x, q.HolomorphicAt x) : 0 ≤ q.divisor := by
  rw [nonneg_iff]; intro x; rw [coeff_divisor fun y ↦ (hq y).meromorphicAt]
  rcases eq_or_ne (q.order x) ⊤ with h | h
  · simp [h]
  · exact WithTop.coe_nonneg.1 ((WithTop.coe_untop₀_of_ne_top h).symm ▸ (hq x).order_nonneg)

/-- **`div(ω^{\otimes 2}) = 2 • div(ω)`** for an everywhere-meromorphic finite-order `1`-form. -/
theorem divisor_sq {ω : OneForm X} (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) : ω.sq.divisor = 2 • ω.divisor := by
  have hsq : ∀ x, ω.sq.MeromorphicAt x := fun x ↦ meromorphicAt_sq (hω x)
  refine WeilDivisor.ext fun x ↦ ?_
  rw [coeff_divisor hsq, order_sq (hω x), two_nsmul, WithTop.untop₀_add (hω₀ x) (hω₀ x),
    WeilDivisor.coeff_nsmul, OneForm.coeff_divisor hω]; ring

/-- Finite pole support `Finset X` of a quadratic differential `q` extracted from `q.divisor`. -/
def poleFinset (q : QuadraticDifferential X) : Finset X := by
  classical exact q.divisor.support.filter fun p ↦ WeilDivisor.coeff q.divisor p < 0

/-- Finite zero support `Finset X` of a quadratic differential `q` extracted from `q.divisor`. -/
def zeroFinset (q : QuadraticDifferential X) : Finset X := by
  classical exact q.divisor.support.filter fun p ↦ 0 < WeilDivisor.coeff q.divisor p

/-- Membership characterization of `q.poleFinset` for an everywhere-meromorphic quadratic
differential `q` with everywhere-finite meromorphic order. -/
lemma mem_poleFinset_iff {q : QuadraticDifferential X}
    (hm : ∀ x, q.MeromorphicAt x) (hnt : ∀ x, q.order x ≠ ⊤) {p : X} :
    p ∈ q.poleFinset ↔ q.order p < 0 := by
  classical
  simp only [poleFinset, Finset.mem_filter, Finsupp.mem_support_iff,
    show ∀ x : X, q.divisor x = WeilDivisor.coeff q.divisor x from fun _ ↦ rfl]
  rw [coeff_divisor hm]
  have hcoe : ((q.order p).untop₀ : WithTop ℤ) = q.order p := WithTop.coe_untop₀_of_ne_top (hnt p)
  constructor
  · intro h; rw [← hcoe]; exact WithTop.coe_lt_coe.mpr h.2
  · intro h; have hlt : (q.order p).untop₀ < 0 := WithTop.coe_lt_coe.mp (hcoe.symm ▸ h)
    exact ⟨ne_of_lt hlt, hlt⟩

/-- Membership characterization of `q.zeroFinset` for an everywhere-meromorphic quadratic
differential `q` with everywhere-finite meromorphic order. -/
lemma mem_zeroFinset_iff {q : QuadraticDifferential X}
    (hm : ∀ x, q.MeromorphicAt x) (hnt : ∀ x, q.order x ≠ ⊤) {p : X} :
    p ∈ q.zeroFinset ↔ (0 : WithTop ℤ) < q.order p := by
  classical
  simp only [zeroFinset, Finset.mem_filter, Finsupp.mem_support_iff,
    show ∀ x : X, q.divisor x = WeilDivisor.coeff q.divisor x from fun _ ↦ rfl]
  rw [coeff_divisor hm]
  have hcoe : ((q.order p).untop₀ : WithTop ℤ) = q.order p := WithTop.coe_untop₀_of_ne_top (hnt p)
  constructor
  · intro h; rw [← hcoe]; exact WithTop.coe_lt_coe.mpr h.2
  · intro h; have hgt : 0 < (q.order p).untop₀ := WithTop.coe_lt_coe.mp (hcoe.symm ▸ h)
    exact ⟨ne_of_gt hgt, hgt⟩

/-- The pole finset and zero finset of a quadratic differential are disjoint. -/
lemma disjoint_poleFinset_zeroFinset (q : QuadraticDifferential X) :
    Disjoint q.poleFinset q.zeroFinset := by
  classical
  refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  simp only [poleFinset, zeroFinset, Finset.mem_filter] at hp1 hp2
  exact not_lt.mpr hp1.2.le hp2.2

/-- The support of `q.divisor` decomposes as the union `q.poleFinset ∪ q.zeroFinset`. -/
lemma support_divisor_eq_poleFinset_union_zeroFinset [DecidableEq X]
    (q : QuadraticDifferential X) :
    q.divisor.support = q.poleFinset ∪ q.zeroFinset := by
  ext x
  simp only [Finset.mem_union, poleFinset, zeroFinset, Finset.mem_filter,
    Finsupp.mem_support_iff,
    show ∀ y : X, q.divisor y = WeilDivisor.coeff q.divisor y from fun _ ↦ rfl]
  exact ⟨fun h ↦ (lt_or_gt_of_ne h).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hgt ↦ ⟨h, hgt⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Multiset of positive zero multiplicities of a quadratic differential `q` on a compact Riemann
surface. -/
def zeroOrders (q : QuadraticDifferential X) : Multiset ℕ :=
  q.zeroFinset.val.map fun z ↦ (WeilDivisor.coeff q.divisor z).toNat

/-- Definitional formula for `QuadraticDifferential.zeroOrders`. -/
lemma zeroOrders_def (q : QuadraticDifferential X) :
    q.zeroOrders = q.zeroFinset.val.map fun z ↦ (WeilDivisor.coeff q.divisor z).toNat := rfl

/-- The cardinality of `q.zeroOrders` equals `q.zeroFinset.card`. -/
@[simp] lemma card_zeroOrders (q : QuadraticDifferential X) :
    q.zeroOrders.card = q.zeroFinset.card := by
  simp [zeroOrders_def]

/-- Sum of zero multiplicities in `q.zeroOrders` equals the sum of divisor coefficients over
`q.zeroFinset`. -/
lemma sum_zeroOrders_eq_sum_zeroFinset (q : QuadraticDifferential X) :
    (q.zeroOrders.sum : ℤ) = ∑ z ∈ q.zeroFinset, WeilDivisor.coeff q.divisor z := by
  classical
  have hsum : q.zeroOrders.sum = ∑ z ∈ q.zeroFinset, (WeilDivisor.coeff q.divisor z).toNat := rfl
  rw [hsum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzpos : 0 < WeilDivisor.coeff q.divisor z := (Finset.mem_filter.mp hz).2
  exact Int.toNat_of_nonneg hzpos.le

section Connected

variable [ConnectedSpace X]

/-- **`div(f • q) = div(f) + div(q)`.** -/
theorem divisor_smul (f : MeromorphicFunction X) (hf : f ≠ 0)
    (hq : ∀ x, q.MeromorphicAt x) (hq₀ : ∀ x, q.order x ≠ ⊤) :
    (f.finitePart • q).divisor = (MeromorphicFunction.orderSystem X).principalDivisor
      (Additive.ofMul (Units.mk0 f hf)) + q.divisor := by
  have hfq (x : X) : (f.finitePart • q).MeromorphicAt x :=
    (hq x).smul (f.meromorphicAt_finitePart x)
  have hord (x : X) : (f.finitePart • q).order x =
      MeromorphicFunction.order x f + q.order x := by
    rw [order_smul (f.meromorphicAt_finitePart x) (hq x), MeromorphicFunction.order_apply]
  have hf₀ (x : X) : MeromorphicFunction.order x f ≠ ⊤ :=
    (MeromorphicFunction.order x).ne_top_iff.2 hf
  refine WeilDivisor.ext fun x ↦ ?_
  have hp := MeromorphicFunction.coe_coeff_principalDivisor_orderSystem
    (Additive.ofMul (Units.mk0 f hf)) x
  simp only [toMul_ofMul, Units.val_mk0] at hp
  rw [WeilDivisor.coeff_add, coeff_divisor hfq, hord, WithTop.untop₀_add (hf₀ x) (hq₀ x),
    coeff_divisor hq, ← hp, WithTop.untop₀_coe]

/-- On a compact connected Riemann surface, any two everywhere-meromorphic finite-order quadratic
differentials have linearly equivalent divisors. -/
theorem linearlyEquivalent_divisor {q₁ q₂ : QuadraticDifferential X}
    (hq₁ : ∀ x, q₁.MeromorphicAt x) (hq₂ : ∀ x, q₂.MeromorphicAt x)
    (hq₁₀ : ∀ x, q₁.order x ≠ ⊤) (hq₂₀ : ∀ x, q₂.order x ≠ ⊤) :
    (MeromorphicFunction.orderSystem X).LinearlyEquivalent q₁.divisor q₂.divisor := by
  let f : MeromorphicFunction X :=
    MeromorphicFunction.ofMeromorphic fun x ↦ meromorphicAt_ratio (hq₁ x) (hq₂ x)
  have hord : ∀ x, MeromorphicFunction.order x f + q₂.order x = q₁.order x := fun x ↦ by
    rw [MeromorphicFunction.order_apply, RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ x)]
    exact meromorphicOrderAt_ratio_add_order (hq₁ x) (hq₂ x) (hq₂₀ x)
  have hf : f ≠ 0 := fun h0 ↦ hq₁₀ (Classical.arbitrary X) <| by
    have h := hord (Classical.arbitrary X)
    rw [h0, AddValuation.map_zero, WithTop.top_add] at h; exact h.symm
  refine (MeromorphicFunction.orderSystem X).linearlyEquivalent_iff_exists_principalDivisor.2
    ⟨Additive.ofMul (Units.mk0 f hf), WeilDivisor.ext fun x ↦ ?_⟩
  have hp := MeromorphicFunction.coe_coeff_principalDivisor_orderSystem
    (Additive.ofMul (Units.mk0 f hf)) x
  simp only [toMul_ofMul, Units.val_mk0] at hp
  have hf₀ : MeromorphicFunction.order x f ≠ ⊤ := (MeromorphicFunction.order x).ne_top_iff.2 hf
  rw [WeilDivisor.coeff_sub, coeff_divisor hq₁, coeff_divisor hq₂, ← hord x,
    WithTop.untop₀_add hf₀ (hq₂₀ x), ← hp, WithTop.untop₀_coe, add_sub_cancel_right]

/-- **Canonical degree of a meromorphic quadratic differential.** On a compact connected Hausdorff
Riemann surface `X`, every everywhere-meromorphic finite-order quadratic differential `q` and every
canonical divisor `K` satisfy `deg div(q) = 2 * deg K`. -/
theorem degree_divisor_eq_two_mul_canonical [T2Space X]
    {q : QuadraticDifferential X} {K : WeilDivisor X}
    (hq : ∀ x, q.MeromorphicAt x) (hq₀ : ∀ x, q.order x ≠ ⊤) (hK : IsCanonicalDivisor K) :
    WeilDivisor.degree q.divisor = 2 * WeilDivisor.degree K := by
  obtain ⟨ω, hω, hω₀, rfl⟩ := hK.exists_divisor_eq
  have hsq : ∀ x, ω.sq.MeromorphicAt x := fun x ↦ meromorphicAt_sq (hω x)
  have hsq₀ : ∀ x, ω.sq.order x ≠ ⊤ := fun x ↦ order_sq_ne_top (hω x) (hω₀ x)
  rw [MeromorphicFunction.degree_eq_of_linearlyEquivalent
      (linearlyEquivalent_divisor hq hsq hq₀ hsq₀),
    divisor_sq hω hω₀, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

end Connected

end Compact

end RatioAndDivisor

/-- Every everywhere-meromorphic finite-order quadratic differential on `OnePoint ℂ` has divisor
degree `-4`. -/
theorem degree_divisor_sphere {q : QuadraticDifferential (OnePoint ℂ)}
    (hq : ∀ x, q.MeromorphicAt x) (hq₀ : ∀ x, q.order x ≠ ⊤) :
    WeilDivisor.degree q.divisor = -4 := by
  rw [degree_divisor_eq_two_mul_canonical hq hq₀ isCanonicalDivisor_neg_two_infty,
    isCanonicalDivisor_neg_two_infty.degree_eq_neg_two_of_sphere]
  norm_num

end QuadraticDifferential

/-- The Riemann sphere `OnePoint ℂ` admits no nonzero global holomorphic quadratic differential:
$H^0(\widehat{\mathbb{C}}, K_{\widehat{\mathbb{C}}}^{\otimes 2}) = \{0\}$. -/
theorem holomorphicQuadraticDifferentials_sphere_eq_bot :
    holomorphicQuadraticDifferentials (OnePoint ℂ) = ⊥ := by
  rw [eq_bot_iff]; intro q hq; rw [Submodule.mem_bot]
  by_contra hne
  have hhol : ∀ x, q.HolomorphicAt x := mem_holomorphicQuadraticDifferentials.1 hq
  have hdeg := QuadraticDifferential.degree_divisor_sphere (fun x ↦ (hhol x).meromorphicAt)
    (QuadraticDifferential.order_ne_top_of_forall_holomorphicAt_of_ne_zero hhol hne)
  have hnn := WeilDivisor.degree_nonneg (QuadraticDifferential.divisor_nonneg hhol)
  omega

end TauCeti.RiemannSurface
