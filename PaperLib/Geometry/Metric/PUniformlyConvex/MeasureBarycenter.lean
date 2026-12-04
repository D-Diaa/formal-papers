module

public import PaperLib.Geometry.Metric.PUniformlyConvex.Barycenter
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.MeasureTheory.Measure.FrechetMean.TwoPoint

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Measure-Theoretic $p$-Barycenters in $p$-Uniformly Convex Spaces

This module extends the finite-support variational barycenter theory of
`PaperLib.Geometry.Metric.PUniformlyConvex.Barycenter` to general probability measures with
finite $p$-th moment on complete $p$-uniformly convex metric spaces, without assuming local
compactness (`ProperSpace`), following Kuwae (2014, Proposition 3.3), and bridges directly to the
extended-valued Fréchet mean API in `TauCeti.MeasureTheory.Measure.FrechetMean`.

## Main declarations

- `Metric.integrable_dist_rpow_of_frechetRadius_ne_top`, `Metric.frechetPower_eq_ofReal_integral`,
  `Metric.toReal_frechetPower_eq_integral`, `Metric.continuous_integral_dist_rpow`,
  `Metric.isPUniformlyConvexFun_integral_dist_rpow`,
  `Metric.isFrechetBarycenter_iff_isMinOn_integral_dist_rpow`: Bochner integral representation,
  continuity, and $p$-uniform convexity of the $p$-th power moment functional
  $z \mapsto \int d(z, y)^p \, d\mu(y)$ whenever `TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀`
  is finite for some $x_0 \in X$.
- `Metric.existsUnique_isFrechetBarycenter_of_isPUniformlyConvex`, `Metric.measurePBarycenter`,
  `Metric.measurePBarycenter_def`, `Metric.measurePBarycenter_isFrechetBarycenter`,
  `Metric.eq_measurePBarycenter_of_isFrechetBarycenter`, `Metric.frechetBarycenters_eq_singleton`,
  `Metric.measurePBarycenter_isMinOn`, `Metric.eq_measurePBarycenter_of_isMinOn`,
  `Metric.measurePBarycenter_add_mul_dist_rpow_le`: existence, uniqueness, and polynomial growth
  for the measure $p$-barycenter in complete $p$-uniformly convex metric spaces under standard
  Lean axioms.
- `Metric.isProbabilityMeasure_sum_ofReal_smul_dirac`,
  `Metric.exists_frechetRadius_ne_top_sum_ofReal_smul_dirac`,
  `Metric.isProbabilityMeasure_twoPoint`, `Metric.exists_frechetRadius_ne_top_twoPoint`,
  `Metric.measurePBarycenter_const`, `Metric.measurePBarycenter_dirac`,
  `Metric.measurePBarycenter_mem_of_isGeodesicallyConvex`,
  `Metric.measurePBarycenter_eq_pBarycenter_finset`,
  `Metric.measurePBarycenter_twoPoint_eq_pUniformGeodesic`,
  `Metric.measurePBarycenter_twoPoint_two_eq_pUniformGeodesic`: specialization to
  almost-everywhere constant, Dirac, finite weighted, and two-point laws (recovering
  `TauCeti.twoPointBarycenterTime` along `Metric.pUniformGeodesic`), together with closed
  geodesically convex hull invariance under `Metric.IsSymmetricPerp`.
- `Metric.measurePBarycenter_real_two_finTwo`, `Metric.measurePBarycenter_real_four_finTwo_ne`:
  concrete evaluation and $p = 4$ non-geodesic separation witnesses on $\mathbb{R}$.

## References

* K. Kuwae, *Jensen's inequality on convex spaces*, Calc. Var. Partial Differential Equations 49
  (2014), 1359–1378 (Proposition 3.3).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Metric

public section

/-! ### Private analytic helpers -/

private lemma tendsto_of_le_of_lt_add_inv_succ {f : ℕ → ℝ} {L : ℝ}
    (hge : ∀ n, L ≤ f n) (hlt : ∀ n, f n < L + 1 / (n + 1 : ℝ)) :
    Tendsto f atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hge
    fun n ↦ (hlt n).le
  simpa only [add_zero] using
    (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma eq_of_pos_mul_dist_rpow_le_zero {X : Type*} [MetricSpace X] {p a : ℝ}
    (hp : 0 < p) (ha : 0 < a) {x y : X} (hle : a * dist x y ^ p ≤ 0) : x = y := by
  have hnn : 0 ≤ a * dist x y ^ p := mul_nonneg ha.le (Real.rpow_nonneg dist_nonneg p)
  have hpow0 : dist x y ^ p = 0 := (mul_eq_zero.1 (le_antisymm hle hnn)).resolve_left ha.ne'
  exact dist_eq_zero.1 ((Real.rpow_eq_zero dist_nonneg hp.ne').1 hpow0)

private lemma aestronglyMeasurable_dist_rpow {p : ℝ} (hp : 0 ≤ p) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (z : X) :
    AEStronglyMeasurable (fun y ↦ dist z y ^ p) μ :=
  ((continuous_const.dist continuous_id).rpow_const
    (fun _ ↦ Or.inr hp)).measurable.aestronglyMeasurable

private lemma frechetPower_eq_lintegral_ofReal_dist_rpow {p : ℝ} (hp : 0 ≤ p) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) (z : X) :
    TauCeti.frechetPower (ENNReal.ofReal p) μ z = ∫⁻ y, ENNReal.ofReal (dist z y ^ p) ∂μ := by
  rw [TauCeti.frechetPower_def, ENNReal.toReal_ofReal hp]
  refine lintegral_congr fun y ↦ ?_
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp]

/-! ### Power Functional as Bochner Integral -/

/-- If a probability measure has finite `p`-Fréchet radius at some point `x₀` (`1 ≤ p`), then
`y ↦ dist z y ^ p` is Bochner integrable for every center `z : X`. -/
theorem integrable_dist_rpow_of_frechetRadius_ne_top {p : ℝ} (hp : 1 ≤ p) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {x₀ : X}
    (hfin : TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) (z : X) :
    Integrable (fun y ↦ dist z y ^ p) μ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hq₀ : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hq_one).ne'
  have hz_ne_top : TauCeti.frechetRadius (ENNReal.ofReal p) μ z ≠ ⊤ :=
    TauCeti.frechetRadius_ne_top_of_ne_top hq_one μ hfin z
  have haemeas : AEMeasurable (fun y ↦ edist z y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hrpow :
      TauCeti.frechetRadius (ENNReal.ofReal p) μ z ^ p =
        TauCeti.frechetPower (ENNReal.ofReal p) μ z := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using
      TauCeti.frechetRadius_rpow_eq_frechetPower hq₀ ENNReal.ofReal_ne_top haemeas
  have hpow_ne_top : TauCeti.frechetPower (ENNReal.ofReal p) μ z ≠ ⊤ := by
    rw [← hrpow]
    exact ENNReal.rpow_ne_top_of_nonneg hp₀.le hz_ne_top
  rw [frechetPower_eq_lintegral_ofReal_dist_rpow hp₀.le μ z] at hpow_ne_top
  exact (lintegral_ofReal_ne_top_iff_integrable
    (aestronglyMeasurable_dist_rpow hp₀.le μ z)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)).1 hpow_ne_top

/-- When `y ↦ dist z y ^ p` is Bochner integrable (`0 ≤ p`), the extended-valued Fréchet power
functional equals `ENNReal.ofReal (∫ y, dist z y ^ p ∂μ)`. -/
theorem frechetPower_eq_ofReal_integral {p : ℝ} (hp : 0 ≤ p) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {z : X}
    (hint : Integrable (fun y ↦ dist z y ^ p) μ) :
    TauCeti.frechetPower (ENNReal.ofReal p) μ z = ENNReal.ofReal (∫ y, dist z y ^ p ∂μ) := by
  rw [frechetPower_eq_lintegral_ofReal_dist_rpow hp μ z]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)).symm

/-- When `y ↦ dist z y ^ p` is Bochner integrable (`0 ≤ p`), the real value of the Fréchet power
functional equals the Bochner integral `∫ y, dist z y ^ p ∂μ`. -/
theorem toReal_frechetPower_eq_integral {p : ℝ} (hp : 0 ≤ p) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {z : X}
    (hint : Integrable (fun y ↦ dist z y ^ p) μ) :
    (TauCeti.frechetPower (ENNReal.ofReal p) μ z).toReal = ∫ y, dist z y ^ p ∂μ := by
  rw [frechetPower_eq_ofReal_integral hp hint]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p)

/-- If a probability measure has finite `p`-Fréchet radius somewhere (`1 ≤ p`), the Bochner
integral functional `z ↦ ∫ y, dist z y ^ p ∂μ` is continuous on `X`. -/
theorem continuous_integral_dist_rpow {p : ℝ} (hp : 1 ≤ p) {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    Continuous (fun z : X ↦ ∫ y, dist z y ^ p ∂μ) := by
  obtain ⟨x₀, hx₀⟩ := hfin
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hq₀ : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hq_one).ne'
  have hR_cont :
      Continuous (fun z : X ↦ (TauCeti.frechetRadius (ENNReal.ofReal p) μ z).toReal ^ p) :=
    (TauCeti.lipschitzWith_one_toReal_frechetRadius hq_one μ hx₀).continuous.rpow_const
      (fun _ ↦ Or.inr hp₀.le)
  have heq :
      (fun z : X ↦ ∫ y, dist z y ^ p ∂μ) =
        fun z : X ↦ (TauCeti.frechetRadius (ENNReal.ofReal p) μ z).toReal ^ p := by
    ext z
    have hint := integrable_dist_rpow_of_frechetRadius_ne_top hp hx₀ z
    have haemeas : AEMeasurable (fun y ↦ edist z y) μ :=
      (continuous_const.edist continuous_id).measurable.aemeasurable
    have hrpow :
        TauCeti.frechetRadius (ENNReal.ofReal p) μ z ^ p =
          TauCeti.frechetPower (ENNReal.ofReal p) μ z := by
      simpa only [ENNReal.toReal_ofReal hp₀.le] using
        TauCeti.frechetRadius_rpow_eq_frechetPower hq₀ ENNReal.ofReal_ne_top haemeas
    rw [← toReal_frechetPower_eq_integral hp₀.le hint, ← hrpow, ENNReal.toReal_rpow]
  rw [heq]
  exact hR_cont

/-- In a $p$-uniformly convex pseudometric space (without assuming `ProperSpace`), if a
probability measure has finite $p$-Fréchet radius somewhere, then $z \mapsto \int d(z, y)^p \,
d\mu(y)$ is $p$-uniformly convex with constant $c$. -/
theorem isPUniformlyConvexFun_integral_dist_rpow {p c : ℝ} {X : Type*} [PseudoMetricSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    IsPUniformlyConvexFun p c (fun z ↦ ∫ y, dist z y ^ p ∂μ) := by
  obtain ⟨x₀, hx₀⟩ := hfin
  have hp : 1 ≤ p := (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)).le
  rw [isPUniformlyConvexFun_iff]
  intro x y t ht
  have hint_m : Integrable (fun w ↦ dist (pUniformGeodesic y x t) w ^ p) μ :=
    integrable_dist_rpow_of_frechetRadius_ne_top hp hx₀ (pUniformGeodesic y x t)
  have hint_x : Integrable (fun w ↦ dist x w ^ p) μ :=
    integrable_dist_rpow_of_frechetRadius_ne_top hp hx₀ x
  have hint_y : Integrable (fun w ↦ dist y w ^ p) μ :=
    integrable_dist_rpow_of_frechetRadius_ne_top hp hx₀ y
  have hint_tx : Integrable (fun w ↦ t * dist x w ^ p) μ := hint_x.const_mul t
  have hint_ty : Integrable (fun w ↦ (1 - t) * dist y w ^ p) μ := hint_y.const_mul (1 - t)
  have hint_sum : Integrable (fun w ↦ t * dist x w ^ p + (1 - t) * dist y w ^ p) μ :=
    hint_tx.add hint_ty
  have hint_rhs :
      Integrable (fun w ↦ t * dist x w ^ p + (1 - t) * dist y w ^ p -
        (c / 2) * t * (1 - t) * dist x y ^ p) μ :=
    hint_sum.sub (integrable_const _)
  have hpt (w : X) :
      dist (pUniformGeodesic y x t) w ^ p ≤
        t * dist x w ^ p + (1 - t) * dist y w ^ p - (c / 2) * t * (1 - t) * dist x y ^ p :=
    isPUniformlyConvexFun_dist_rpow w x y t ht
  have hmono := integral_mono hint_m hint_rhs hpt
  rw [integral_sub hint_sum (integrable_const _), integral_add hint_tx hint_ty,
    integral_const_mul, integral_const_mul, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at hmono
  exact hmono

/-- Under finite `p`-Fréchet radius somewhere (`1 ≤ p`), `z` is an extended-valued Fréchet
barycenter of `μ` if and only if it globally minimizes `w ↦ ∫ y, dist w y ^ p ∂μ`. -/
theorem isFrechetBarycenter_iff_isMinOn_integral_dist_rpow {p : ℝ} (hp : 1 ≤ p) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) (z : X) :
    TauCeti.IsFrechetBarycenter (ENNReal.ofReal p) μ z ↔
      IsMinOn (fun w ↦ ∫ y, dist w y ^ p ∂μ) univ z := by
  obtain ⟨x₀, hx₀⟩ := hfin
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hq₀ : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hq_one).ne'
  have hz_ne_top : TauCeti.frechetRadius (ENNReal.ofReal p) μ z ≠ ⊤ :=
    TauCeti.frechetRadius_ne_top_of_ne_top hq_one μ hx₀ z
  have haemeas (w : X) : AEMeasurable (fun y ↦ edist w y) μ :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le hq₀ ENNReal.ofReal_ne_top haemeas,
    and_iff_right hz_ne_top, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  have hint_z := integrable_dist_rpow_of_frechetRadius_ne_top hp hx₀ z
  have hint_w := integrable_dist_rpow_of_frechetRadius_ne_top hp hx₀ w
  rw [frechetPower_eq_ofReal_integral hp₀.le hint_z,
    frechetPower_eq_ofReal_integral hp₀.le hint_w,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p)]

/-! ### Existence, Uniqueness, and Minimality of Measure $p$-Barycenters -/

/-- **Existence and uniqueness of measure $p$-barycenters without `ProperSpace`** (Kuwae 2014,
Proposition 3.3). In a complete $p$-uniformly convex metric space, every probability measure with
finite $p$-Fréchet radius somewhere admits a unique $p$-Fréchet barycenter. -/
theorem existsUnique_isFrechetBarycenter_of_isPUniformlyConvex (p c : ℝ) {X : Type*}
    [MetricSpace X] [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    ∃! b : X, TauCeti.IsFrechetBarycenter (ENNReal.ofReal p) μ b := by
  let F : X → ℝ := fun z ↦ ∫ y, dist z y ^ p ∂μ
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hF_puc : IsPUniformlyConvexFun p c F := isPUniformlyConvexFun_integral_dist_rpow hfin
  have hF_nonneg (z : X) : 0 ≤ F z :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have ⟨x₀, _⟩ := hfin
  have hrange_ne : (range F).Nonempty := ⟨F x₀, x₀, rfl⟩
  have hrange_bdd : BddBelow (range F) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hF_nonneg z⟩
  set I := sInf (range F)
  have hchoose (n : ℕ) : ∃ z : X, F z < I + 1 / (n + 1 : ℝ) := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (csInf_lt_iff hrange_bdd hrange_ne).1
      (lt_add_of_pos_right I (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨z, hz⟩
  choose u hu_lt using hchoose
  have hu_ge (n : ℕ) : I ≤ F (u n) := csInf_le hrange_bdd ⟨u n, rfl⟩
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc8 : 0 < c / 8 := by positivity
    have htarget : 0 < (c / 8) * ε ^ p := mul_pos hc8 (Real.rpow_pos_of_pos hε p)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt htarget
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmid := hF_puc (u j) (u k) (1 / 2) hhalf
    have hc8_eq : (c / 2) * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
    rw [hc8_eq] at hmid
    have hIm : I ≤ F (pUniformGeodesic (u k) (u j) (1 / 2)) :=
      csInf_le hrange_bdd ⟨_, rfl⟩
    have hinv_j : (1 / (j + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    have hinv_k : (1 / (k + 1 : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hFj : F (u j) < I + 1 / (N + 1 : ℝ) := (hu_lt j).trans_le (by linarith)
    have hFk : F (u k) < I + 1 / (N + 1 : ℝ) := (hu_lt k).trans_le (by linarith)
    have hpow_lt : (c / 8) * dist (u j) (u k) ^ p < (c / 8) * ε ^ p := by linarith
    have hdist_pow : dist (u j) (u k) ^ p < ε ^ p :=
      (mul_lt_mul_iff_right₀ hc8).1 hpow_lt
    exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp₀).1 hdist_pow
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hF_cont : Continuous F := continuous_integral_dist_rpow hp.le hfin
  have hFy_lim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F y)) :=
    (hF_cont.continuousAt.tendsto).comp hy
  have hI_lim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 I) :=
    tendsto_of_le_of_lt_add_inv_succ hu_ge hu_lt
  have hFy_eq : F y = I := tendsto_nhds_unique hFy_lim hI_lim
  have hy_min : IsMinOn F univ y := fun z _ ↦ hFy_eq ▸ csInf_le hrange_bdd ⟨z, rfl⟩
  have hy_bar : TauCeti.IsFrechetBarycenter (ENNReal.ofReal p) μ y :=
    (isFrechetBarycenter_iff_isMinOn_integral_dist_rpow hp.le hfin y).2 hy_min
  refine ⟨y, hy_bar, fun z hz ↦ ?_⟩
  have hz_min : IsMinOn F univ z :=
    (isFrechetBarycenter_iff_isMinOn_integral_dist_rpow hp.le hfin z).1 hz
  exact hF_puc.eq_of_isMinOn hp₀ hc hz_min hy_min

/-- The unique $p$-Fréchet barycenter of a probability measure $\mu$ with finite $p$-Fréchet
radius somewhere on a complete $p$-uniformly convex metric space. -/
noncomputable def measurePBarycenter (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) : X :=
  (existsUnique_isFrechetBarycenter_of_isPUniformlyConvex p c μ hfin).choose

/-- Definitional equality for `Metric.measurePBarycenter`. -/
theorem measurePBarycenter_def (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    measurePBarycenter p c μ hfin =
      (existsUnique_isFrechetBarycenter_of_isPUniformlyConvex p c μ hfin).choose := by
  rw [measurePBarycenter]

/-- `Metric.measurePBarycenter p c μ hfin` is an `(ENNReal.ofReal p)`-Fréchet barycenter
of `μ`. -/
theorem measurePBarycenter_isFrechetBarycenter (p c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    TauCeti.IsFrechetBarycenter (ENNReal.ofReal p) μ (measurePBarycenter p c μ hfin) :=
  (existsUnique_isFrechetBarycenter_of_isPUniformlyConvex p c μ hfin).choose_spec.1

/-- Any `(ENNReal.ofReal p)`-Fréchet barycenter of `μ` equals `Metric.measurePBarycenter`. -/
theorem eq_measurePBarycenter_of_isFrechetBarycenter (p c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) {y : X}
    (hy : TauCeti.IsFrechetBarycenter (ENNReal.ofReal p) μ y) :
    y = measurePBarycenter p c μ hfin :=
  (existsUnique_isFrechetBarycenter_of_isPUniformlyConvex p c μ hfin).choose_spec.2 y hy

/-- The set `TauCeti.frechetBarycenters (ENNReal.ofReal p) μ` is the singleton
`{measurePBarycenter p c μ hfin}`. -/
theorem frechetBarycenters_eq_singleton (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    TauCeti.frechetBarycenters (ENNReal.ofReal p) μ = {measurePBarycenter p c μ hfin} := by
  ext y
  rw [TauCeti.mem_frechetBarycenters, mem_singleton_iff]
  exact ⟨eq_measurePBarycenter_of_isFrechetBarycenter p c μ hfin,
    fun h ↦ h ▸ measurePBarycenter_isFrechetBarycenter p c μ hfin⟩

/-- `Metric.measurePBarycenter p c μ hfin` globally minimizes `z ↦ ∫ y, dist z y ^ p ∂μ`. -/
theorem measurePBarycenter_isMinOn (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    IsMinOn (fun z ↦ ∫ y, dist z y ^ p ∂μ) univ (measurePBarycenter p c μ hfin) := by
  have hp : 1 ≤ p := (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)).le
  exact (isFrechetBarycenter_iff_isMinOn_integral_dist_rpow hp hfin
    (measurePBarycenter p c μ hfin)).1 (measurePBarycenter_isFrechetBarycenter p c μ hfin)

/-- Any global minimizer of `z ↦ ∫ w, dist z w ^ p ∂μ` equals `Metric.measurePBarycenter`. -/
theorem eq_measurePBarycenter_of_isMinOn (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) {y : X}
    (hy : IsMinOn (fun z ↦ ∫ w, dist z w ^ p ∂μ) univ y) :
    y = measurePBarycenter p c μ hfin := by
  have hp : 1 ≤ p := (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)).le
  exact eq_measurePBarycenter_of_isFrechetBarycenter p c μ hfin
    ((isFrechetBarycenter_iff_isMinOn_integral_dist_rpow hp hfin y).2 hy)

/-- Quantitative growth bound away from the measure $p$-barycenter: for every $z \in X$,
$\int d(b, y)^p \, d\mu(y) + \frac{c}{2} d(b, z)^p \le \int d(z, y)^p \, d\mu(y)$, where
$b = \mathrm{measurePBarycenter}(p, c, \mu)$. -/
theorem measurePBarycenter_add_mul_dist_rpow_le (p c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) (z : X) :
    ∫ y, dist (measurePBarycenter p c μ hfin) y ^ p ∂μ +
        (c / 2) * dist (measurePBarycenter p c μ hfin) z ^ p ≤
      ∫ y, dist z y ^ p ∂μ :=
  (isPUniformlyConvexFun_integral_dist_rpow hfin).add_mul_dist_rpow_le
    (isMinOn_univ_iff.1 (measurePBarycenter_isMinOn p c μ hfin)) z

/-! ### Specializations, Convex-Hull Invariance, and Two-Point Formula -/

/-- A finite weighted sum of Dirac masses with nonnegative real weights summing to `1` is a
probability measure. -/
theorem isProbabilityMeasure_sum_ofReal_smul_dirac {X : Type*} [MeasurableSpace X] {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) := by
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac' _ measurable_const,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]

/-- Any finite weighted sum of Dirac masses has finite `p`-Fréchet radius at every center
(`0 ≤ p`). -/
theorem exists_frechetRadius_ne_top_sum_ofReal_smul_dirac {p : ℝ} (hp : 0 ≤ p) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {ι : Type*}
    (s : Finset ι) (w : ι → ℝ) (x : ι → X) (x₀ : X) :
    ∃ z : X, TauCeti.frechetRadius (ENNReal.ofReal p)
      (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) z ≠ ⊤ := by
  refine ⟨x₀, ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp₀
  · have hmeas0 :
        AEStronglyMeasurable (fun y ↦ edist x₀ y)
          (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
      (continuous_const.edist continuous_id).measurable.aestronglyMeasurable
    rw [TauCeti.frechetRadius_def, ENNReal.ofReal_zero, eLpNorm_exponent_zero hmeas0]
    exact ENNReal.zero_ne_top
  have hq₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp₀).ne'
  have hmeas : AEMeasurable (fun y ↦ edist x₀ y)
      (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hrpow :
      TauCeti.frechetRadius (ENNReal.ofReal p)
        (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) x₀ ^ p =
        ∑ i ∈ s, ENNReal.ofReal (w i) • edist x₀ (x i) ^ p := by
    have h1 := TauCeti.frechetRadius_rpow_eq_frechetPower hq₀ ENNReal.ofReal_ne_top hmeas
    rw [ENNReal.toReal_ofReal hp₀.le] at h1
    rw [h1, TauCeti.frechetPower_sum_smul_dirac, ENNReal.toReal_ofReal hp₀.le]
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hp₀] at hrpow
  have hne : (∑ i ∈ s, ENNReal.ofReal (w i) • edist x₀ (x i) ^ p) ≠ ⊤ := by
    refine ne_of_lt (ENNReal.sum_lt_top.2 fun i _ ↦ ?_)
    rw [smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp (edist_ne_top _ _))
  exact hne hrpow.symm

/-- The convex combination `(1 - t) δ_x + t δ_y` (`t ∈ [0, 1]`) is a probability measure. -/
theorem isProbabilityMeasure_twoPoint {X : Type*} [MeasurableSpace X] (x y : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - t) • Measure.dirac x +
      ENNReal.ofReal t • Measure.dirac y) := by
  have hμ :
      ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y =
        ∑ i : Fin 2, ENNReal.ofReal (![1 - t, t] i) • Measure.dirac (![x, y] i) := by
    simp [Fin.sum_univ_two]
  rw [hμ]
  refine isProbabilityMeasure_sum_ofReal_smul_dirac ?_ (by simp) _
  intro i _
  fin_cases i
  · exact sub_nonneg.2 ht.2
  · exact ht.1

/-- The two-point measure `ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t •
Measure.dirac y` has finite `p`-Fréchet radius (`0 ≤ p`). -/
theorem exists_frechetRadius_ne_top_twoPoint {p : ℝ} (hp : 0 ≤ p) {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (x y : X) (t : ℝ) :
    ∃ z : X, TauCeti.frechetRadius (ENNReal.ofReal p)
      (ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y) z ≠ ⊤ := by
  have hμ :
      ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y =
        ∑ i : Fin 2, ENNReal.ofReal (![1 - t, t] i) • Measure.dirac (![x, y] i) := by
    simp [Fin.sum_univ_two]
  rw [hμ]
  exact exists_frechetRadius_ne_top_sum_ofReal_smul_dirac hp Finset.univ ![1 - t, t] ![x, y] x

/-- If `μ` is concentrated `μ`-almost everywhere at `a`, its measure $p$-barycenter is `a`. -/
theorem measurePBarycenter_const (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤)
    (a : X) (h : ∀ᵐ y ∂μ, y = a) :
    measurePBarycenter p c μ hfin = a := by
  have hp₀ : 0 < p :=
    zero_lt_one.trans (IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X))
  have ha_min : IsMinOn (fun z ↦ ∫ y, dist z y ^ p ∂μ) univ a := by
    intro z _
    have ha0 : ∫ y, dist a y ^ p ∂μ = 0 := by
      have hae : (fun y ↦ dist a y ^ p) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [h] with y hy
        rw [hy, dist_self, Real.zero_rpow hp₀.ne']
      rw [integral_congr_ae hae, integral_zero]
    change ∫ y, dist a y ^ p ∂μ ≤ ∫ y, dist z y ^ p ∂μ
    rw [ha0]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p
  exact (eq_measurePBarycenter_of_isMinOn p c μ hfin ha_min).symm

/-- The measure $p$-barycenter of a Dirac point mass `Measure.dirac x` is `x`. -/
theorem measurePBarycenter_dirac (p c : ℝ) {X : Type*} [MetricSpace X] [CompleteSpace X]
    [IsPUniformlyConvexSpace p c X] [MeasurableSpace X] [OpensMeasurableSpace X] (x : X)
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) (Measure.dirac x) x₀ ≠ ⊤) :
    measurePBarycenter p c (Measure.dirac x) hfin = x :=
  measurePBarycenter_const p c (Measure.dirac x) hfin x (by simp)

/-- **Closed geodesically convex hull invariance**: in a complete $p$-uniformly convex metric
space with symmetric perpendicularity (`Metric.IsSymmetricPerp`), if `μ` is concentrated
`μ`-almost everywhere on a closed geodesically convex set `C`, then
`measurePBarycenter p c μ hfin ∈ C`. -/
theorem measurePBarycenter_mem_of_isGeodesicallyConvex (p c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [IsSymmetricPerp X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {C : Set X} (hC_closed : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤)
    (hsupp : ∀ᵐ y ∂μ, y ∈ C) :
    measurePBarycenter p c μ hfin ∈ C := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hc : 0 < c := IsPUniformlyConvexSpace.c_pos (p := p) (c := c) (X := X)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have _ : (ae μ).NeBot := MeasureTheory.ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  have hC_ne : C.Nonempty := hsupp.exists
  obtain ⟨x₀, hx₀⟩ := hfin
  set b := measurePBarycenter p c μ ⟨x₀, hx₀⟩
  set b' := pUniformProj (p := p) (c := c) hC_ne hC_closed hC_conv b
  have hb'C : b' ∈ C := pUniformProj_mem hC_ne hC_closed hC_conv b
  have hint_b' : Integrable (fun y ↦ dist b' y ^ p) μ :=
    integrable_dist_rpow_of_frechetRadius_ne_top hp.le hx₀ b'
  have hint_add : Integrable (fun y ↦ dist b' y ^ p + (c / 2) * dist b b' ^ p) μ :=
    hint_b'.add (integrable_const _)
  have hint_b : Integrable (fun y ↦ dist b y ^ p) μ :=
    integrable_dist_rpow_of_frechetRadius_ne_top hp.le hx₀ b
  have hae_ineq : ∀ᵐ y ∂μ, dist b' y ^ p + (c / 2) * dist b b' ^ p ≤ dist b y ^ p := by
    filter_upwards [hsupp] with y hy
    exact dist_pUniformProj_rpow_add_le (p := p) (c := c) hC_ne hC_closed hC_conv b hy
  have hint_mono := integral_mono_ae hint_add hint_b hae_ineq
  rw [integral_add hint_b' (integrable_const _), integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at hint_mono
  have hmin : ∫ y, dist b y ^ p ∂μ ≤ ∫ y, dist b' y ^ p ∂μ :=
    measurePBarycenter_isMinOn p c μ ⟨x₀, hx₀⟩ (mem_univ b')
  have hbb' : b = b' := eq_of_pos_mul_dist_rpow_le_zero hp₀ (half_pos hc) (by linarith)
  rwa [hbb']

/-- For a finite weighted sum of Dirac masses with nonnegative weights summing to `1`,
`Metric.measurePBarycenter` coincides with the discrete `Metric.pBarycenter`. -/
theorem measurePBarycenter_eq_pBarycenter_finset (p c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (x : ι → X)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : μ = ∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i))
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    measurePBarycenter p c μ hfin = pBarycenter (p := p) (c := c) hs hw hsum x := by
  obtain ⟨x₀, hx₀⟩ := hfin
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hint_eq (z : X) : ∫ y, dist z y ^ p ∂μ = ∑ i ∈ s, w i * dist z (x i) ^ p := by
    have hint := integrable_dist_rpow_of_frechetRadius_ne_top hp.le hx₀ z
    have hpow1 := frechetPower_eq_ofReal_integral hp₀.le hint
    have hpow2 :
        TauCeti.frechetPower (ENNReal.ofReal p) μ z =
          ENNReal.ofReal (∑ i ∈ s, w i * dist z (x i) ^ p) := by
      rw [hμ, TauCeti.frechetPower_sum_smul_dirac, ENNReal.toReal_ofReal hp₀.le]
      have hterm (i : ι) (hi : i ∈ s) :
          ENNReal.ofReal (w i) • edist z (x i) ^ p = ENNReal.ofReal (w i * dist z (x i) ^ p) := by
        rw [smul_eq_mul, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp₀.le,
          ← ENNReal.ofReal_mul (hw i hi)]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
        fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg dist_nonneg p)]
    have hnonneg1 : 0 ≤ ∫ y, dist z y ^ p ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p
    have hnonneg2 : 0 ≤ ∑ i ∈ s, w i * dist z (x i) ^ p :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg dist_nonneg p)
    have hof : ENNReal.ofReal (∫ y, dist z y ^ p ∂μ) =
        ENNReal.ofReal (∑ i ∈ s, w i * dist z (x i) ^ p) := hpow1.symm.trans hpow2
    exact (ENNReal.ofReal_eq_ofReal_iff hnonneg1 hnonneg2).1 hof
  have hmin_int :
      IsMinOn (fun z ↦ ∫ y, dist z y ^ p ∂μ) univ
        (pBarycenter (p := p) (c := c) hs hw hsum x) := by
    intro z _
    change ∫ y, dist (pBarycenter (p := p) (c := c) hs hw hsum x) y ^ p ∂μ ≤
      ∫ y, dist z y ^ p ∂μ
    rw [hint_eq, hint_eq]
    exact pBarycenter_isMinOn hs hw hsum x (mem_univ z)
  exact (eq_measurePBarycenter_of_isMinOn p c μ ⟨x₀, hx₀⟩ hmin_int).symm

/-- **Two-point formula**: in a complete $p$-uniformly convex metric space, the measure
$p$-barycenter of `(1 - t) δ_x + t δ_y` (`t ∈ [0, 1]`) lies on `Metric.pUniformGeodesic x y` at
time `TauCeti.twoPointBarycenterTime p t`. -/
theorem measurePBarycenter_twoPoint_eq_pUniformGeodesic (p c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace p c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x y : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y)
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal p) μ x₀ ≠ ⊤) :
    measurePBarycenter p c μ hfin =
      pUniformGeodesic x y (TauCeti.twoPointBarycenterTime p t) := by
  have hp : 1 < p := IsPUniformlyConvexSpace.one_lt_p (p := p) (c := c) (X := X)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq_one : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp₀).2 hp
  have hbar :
      TauCeti.IsFrechetBarycenter (ENNReal.ofReal p)
        (ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y)
        (measurePBarycenter p c μ hfin) := by
    simpa only [← hμ] using measurePBarycenter_isFrechetBarycenter p c μ hfin
  have hdist := (TauCeti.isFrechetBarycenter_iff_dist_eq_twoPointBarycenterTime
    hq_one ENNReal.ofReal_ne_top ht).1 hbar
  rw [ENNReal.toReal_ofReal hp₀.le] at hdist
  exact eq_pUniformGeodesic_of_dist_eq (p := p) (c := c)
    (TauCeti.twoPointBarycenterTime_mem_Icc p ht) hdist.1 hdist.2

/-- At exponent `p = 2`, the measure $2$-barycenter of `(1 - t) δ_x + t δ_y` (`t ∈ [0, 1]`)
recovers `Metric.pUniformGeodesic x y t`. -/
theorem measurePBarycenter_twoPoint_two_eq_pUniformGeodesic (c : ℝ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsPUniformlyConvexSpace 2 c X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x y : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ : Measure X}
    [IsProbabilityMeasure μ]
    (hμ : μ = ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y)
    (hfin : ∃ x₀ : X, TauCeti.frechetRadius (ENNReal.ofReal 2) μ x₀ ≠ ⊤) :
    measurePBarycenter 2 c μ hfin = pUniformGeodesic x y t := by
  simpa only [TauCeti.twoPointBarycenterTime_two] using
    measurePBarycenter_twoPoint_eq_pUniformGeodesic 2 c ht hμ hfin

/-! ### Concrete Witnesses -/

/-- On $\mathbb{R}$, the measure $2$-barycenter of `(1 - t) δ_x + t δ_y` (`t ∈ [0, 1]`) equals
the affine convex combination `(1 - t) * x + t * y`. -/
theorem measurePBarycenter_real_two_finTwo (x y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let _ : IsPUniformlyConvexSpace 2 2 ℝ := isPUniformlyConvexSpace_innerProductSpace ℝ
    let μ : Measure ℝ :=
      ENNReal.ofReal (1 - t) • Measure.dirac x + ENNReal.ofReal t • Measure.dirac y
    let _ : IsProbabilityMeasure μ := isProbabilityMeasure_twoPoint x y ht
    let hfin : ∃ x₀ : ℝ, TauCeti.frechetRadius (ENNReal.ofReal 2) μ x₀ ≠ ⊤ :=
      exists_frechetRadius_ne_top_twoPoint (p := 2) (by norm_num) x y t
    measurePBarycenter 2 2 μ hfin = (1 - t) * x + t * y := by
  have _ : IsPUniformlyConvexSpace 2 2 ℝ := isPUniformlyConvexSpace_innerProductSpace ℝ
  intro _ μ _ hfin
  rw [measurePBarycenter_twoPoint_two_eq_pUniformGeodesic 2 ht rfl hfin,
    ← (TauCeti.isGeodesicSegment_lineMap x y).eq_pUniformGeodesic (p := 2) (c := 2) ht,
    AffineMap.lineMap_apply_ring']
  ring

/-- Separation witness showing that for $p = 4$ on $\mathbb{R}$, the asymmetric two-point measure
$4$-barycenter of `(2 / 3) δ_0 + (1 / 3) δ_1` differs from
`Metric.pUniformGeodesic 0 1 (1 / 3)`. -/
theorem measurePBarycenter_real_four_finTwo_ne :
    let _ : IsPUniformlyConvexSpace 4 (1 / 2) ℝ := isPUniformlyConvexSpace_real_four
    let μ : Measure ℝ :=
      ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 1
    let _ : IsProbabilityMeasure μ := by
      simpa only [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] using
        isProbabilityMeasure_twoPoint (0 : ℝ) (1 : ℝ) (t := 1 / 3) ⟨by norm_num, by norm_num⟩
    let hfin : ∃ x₀ : ℝ, TauCeti.frechetRadius (ENNReal.ofReal 4) μ x₀ ≠ ⊤ := by
      simpa only [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] using
        exists_frechetRadius_ne_top_twoPoint (p := 4) (by norm_num) (0 : ℝ) (1 : ℝ) (1 / 3)
    measurePBarycenter 4 (1 / 2) μ hfin ≠ pUniformGeodesic (0 : ℝ) 1 (1 / 3) := by
  have _ : IsPUniformlyConvexSpace 4 (1 / 2) ℝ := isPUniformlyConvexSpace_real_four
  intro _ μ _ hfin
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 3
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hs : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _; fin_cases i <;> norm_num [w]
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
    simp [w]; norm_num
  have hμ :
      μ = ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        ENNReal.ofReal (w i) • Measure.dirac (x i) := by
    simp [μ, w, x, Fin.sum_univ_two]
  rw [measurePBarycenter_eq_pBarycenter_finset 4 (1 / 2) hs hw hsum x hμ hfin]
  have hne :
      pBarycenter (p := 4) (c := 1 / 2) hs hw hsum x ≠
        pUniformGeodesic (x 0) (x 1) (1 / 3) :=
    pBarycenter_real_four_finTwo_ne
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = 1 := by simp [x]
  rwa [hx0, hx1] at hne

end

end Metric
