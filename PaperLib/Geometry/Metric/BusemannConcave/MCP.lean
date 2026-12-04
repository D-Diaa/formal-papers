module

public import PaperLib.Geometry.Metric.BusemannConcave.BusemannConcave
public import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.MeasureContraction

import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Volume Comparison, Measure Contraction, and Non-Cut Points in Busemann Concave Spaces

This module develops the geometric measure theory of Busemann concave metric spaces carrying a
nontrivial $d$-dimensional Hausdorff measure $\mathcal{H}^d$:

- **Positivity, finiteness, and Bishop–Gromov comparison $\mathrm{BG}(0, d)$**: positive finite
  $\mathcal{H}^d$-measure on all open and closed balls of positive radius, radial volume comparison
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_ball_mul_le` and
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_closedBall_mul_le` together with scale-ratio
  antitonicity on $(0, \infty)$, and the dimension lower bound $1 \le d$ on nontrivial spaces
  (`Metric.IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_lt_top`).
- **Global doubling and metric-topological bridges**: global closed-ball doubling
  `MeasureTheory.IsDoublingMetricMeasureWith (2 ^ d) μH[d]`
  (`Metric.IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure`), metric doubling
  with constant $\lfloor 2^{4 d} \rfloor_+$ (specializing to $16^n$ for $d = n \in \mathbb{N}$),
  separability, second countability, metric properness under completeness, full measure support, and
  the canonical `TauCeti.MetricMeasureSpace` bundle
  (`Metric.IsBusemannConcaveSpace.hausdorffMetricMeasureSpace`).
- **Measure contraction property $\mathrm{MCP}(0, d)$**: every complete Polish Busemann concave
  metric-measure space with reference measure $\mathcal{H}^d$ ($d \ge 0$) satisfies
  `TauCeti.MetricMeasureSpace.MeasureContraction` with parameters $(0, d)$
  (`Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMeasure`), proved via measurable
  geodesic selection (`MeasureTheory.Measure.exists_measurable_ae_mem_geodesicPaths`) and radial
  antilipschitz expansion (`Metric.IsBusemannConcaveSpace.dist_le_div_mul_dist`).
- **Non-cut points and full $\mathcal{H}^d$-measure**: definition of `Metric.nonCutPoints`,
  characterization via extendable unit-speed geodesic germs
  (`Metric.mem_nonCutPoints_iff_exists_unitGeodesicGerm`), Borel measurability in proper metric
  spaces (`Metric.measurableSet_nonCutPoints`), and full $\mathcal{H}^d$-measure of non-cut points
  (`Metric.IsBusemannConcaveSpace.ae_mem_nonCutPoints`) via $\mathrm{MCP}(0, d)$, doubling, and
  Lebesgue differentiation (`IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_closedBall`).
- **Concrete witnesses**: positive witnesses on $\mathbb{R}$, $\mathbb{R}^2$, $\ell^4(\{0, 1\})$,
  and the compact interval $[0, 1]$ (with boundary cut point $1 \notin I_0$), alongside sharpness
  counterexamples for $\mathcal{H}^0$ and $\mathcal{H}^2$ on $B(0, 1) \subset \mathbb{R}$.

## Main declarations

- `Metric.IsBusemannConcaveSpace.hausdorffMeasure_ball_pos`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_closedBall_pos`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_ball_lt_top`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_closedBall_lt_top`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_ball_mul_le`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_closedBall_mul_le`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_ball_div_le`,
  `Metric.IsBusemannConcaveSpace.hausdorffMeasure_closedBall_div_le`,
  `Metric.IsBusemannConcaveSpace.antitoneOn_hausdorffMeasure_ball_div`,
  `Metric.IsBusemannConcaveSpace.antitoneOn_hausdorffMeasure_closedBall_div`,
  `Metric.IsBusemannConcaveSpace.one_le_dimH_of_isOpen`,
  `Metric.IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_lt_top`,
  `Metric.IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_nat_lt_top`: ball bounds,
  $\mathrm{BG}(0, d)$ volume comparison, and dimension lower bound $1 \le d$.
- `Metric.IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure_nat`,
  `Metric.IsBusemannConcaveSpace.isDoublingMetricMeasure_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.isDoublingWith_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.isDoublingWith_hausdorffMeasure_nat`,
  `Metric.IsBusemannConcaveSpace.isDoubling_of_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.separableSpace_of_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.secondCountableTopology_of_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.properSpace_of_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.support_hausdorffMeasure_eq_univ`,
  `Metric.IsBusemannConcaveSpace.hausdorffMetricMeasureSpace`,
  `Metric.IsBusemannConcaveSpace.reference_hausdorffMetricMeasureSpace`,
  `Metric.IsBusemannConcaveSpace.support_hausdorffMetricMeasureSpace`: global doubling, topological
  and metric bridges, and canonical `TauCeti.MetricMeasureSpace` bundle.
- `Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.measureContraction_of_nonpos_hausdorffMeasure`,
  `Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMetricMeasureSpace`,
  `Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMeasure_nat`: measure contraction
  property $\mathrm{MCP}(0, d)$ and $\mathrm{MCP}(K, d)$ ($K \le 0$).
- `Metric.nonCutPoints`, `Metric.nonCutPoints_def`, `Metric.mem_nonCutPoints_iff`,
  `Metric.self_mem_nonCutPoints`, `Metric.mem_nonCutPoints_of_mem_geodesicPaths`,
  `Metric.mem_nonCutPoints_iff_exists_unitGeodesicGerm`, `Metric.measurableSet_nonCutPoints`,
  `Metric.IsBusemannConcaveSpace.ae_mem_nonCutPoints`,
  `Metric.IsBusemannConcaveSpace.measure_compl_nonCutPoints`,
  `Metric.IsBusemannConcaveSpace.ae_mem_nonCutPoints_nat`: non-cut points, geodesic germ
  characterization, Borel measurability, and full $\mathcal{H}^d$-measure.
- `Metric.realHausdorffMetricMeasureSpace`, `Metric.measureContraction_real_hausdorffMeasure`,
  `Metric.ae_mem_nonCutPoints_real`, `Metric.nonCutPoints_real_eq_univ`,
  `Metric.euclideanFinTwoHausdorffMetricMeasureSpace`,
  `Metric.measureContraction_euclidean_fin_two`, `Metric.ae_mem_nonCutPoints_euclidean_fin_two`,
  `Metric.piLpFourFinTwoHausdorffMetricMeasureSpace`, `Metric.measureContraction_piLp_four_fin_two`,
  `Metric.ae_mem_nonCutPoints_piLp_four_fin_two`, `Metric.instIsBusemannConcaveSpaceUnitInterval`,
  `Metric.not_mem_nonCutPoints_unitInterval_one`, `Metric.ae_mem_nonCutPoints_unitInterval`,
  `Metric.hausdorffMeasure_zero_ball_real_eq_top`,
  `Metric.hausdorffMeasure_two_ball_real_eq_zero`: positive and sharpness witnesses.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Metric

/-! ### Ball Positivity, Finiteness, Bishop–Gromov Comparison $\mathrm{BG}(0, d)$, and $1 \le d$ -/

section BishopGromov

variable {X : Type*} [MetricSpace X] [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X]

/-- In a Busemann concave Borel metric space where some bounded set $U$ has positive
$d$-dimensional Hausdorff measure ($d \ge 0$), every open ball of positive radius has strictly
positive $d$-dimensional Hausdorff measure. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_ball_pos {U : Set X} (hU_bdd : IsBounded U)
    {d : ℝ} (hd : 0 ≤ d) (hpos : 0 < μH[d] U) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μH[d] (ball x r) :=
  IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen hU_bdd ⟨x, mem_ball_self hr⟩ isOpen_ball hd
    hpos

/-- In a Busemann concave Borel metric space where some bounded set $U$ has positive
$d$-dimensional Hausdorff measure ($d \ge 0$), every closed ball of positive radius has strictly
positive $d$-dimensional Hausdorff measure. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_closedBall_pos {U : Set X} (hU_bdd : IsBounded U)
    {d : ℝ} (hd : 0 ≤ d) (hpos : 0 < μH[d] U) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μH[d] (closedBall x r) :=
  (IsBusemannConcaveSpace.hausdorffMeasure_ball_pos hU_bdd hd hpos x hr).trans_le
    (measure_mono ball_subset_closedBall)

/-- In a Busemann concave Borel metric space where some nonempty open set $U$ has finite
$d$-dimensional Hausdorff measure ($d \ge 0$), every open ball has finite $d$-dimensional
Hausdorff measure. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_ball_lt_top {U : Set X} (hU_ne : U.Nonempty)
    (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) (x : X) (r : ℝ) :
    μH[d] (ball x r) < ⊤ :=
  IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen hU_ne hU_open isBounded_ball hd hlt

/-- In a Busemann concave Borel metric space where some nonempty open set $U$ has finite
$d$-dimensional Hausdorff measure ($d \ge 0$), every closed ball has finite $d$-dimensional
Hausdorff measure. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_closedBall_lt_top {U : Set X} (hU_ne : U.Nonempty)
    (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) (x : X) (r : ℝ) :
    μH[d] (closedBall x r) < ⊤ :=
  IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen hU_ne hU_open isBounded_closedBall hd
    hlt

end BishopGromov

section RadialComparison

private lemma exists_radial_contraction_antilipschitz {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] (x : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ φ : X → X, AntilipschitzWith (Real.toNNReal (R / r)) φ ∧
      φ '' ball x R ⊆ ball x r ∧ φ '' closedBall x R ⊆ closedBall x r := by
  have hR : 0 < R := hr.trans_le hrR
  set t : ℝ := r / R
  have ht_pos : 0 < t := div_pos hr hR
  have ht_le1 : t ≤ 1 := (div_le_one hR).2 hrR
  choose γ hγ using fun y : X ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  refine ⟨fun y ↦ γ y t, AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (div_pos hR hr).le, show R / r = t⁻¹ by simp [t]]
    exact IsBusemannConcaveSpace.dist_le_div_mul_dist (hγ y₁) (hγ y₂) ⟨ht_pos, ht_le1⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, dist_comm, (hγ y).dist_source_apply ⟨ht_pos.le, ht_le1⟩]
    have hy' : dist x y < R := by simpa [mem_ball, dist_comm] using hy
    calc
      t * dist x y < t * R := mul_lt_mul_of_pos_left hy' ht_pos
      _ = r := div_mul_cancel₀ r hR.ne'
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall, dist_comm, (hγ y).dist_source_apply ⟨ht_pos.le, ht_le1⟩]
    have hy' : dist x y ≤ R := by simpa [mem_closedBall, dist_comm] using hy
    calc
      t * dist x y ≤ t * R := mul_le_mul_of_nonneg_left hy' ht_pos.le
      _ = r := div_mul_cancel₀ r hR.ne'

variable {X : Type*} [MetricSpace X] [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Bishop–Gromov volume comparison $\mathrm{BG}(0, d)$ for open balls**: in any Busemann concave
Borel metric space, for $d \ge 0$, $x \in X$, and $0 < r \le R$,
$\mathcal{H}^d(B(x, R)) \le (R / r)^d \, \mathcal{H}^d(B(x, r))$. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_ball_mul_le {d : ℝ} (hd : 0 ≤ d) (x : X)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μH[d] (ball x R) ≤ ENNReal.ofReal (R / r) ^ d * μH[d] (ball x r) := by
  obtain ⟨φ, hφ, hball, -⟩ := exists_radial_contraction_antilipschitz x hr hrR
  calc
    μH[d] (ball x R) ≤ (Real.toNNReal (R / r) : ℝ≥0∞) ^ d * μH[d] (φ '' ball x R) :=
      hφ.le_hausdorffMeasure_image hd (ball x R)
    _ ≤ ENNReal.ofReal (R / r) ^ d * μH[d] (ball x r) := by
      rw [ENNReal.ofReal]
      exact mul_le_mul_right (measure_mono hball) _

/-- **Bishop–Gromov volume comparison $\mathrm{BG}(0, d)$ for closed balls**: in any Busemann
concave Borel metric space, for $d \ge 0$, $x \in X$, and $0 < r \le R$,
$\mathcal{H}^d(\overline{B}(x, R)) \le (R / r)^d \, \mathcal{H}^d(\overline{B}(x, r))$. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_closedBall_mul_le {d : ℝ} (hd : 0 ≤ d) (x : X)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μH[d] (closedBall x R) ≤ ENNReal.ofReal (R / r) ^ d * μH[d] (closedBall x r) := by
  obtain ⟨φ, hφ, -, hcball⟩ := exists_radial_contraction_antilipschitz x hr hrR
  calc
    μH[d] (closedBall x R) ≤ (Real.toNNReal (R / r) : ℝ≥0∞) ^ d * μH[d] (φ '' closedBall x R) :=
      hφ.le_hausdorffMeasure_image hd (closedBall x R)
    _ ≤ ENNReal.ofReal (R / r) ^ d * μH[d] (closedBall x r) := by
      rw [ENNReal.ofReal]
      exact mul_le_mul_right (measure_mono hcball) _

private lemma ratio_div_le_of_mul_le {r R d : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hrR : r ≤ R)
    {ma mb : ℝ≥0∞} (hm : ma ≤ ENNReal.ofReal (R / r) ^ d * mb) :
    ma / ENNReal.ofReal R ^ d ≤ mb / ENNReal.ofReal r ^ d := by
  have hR : 0 < R := hr.trans_le hrR
  have hr_pos : 0 < ENNReal.ofReal r ^ d :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top
  have hR_pos : 0 < ENNReal.ofReal R ^ d :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hR) ENNReal.ofReal_ne_top
  have hr_top : ENNReal.ofReal r ^ d ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.ofReal_ne_top).ne
  have hR_top : ENNReal.ofReal R ^ d ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.ofReal_ne_top).ne
  have hprod : ENNReal.ofReal (R / r) ^ d * ENNReal.ofReal r ^ d = ENNReal.ofReal R ^ d := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hd, ← ENNReal.ofReal_mul (div_nonneg hR.le hr.le),
      div_mul_cancel₀ R hr.ne']
  rw [ENNReal.div_le_iff_le_mul (Or.inl hR_pos.ne') (Or.inl hR_top)]
  calc
    ma ≤ ENNReal.ofReal (R / r) ^ d * mb := hm
    _ = (mb * (ENNReal.ofReal r ^ d)⁻¹) *
          (ENNReal.ofReal (R / r) ^ d * ENNReal.ofReal r ^ d) := by
      rw [mul_comm (ENNReal.ofReal (R / r) ^ d) (ENNReal.ofReal r ^ d), ← mul_assoc,
        mul_assoc mb, ENNReal.inv_mul_cancel hr_pos.ne' hr_top, mul_one, mul_comm]
    _ = (mb / ENNReal.ofReal r ^ d) * ENNReal.ofReal R ^ d := by
      rw [hprod, ← div_eq_mul_inv]

/-- Ratio form of Bishop–Gromov volume comparison for open balls:
$\mathcal{H}^d(B(x, R)) / R^d \le \mathcal{H}^d(B(x, r)) / r^d$ for $0 < r \le R$ and $d \ge 0$. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_ball_div_le {d : ℝ} (hd : 0 ≤ d) (x : X)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μH[d] (ball x R) / ENNReal.ofReal R ^ d ≤ μH[d] (ball x r) / ENNReal.ofReal r ^ d :=
  ratio_div_le_of_mul_le hd hr hrR (IsBusemannConcaveSpace.hausdorffMeasure_ball_mul_le hd x hr hrR)

/-- Ratio form of Bishop–Gromov volume comparison for closed balls:
$\mathcal{H}^d(\overline{B}(x, R)) / R^d \le \mathcal{H}^d(\overline{B}(x, r)) / r^d$ for
$0 < r \le R$ and $d \ge 0$. -/
theorem IsBusemannConcaveSpace.hausdorffMeasure_closedBall_div_le {d : ℝ} (hd : 0 ≤ d) (x : X)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μH[d] (closedBall x R) / ENNReal.ofReal R ^ d ≤
      μH[d] (closedBall x r) / ENNReal.ofReal r ^ d :=
  ratio_div_le_of_mul_le hd hr hrR
    (IsBusemannConcaveSpace.hausdorffMeasure_closedBall_mul_le hd x hr hrR)

/-- In a Busemann concave Borel metric space, the open-ball volume ratio
$r \mapsto \mathcal{H}^d(B(x, r)) / r^d$ is antitone on $(0, \infty)$ for every $d \ge 0$. -/
theorem IsBusemannConcaveSpace.antitoneOn_hausdorffMeasure_ball_div {d : ℝ} (hd : 0 ≤ d)
    (x : X) :
    AntitoneOn (fun r : ℝ ↦ μH[d] (ball x r) / ENNReal.ofReal r ^ d) (Ioi 0) :=
  fun _ hr _ _ hrR ↦ IsBusemannConcaveSpace.hausdorffMeasure_ball_div_le hd x hr hrR

/-- In a Busemann concave Borel metric space, the closed-ball volume ratio
$r \mapsto \mathcal{H}^d(\overline{B}(x, r)) / r^d$ is antitone on $(0, \infty)$ for every
$d \ge 0$. -/
theorem IsBusemannConcaveSpace.antitoneOn_hausdorffMeasure_closedBall_div {d : ℝ} (hd : 0 ≤ d)
    (x : X) :
    AntitoneOn (fun r : ℝ ↦ μH[d] (closedBall x r) / ENNReal.ofReal r ^ d) (Ioi 0) :=
  fun _ hr _ _ hrR ↦ IsBusemannConcaveSpace.hausdorffMeasure_closedBall_div_le hd x hr hrR

end RadialComparison

section DimensionLowerBound

private lemma exists_isometry_Icc_mapsTo_of_isOpen {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] [Nontrivial X] {U : Set X} (hU_ne : U.Nonempty)
    (hU_open : IsOpen U) :
    ∃ (L : ℝ) (ψ : Icc (0 : ℝ) L → X), 0 < L ∧ Isometry ψ ∧ range ψ ⊆ U := by
  obtain ⟨x, hx⟩ := hU_ne
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hU_open x hx
  obtain ⟨y, hy⟩ := exists_ne x
  have hD : 0 < dist x y := dist_pos.2 hy.symm
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  set L : ℝ := min (dist x y) (r / 2)
  have hL : 0 < L := lt_min hD (half_pos hr)
  have hLD : L ≤ dist x y := min_le_left _ _
  have hLr : L < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let ψ : Icc (0 : ℝ) L → X := fun s ↦ γ ((s : ℝ) / dist x y)
  refine ⟨L, ψ, hL, Isometry.of_dist_eq fun s t ↦ ?_, ?_⟩
  · have hs : (s : ℝ) / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg s.2.1 hD.le, (div_le_one hD).2 (s.2.2.trans hLD)⟩
    have ht : (t : ℝ) / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.2.1 hD.le, (div_le_one hD).2 (t.2.2.trans hLD)⟩
    rw [hγ.dist_eq _ hs _ ht, ← sub_div, abs_div, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']
    rfl
  · rintro _ ⟨s, rfl⟩
    refine hball ?_
    have hs : (s : ℝ) / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg s.2.1 hD.le, (div_le_one hD).2 (s.2.2.trans hLD)⟩
    rw [mem_ball, dist_comm, hγ.dist_source_apply hs, div_mul_cancel₀ _ hD.ne']
    exact s.2.2.trans_lt hLr

/-- Every nonempty open subset of a nontrivial Busemann concave metric space has Hausdorff
dimension at least $1$. -/
theorem IsBusemannConcaveSpace.one_le_dimH_of_isOpen {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [Nontrivial X] {U : Set X} (hU_ne : U.Nonempty)
    (hU_open : IsOpen U) :
    (1 : ℝ≥0∞) ≤ dimH U := by
  obtain ⟨L, ψ, hL, hψ_iso, hrange⟩ := exists_isometry_Icc_mapsTo_of_isOpen hU_ne hU_open
  have h_icc_ne_zero : μH[(1 : ℝ≥0)] (Icc (0 : ℝ) L) ≠ 0 := by
    rw [NNReal.coe_one, hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.2 hL).ne'
  calc
    (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
    _ ≤ dimH (Icc (0 : ℝ) L) := le_dimH_of_hausdorffMeasure_ne_zero h_icc_ne_zero
    _ = dimH (Subtype.val '' (univ : Set (Icc (0 : ℝ) L))) := by
        rw [image_univ, Subtype.range_coe]
    _ = dimH (univ : Set (Icc (0 : ℝ) L)) := isometry_subtype_coe.dimH_image univ
    _ = dimH (ψ '' univ) := (hψ_iso.dimH_image univ).symm
    _ ≤ dimH U := dimH_mono (by simpa [image_univ] using hrange)

/-- In a nontrivial Busemann concave Borel metric space, if a nonempty open set $U$ has finite
$d$-dimensional Hausdorff measure ($d \ge 0$), then $1 \le d$. -/
theorem IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_lt_top {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X] {U : Set X}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) :
    1 ≤ d := by
  lift d to ℝ≥0 using hd
  have hle : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) :=
    (IsBusemannConcaveSpace.one_le_dimH_of_isOpen hU_ne hU_open).trans
      (dimH_le_of_hausdorffMeasure_ne_top hlt.ne)
  exact_mod_cast hle

/-- Natural-number specialization of
`Metric.IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_lt_top`: if a nonempty open set $U$ in a
nontrivial Busemann concave Borel metric space has $\mathcal{H}^n(U) < \infty$ ($n \in \mathbb{N}$),
then $1 \le n$. -/
theorem IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_nat_lt_top {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X] {U : Set X}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) {n : ℕ} (hlt : μH[(n : ℝ)] U < ⊤) :
    1 ≤ n := by
  exact_mod_cast IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_lt_top hU_ne hU_open
    (Nat.cast_nonneg n) hlt

end DimensionLowerBound

/-! ### Global Doubling, Metric-Topological Bridges, and Canonical `MetricMeasureSpace` -/

section DoublingAndBridges

variable {X : Type*} [MetricSpace X] [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X]

/-- In a Busemann concave Borel metric space carrying a bounded nonempty open set $U$ with
$0 < \mathcal{H}^d(U) < \infty$ ($d \ge 0$), the Hausdorff measure $\mathcal{H}^d$ is globally
closed-ball doubling with constant $2^d$. -/
theorem IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    IsDoublingMetricMeasureWith ((2 : ℝ) ^ d) (μH[d] : Measure X) := by
  refine isDoublingMetricMeasureWith_iff.2 ⟨Real.one_le_rpow one_le_two hd, fun x {r} hr ↦ ?_⟩
  refine ⟨IsBusemannConcaveSpace.hausdorffMeasure_closedBall_pos hU_bdd hd hpos x (by positivity),
    ?_, IsBusemannConcaveSpace.hausdorffMeasure_closedBall_lt_top hU_ne hU_open hd hlt x r⟩
  have hbg := IsBusemannConcaveSpace.hausdorffMeasure_closedBall_mul_le hd x hr
    (by linarith : r ≤ 2 * r)
  rw [mul_div_cancel_right₀ 2 hr.ne'] at hbg
  rwa [ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < 2)] at hbg

/-- Natural-number specialization of
`Metric.IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure` with doubling constant
$2^n$. -/
theorem IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure_nat {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {n : ℕ}
    (hpos : 0 < μH[(n : ℝ)] U) (hlt : μH[(n : ℝ)] U < ⊤) :
    IsDoublingMetricMeasureWith ((2 : ℝ) ^ n) (μH[(n : ℝ)] : Measure X) := by
  simpa [Real.rpow_natCast] using
    IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure hU_bdd hU_ne hU_open
      (Nat.cast_nonneg n) hpos hlt

/-- Global closed-ball doubling (`MeasureTheory.IsDoublingMetricMeasure`) of $\mathcal{H}^d$ on a
Busemann concave Borel metric space with $0 < \mathcal{H}^d(U) < \infty$. -/
theorem IsBusemannConcaveSpace.isDoublingMetricMeasure_hausdorffMeasure {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    IsDoublingMetricMeasure (μH[d] : Measure X) :=
  (IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure hU_bdd hU_ne hU_open hd
    hpos hlt).isDoublingMetricMeasure

/-- Quantitative metric doubling (`Metric.IsDoublingWith ⌊(2 ^ d) ^ 4⌋₊ X`) of a Busemann concave
Borel metric space with $0 < \mathcal{H}^d(U) < \infty$. -/
theorem IsBusemannConcaveSpace.isDoublingWith_hausdorffMeasure {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    IsDoublingWith ⌊((2 : ℝ) ^ d) ^ 4⌋₊ X :=
  (IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure hU_bdd hU_ne hU_open hd
    hpos hlt).metric_isDoublingWith

/-- For $n \in \mathbb{N}$, a Busemann concave Borel metric space carrying a bounded nonempty open
set $U$ with $0 < \mathcal{H}^n(U) < \infty$ is metric doubling with constant $16^n$. -/
theorem IsBusemannConcaveSpace.isDoublingWith_hausdorffMeasure_nat {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {n : ℕ}
    (hpos : 0 < μH[(n : ℝ)] U) (hlt : μH[(n : ℝ)] U < ⊤) :
    IsDoublingWith (16 ^ n) X := by
  have h := IsBusemannConcaveSpace.isDoublingWith_hausdorffMeasure hU_bdd hU_ne hU_open
    (Nat.cast_nonneg n) hpos hlt
  have hpow : (((2 : ℝ) ^ (n : ℝ)) ^ 4) = ((16 ^ n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rwa [hpow, Nat.floor_natCast] at h

/-- Metric doubling (`Metric.IsDoubling X`) of a Busemann concave Borel metric space with
$0 < \mathcal{H}^d(U) < \infty$. Registered as a theorem rather than a global instance because the
conclusion does not mention $U$ or $d$. -/
theorem IsBusemannConcaveSpace.isDoubling_of_hausdorffMeasure {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    IsDoubling X :=
  (IsBusemannConcaveSpace.isDoublingWith_hausdorffMeasure hU_bdd hU_ne hU_open hd hpos
    hlt).isDoubling

/-- Separability of a Busemann concave Borel metric space carrying a bounded nonempty open set $U$
with $0 < \mathcal{H}^d(U) < \infty$. -/
theorem IsBusemannConcaveSpace.separableSpace_of_hausdorffMeasure {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    SeparableSpace X := by
  let _ := IsBusemannConcaveSpace.isDoublingMetricMeasure_hausdorffMeasure hU_bdd hU_ne hU_open hd
    hpos hlt
  exact IsDoublingMetricMeasure.toSeparableSpace (μH[d] : Measure X)

/-- Second countability of a Busemann concave Borel metric space carrying a bounded nonempty open
set $U$ with $0 < \mathcal{H}^d(U) < \infty$. -/
theorem IsBusemannConcaveSpace.secondCountableTopology_of_hausdorffMeasure {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    SecondCountableTopology X := by
  let _ := IsBusemannConcaveSpace.isDoublingMetricMeasure_hausdorffMeasure hU_bdd hU_ne hU_open hd
    hpos hlt
  exact IsDoublingMetricMeasure.toSecondCountableTopology (μH[d] : Measure X)

/-- Metric properness of a complete Busemann concave Borel metric space carrying a bounded nonempty
open set $U$ with $0 < \mathcal{H}^d(U) < \infty$. -/
theorem IsBusemannConcaveSpace.properSpace_of_hausdorffMeasure [CompleteSpace X] {U : Set X}
    (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d)
    (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    ProperSpace X := by
  let _ := IsBusemannConcaveSpace.isDoublingMetricMeasure_hausdorffMeasure hU_bdd hU_ne hU_open hd
    hpos hlt
  exact IsDoublingMetricMeasure.toProperSpace (μH[d] : Measure X)

/-- In a Busemann concave Borel metric space where some bounded set $U$ has positive
$d$-dimensional Hausdorff measure ($d \ge 0$), the topological support of $\mathcal{H}^d$ is the
whole space $X$. -/
theorem IsBusemannConcaveSpace.support_hausdorffMeasure_eq_univ {U : Set X}
    (hU_bdd : IsBounded U) {d : ℝ} (hd : 0 ≤ d) (hpos : 0 < μH[d] U) :
    (μH[d] : Measure X).support = univ := by
  let _ : (μH[d] : Measure X).IsOpenPosMeasure :=
    ⟨fun V hV hV_ne ↦
      (IsBusemannConcaveSpace.hausdorffMeasure_pos_of_isOpen hU_bdd hV_ne hV hd hpos).ne'⟩
  exact Measure.support_eq_univ

/-- The canonical `TauCeti.MetricMeasureSpace` with reference measure $\mathcal{H}^d$ on a complete
second-countable Busemann concave Borel metric space admitting a nonempty open set $U$ with
$\mathcal{H}^d(U) < \infty$ ($d \ge 0$). -/
noncomputable def IsBusemannConcaveSpace.hausdorffMetricMeasureSpace [CompleteSpace X]
    [SecondCountableTopology X] {U : Set X} (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ}
    (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) :
    TauCeti.MetricMeasureSpace X where
  reference := μH[d]
  finite_bounded _ hs :=
    IsBusemannConcaveSpace.hausdorffMeasure_lt_top_of_isOpen hU_ne hU_open hs hd hlt

@[simp, grind =]
theorem IsBusemannConcaveSpace.reference_hausdorffMetricMeasureSpace [CompleteSpace X]
    [SecondCountableTopology X] {U : Set X} (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ}
    (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) :
    (IsBusemannConcaveSpace.hausdorffMetricMeasureSpace hU_ne hU_open hd hlt).reference = μH[d] :=
  rfl

/-- When the open set $U$ is also bounded and satisfies $0 < \mathcal{H}^d(U)$, the support of
`Metric.IsBusemannConcaveSpace.hausdorffMetricMeasureSpace` is the whole space $X$. -/
theorem IsBusemannConcaveSpace.support_hausdorffMetricMeasureSpace [CompleteSpace X]
    [SecondCountableTopology X] {U : Set X} (hU_bdd : IsBounded U) (hU_ne : U.Nonempty)
    (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d) (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) :
    (IsBusemannConcaveSpace.hausdorffMetricMeasureSpace hU_ne hU_open hd hlt).support = univ := by
  rw [TauCeti.MetricMeasureSpace.support_def,
    IsBusemannConcaveSpace.reference_hausdorffMetricMeasureSpace]
  exact IsBusemannConcaveSpace.support_hausdorffMeasure_eq_univ hU_bdd hd hpos

end DoublingAndBridges

/-! ### Measure Contraction Property $\mathrm{MCP}(0, d)$ -/

section MeasureContraction

private lemma subsingleton_of_hausdorffMeasure_zero_ball_lt_top {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [MeasurableSpace X] [BorelSpace X] (o : X)
    (hfin : μH[(0 : ℝ)] (ball o 1) < ⊤) : Subsingleton X := by
  refine subsingleton_iff.2 fun x y ↦ ?_
  by_contra hne
  have : Nontrivial X := ⟨⟨x, y, hne⟩⟩
  have h1 : (1 : ℝ) ≤ 0 :=
    IsBusemannConcaveSpace.one_le_of_hausdorffMeasure_lt_top ⟨o, mem_ball_self zero_lt_one⟩
      isOpen_ball le_rfl hfin
  linarith

variable {X : Type*} [MetricSpace X] [IsBusemannConcaveSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Measure contraction property $\mathrm{MCP}(0, d)$ for Busemann concave spaces**: every
complete Polish Busemann concave metric-measure space $M$ with reference measure $\mathcal{H}^d$
($d \ge 0$) satisfies `TauCeti.MetricMeasureSpace.MeasureContraction M 0 d`. -/
theorem IsBusemannConcaveSpace.measureContraction_hausdorffMeasure
    (M : TauCeti.MetricMeasureSpace X) {d : ℝ} (hd : 0 ≤ d) (hM : M.reference = μH[d]) :
    M.MeasureContraction 0 d := by
  rw [TauCeti.MetricMeasureSpace.measureContraction_iff]
  intro o _ A hA hpos hfin
  set μ : Measure X := M.reference
  have hprob : IsProbabilityMeasure μ[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos.ne' hfin.ne
  have h_pair : Measurable fun y : X ↦ (y, o) := measurable_id.prodMk measurable_const
  set π : Measure (X × X) := μ[|A].map fun y ↦ (y, o)
  obtain ⟨G, hG_meas, hG_ae⟩ := Measure.exists_measurable_ae_mem_geodesicPaths π
    (.of_forall fun z ↦ TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths z.1 z.2)
  set F : X → C(I, X) := fun y ↦ G (y, o)
  have hF_meas : Measurable F := hG_meas.comp h_pair
  have hGood_ae : ∀ᵐ y ∂μ[|A], F y ∈ TauCeti.geodesicPaths X ∧ F y 0 = y ∧ F y 1 = o :=
    ae_of_ae_map h_pair.aemeasurable hG_ae
  set η : Measure C(I, X) := μ[|A].map F
  have hη_geo : ∀ᵐ γ ∂η, γ ∈ TauCeti.geodesicPaths X :=
    (ae_map_iff hF_meas.aemeasurable TauCeti.isClosed_geodesicPaths.measurableSet).2
      (hGood_ae.mono fun _ hy ↦ hy.1)
  have hη_zero : η.timeMarginal 0 = μ[|A] := by
    rw [Measure.timeMarginal_map _ hF_meas]
    conv_rhs => rw [← Measure.map_id (μ := μ[|A])]
    exact Measure.map_congr (hGood_ae.mono fun _ hy ↦ hy.2.1)
  have hη_one : η.timeMarginal 1 = Measure.dirac o := by
    rw [Measure.timeMarginal_map _ hF_meas]
    have hconst : μ[|A].map (fun y ↦ F y 1) = μ[|A].map (fun _ : X ↦ o) :=
      Measure.map_congr (hGood_ae.mono fun _ hy ↦ hy.2.2)
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  refine ⟨η, hη_geo, hη_zero, hη_one, fun t ↦ ?_⟩
  have hdens : (η.withDensity fun γ ↦
      TauCeti.distortionTau 0 d (1 - t) (dist (γ 0) (γ 1)) ^ d) =
        ENNReal.ofReal (1 - (t : ℝ)) ^ d • η := by
    simp only [TauCeti.distortionTau_zero_left]
    exact withDensity_const _
  rw [hdens, Measure.timeMarginal_smul]
  rcases (unitInterval.le_one t).lt_or_eq with ht | ht
  · set s : ℝ := 1 - (t : ℝ)
    have hs_pos : 0 < s := sub_pos.2 ht
    have hs_le1 : s ≤ 1 := sub_le_self 1 (unitInterval.nonneg t)
    set Good : Set X := {y : X | F y ∈ TauCeti.geodesicPaths X ∧ F y 0 = y ∧ F y 1 = o}
    have h_null : μ (A ∩ Goodᶜ) = 0 := by
      have hcond0 : μ[Goodᶜ | A] = 0 := ae_iff.1 hGood_ae
      rw [ProbabilityTheory.cond_apply hA] at hcond0
      exact (mul_eq_zero.1 hcond0).resolve_left (ENNReal.inv_ne_zero.2 hfin.ne)
    let φ : Good → X := fun u ↦ F u.1 t
    let K : ℝ≥0 := ⟨s⁻¹, (inv_pos.2 hs_pos).le⟩
    have hφ_anti : AntilipschitzWith K φ := by
      refine AntilipschitzWith.of_le_mul_dist fun u₁ u₂ ↦ ?_
      have hseg₁ := (TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.1 u₁.2.1).reverse
      have hseg₂ := (TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.1 u₂.2.1).reverse
      rw [u₁.2.2.1, u₁.2.2.2] at hseg₁
      rw [u₂.2.2.1, u₂.2.2.2] at hseg₂
      have hdist := IsBusemannConcaveSpace.dist_le_div_mul_dist hseg₁ hseg₂ ⟨hs_pos, hs_le1⟩
      have h1s : 1 - s = (t : ℝ) := by simp [s]
      change dist u₁.1 u₂.1 ≤ s⁻¹ * dist (F u₁.1 t) (F u₂.1 t)
      simpa only [h1s, IccExtend_of_mem _ _ t.2, Subtype.coe_eta] using hdist
    refine Measure.le_iff.2 fun B hB ↦ ?_
    have hFt_meas : Measurable fun y : X ↦ F y t :=
      (ContinuousMap.measurable_eval t).comp hF_meas
    rw [_root_.smul_apply, smul_eq_mul, Measure.timeMarginal_map _ hF_meas,
      Measure.map_apply hFt_meas hB, ProbabilityTheory.cond_apply hA, _root_.smul_apply,
      smul_eq_mul]
    set S : Set X := (fun y : X ↦ F y t) ⁻¹' B
    have hsub : A ∩ S ⊆ (Good ∩ (A ∩ S)) ∪ (A ∩ Goodᶜ) := fun y hy ↦ by
      by_cases hyG : y ∈ Good
      · exact Or.inl ⟨hyG, hy⟩
      · exact Or.inr ⟨hy.1, hyG⟩
    have hmeas_le : μ (A ∩ S) ≤ μ (Good ∩ (A ∩ S)) := by
      calc
        μ (A ∩ S) ≤ μ ((Good ∩ (A ∩ S)) ∪ (A ∩ Goodᶜ)) := measure_mono hsub
        _ ≤ μ (Good ∩ (A ∩ S)) + μ (A ∩ Goodᶜ) := measure_union_le _ _
        _ = μ (Good ∩ (A ∩ S)) := by rw [h_null, add_zero]
    set E : Set Good := Subtype.val ⁻¹' (A ∩ S)
    have hE_eq : μH[d] (Good ∩ (A ∩ S)) = μH[d] E := by
      rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl hd) E, Subtype.image_preimage_coe]
    have hφE_sub : φ '' E ⊆ B := by
      rintro _ ⟨u, hu, rfl⟩
      exact hu.2
    have hK_cancel : ENNReal.ofReal s ^ d * (K : ℝ≥0∞) ^ d = 1 := by
      have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal s⁻¹ := by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (inv_pos.2 hs_pos).le]
        rfl
      rw [hK_eq, ← ENNReal.mul_rpow_of_nonneg _ _ hd, ← ENNReal.ofReal_mul hs_pos.le,
        mul_inv_cancel₀ hs_pos.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
    have hB_bound : ENNReal.ofReal s ^ d * μ (A ∩ S) ≤ μ B := by
      rw [show μ = μH[d] from hM] at hmeas_le ⊢
      calc
        ENNReal.ofReal s ^ d * μH[d] (A ∩ S)
          ≤ ENNReal.ofReal s ^ d * μH[d] (Good ∩ (A ∩ S)) := mul_le_mul_right hmeas_le _
        _ = ENNReal.ofReal s ^ d * μH[d] E := by rw [hE_eq]
        _ ≤ ENNReal.ofReal s ^ d * ((K : ℝ≥0∞) ^ d * μH[d] (φ '' E)) :=
            mul_le_mul_right (hφ_anti.le_hausdorffMeasure_image hd E) _
        _ ≤ ENNReal.ofReal s ^ d * ((K : ℝ≥0∞) ^ d * μH[d] B) :=
            mul_le_mul_right (mul_le_mul_right (measure_mono hφE_sub) _) _
        _ = (ENNReal.ofReal s ^ d * (K : ℝ≥0∞) ^ d) * μH[d] B := by ring
        _ = μH[d] B := by rw [hK_cancel, one_mul]
    calc
      ENNReal.ofReal s ^ d * ((μ A)⁻¹ * μ (A ∩ S))
        = (μ A)⁻¹ * (ENNReal.ofReal s ^ d * μ (A ∩ S)) := by ring
      _ ≤ (μ A)⁻¹ * μ B := mul_le_mul_right hB_bound _
  · rcases hd.eq_or_lt with rfl | hd_pos
    · have ht1 : t = 1 := Subtype.ext ht
      rw [ht1, ENNReal.rpow_zero, one_smul, hη_one]
      have hball_fin : μH[(0 : ℝ)] (ball o 1) < ⊤ :=
        hM ▸ M.finite_bounded (ball o 1) isBounded_ball
      have hsub : Subsingleton X := subsingleton_of_hausdorffMeasure_zero_ball_lt_top o hball_fin
      have hA_ne : A.Nonempty := nonempty_iff_ne_empty.2 (by rintro rfl; simp at hpos)
      obtain ⟨a, ha⟩ := hA_ne
      have hoA : o ∈ A := hsub.elim a o ▸ ha
      refine Measure.le_iff.2 fun B hB ↦ ?_
      rw [Measure.dirac_apply' o hB, _root_.smul_apply, smul_eq_mul]
      by_cases hoB : o ∈ B
      · have hAB : A ⊆ B := fun x _ ↦ hsub.elim x o ▸ hoB
        rw [indicator_of_mem hoB, Pi.one_apply, ← ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
        exact mul_le_mul_right (measure_mono hAB) _
      · simp [hoB]
    · simp only [ht, sub_self, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hd_pos, zero_smul]
      exact Measure.zero_le _

/-- Monotonicity corollary: for every $K \le 0$ and $d \ge 0$, a complete Polish Busemann concave
metric-measure space with reference measure $\mathcal{H}^d$ satisfies $\mathrm{MCP}(K, d)$. -/
theorem IsBusemannConcaveSpace.measureContraction_of_nonpos_hausdorffMeasure
    (M : TauCeti.MetricMeasureSpace X) {K d : ℝ} (hK : K ≤ 0) (hd : 0 ≤ d)
    (hM : M.reference = μH[d]) :
    M.MeasureContraction K d :=
  (IsBusemannConcaveSpace.measureContraction_hausdorffMeasure M hd hM).mono hK hd

/-- Direct specialization of `Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMeasure` to
`Metric.IsBusemannConcaveSpace.hausdorffMetricMeasureSpace`. -/
theorem IsBusemannConcaveSpace.measureContraction_hausdorffMetricMeasureSpace {U : Set X}
    (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ} (hd : 0 ≤ d) (hlt : μH[d] U < ⊤) :
    (IsBusemannConcaveSpace.hausdorffMetricMeasureSpace hU_ne hU_open hd hlt).MeasureContraction
      0 d :=
  IsBusemannConcaveSpace.measureContraction_hausdorffMeasure _ hd rfl

/-- Natural-number specialization of
`Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMeasure`: $\mathrm{MCP}(0, n)$ for
$n \in \mathbb{N}$ when $M.\mathrm{reference} = \mathcal{H}^n$. -/
theorem IsBusemannConcaveSpace.measureContraction_hausdorffMeasure_nat
    (M : TauCeti.MetricMeasureSpace X) {n : ℕ} (hM : M.reference = μH[(n : ℝ)]) :
    M.MeasureContraction 0 n :=
  IsBusemannConcaveSpace.measureContraction_hausdorffMeasure M (Nat.cast_nonneg n) hM

end MeasureContraction

/-! ### Non-Cut Points $I_x$, Borel Measurability, and Full $\mathcal{H}^d$-Measure -/

section NonCutPoints

/-- The set $I_x$ of *non-cut points* relative to $x \in X$ in a pseudometric space: the set of
all $y \in X$ admitting $z \ne y$ such that $d(x, y) + d(y, z) = d(x, z)$. -/
def nonCutPoints {X : Type*} [PseudoMetricSpace X] (x : X) : Set X :=
  {y : X | ∃ z : X, z ≠ y ∧ dist x y + dist y z = dist x z}

/-- Definitional unfolding of `Metric.nonCutPoints`. -/
lemma nonCutPoints_def {X : Type*} [PseudoMetricSpace X] (x : X) :
    nonCutPoints x = {y : X | ∃ z : X, z ≠ y ∧ dist x y + dist y z = dist x z} :=
  rfl

@[simp, grind =]
lemma mem_nonCutPoints_iff {X : Type*} [PseudoMetricSpace X] {x y : X} :
    y ∈ nonCutPoints x ↔ ∃ z : X, z ≠ y ∧ dist x y + dist y z = dist x z :=
  Iff.rfl

/-- In any nontrivial metric space, the basepoint $x$ itself belongs to `Metric.nonCutPoints x`. -/
theorem self_mem_nonCutPoints {X : Type*} [MetricSpace X] [Nontrivial X] (x : X) :
    x ∈ nonCutPoints x := by
  obtain ⟨z, hz⟩ := exists_ne x
  exact ⟨z, hz, by simp⟩

/-- Along any nondegenerate constant-speed geodesic path $\gamma \in \mathrm{geodesicPaths}(X)$
ending at $x = \gamma(1)$ with $\gamma(0) \ne x$, every point $\gamma(t)$ at positive parameter
$t > 0$ belongs to `Metric.nonCutPoints x`. -/
theorem mem_nonCutPoints_of_mem_geodesicPaths {X : Type*} [MetricSpace X] {γ : C(I, X)}
    (hγ : γ ∈ TauCeti.geodesicPaths X) {x : X} (hγ1 : γ 1 = x) (hne : γ 0 ≠ x) {t : I}
    (ht : 0 < (t : ℝ)) :
    γ t ∈ nonCutPoints x := by
  refine ⟨γ 0, ?_, ?_⟩
  · intro heq
    have hd : dist (γ 0) (γ t) = 0 := by rw [heq, dist_self]
    rw [TauCeti.mem_geodesicPaths_iff.1 hγ 0 t, Icc.coe_zero, zero_sub, abs_neg,
      abs_of_pos ht, hγ1] at hd
    exact (mul_pos ht (dist_pos.2 hne)).ne' hd
  · have hd1 := TauCeti.mem_geodesicPaths_iff.1 hγ 1 t
    have hd0 := TauCeti.mem_geodesicPaths_iff.1 hγ t 0
    rw [Icc.coe_one, abs_of_nonneg (sub_nonneg.2 t.2.2), hγ1] at hd1
    rw [Icc.coe_zero, sub_zero, abs_of_pos ht, hγ1] at hd0
    rw [hd1, hd0, dist_comm x (γ 0)]
    ring

/-- **Geodesic germ characterization of non-cut points**: in a geodesic metric space, $y$ belongs
to `Metric.nonCutPoints x` if and only if $y = \gamma(t)$ for some unit-speed minimizing geodesic
germ $\gamma$ based at $x$ and some $t \in [0, L_\gamma)$ strictly before the endpoint of
$\gamma$. -/
theorem mem_nonCutPoints_iff_exists_unitGeodesicGerm {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {x y : X} :
    y ∈ nonCutPoints x ↔
      ∃ (γ : UnitGeodesicGerm X x) (t : ℝ), t ∈ Ico 0 γ.len ∧ γ t = y := by
  constructor
  · rintro ⟨z, hzy, hadd⟩
    by_cases hyx : y = x
    · subst hyx
      have hxz : 0 < dist y z := dist_pos.2 hzy.symm
      obtain ⟨γ₀, hγ₀⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
      refine ⟨⟨fun s ↦ γ₀ (s / dist y z), dist y z, hxz, by rw [zero_div, hγ₀.source],
        fun s hs u hu ↦ ?_⟩, 0, ⟨le_rfl, hxz⟩, ?_⟩
      · have hs' : s / dist y z ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hs.1 hxz.le, (div_le_one hxz).2 hs.2⟩
        have hu' : u / dist y z ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hu.1 hxz.le, (div_le_one hxz).2 hu.2⟩
        rw [hγ₀.dist_eq _ hs' _ hu', ← sub_div, abs_div, abs_of_pos hxz,
          div_mul_cancel₀ _ hxz.ne']
      · simp [hγ₀.source]
    · set a : ℝ := dist x y
      set b : ℝ := dist y z
      have ha : 0 < a := dist_pos.2 (Ne.symm hyx)
      have hb : 0 < b := dist_pos.2 hzy.symm
      have hab : 0 < a + b := add_pos ha hb
      obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
      obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
      let f : ℝ → X := fun s ↦ if s ≤ a then γ₁ (s / a) else γ₂ ((s - a) / b)
      have hf0 : f 0 = x := by
        simp only [f, ha.le, ↓reduceIte, zero_div, hγ₁.source]
      have hfa : f a = y := by
        simp only [f, le_rfl, ↓reduceIte, div_self ha.ne', hγ₁.target]
      have hf_xs : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) (a + b) → dist x (f s) ≤ s ∧
          dist (f s) z ≤ (a + b) - s := by
        intro s hs
        by_cases hsa : s ≤ a
        · have hs1 : s / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ha.le, (div_le_one ha).2 hsa⟩
          have hd_x : dist x (f s) = s := by
            simp only [f, hsa, ↓reduceIte]
            rw [hγ₁.dist_source_apply hs1, div_mul_cancel₀ _ ha.ne']
          have hd_y : dist (f s) y = a - s := by
            simp only [f, hsa, ↓reduceIte]
            rw [hγ₁.dist_apply_target hs1]
            field_simp [ha.ne']
            ring
          refine ⟨hd_x.le, ?_⟩
          calc
            dist (f s) z ≤ dist (f s) y + dist y z := dist_triangle _ _ _
            _ = (a - s) + b := by rw [hd_y]
            _ = (a + b) - s := by ring
        · push Not at hsa
          have hs2 : (s - a) / b ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.2 hsa.le) hb.le, (div_le_one hb).2 (by linarith [hs.2])⟩
          have hf_eq : f s = γ₂ ((s - a) / b) := ite_eq_right hsa.not_ge
          have hd_y : dist y (f s) = s - a := by
            rw [hf_eq, hγ₂.dist_source_apply hs2, div_mul_cancel₀ _ hb.ne']
          have hd_z : dist (f s) z = (a + b) - s := by
            rw [hf_eq, hγ₂.dist_apply_target hs2]
            field_simp [hb.ne']
            ring
          refine ⟨?_, hd_z.le⟩
          calc
            dist x (f s) ≤ dist x y + dist y (f s) := dist_triangle _ _ _
            _ = a + (s - a) := by rw [hd_y]
            _ = s := by ring
      have hf_unit : ∀ s ∈ Icc (0 : ℝ) (a + b), ∀ u ∈ Icc (0 : ℝ) (a + b),
          dist (f s) (f u) = |s - u| := by
        intro s hs u hu
        wlog hsu : s ≤ u generalizing s u
        · rw [dist_comm, abs_sub_comm]
          exact this u hu s hs (le_of_not_ge hsu)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsu)]
        refine le_antisymm ?_ ?_
        · by_cases hua : u ≤ a
          · have hs1 : s / a ∈ Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hs.1 ha.le, (div_le_one ha).2 (hsu.trans hua)⟩
            have hu1 : u / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 ha.le, (div_le_one ha).2 hua⟩
            simp only [f, hsu.trans hua, hua, ↓reduceIte]
            rw [hγ₁.dist_eq _ hs1 _ hu1, ← sub_div, abs_div, abs_of_pos ha,
              div_mul_cancel₀ _ ha.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsu)]
          · push Not at hua
            by_cases hsa : a ≤ s
            · have hs2 : (s - a) / b ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg (sub_nonneg.2 hsa) hb.le, (div_le_one hb).2 (by linarith [hs.2])⟩
              have hu2 : (u - a) / b ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg (sub_nonneg.2 hua.le) hb.le, (div_le_one hb).2 (by linarith [hu.2])⟩
              rcases hsa.eq_or_lt with rfl | hsa_lt
              · rw [hfa, show f u = γ₂ ((u - a) / b) from ite_eq_right hua.not_ge,
                  hγ₂.dist_source_apply hu2, div_mul_cancel₀ _ hb.ne']
              · rw [show f s = γ₂ ((s - a) / b) from ite_eq_right hsa_lt.not_ge,
                  show f u = γ₂ ((u - a) / b) from ite_eq_right hua.not_ge,
                  hγ₂.dist_eq _ hs2 _ hu2,
                  show (s - a) / b - (u - a) / b = (s - u) / b by ring,
                  abs_div, abs_of_pos hb, div_mul_cancel₀ _ hb.ne', abs_sub_comm,
                  abs_of_nonneg (sub_nonneg.2 hsu)]
            · push Not at hsa
              have hs1 : s / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ha.le, (div_le_one ha).2 hsa.le⟩
              have hu2 : (u - a) / b ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg (sub_nonneg.2 hua.le) hb.le, (div_le_one hb).2 (by linarith [hu.2])⟩
              have hd1 : dist (f s) y = a - s := by
                simp only [f, hsa.le, ↓reduceIte]
                rw [hγ₁.dist_apply_target hs1]
                field_simp [ha.ne']
                ring
              have hd2 : dist y (f u) = u - a := by
                rw [show f u = γ₂ ((u - a) / b) from ite_eq_right hua.not_ge,
                  hγ₂.dist_source_apply hu2, div_mul_cancel₀ _ hb.ne']
              calc
                dist (f s) (f u) ≤ dist (f s) y + dist y (f u) := dist_triangle _ _ _
                _ = (a - s) + (u - a) := by rw [hd1, hd2]
                _ = u - s := by ring
        · have hxs := (hf_xs hs).1
          have huz := (hf_xs hu).2
          have htri : dist x z ≤ dist x (f s) + dist (f s) (f u) + dist (f u) z :=
            dist_triangle4 x (f s) (f u) z
          linarith [hadd]
      refine ⟨⟨f, a + b, hab, hf0, hf_unit⟩, a, ⟨ha.le, by linarith⟩, hfa⟩
  · rintro ⟨γ, t, ht, rfl⟩
    refine ⟨γ γ.len, ?_, ?_⟩
    · intro heq
      have hd : dist (γ t) (γ γ.len) = 0 := by rw [heq, dist_self]
      rw [γ.dist_apply ⟨ht.1, ht.2.le⟩ ⟨γ.len_pos.le, le_rfl⟩, abs_sub_comm,
        abs_of_pos (sub_pos.2 ht.2)] at hd
      linarith [ht.2]
    · rw [γ.dist_zero_apply ⟨ht.1, ht.2.le⟩,
        γ.dist_apply ⟨ht.1, ht.2.le⟩ ⟨γ.len_pos.le, le_rfl⟩, γ.dist_zero_endpoint,
        abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
      ring

private lemma isClosed_nonCutPoints_piece {X : Type*} [MetricSpace X] [ProperSpace X] (x : X)
    (k : ℕ) :
    IsClosed {y : X | ∃ z : X, ((k : ℝ) + 1)⁻¹ ≤ dist y z ∧ dist y z ≤ (k : ℝ) + 1 ∧
      dist x y + dist y z = dist x z} := by
  refine isSeqClosed_iff_isClosed.1 fun yseq y₀ hy_mem hy_lim ↦ ?_
  choose zseq hz_lo hz_hi hz_add using hy_mem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_lim 1 zero_lt_one
  have hz_in_ball : ∀ m : ℕ, zseq (m + N) ∈ closedBall y₀ ((k : ℝ) + 2) := fun m ↦ by
    rw [mem_closedBall]
    have hyn : dist (yseq (m + N)) y₀ < 1 := hN (m + N) (Nat.le_add_left N m)
    calc
      dist (zseq (m + N)) y₀
        ≤ dist (zseq (m + N)) (yseq (m + N)) + dist (yseq (m + N)) y₀ := dist_triangle _ _ _
      _ = dist (yseq (m + N)) (zseq (m + N)) + dist (yseq (m + N)) y₀ := by rw [dist_comm]
      _ ≤ ((k : ℝ) + 1) + 1 := add_le_add (hz_hi (m + N)) hyn.le
      _ = (k : ℝ) + 2 := by ring
  obtain ⟨z₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall y₀ ((k : ℝ) + 2)).tendsto_subseq hz_in_ball
  have hy_sub : Tendsto (fun m ↦ yseq (φ m + N)) atTop (𝓝 y₀) :=
    ((tendsto_add_atTop_iff_nat N).2 hy_lim).comp hφ_mono.tendsto_atTop
  have hdist_yz :
      Tendsto (fun m ↦ dist (yseq (φ m + N)) (zseq (φ m + N))) atTop (𝓝 (dist y₀ z₀)) :=
    hy_sub.dist hφ_lim
  have hdist_xy : Tendsto (fun m ↦ dist x (yseq (φ m + N))) atTop (𝓝 (dist x y₀)) :=
    tendsto_const_nhds.dist hy_sub
  have hdist_xz : Tendsto (fun m ↦ dist x (zseq (φ m + N))) atTop (𝓝 (dist x z₀)) :=
    tendsto_const_nhds.dist hφ_lim
  refine ⟨z₀, ?_, ?_, ?_⟩
  · exact ge_of_tendsto' hdist_yz fun m ↦ hz_lo (φ m + N)
  · exact le_of_tendsto' hdist_yz fun m ↦ hz_hi (φ m + N)
  · exact tendsto_nhds_unique (hdist_xy.add hdist_yz)
      (hdist_xz.congr fun m ↦ (hz_add (φ m + N)).symm)

/-- In any proper metric space with measurable open sets, `Metric.nonCutPoints x` is an $F_\sigma$
set and hence measurable. -/
theorem measurableSet_nonCutPoints {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) :
    MeasurableSet (nonCutPoints x) := by
  have heq : nonCutPoints x = ⋃ k : ℕ,
      {y : X | ∃ z : X, ((k : ℝ) + 1)⁻¹ ≤ dist y z ∧ dist y z ≤ (k : ℝ) + 1 ∧
        dist x y + dist y z = dist x z} := by
    ext y
    simp only [mem_nonCutPoints_iff, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hzy, hadd⟩
      have hd_pos : 0 < dist y z := dist_pos.2 hzy.symm
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt (dist y z)
      obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hd_pos
      refine ⟨max k₁ k₂, z, ?_, ?_, hadd⟩
      · have hle : ((max k₁ k₂ : ℕ) + 1 : ℝ)⁻¹ ≤ ((k₂ : ℝ) + 1)⁻¹ := by
          gcongr
          exact_mod_cast le_max_right k₁ k₂
        rw [one_div] at hk₂
        exact hle.trans hk₂.le
      · calc
          dist y z ≤ k₁ := hk₁.le
          _ ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
          _ ≤ (max k₁ k₂ : ℕ) + 1 := by linarith
    · rintro ⟨k, z, hlo, -, hadd⟩
      have hd_pos : 0 < dist y z := (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹).trans_le hlo
      exact ⟨z, (dist_pos.1 hd_pos).symm, hadd⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (isClosed_nonCutPoints_piece x k).measurableSet

private lemma measure_half_rpow_mul_le_sdiff_of_measureContraction {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) {d : ℝ} (hd : 0 ≤ d) (hMCP : M.MeasureContraction 0 d)
    {x : X} (hx_supp : x ∈ M.support) {A : Set X} (hA_meas : MeasurableSet A)
    (hA_nc : A ⊆ (nonCutPoints x)ᶜ) (hA_ne_x : ∀ z ∈ A, z ≠ x) {y₀ : X}
    (hd_xy₀ : 0 < dist x y₀) {ρ : ℝ} (hρ : 0 < ρ) (hρ_le : ρ ≤ 2 * dist x y₀)
    (hB_pos : 0 < M.reference (A ∩ closedBall y₀ (ρ / 2)))
    (hB_lt_top : M.reference (A ∩ closedBall y₀ (ρ / 2)) < ⊤) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * M.reference (A ∩ closedBall y₀ (ρ / 2)) ≤
      M.reference (closedBall y₀ ρ \ A) := by
  set μ : Measure X := M.reference
  set B : Set X := A ∩ closedBall y₀ (ρ / 2)
  have hB_meas : MeasurableSet B := hA_meas.inter measurableSet_closedBall
  obtain ⟨η, hgeo, h₀, h₁, hle⟩ :=
    (TauCeti.MetricMeasureSpace.measureContraction_iff.1 hMCP) x hx_supp B hB_meas hB_pos hB_lt_top
  have hprob_B : IsProbabilityMeasure μ[|B] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hB_pos.ne' hB_lt_top.ne
  have hη_univ : η univ = 1 := by
    have hu := Measure.timeMarginal_apply η 0 MeasurableSet.univ
    rw [h₀, measure_univ] at hu
    simpa using hu.symm
  let _ : IsProbabilityMeasure η := ⟨hη_univ⟩
  set t₀_val : ℝ := ρ / (8 * dist x y₀)
  have ht₀_pos : 0 < t₀_val := div_pos hρ (by positivity)
  have ht₀_le_quarter : t₀_val ≤ 1 / 4 := by
    simp only [t₀_val]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let t₀ : I := ⟨t₀_val, ht₀_pos.le, ht₀_le_quarter.trans (by norm_num)⟩
  set S : Set X := closedBall y₀ ρ \ A
  have hS_meas : MeasurableSet S := measurableSet_closedBall.diff hA_meas
  have hS_ae : ∀ᵐ γ ∂η, γ t₀ ∈ S := by
    have hγ0_ae : ∀ᵐ γ ∂η, γ 0 ∈ B :=
      (Measure.ae_timeMarginal_iff (p := (· ∈ B)) hB_meas).1
        (h₀ ▸ ProbabilityTheory.ae_cond_mem hB_meas)
    filter_upwards [hgeo, hγ0_ae, Measure.ae_eq_of_timeMarginal_eq_dirac h₁]
      with γ hγ hγ0 hγ1
    have hnc : γ t₀ ∈ nonCutPoints x :=
      mem_nonCutPoints_of_mem_geodesicPaths hγ hγ1 (hA_ne_x (γ 0) hγ0.1) ht₀_pos
    refine ⟨?_, fun hA_mem ↦ hA_nc hA_mem hnc⟩
    rw [mem_closedBall]
    have hd_γ0_y0 : dist (γ 0) y₀ ≤ ρ / 2 := mem_closedBall.1 hγ0.2
    have hd_γ0_x : dist (γ 0) x ≤ 2 * dist x y₀ := by
      calc
        dist (γ 0) x ≤ dist (γ 0) y₀ + dist y₀ x := dist_triangle _ _ _
        _ = dist (γ 0) y₀ + dist x y₀ := by rw [dist_comm y₀ x]
        _ ≤ ρ / 2 + dist x y₀ := by linarith
        _ ≤ 2 * dist x y₀ := by linarith
    have hd_step : dist (γ t₀) (γ 0) ≤ ρ / 4 := by
      rw [TauCeti.mem_geodesicPaths_iff.1 hγ t₀ 0, Icc.coe_zero, sub_zero, abs_of_pos ht₀_pos,
        hγ1]
      calc
        t₀_val * dist (γ 0) x ≤ t₀_val * (2 * dist x y₀) :=
          mul_le_mul_of_nonneg_left hd_γ0_x ht₀_pos.le
        _ = ρ / 4 := by
          simp only [t₀_val]
          field_simp [hd_xy₀.ne']
          ring
    calc
      dist (γ t₀) y₀ ≤ dist (γ t₀) (γ 0) + dist (γ 0) y₀ := dist_triangle _ _ _
      _ ≤ ρ / 4 + ρ / 2 := add_le_add hd_step hd_γ0_y0
      _ ≤ ρ := by linarith
  have hηS : η {γ : C(I, X) | γ t₀ ∈ S} = 1 := by
    have hmeas_ev : MeasurableSet {γ : C(I, X) | γ t₀ ∈ S} :=
      ContinuousMap.measurable_eval t₀ hS_meas
    rw [← hη_univ, ← ae_iff_measure_eq hmeas_ev.nullMeasurableSet]
    exact hS_ae
  have hS_le := Measure.le_iff'.1 (hle t₀) S
  simp only [TauCeti.distortionTau_zero_left] at hS_le
  rw [Measure.timeMarginal_withDensity_apply_of_ae_eq hS_meas (ae_of_all _ fun _ _ ↦ rfl),
    hηS, mul_one, _root_.smul_apply, smul_eq_mul] at hS_le
  have h1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) ≤ ENNReal.ofReal (1 - (t₀ : ℝ)) ^ d := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (by change (1 / 2 : ℝ) ≤ 1 - t₀_val; linarith)) hd
  calc
    ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * μ B
      ≤ ENNReal.ofReal (1 - (t₀ : ℝ)) ^ d * μ B := mul_le_mul_left h1 _
    _ ≤ ((μ B)⁻¹ * μ S) * μ B := mul_le_mul_left hS_le _
    _ = ((μ B)⁻¹ * μ B) * μ S := by ring
    _ = μ S := by rw [ENNReal.inv_mul_cancel hB_pos.ne' hB_lt_top.ne, one_mul]

private lemma not_tendsto_setLAverage_of_subset_compl_nonCutPoints {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) {d : ℝ} (hd : 0 ≤ d)
    (hd_doub : IsDoublingMetricMeasureWith ((2 : ℝ) ^ d) M.reference)
    (hMCP : M.MeasureContraction 0 d) {x : X} (hx_supp : x ∈ M.support) {A : Set X}
    (hA_meas : MeasurableSet A) (hA_nc : A ⊆ (nonCutPoints x)ᶜ) (hA_ne_x : ∀ z ∈ A, z ≠ x)
    {y₀ : X} (hy₀A : y₀ ∈ A) :
    ¬ Tendsto (fun r : ℝ ↦ ⨍⁻ z in closedBall y₀ r, A.indicator (1 : X → ℝ≥0∞) z ∂M.reference)
      (𝓝[>] 0) (𝓝 1) := by
  intro hy₀_lim
  set μ : Measure X := M.reference
  have hd_xy₀ : 0 < dist x y₀ := dist_pos.2 (hA_ne_x y₀ hy₀A).symm
  have h_real_lim : Tendsto
      (fun r : ℝ ↦ μ.real (A ∩ closedBall y₀ r) / μ.real (closedBall y₀ r))
      (𝓝[>] 0) (𝓝 1) := by
    have hto := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hy₀_lim
    rw [ENNReal.toReal_one] at hto
    refine hto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    simp only [Function.comp_apply, setLAverage_eq, ENNReal.toReal_div,
      lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas, Pi.one_apply,
      lintegral_const, one_mul, Measure.restrict_apply_univ, Measure.real_def]
  set c : ℝ := (1 / 4 : ℝ) ^ d
  have hc_pos : 0 < c := by positivity
  have hev₁ : ∀ᶠ r : ℝ in 𝓝[>] 0,
      1 / 2 < μ.real (A ∩ closedBall y₀ r) / μ.real (closedBall y₀ r) :=
    h_real_lim.eventually (Ioi_mem_nhds (by norm_num))
  have hev₂ : ∀ᶠ r : ℝ in 𝓝[>] 0,
      1 - c / 4 < μ.real (A ∩ closedBall y₀ r) / μ.real (closedBall y₀ r) :=
    h_real_lim.eventually (Ioi_mem_nhds (by linarith))
  have hhalf_tendsto : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ half_pos hr⟩
  have hev_all : ∀ᶠ r : ℝ in 𝓝[>] 0,
      r ≤ 2 * dist x y₀ ∧
      1 / 2 < μ.real (A ∩ closedBall y₀ (r / 2)) / μ.real (closedBall y₀ (r / 2)) ∧
      1 - c / 4 < μ.real (A ∩ closedBall y₀ r) / μ.real (closedBall y₀ r) := by
    filter_upwards [Ioc_mem_nhdsGT (mul_pos zero_lt_two hd_xy₀), hhalf_tendsto.eventually hev₁,
      hev₂] with r hr h1 h2
    exact ⟨hr.2, h1, h2⟩
  obtain ⟨ρ, ⟨hρ_le, hρ_half_dens, hρ_dens⟩, hρ⟩ :=
    (hev_all.and self_mem_nhdsWithin).exists
  set B : Set X := A ∩ closedBall y₀ (ρ / 2)
  have hV_half_pos : 0 < μ.real (closedBall y₀ (ρ / 2)) :=
    hd_doub.measureReal_closedBall_pos y₀ (half_pos hρ)
  have hV_pos : 0 < μ.real (closedBall y₀ ρ) := hd_doub.measureReal_closedBall_pos y₀ hρ
  have hB_real_gt : (1 / 2 : ℝ) * μ.real (closedBall y₀ (ρ / 2)) < μ.real B :=
    (lt_div_iff₀ hV_half_pos).1 hρ_half_dens
  have hB_pos : 0 < μ B := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hr0 : μ.real B = 0 := by simp [Measure.real, h0]
    linarith
  have hB_lt_top : μ B < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (hd_doub.measure_closedBall_lt_top y₀ (half_pos hρ))
  set S : Set X := closedBall y₀ ρ \ A
  have h_half_le : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * μ B ≤ μ S :=
    measure_half_rpow_mul_le_sdiff_of_measureContraction M hd hMCP hx_supp hA_meas hA_nc hA_ne_x
      hd_xy₀ hρ hρ_le hB_pos hB_lt_top
  have hS_lt_top : μ S ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (hd_doub.measure_closedBall_lt_top y₀ hρ)).ne
  have h_real_mcp : (1 / 2 : ℝ) ^ d * μ.real B ≤ μ.real S := by
    have hto := ENNReal.toReal_mono hS_lt_top h_half_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  have hS_real_eq : μ.real S = μ.real (closedBall y₀ ρ) - μ.real (A ∩ closedBall y₀ ρ) := by
    have hpart : μ S + μ (A ∩ closedBall y₀ ρ) = μ (closedBall y₀ ρ) := by
      rw [inter_comm]
      exact measure_sdiff_add_inter (closedBall y₀ ρ) hA_meas
    have hA_ball_ne_top : μ (A ∩ closedBall y₀ ρ) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (hd_doub.measure_closedBall_lt_top y₀ hρ)).ne
    have hto := congr_arg ENNReal.toReal hpart
    rw [ENNReal.toReal_add hS_lt_top hA_ball_ne_top] at hto
    change μ.real S + μ.real (A ∩ closedBall y₀ ρ) = μ.real (closedBall y₀ ρ) at hto
    linarith
  have hd_real : μ.real (closedBall y₀ ρ) ≤ (2 : ℝ) ^ d * μ.real (closedBall y₀ (ρ / 2)) := by
    have h2 := hd_doub.measureReal_closedBall_two_mul_le y₀ (half_pos hρ)
    rwa [mul_div_cancel₀ ρ two_ne_zero] at h2
  have hc_ident : c * (2 : ℝ) ^ d = (1 / 2 : ℝ) ^ d := by
    simp only [c]
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  have h_upper : μ.real (closedBall y₀ ρ) - μ.real (A ∩ closedBall y₀ ρ) <
      (c / 4) * μ.real (closedBall y₀ ρ) := by
    have hlt := (lt_div_iff₀ hV_pos).1 hρ_dens
    linarith
  have h_lower : (c / 2) * μ.real (closedBall y₀ ρ) < (1 / 2 : ℝ) ^ d * μ.real B := by
    calc
      (c / 2) * μ.real (closedBall y₀ ρ)
        ≤ (c / 2) * ((2 : ℝ) ^ d * μ.real (closedBall y₀ (ρ / 2))) :=
          mul_le_mul_of_nonneg_left hd_real (by positivity)
      _ = (c * (2 : ℝ) ^ d) * ((1 / 2 : ℝ) * μ.real (closedBall y₀ (ρ / 2))) := by ring
      _ = (1 / 2 : ℝ) ^ d * ((1 / 2 : ℝ) * μ.real (closedBall y₀ (ρ / 2))) := by rw [hc_ident]
      _ < (1 / 2 : ℝ) ^ d * μ.real B := mul_lt_mul_of_pos_left hB_real_gt (by positivity)
  nlinarith [hc_pos, hV_pos, h_real_mcp, hS_real_eq, h_upper, h_lower]

/-- **Full $\mathcal{H}^d$-measure of non-cut points**: in a complete nontrivial Busemann concave
Borel metric space carrying a bounded nonempty open set $U$ with $0 < \mathcal{H}^d(U) < \infty$
($d \ge 0$), almost every point with respect to $\mathcal{H}^d$ belongs to
`Metric.nonCutPoints x`. -/
theorem IsBusemannConcaveSpace.ae_mem_nonCutPoints {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [CompleteSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ}
    (hd : 0 ≤ d) (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) (x : X) :
    ∀ᵐ y ∂(μH[d] : Measure X), y ∈ nonCutPoints x := by
  set μ : Measure X := μH[d]
  have hd_doub : IsDoublingMetricMeasureWith ((2 : ℝ) ^ d) μ :=
    IsBusemannConcaveSpace.isDoublingMetricMeasureWith_hausdorffMeasure hU_bdd hU_ne hU_open hd
      hpos hlt
  let _ : IsDoublingMetricMeasure μ := hd_doub.isDoublingMetricMeasure
  let _ : SecondCountableTopology X :=
    IsBusemannConcaveSpace.secondCountableTopology_of_hausdorffMeasure hU_bdd hU_ne hU_open hd
      hpos hlt
  let _ : ProperSpace X :=
    IsBusemannConcaveSpace.properSpace_of_hausdorffMeasure hU_bdd hU_ne hU_open hd hpos hlt
  let M : TauCeti.MetricMeasureSpace X :=
    IsBusemannConcaveSpace.hausdorffMetricMeasureSpace hU_ne hU_open hd hlt
  have hMCP : M.MeasureContraction 0 d :=
    IsBusemannConcaveSpace.measureContraction_hausdorffMeasure M hd rfl
  have hx_supp : x ∈ M.support := by
    rw [IsBusemannConcaveSpace.support_hausdorffMetricMeasureSpace hU_bdd hU_ne hU_open hd hpos
      hlt]
    exact mem_univ x
  rw [ae_iff]
  by_contra h_compl_ne
  have h_compl_sub : (nonCutPoints x)ᶜ ⊆ ⋃ n : ℕ, (nonCutPoints x)ᶜ ∩ closedBall x (n + 1 : ℝ) := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
    exact mem_iUnion.2 ⟨n, hy, mem_closedBall.2 (by linarith)⟩
  have hex_n : ∃ n : ℕ, μ ((nonCutPoints x)ᶜ ∩ closedBall x (n + 1 : ℝ)) ≠ 0 := by
    by_contra! hall
    exact h_compl_ne (measure_mono_null h_compl_sub (measure_iUnion_null hall))
  obtain ⟨n, hn_ne⟩ := hex_n
  set A : Set X := (nonCutPoints x)ᶜ ∩ closedBall x (n + 1 : ℝ)
  have hA_meas : MeasurableSet A :=
    (measurableSet_nonCutPoints x).compl.inter measurableSet_closedBall
  have hA_lt_top : μ A < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (hd_doub.measure_closedBall_lt_top x (by positivity))
  have hfin_int : ∫⁻ z, A.indicator (1 : X → ℝ≥0∞) z ∂μ ≠ ⊤ := by
    rw [lintegral_indicator_one hA_meas]
    exact hA_lt_top.ne
  have hdens_ae := IsUnifLocDoublingMeasure.ae_tendsto_setLAverage_closedBall μ
    (measurable_const.indicator hA_meas).aemeasurable hfin_int
  have hsub_bad : A ⊆ {y : X | ¬ Tendsto
      (fun r : ℝ ↦ ⨍⁻ z in closedBall y r, A.indicator (1 : X → ℝ≥0∞) z ∂μ)
      (𝓝[>] 0) (𝓝 (A.indicator 1 y))} := fun y₀ hy₀A hlim ↦ by
    rw [indicator_of_mem hy₀A, Pi.one_apply] at hlim
    exact not_tendsto_setLAverage_of_subset_compl_nonCutPoints M hd hd_doub hMCP hx_supp hA_meas
      inter_subset_left (fun z hz hzx ↦ hz.1 (hzx ▸ self_mem_nonCutPoints x)) hy₀A hlim
  exact hn_ne (measure_mono_null hsub_bad (ae_iff.1 hdens_ae))

/-- Complement-null restatement of `Metric.IsBusemannConcaveSpace.ae_mem_nonCutPoints`:
$\mathcal{H}^d(X \setminus I_x) = 0$. -/
theorem IsBusemannConcaveSpace.measure_compl_nonCutPoints {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [CompleteSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {d : ℝ}
    (hd : 0 ≤ d) (hpos : 0 < μH[d] U) (hlt : μH[d] U < ⊤) (x : X) :
    μH[d] (nonCutPoints x)ᶜ = 0 :=
  ae_iff.1 (IsBusemannConcaveSpace.ae_mem_nonCutPoints hU_bdd hU_ne hU_open hd hpos hlt x)

/-- Natural-number specialization of `Metric.IsBusemannConcaveSpace.ae_mem_nonCutPoints`:
$\mathcal{H}^n$-almost every point belongs to `Metric.nonCutPoints x`. -/
theorem IsBusemannConcaveSpace.ae_mem_nonCutPoints_nat {X : Type*} [MetricSpace X]
    [IsBusemannConcaveSpace X] [CompleteSpace X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU_bdd : IsBounded U) (hU_ne : U.Nonempty) (hU_open : IsOpen U) {n : ℕ}
    (hpos : 0 < μH[(n : ℝ)] U) (hlt : μH[(n : ℝ)] U < ⊤) (x : X) :
    ∀ᵐ y ∂(μH[(n : ℝ)] : Measure X), y ∈ nonCutPoints x :=
  IsBusemannConcaveSpace.ae_mem_nonCutPoints hU_bdd hU_ne hU_open (Nat.cast_nonneg n) hpos hlt x

end NonCutPoints

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

open scoped Metric.PiLpFour

private lemma hausdorffMeasure_ball_pos_and_lt_top_of_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < μH[(Module.finrank ℝ E : ℝ)] (ball (0 : E) 1) ∧
      μH[(Module.finrank ℝ E : ℝ)] (ball (0 : E) 1) < ⊤ :=
  ⟨isOpen_ball.measure_pos _ ⟨0, mem_ball_self zero_lt_one⟩,
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : E) 1).measure_lt_top⟩

/-- Canonical `TauCeti.MetricMeasureSpace` on $\mathbb{R}$ equipped with $\mathcal{H}^1$
constructed via `Metric.IsBusemannConcaveSpace.hausdorffMetricMeasureSpace` on $U = B(0, 1)$. -/
noncomputable def realHausdorffMetricMeasureSpace : TauCeti.MetricMeasureSpace ℝ :=
  IsBusemannConcaveSpace.hausdorffMetricMeasureSpace ⟨(0 : ℝ), mem_ball_self zero_lt_one⟩
    isOpen_ball zero_le_one (by
      rw [hausdorffMeasure_real, Real.volume_ball]
      exact ENNReal.ofReal_lt_top)

/-- Concrete positive witness: $(\mathbb{R}, d, \mathcal{H}^1)$ satisfies $\mathrm{MCP}(0, 1)$ via
`Metric.IsBusemannConcaveSpace.measureContraction_hausdorffMeasure`. -/
theorem measureContraction_real_hausdorffMeasure :
    realHausdorffMetricMeasureSpace.MeasureContraction 0 1 :=
  IsBusemannConcaveSpace.measureContraction_hausdorffMeasure _ zero_le_one rfl

/-- Concrete positive witness: on $\mathbb{R}$, $\mathcal{H}^1$-almost every point belongs to
`Metric.nonCutPoints x`. -/
theorem ae_mem_nonCutPoints_real (x : ℝ) :
    ∀ᵐ y ∂(μH[1] : Measure ℝ), y ∈ nonCutPoints x := by
  refine IsBusemannConcaveSpace.ae_mem_nonCutPoints (U := ball (0 : ℝ) 1) isBounded_ball
    ⟨0, mem_ball_self zero_lt_one⟩ isOpen_ball zero_le_one ?_ ?_ x
  · rw [hausdorffMeasure_real, Real.volume_ball]
    positivity
  · rw [hausdorffMeasure_real, Real.volume_ball]
    exact ENNReal.ofReal_lt_top

/-- On $\mathbb{R}$, every point is a non-cut point of every basepoint $x$:
`Metric.nonCutPoints x = Set.univ`. -/
theorem nonCutPoints_real_eq_univ (x : ℝ) : nonCutPoints x = univ := by
  ext y
  simp only [mem_nonCutPoints_iff, mem_univ, iff_true]
  rcases le_or_gt x y with hxy | hyx
  · refine ⟨y + 1, by linarith, ?_⟩
    simp only [Real.dist_eq]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · refine ⟨y - 1, by linarith, ?_⟩
    simp only [Real.dist_eq]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
    ring

private lemma euclidean_fin_two_ball_pos_lt_top :
    0 < μH[2] (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      μH[2] (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤ := by
  simpa [finrank_euclideanSpace_fin] using
    hausdorffMeasure_ball_pos_and_lt_top_of_finrank (E := EuclideanSpace ℝ (Fin 2))

/-- Canonical `TauCeti.MetricMeasureSpace` on the Euclidean plane $\mathbb{R}^2$ equipped with
$\mathcal{H}^2$. -/
noncomputable def euclideanFinTwoHausdorffMetricMeasureSpace :
    TauCeti.MetricMeasureSpace (EuclideanSpace ℝ (Fin 2)) :=
  IsBusemannConcaveSpace.hausdorffMetricMeasureSpace ⟨0, mem_ball_self zero_lt_one⟩ isOpen_ball
    zero_le_two (by
      have hfin : μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)]
          (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤ :=
        (measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top
      simpa [finrank_euclideanSpace_fin] using hfin)

/-- Concrete $2$-dimensional positive witness: $(\mathbb{R}^2, d, \mathcal{H}^2)$ satisfies
$\mathrm{MCP}(0, 2)$. -/
theorem measureContraction_euclidean_fin_two :
    euclideanFinTwoHausdorffMetricMeasureSpace.MeasureContraction 0 2 :=
  IsBusemannConcaveSpace.measureContraction_hausdorffMeasure _ zero_le_two rfl

/-- Concrete $2$-dimensional positive witness: on $\mathbb{R}^2$, $\mathcal{H}^2$-almost every
point belongs to `Metric.nonCutPoints x`. -/
theorem ae_mem_nonCutPoints_euclidean_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ y ∂(μH[2] : Measure (EuclideanSpace ℝ (Fin 2))), y ∈ nonCutPoints x :=
  IsBusemannConcaveSpace.ae_mem_nonCutPoints isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩
    isOpen_ball zero_le_two euclidean_fin_two_ball_pos_lt_top.1 euclidean_fin_two_ball_pos_lt_top.2
    x

private lemma piLp_four_fin_two_ball_pos_lt_top :
    0 < μH[2] (ball (0 : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) 1) ∧
      μH[2] (ball (0 : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) 1) < ⊤ := by
  have hfr : Module.finrank ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 4 ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]
  simpa [hfr] using
    hausdorffMeasure_ball_pos_and_lt_top_of_finrank (E := PiLp 4 (fun _ : Fin 2 ↦ ℝ))

/-- Canonical `TauCeti.MetricMeasureSpace` on the non-Riemannian strictly convex Banach plane
$\ell^4(\{0, 1\})$ equipped with $\mathcal{H}^2$. -/
noncomputable def piLpFourFinTwoHausdorffMetricMeasureSpace :
    TauCeti.MetricMeasureSpace (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :=
  IsBusemannConcaveSpace.hausdorffMetricMeasureSpace ⟨0, mem_ball_self zero_lt_one⟩ isOpen_ball
    zero_le_two (by
      have hfr : Module.finrank ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) = 2 := by
        rw [(WithLp.linearEquiv 4 ℝ (Fin 2 → ℝ)).finrank_eq, Module.finrank_fin_fun]
      have hfin : μH[(Module.finrank ℝ (PiLp 4 (fun _ : Fin 2 ↦ ℝ)) : ℝ)]
          (ball (0 : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) 1) < ⊤ :=
        (measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall (0 : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) 1).measure_lt_top
      simpa [hfr] using hfin)

/-- Non-$\mathrm{CBB}(0)$ Banach witness: $\ell^4(\{0, 1\})$ equipped with $\mathcal{H}^2$
satisfies $\mathrm{MCP}(0, 2)$. -/
theorem measureContraction_piLp_four_fin_two :
    piLpFourFinTwoHausdorffMetricMeasureSpace.MeasureContraction 0 2 :=
  IsBusemannConcaveSpace.measureContraction_hausdorffMeasure _ zero_le_two rfl

/-- Non-$\mathrm{CBB}(0)$ Banach witness: on $\ell^4(\{0, 1\})$, $\mathcal{H}^2$-almost every point
belongs to `Metric.nonCutPoints x`. -/
theorem ae_mem_nonCutPoints_piLp_four_fin_two (x : PiLp 4 (fun _ : Fin 2 ↦ ℝ)) :
    ∀ᵐ y ∂(μH[2] : Measure (PiLp 4 (fun _ : Fin 2 ↦ ℝ))), y ∈ nonCutPoints x :=
  IsBusemannConcaveSpace.ae_mem_nonCutPoints isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩
    isOpen_ball zero_le_two piLp_four_fin_two_ball_pos_lt_top.1
    piLp_four_fin_two_ball_pos_lt_top.2 x

/-- The compact unit interval $[0, 1]$ (`unitInterval`) is a Busemann concave metric space. -/
instance instIsBusemannConcaveSpaceUnitInterval : IsBusemannConcaveSpace I := by
  let _ : TauCeti.IsGeodesicSpace I :=
    ⟨fun x y ↦ by
      refine ⟨fun t ↦ ⟨AffineMap.lineMap (x : ℝ) (y : ℝ) (max 0 (min 1 t)),
        (convex_Icc (0 : ℝ) 1).lineMap_mem x.2 y.2
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩, ?_⟩
      refine ⟨by ext; simp, by ext; simp, fun s hs t ht ↦ ?_⟩
      change dist (AffineMap.lineMap (x : ℝ) (y : ℝ) (max 0 (min 1 s)))
          (AffineMap.lineMap (x : ℝ) (y : ℝ) (max 0 (min 1 t))) =
        |s - t| * dist (x : ℝ) (y : ℝ)
      rw [min_eq_right hs.2, max_eq_right hs.1, min_eq_right ht.2, max_eq_right ht.1,
        dist_lineMap_lineMap, Real.dist_eq]⟩
  exact IsBusemannConcaveSpace.of_isometry isometry_subtype_coe

/-- Boundary cut-point witness on $[0, 1]$: the right endpoint $1 \in [0, 1]$ is a cut point of
$0 \in [0, 1]$ (`(1 : I) ∉ nonCutPoints (0 : I)`), showing that `Metric.nonCutPoints x` can be a
strict subset of a Busemann concave space. -/
theorem not_mem_nonCutPoints_unitInterval_one : (1 : I) ∉ nonCutPoints (0 : I) := by
  rintro ⟨z, hz1, hadd⟩
  change dist (0 : ℝ) 1 + dist (1 : ℝ) z.1 = dist (0 : ℝ) z.1 at hadd
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_one, abs_of_nonneg (sub_nonneg.2 z.2.2),
    abs_of_nonneg z.2.1] at hadd
  have hz_eq : (z : ℝ) = 1 := by linarith
  exact hz1 (Subtype.ext hz_eq)

/-- On $[0, 1]$, despite `(1 : I) ∉ nonCutPoints (0 : I)`, $\mathcal{H}^1$-almost every point of
$[0, 1]$ belongs to `Metric.nonCutPoints (0 : I)`. -/
theorem ae_mem_nonCutPoints_unitInterval :
    ∀ᵐ y ∂(μH[1] : Measure I), y ∈ nonCutPoints (0 : I) := by
  let c : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have himg : Subtype.val '' ball c (1 / 4) = Ioo (1 / 4 : ℝ) (3 / 4) := by
    ext r
    simp only [mem_image, mem_ball, Subtype.dist_eq, Real.dist_eq, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := (abs_lt.1 hu).1
      have h2 := (abs_lt.1 hu).2
      change |u.1 - 1 / 2| < 1 / 4 at hu
      constructor <;> linarith [abs_lt.1 hu]
    · rintro ⟨h1, h2⟩
      refine ⟨⟨r, by linarith, by linarith⟩, ?_, rfl⟩
      change |r - 1 / 2| < 1 / 4
      rw [abs_lt]
      constructor <;> linarith
  have hmeas_eq : μH[1] (ball c (1 / 4)) = ENNReal.ofReal (1 / 2) := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) (ball c (1 / 4)),
      himg, hausdorffMeasure_real, Real.volume_Ioo]
    norm_num
  refine IsBusemannConcaveSpace.ae_mem_nonCutPoints (U := ball c (1 / 4)) isBounded_ball
    ⟨c, mem_ball_self (by norm_num)⟩ isOpen_ball zero_le_one ?_ ?_ (0 : I)
  · rw [hmeas_eq]; positivity
  · rw [hmeas_eq]; exact ENNReal.ofReal_lt_top

/-- Sharpness witness for the finiteness hypothesis $\mathcal{H}^d(U) < \infty$: on $\mathbb{R}$,
the $0$-dimensional Hausdorff measure of $B(0, 1)$ is infinite
(`μH[0] (ball (0 : ℝ) 1) = ⊤`). -/
theorem hausdorffMeasure_zero_ball_real_eq_top : μH[0] (ball (0 : ℝ) 1) = ⊤ := by
  refine (Measure.hausdorffMeasure_zero_or_top zero_lt_one (ball (0 : ℝ) 1)).resolve_left ?_
  rw [hausdorffMeasure_real, Real.volume_ball]
  positivity

/-- Sharpness witness for the positivity hypothesis $0 < \mathcal{H}^d(U)$: on $\mathbb{R}$, the
$2$-dimensional Hausdorff measure of $B(0, 1)$ vanishes (`μH[2] (ball (0 : ℝ) 1) = 0`). -/
theorem hausdorffMeasure_two_ball_real_eq_zero : μH[2] (ball (0 : ℝ) 1) = 0 := by
  refine (Measure.hausdorffMeasure_zero_or_top one_lt_two (ball (0 : ℝ) 1)).resolve_right ?_
  rw [hausdorffMeasure_real, Real.volume_ball]
  exact ENNReal.ofReal_ne_top

end Witnesses

end Metric

end
