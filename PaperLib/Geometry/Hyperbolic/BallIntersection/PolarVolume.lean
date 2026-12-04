module

public import PaperLib.Geometry.Hyperbolic.PolarCalculus
public import PaperLib.Geometry.SpaceForm.ModelMetric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Hyperbolic Polar Integration, Exact Ball Volumes, Volume Asymptotics, and Poincaré Ball Formula

Isometric and measure-theoretic bridge between `SpaceForm.HyperbolicSpace (m + 1) (-1)` equipped
with Euclidean Hausdorff measure `μHE[m + 1]` and the Riemannian hyperboloid model
`TauCeti.Mostow.HypSpace m` equipped with `TauCeti.riemannianVolume`, together with geodesic polar
coordinates, polar and radial Lebesgue integration formulas, exact geodesic ball volumes, sharp
two-sided volume asymptotics, local doubling, and the curvature `-1` Poincaré ball distance formula
on `SpaceForm.HyperbolicSpace n (-1)`.

## Main declarations

* **Isometric & measure bridge**: `equivHypSpace`, `equivHypSpace_origin`, `dist_equivHypSpace`,
  `euclideanHausdorffMeasure_eq_map_riemannianVolume`.
* **Polar coordinates & exact ball volumes**: `hypPolar`, `dist_hypPolar`,
  `lintegral_hyperbolicSpace_eq_polar`, `lintegral_radial_hyperbolicSpace`, `measure_ball_eq`,
  `measure_closedBall_eq`, `measure_ball_eq_origin`, `measure_ball_pos`, `measure_ball_lt_top`,
  `measure_closedBall_lt_top`, `measure_sphere_eq_zero`,
  `isLocallyFiniteMeasure_euclideanHausdorffMeasure`, `sigmaFinite_euclideanHausdorffMeasure`,
  `isOpenPosMeasure_euclideanHausdorffMeasure`.
* **Volume asymptotics & local doubling**: `exists_ball_volume_asymp`,
  `exists_ball_volume_exp_asymp`, `exists_ball_volume_exp_asymp_ennreal`,
  `exists_measure_ball_add_le`, `exists_local_doubling_const`.
* **Poincaré ball model**: `toPoincareBall`, `norm_toPoincareBall_lt_one`, `toPoincareBall_origin`,
  `norm_toPoincareBall_eq_tanh_half_dist`, `dist_eq_two_mul_artanh_toPoincareBall`.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace SpaceForm.HyperbolicSpace

/-- The Riemannian `MetricSpace` structure on `TauCeti.Mostow.HypSpace m`, whose induced topology
is definitionally equal to the manifold topology. -/
local instance instMetricSpaceHypSpace (m : ℕ) : MetricSpace (TauCeti.Mostow.HypSpace m) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)

/-! ### 1. Canonical Isometric Bridge to `TauCeti.Mostow.HypSpace m` -/

section HypSpaceBridge

private lemma dist_homeomorphEuclidean_symm_eq_hypDist {m : ℕ}
    (p q : TauCeti.Mostow.HypSpace m) :
    dist ((homeomorphEuclidean (m + 1) (-1)).symm p.ofWithMetric)
        ((homeomorphEuclidean (m + 1) (-1)).symm q.ofWithMetric) =
      TauCeti.Mostow.hypDist p q := by
  refine Real.cosh_injOn (mem_Ici.mpr dist_nonneg)
    (mem_Ici.mpr (TauCeti.Mostow.hypDist_nonneg p q)) ?_
  have h1 := cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0)
    ((homeomorphEuclidean (m + 1) (-1)).symm p.ofWithMetric)
    ((homeomorphEuclidean (m + 1) (-1)).symm q.ofWithMetric)
  simp only [neg_neg, Real.sqrt_one, one_mul, coe_homeomorphEuclidean_symm_apply] at h1
  have hlift : ∀ x : TauCeti.Mostow.HypSpace m,
      (Real.sqrt (1 + ‖x.ofWithMetric‖ ^ 2), x.ofWithMetric) =
        TauCeti.Mostow.hypLift x.ofWithMetric := fun x ↦
    Prod.ext (by rw [TauCeti.Mostow.hypLift_fst, TauCeti.Mostow.hypTime_def])
      (by rw [TauCeti.Mostow.hypLift_snd])
  rw [h1, hlift p, hlift q, TauCeti.Mostow.cosh_hypDist]

/-- Canonical isometric equivalence between the Riemannian hyperboloid model
`TauCeti.Mostow.HypSpace m` and `SpaceForm.HyperbolicSpace (m + 1) (-1)` via spatial graph
coordinates. -/
def equivHypSpace (m : ℕ) :
    TauCeti.Mostow.HypSpace m ≃ᵢ HyperbolicSpace (m + 1) (-1) where
  toFun p := (homeomorphEuclidean (m + 1) (-1)).symm p.ofWithMetric
  invFun q := TauCeti.WithMetric.toWithMetric (TauCeti.Mostow.hypMetric m)
    (homeomorphEuclidean (m + 1) (-1) q)
  left_inv p := TauCeti.WithMetric.ofWithMetric_injective (by simp)
  right_inv q := (homeomorphEuclidean (m + 1) (-1)).symm_apply_apply q
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [TauCeti.Mostow.hypDist_eq_dist p q]
    exact dist_homeomorphEuclidean_symm_eq_hypDist p q

/-- Forward evaluation of `equivHypSpace m` via `homeomorphEuclidean`. -/
theorem equivHypSpace_apply (m : ℕ) (p : TauCeti.Mostow.HypSpace m) :
    equivHypSpace m p = (homeomorphEuclidean (m + 1) (-1)).symm p.ofWithMetric := by rfl

/-- Inverse evaluation of `equivHypSpace m` via `homeomorphEuclidean`. -/
theorem equivHypSpace_symm_apply (m : ℕ) (q : HyperbolicSpace (m + 1) (-1)) :
    (equivHypSpace m).symm q =
      TauCeti.WithMetric.toWithMetric (TauCeti.Mostow.hypMetric m)
        (homeomorphEuclidean (m + 1) (-1) q) := by rfl

/-- `equivHypSpace m` maps the origin `TauCeti.Mostow.hypOrigin m` to `HyperbolicSpace.origin`. -/
@[simp, grind =] theorem equivHypSpace_origin (m : ℕ) :
    equivHypSpace m (TauCeti.Mostow.hypOrigin m) = origin := by
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← toHyperboloid_def, ← toHyperboloid_def, equivHypSpace_apply,
    TauCeti.Mostow.ofWithMetric_hypOrigin, coe_homeomorphEuclidean_symm_apply,
    coe_toHyperboloid_origin]
  simp

/-- The inverse of `equivHypSpace m` maps `HyperbolicSpace.origin` to
`TauCeti.Mostow.hypOrigin m`. -/
@[simp, grind =] theorem equivHypSpace_symm_origin (m : ℕ) :
    (equivHypSpace m).symm origin = TauCeti.Mostow.hypOrigin m := by
  rw [← equivHypSpace_origin m, (equivHypSpace m).symm_apply_apply]

/-- `equivHypSpace m` preserves hyperbolic distance exactly. -/
@[simp, grind =] theorem dist_equivHypSpace {m : ℕ} (p q : TauCeti.Mostow.HypSpace m) :
    dist (equivHypSpace m p) (equivHypSpace m q) = TauCeti.Mostow.hypDist p q :=
  dist_homeomorphEuclidean_symm_eq_hypDist p q

/-- The inverse of `equivHypSpace m` preserves hyperbolic distance exactly. -/
@[simp, grind =] theorem hypDist_equivHypSpace_symm {m : ℕ}
    (x y : HyperbolicSpace (m + 1) (-1)) :
    TauCeti.Mostow.hypDist ((equivHypSpace m).symm x) ((equivHypSpace m).symm y) = dist x y := by
  rw [← dist_equivHypSpace, (equivHypSpace m).apply_symm_apply, (equivHypSpace m).apply_symm_apply]

private lemma measurable_equivHypSpace (m : ℕ) : Measurable (equivHypSpace m) :=
  ((homeomorphEuclidean (m + 1) (-1)).symm.continuous.comp
    TauCeti.WithMetric.continuous_ofWithMetric).measurable

private lemma toSphere_volume_univ (m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume m) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_add,
    Nat.cast_one, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]

private lemma integral_sinh_pow_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ t in (0 : ℝ)..r, Real.sinh t ^ k :=
  intervalIntegral.integral_nonneg hr fun _ ht ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1) k

private lemma integral_sinh_pow_pos (k : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < ∫ t in (0 : ℝ)..r, Real.sinh t ^ k :=
  intervalIntegral.integral_pos hr (by fun_prop : Continuous _).continuousOn
    (fun _ ht ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1.le) k)
    ⟨r, ⟨hr.le, le_rfl⟩, pow_pos (Real.sinh_pos_iff.mpr hr) k⟩

private lemma lintegral_Ioc_sinh_pow (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ t in Set.Ioc (0 : ℝ) r, ENNReal.ofReal (Real.sinh t ^ k) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..r, Real.sinh t ^ k) := by
  rw [intervalIntegral.integral_of_le hr,
    ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
        pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1.le) k))]

private lemma integral_sinh_pow_two_mul_le (k : ℕ) {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    ∫ t in (0 : ℝ)..(2 * r), Real.sinh t ^ k ≤
      2 * (2 * Real.cosh R) ^ k * ∫ t in (0 : ℝ)..r, Real.sinh t ^ k := by
  have hsub : ∫ t in (0 : ℝ)..(2 * r), Real.sinh t ^ k =
      2 * ∫ u in (0 : ℝ)..r, Real.sinh (2 * u) ^ k := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := r)
      (f := fun t : ℝ ↦ Real.sinh t ^ k) (c := 2) two_ne_zero
    rw [mul_zero, smul_eq_mul] at h; linarith
  rw [hsub]
  conv_rhs => rw [mul_assoc, ← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (μ := volume) hr0
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.sinh (2 * u) ^ k).intervalIntegrable 0 r)
    ((by fun_prop : Continuous fun u : ℝ ↦
      (2 * Real.cosh R) ^ k * Real.sinh u ^ k).intervalIntegrable 0 r)
    fun u hu ↦ ?_) zero_le_two
  rw [Real.sinh_two_mul, show 2 * Real.sinh u * Real.cosh u = (2 * Real.cosh u) * Real.sinh u
    by ring, mul_pow]
  have hcu : Real.cosh u ≤ Real.cosh R :=
    Real.cosh_strictMonoOn.monotoneOn hu.1 (hr0.trans hrR) (hu.2.trans hrR)
  have hsu : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu.1
  gcongr

private lemma lintegral_radial_map_riemannianVolume {m : ℕ}
    (x₀ : HyperbolicSpace (m + 1) (-1)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (dist x₀ x) ∂Measure.map (equivHypSpace m)
        (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)) =
      ENNReal.ofReal (TauCeti.roundSphereVolume m) *
        ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.sinh r ^ m) := by
  let p₀ := (equivHypSpace m).symm x₀
  rw [lintegral_map (f := fun x ↦ g (dist x₀ x))
    (hg.comp (continuous_const.dist continuous_id).measurable) (measurable_equivHypSpace m)]
  have hfun : (fun p : TauCeti.Mostow.HypSpace m ↦ g (dist x₀ (equivHypSpace m p))) =
      fun p ↦ g (TauCeti.Mostow.hypDist p₀ p) := funext fun p ↦ by
    rw [← (equivHypSpace m).apply_symm_apply x₀, dist_equivHypSpace]
  rw [hfun, TauCeti.Mostow.lintegral_hypSpace_eq_polar
    (F := fun p ↦ g (TauCeti.Mostow.hypDist p₀ p)) p₀
    (hg.comp (TauCeti.Mostow.continuous_hypDist_right p₀).measurable)]
  calc ∫⁻ r in Set.Ioi (0 : ℝ),
        (∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          g (TauCeti.Mostow.hypDist p₀ (TauCeti.Mostow.hypPolarAt p₀ r θ))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere) *
          ENNReal.ofReal (Real.sinh r ^ m)
      = ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (TauCeti.roundSphereVolume m) *
            (g r * ENNReal.ofReal (Real.sinh r ^ m)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        simp_rw [TauCeti.Mostow.hypDist_hypPolarAt hr.le p₀]
        rw [lintegral_const, toSphere_volume_univ m]; ring
    _ = ENNReal.ofReal (TauCeti.roundSphereVolume m) *
          ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.sinh r ^ m) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma map_riemannianVolume_radial_set {m : ℕ} (x : HyperbolicSpace (m + 1) (-1))
    {S : Set ℝ} (hS : MeasurableSet S) :
    Measure.map (equivHypSpace m)
        (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)) {y | dist x y ∈ S} =
      ENNReal.ofReal (TauCeti.roundSphereVolume m) *
        ∫⁻ t in Set.Ioi (0 : ℝ) ∩ S, ENNReal.ofReal (Real.sinh t ^ m) := by
  have hmeas : MeasurableSet {y : HyperbolicSpace (m + 1) (-1) | dist x y ∈ S} :=
    hS.preimage (continuous_const.dist continuous_id).measurable
  rw [← lintegral_indicator_one hmeas,
    show ({y : HyperbolicSpace (m + 1) (-1) | dist x y ∈ S}).indicator
        (1 : HyperbolicSpace (m + 1) (-1) → ℝ≥0∞) =
      fun y ↦ S.indicator (1 : ℝ → ℝ≥0∞) (dist x y) from funext fun y ↦ by
        by_cases hy : dist x y ∈ S <;> simp [hy],
    lintegral_radial_map_riemannianVolume x (measurable_one.indicator hS),
    show (fun t : ℝ ↦ S.indicator (1 : ℝ → ℝ≥0∞) t * ENNReal.ofReal (Real.sinh t ^ m)) =
      S.indicator (fun t : ℝ ↦ ENNReal.ofReal (Real.sinh t ^ m)) from funext fun t ↦ by
        by_cases ht : t ∈ S <;> simp [ht],
    lintegral_indicator hS, Measure.restrict_restrict hS, inter_comm]

private lemma map_riemannianVolume_closedBall {m : ℕ}
    (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ} (hr : 0 ≤ r) :
    Measure.map (equivHypSpace m)
        (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m))
        (Metric.closedBall x r) =
      ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m) := by
  rw [show Metric.closedBall x r = {y | dist x y ∈ Set.Iic r} from
      Set.ext fun y ↦ by rw [mem_closedBall, dist_comm, mem_ofPred_eq, mem_Iic],
    map_riemannianVolume_radial_set x measurableSet_Iic, Set.Ioi_inter_Iic,
    lintegral_Ioc_sinh_pow m hr, ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos m).le]

private lemma map_riemannianVolume_ball {m : ℕ}
    (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ} (hr : 0 ≤ r) :
    Measure.map (equivHypSpace m)
        (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m))
        (Metric.ball x r) =
      ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m) := by
  rw [show Metric.ball x r = {y | dist x y ∈ Set.Iio r} from
      Set.ext fun y ↦ by rw [mem_ball, dist_comm, mem_ofPred_eq, mem_Iio],
    map_riemannianVolume_radial_set x measurableSet_Iio, Set.Ioi_inter_Iio,
    setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_Ioc_sinh_pow m hr,
    ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos m).le]

private lemma euclideanHausdorffMeasure_closedBall_pos_aux {m : ℕ} (hm : 1 ≤ m)
    (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ} (hr : 0 < r) :
    (μHE[m + 1] : Measure (HyperbolicSpace (m + 1) (-1))) (Metric.closedBall x r) =
      ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m) := by
  have hreal : ((μHE[m + 1] : Measure (HyperbolicSpace (m + 1) (-1)))
      (Metric.closedBall x r)).toReal =
      TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m := by
    simpa only [SpaceForm.hypVol_def, SpaceForm.hypGeodesicBall_def] using
      SpaceForm.hypVol_geodesicBall hm x hr
  have hpos : 0 < TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m :=
    mul_pos (TauCeti.roundSphereVolume_pos m) (integral_sinh_pow_pos m hr)
  have hne : (μHE[m + 1] : Measure (HyperbolicSpace (m + 1) (-1))) (Metric.closedBall x r) ≠ ⊤ :=
    fun htop ↦ by rw [htop, ENNReal.toReal_top] at hreal; linarith
  rw [← ENNReal.ofReal_toReal hne, hreal]

private lemma isLocallyFinite_of_closedBall_eq {m : ℕ}
    {μ : Measure (HyperbolicSpace (m + 1) (-1))}
    (hball : ∀ (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ}, 0 < r →
      μ (Metric.closedBall x r) =
        ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m)) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨Metric.closedBall x 1, closedBall_mem_nhds x zero_lt_one, by
    rw [hball x zero_lt_one]; exact ENNReal.ofReal_lt_top⟩⟩

private lemma isUnifLocDoubling_of_closedBall_eq {m : ℕ}
    {μ : Measure (HyperbolicSpace (m + 1) (-1))}
    (hball : ∀ (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ}, 0 < r →
      μ (Metric.closedBall x r) =
        ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m)) :
    IsUnifLocDoublingMeasure μ := by
  let C : ℝ≥0 := ⟨2 * (2 * Real.cosh 1) ^ m, by positivity⟩
  refine ⟨C, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr x
  rw [hball x (mul_pos zero_lt_two hr.1), hball x hr.1, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := integral_sinh_pow_two_mul_le m (R := 1) hr.1.le hr.2
  have hω := (TauCeti.roundSphereVolume_pos m).le
  change TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..(2 * r), Real.sinh t ^ m ≤
    2 * (2 * Real.cosh 1) ^ m *
      (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m)
  exact (mul_le_mul_of_nonneg_left hle hω).trans_eq (by ring)

private lemma measure_le_of_closedBall_eq {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ₁ μ₂ : Measure X} [IsLocallyFiniteMeasure μ₁]
    [IsUnifLocDoublingMeasure μ₁]
    (hball : ∀ x : X, ∀ r > 0, μ₁ (closedBall x r) = μ₂ (closedBall x r))
    {U : Set X} (hU : IsOpen U) : μ₁ U ≤ μ₂ U := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily μ₁ 0
  let f : X → Set (Set X) := fun x ↦ {a | ∃ r > 0, a = closedBall x r ∧ a ⊆ U}
  have hfine : v.FineSubfamilyOn f U := by
    intro x hx ε hε
    obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    refine ⟨closedBall x (min ε δ), ⟨?_, min ε δ, lt_min hε hδ, rfl,
      (closedBall_subset_closedBall (min_le_right _ _)).trans hδU⟩,
      closedBall_subset_closedBall (min_le_left _ _)⟩
    exact IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul μ₁
      (by simp) (lt_min hε hδ)
  have : Countable hfine.index := hfine.index_countable
  calc μ₁ U
      ≤ ∑' p : hfine.index, μ₁ (hfine.covering p) := hfine.measure_le_tsum
    _ = ∑' p : hfine.index, μ₂ (hfine.covering p) := by
        congr 1; ext p
        obtain ⟨r, hr, heq, _⟩ := hfine.covering_mem p.2
        rw [heq, hball p.1.1 r hr]
    _ = μ₂ (⋃ p : hfine.index, hfine.covering p) := by
        rw [measure_iUnion hfine.covering_disjoint_subtype fun p ↦ hfine.measurableSet_u p.2]
    _ ≤ μ₂ U := measure_mono (iUnion_subset fun p ↦ by
        obtain ⟨_, _, _, hsub⟩ := hfine.covering_mem p.2; exact hsub)

/-- **Measure identification on `HyperbolicSpace (m + 1) (-1)` (`1 ≤ m`)**: the
`(m + 1)`-dimensional Euclidean Hausdorff measure `μHE[m + 1]` coincides with the pushforward of
the Riemannian volume measure on `TauCeti.Mostow.HypSpace m` under `equivHypSpace m`. -/
theorem euclideanHausdorffMeasure_eq_map_riemannianVolume {m : ℕ} (hm : 1 ≤ m) :
    (μHE[m + 1] : Measure (HyperbolicSpace (m + 1) (-1))) =
      Measure.map (equivHypSpace m)
        (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)) := by
  let μ₁ : Measure (HyperbolicSpace (m + 1) (-1)) := μHE[m + 1]
  let μ₂ : Measure (HyperbolicSpace (m + 1) (-1)) :=
    Measure.map (equivHypSpace m)
      (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m))
  have h1 : ∀ (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ}, 0 < r →
      μ₁ (Metric.closedBall x r) =
        ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m) :=
    fun x {_} hr ↦ euclideanHausdorffMeasure_closedBall_pos_aux hm x hr
  have h2 : ∀ (x : HyperbolicSpace (m + 1) (-1)) {r : ℝ}, 0 < r →
      μ₂ (Metric.closedBall x r) =
        ENNReal.ofReal (TauCeti.roundSphereVolume m * ∫ t in (0 : ℝ)..r, Real.sinh t ^ m) :=
    fun x {_} hr ↦ map_riemannianVolume_closedBall x hr.le
  have hball : ∀ (x : HyperbolicSpace (m + 1) (-1)), ∀ r > 0,
      μ₁ (Metric.closedBall x r) = μ₂ (Metric.closedBall x r) := fun x r hr ↦ by
    rw [h1 x hr, h2 x hr]
  have _ : IsLocallyFiniteMeasure μ₁ := isLocallyFinite_of_closedBall_eq h1
  have _ : IsLocallyFiniteMeasure μ₂ := isLocallyFinite_of_closedBall_eq h2
  have _ : IsUnifLocDoublingMeasure μ₁ := isUnifLocDoubling_of_closedBall_eq h1
  have _ : IsUnifLocDoublingMeasure μ₂ := isUnifLocDoubling_of_closedBall_eq h2
  exact Measure.OuterRegular.ext_isOpen fun U hU ↦
    le_antisymm (measure_le_of_closedBall_eq hball hU)
      (measure_le_of_closedBall_eq (fun x r hr ↦ (hball x r hr).symm) hU)

end HypSpaceBridge

/-! ### 2. Hyperbolic Polar Coordinates, Polar Integration, and Exact Ball Volumes -/

section PolarIntegration

/-- Geodesic polar coordinates centered at an arbitrary pole `x₀ : HyperbolicSpace n (-1)`,
sending `(r, θ) ∈ ℝ × S^{n - 1}` to the point at hyperbolic distance `|r|` along the boosted radial
geodesic in direction `θ`. -/
def hypPolar {n : ℕ} (x₀ : HyperbolicSpace n (-1)) (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : HyperbolicSpace n (-1) :=
  let z0 := (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1
  let zb := (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2
  let u := Real.sinh r • (θ : EuclideanSpace ℝ (Fin n))
  (homeomorphEuclidean n (-1)).symm (u + (Real.cosh r + ⟪zb, u⟫_ℝ / (1 + z0)) • zb)

/-- Definitional unfolding of `hypPolar`. -/
theorem hypPolar_def {n : ℕ} (x₀ : HyperbolicSpace n (-1)) (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    hypPolar x₀ r θ =
      (homeomorphEuclidean n (-1)).symm
        (Real.sinh r • (θ : EuclideanSpace ℝ (Fin n)) +
          (Real.cosh r +
            ⟪(x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2,
              Real.sinh r • (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ /
              (1 + (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1)) •
          (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2) := by rfl

/-- Transport identity relating `hypPolar` on `HyperbolicSpace (m + 1) (-1)` to
`TauCeti.Mostow.hypPolarAt` on `TauCeti.Mostow.HypSpace m` via `equivHypSpace m`. -/
theorem hypPolar_eq_equivHypSpace {m : ℕ} (x₀ : HyperbolicSpace (m + 1) (-1)) (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    hypPolar x₀ r θ =
      equivHypSpace m (TauCeti.Mostow.hypPolarAt ((equivHypSpace m).symm x₀) r θ) := by
  have hz0 : TauCeti.Mostow.hypTime (homeomorphEuclidean (m + 1) (-1) x₀) =
      (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin (m + 1))).1 := by
    rw [TauCeti.Mostow.hypTime_def, homeomorphEuclidean_apply, toHyperboloid_def, ← x₀.val.time_sq,
      Real.sqrt_sq x₀.val.time_pos.le]
  rw [hypPolar_def, equivHypSpace_apply]; congr 1
  rw [TauCeti.Mostow.hypPolarAt_def, equivHypSpace_symm_apply,
    TauCeti.WithMetric.ofWithMetric_toWithMetric, TauCeti.Mostow.LorentzGroup.ofWithMetric_smul,
    TauCeti.Mostow.hypLift_hypPolarOrigin, TauCeti.Mostow.LorentzGroup.boostTo_apply, hz0,
    homeomorphEuclidean_apply]

/-- At radius `0`, `hypPolar x₀ 0 θ` evaluates to the pole `x₀`. -/
@[simp, grind =] theorem hypPolar_zero {n : ℕ} (x₀ : HyperbolicSpace n (-1))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : hypPolar x₀ 0 θ = x₀ := by
  rw [hypPolar_def]
  simp only [Real.sinh_zero, zero_smul, Real.cosh_zero, inner_zero_right, zero_div, add_zero,
    one_smul, zero_add]
  rw [← homeomorphEuclidean_apply]; exact (homeomorphEuclidean n (-1)).symm_apply_apply x₀

/-- Polar coordinates centered at `HyperbolicSpace.origin`. -/
@[simp, grind =] theorem hypPolar_origin {n : ℕ} (r : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    hypPolar (origin : HyperbolicSpace n (-1)) r θ =
      (homeomorphEuclidean n (-1)).symm (Real.sinh r • (θ : EuclideanSpace ℝ (Fin n))) := by
  rw [hypPolar_def]; simp

/-- Distance along a radial ray `r ↦ hypPolar x₀ r θ` equals `|s - t|`. -/
theorem dist_hypPolar_self_dir {n : ℕ} (x₀ : HyperbolicSpace n (-1)) (s t : ℝ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    dist (hypPolar x₀ s θ) (hypPolar x₀ t θ) = |s - t| := by
  rcases n with _ | m
  · exfalso
    have h1 := norm_eq_of_mem_sphere θ
    have h0 : (θ : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    simp [h0] at h1
  · rw [hypPolar_eq_equivHypSpace, hypPolar_eq_equivHypSpace, dist_equivHypSpace,
      TauCeti.Mostow.hypDist_hypPolarAt_self_dir]

/-- For `0 ≤ r`, the hyperbolic distance from `x₀` to `hypPolar x₀ r θ` equals `r`. -/
@[simp, grind =] theorem dist_hypPolar {n : ℕ} (x₀ : HyperbolicSpace n (-1)) {r : ℝ} (hr : 0 ≤ r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    dist x₀ (hypPolar x₀ r θ) = r := by
  simpa only [hypPolar_zero, zero_sub, abs_neg, abs_of_nonneg hr] using
    dist_hypPolar_self_dir x₀ 0 r θ

/-- Continuity of the polar coordinate map `(r, θ) ↦ hypPolar x₀ r θ`. -/
theorem continuous_hypPolar {n : ℕ} (x₀ : HyperbolicSpace n (-1)) :
    Continuous (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      hypPolar x₀ p.1 p.2) := by
  have hfun : (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ hypPolar x₀ p.1 p.2) =
      fun p ↦ (homeomorphEuclidean n (-1)).symm
        (Real.sinh p.1 • (p.2 : EuclideanSpace ℝ (Fin n)) +
          (Real.cosh p.1 +
            ⟪(x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2,
              Real.sinh p.1 • (p.2 : EuclideanSpace ℝ (Fin n))⟫_ℝ /
              (1 + (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1)) •
          (x₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2) :=
    funext fun p ↦ hypPolar_def x₀ p.1 p.2
  rw [hfun]; fun_prop

/-- **Hyperbolic polar integration formula** on `HyperbolicSpace n (-1)` (`2 ≤ n`) centered at any
pole `x₀`. -/
theorem lintegral_hyperbolicSpace_eq_polar {n : ℕ} (hn : 2 ≤ n)
    (x₀ : HyperbolicSpace n (-1)) {F : HyperbolicSpace n (-1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂μHE[n] =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          F (hypPolar x₀ r θ) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) *
          ENNReal.ofReal (Real.sinh r ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [euclideanHausdorffMeasure_eq_map_riemannianVolume hm,
    lintegral_map hF (measurable_equivHypSpace m),
    TauCeti.Mostow.lintegral_hypSpace_eq_polar (F := fun a ↦ F (equivHypSpace m a))
      ((equivHypSpace m).symm x₀) (hF.comp (measurable_equivHypSpace m)), Nat.add_sub_cancel]
  simp_rw [← hypPolar_eq_equivHypSpace]

/-- **Radial Lebesgue integration formula** on `HyperbolicSpace n (-1)` (`2 ≤ n`) centered at any
pole `x₀`. -/
theorem lintegral_radial_hyperbolicSpace {n : ℕ} (hn : 2 ≤ n)
    (x₀ : HyperbolicSpace n (-1)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (dist x₀ x) ∂μHE[n] =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) *
        ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (Real.sinh r ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [euclideanHausdorffMeasure_eq_map_riemannianVolume hm, Nat.add_sub_cancel]
  exact lintegral_radial_map_riemannianVolume x₀ hg

/-- Exact `μHE[n]` volume of an open geodesic ball `Metric.ball x r` (`2 ≤ n`, `0 ≤ r`) in
`HyperbolicSpace n (-1)`. -/
theorem measure_ball_eq {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) {r : ℝ} (hr : 0 ≤ r) :
    μHE[n] (Metric.ball x r) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [euclideanHausdorffMeasure_eq_map_riemannianVolume hm, Nat.add_sub_cancel]
  exact map_riemannianVolume_ball x hr

/-- Exact `μHE[n]` volume of a closed geodesic ball `Metric.closedBall x r` (`2 ≤ n`, `0 ≤ r`) in
`HyperbolicSpace n (-1)`. -/
theorem measure_closedBall_eq {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) {r : ℝ}
    (hr : 0 ≤ r) :
    μHE[n] (Metric.closedBall x r) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [euclideanHausdorffMeasure_eq_map_riemannianVolume hm, Nat.add_sub_cancel]
  exact map_riemannianVolume_closedBall x hr

/-- Center invariance of geodesic open-ball volume on `HyperbolicSpace n (-1)` (`2 ≤ n`). -/
theorem measure_ball_eq_origin {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) (r : ℝ) :
    μHE[n] (Metric.ball x r) = μHE[n] (Metric.ball (origin : HyperbolicSpace n (-1)) r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · rw [measure_ball_eq hn x hr.le, measure_ball_eq hn origin hr.le]

/-- Every positive-radius open geodesic ball in `HyperbolicSpace n (-1)` (`2 ≤ n`) has strictly
positive `μHE[n]` measure. -/
theorem measure_ball_pos {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) {r : ℝ} (hr : 0 < r) :
    0 < μHE[n] (Metric.ball x r) := by
  rw [measure_ball_eq hn x hr.le, ENNReal.ofReal_pos]
  exact mul_pos (TauCeti.roundSphereVolume_pos (n - 1)) (integral_sinh_pow_pos (n - 1) hr)

/-- Every open geodesic ball in `HyperbolicSpace n (-1)` (`2 ≤ n`) has finite `μHE[n]` measure. -/
theorem measure_ball_lt_top {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) (r : ℝ) :
    μHE[n] (Metric.ball x r) < ⊤ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · rw [measure_ball_eq hn x hr.le]; exact ENNReal.ofReal_lt_top

/-- Every closed geodesic ball in `HyperbolicSpace n (-1)` (`2 ≤ n`) has finite `μHE[n]`
measure. -/
theorem measure_closedBall_lt_top {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) (r : ℝ) :
    μHE[n] (Metric.closedBall x r) < ⊤ := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [Metric.closedBall_eq_empty.mpr hr]
  · rw [measure_closedBall_eq hn x hr]; exact ENNReal.ofReal_lt_top

/-- Every geodesic sphere in `HyperbolicSpace n (-1)` (`2 ≤ n`) has `μHE[n]` measure zero. -/
theorem measure_sphere_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : HyperbolicSpace n (-1)) (r : ℝ) :
    μHE[n] (Metric.sphere x r) = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [Metric.sphere_eq_empty_of_neg hr]
  · rw [← Metric.closedBall_sdiff_ball,
      measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        (measure_ball_lt_top hn x r).ne,
      measure_closedBall_eq hn x hr, measure_ball_eq hn x hr, tsub_self]

/-- `μHE[n]` on `HyperbolicSpace n (-1)` (`2 ≤ n`) is locally finite. -/
theorem isLocallyFiniteMeasure_euclideanHausdorffMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsLocallyFiniteMeasure (μHE[n] : Measure (HyperbolicSpace n (-1))) :=
  ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, measure_ball_lt_top hn x 1⟩⟩

/-- `μHE[n]` on `HyperbolicSpace n (-1)` (`2 ≤ n`) is $\sigma$-finite. -/
theorem sigmaFinite_euclideanHausdorffMeasure {n : ℕ} (hn : 2 ≤ n) :
    SigmaFinite (μHE[n] : Measure (HyperbolicSpace n (-1))) := by
  have _ := isLocallyFiniteMeasure_euclideanHausdorffMeasure hn; infer_instance

/-- Every nonempty open subset of `HyperbolicSpace n (-1)` (`2 ≤ n`) has strictly positive
`μHE[n]` measure. -/
theorem isOpenPosMeasure_euclideanHausdorffMeasure {n : ℕ} (hn : 2 ≤ n) :
    Measure.IsOpenPosMeasure (μHE[n] : Measure (HyperbolicSpace n (-1))) :=
  ⟨fun U hU hne ↦ by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    exact ((measure_ball_pos hn x hr).trans_le (measure_mono hsub)).ne'⟩

end PolarIntegration

/-! ### 3. Sharp Two-Sided Volume Asymptotics, Additive Shifts, and Local Doubling -/

section VolumeAsymptotics

private lemma sinh_le_cosh_one_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sinh t ≤ Real.cosh 1 * t := by
  have h1 : Real.sinh t = ∫ u in (0 : ℝ)..t, Real.cosh u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ Real.hasDerivAt_sinh u)
      (Real.continuous_cosh.intervalIntegrable 0 t), Real.sinh_zero, sub_zero]
  have h2 : ∫ _ in (0 : ℝ)..t, Real.cosh 1 = Real.cosh 1 * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [h1, ← h2]
  exact intervalIntegral.integral_mono_on ht0
    (Real.continuous_cosh.intervalIntegrable 0 t) intervalIntegrable_const
    fun u hu ↦ Real.cosh_strictMonoOn.monotoneOn hu.1 zero_le_one (hu.2.trans ht1)

private lemma exp_div_four_le_sinh {t : ℝ} (ht : 1 / 2 ≤ t) : Real.exp t / 4 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h2 : (2 : ℝ) ≤ Real.exp (2 * t) := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
      _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  have hprod : 2 * Real.exp (-t) ≤ Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t)).le
    rwa [← Real.exp_add, show 2 * t + -t = t by ring] at hmul
  linarith

private lemma integral_exp_mul_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} :
    ∫ t in (0 : ℝ)..r, Real.exp ((k : ℝ) * t) ≤ Real.exp ((k : ℝ) * r) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := r)
    (f := Real.exp) (c := (k : ℝ)) hk_pos.ne'
  rw [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul] at h
  rw [h, inv_mul_eq_div, sub_div]; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]

private lemma integral_sinh_pow_small_bounds {k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 / (((k : ℝ) + 1) * Real.exp (k : ℝ)) *
        (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) ≤
      ∫ t in (0 : ℝ)..r, Real.sinh t ^ k ∧
    ∫ t in (0 : ℝ)..r, Real.sinh t ^ k ≤
      2 * Real.cosh 1 ^ k / ((k : ℝ) + 1) *
        (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpow_pos : 0 < r ^ (k + 1) := pow_pos hr0 (k + 1)
  have hpow_le1 : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0.le hr1
  have hden_pos : 0 < 1 + r ^ (k + 1) := by positivity
  have hexp_ge1 : 1 ≤ Real.exp ((k : ℝ) * r) := Real.one_le_exp (by positivity)
  have hexp_le : Real.exp ((k : ℝ) * r) ≤ Real.exp (k : ℝ) :=
    Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · have hlo : r ^ (k + 1) / ((k : ℝ) + 1) ≤ ∫ t in (0 : ℝ)..r, Real.sinh t ^ k := by
      have hint : ∫ t in (0 : ℝ)..r, t ^ k = r ^ (k + 1) / ((k : ℝ) + 1) := by
        rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [← hint]
      exact intervalIntegral.integral_mono_on hr0.le
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ k).intervalIntegrable 0 r)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable 0 r)
        fun t ht ↦ pow_le_pow_left₀ ht.1 (Real.self_le_sinh_iff.mpr ht.1) k
    have hfrac : r ^ (k + 1) / (1 + r ^ (k + 1)) ≤ r ^ (k + 1) :=
      div_le_self hpow_pos.le (by linarith)
    calc 1 / (((k : ℝ) + 1) * Real.exp (k : ℝ)) *
            (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r))
        ≤ 1 / (((k : ℝ) + 1) * Real.exp (k : ℝ)) * (r ^ (k + 1) * Real.exp (k : ℝ)) := by gcongr
      _ = r ^ (k + 1) / ((k : ℝ) + 1) := by field_simp [hk1_pos.ne', (Real.exp_pos (k : ℝ)).ne']
      _ ≤ ∫ t in (0 : ℝ)..r, Real.sinh t ^ k := hlo
  · have hhi : ∫ t in (0 : ℝ)..r, Real.sinh t ^ k ≤
        Real.cosh 1 ^ k * (r ^ (k + 1) / ((k : ℝ) + 1)) := by
      have hint : ∫ t in (0 : ℝ)..r, Real.cosh 1 ^ k * t ^ k =
          Real.cosh 1 ^ k * (r ^ (k + 1) / ((k : ℝ) + 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
          sub_zero]
      rw [← hint]
      refine intervalIntegral.integral_mono_on hr0.le
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable 0 r)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.cosh 1 ^ k * t ^ k).intervalIntegrable 0 r)
        fun t ht ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr ht.1)
        (sinh_le_cosh_one_mul ht.1 (ht.2.trans hr1)) k
    have hfrac : r ^ (k + 1) ≤ 2 * (r ^ (k + 1) / (1 + r ^ (k + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ hden_pos]; nlinarith
    have hr_le : r ^ (k + 1) ≤
        2 * (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) :=
      hfrac.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by positivity) hexp_ge1) zero_le_two)
    calc ∫ t in (0 : ℝ)..r, Real.sinh t ^ k
        ≤ Real.cosh 1 ^ k / ((k : ℝ) + 1) * r ^ (k + 1) := hhi.trans_eq (by ring)
      _ ≤ Real.cosh 1 ^ k / ((k : ℝ) + 1) *
            (2 * (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r))) := by gcongr
      _ = 2 * Real.cosh 1 ^ k / ((k : ℝ) + 1) *
            (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) := by ring

private lemma integral_sinh_pow_large_bounds {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ k *
        (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) ≤
      ∫ t in (0 : ℝ)..r, Real.sinh t ^ k ∧
    ∫ t in (0 : ℝ)..r, Real.sinh t ^ k ≤
      2 * (1 / 2 : ℝ) ^ k / (k : ℝ) *
        (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpow_ge1 : 1 ≤ r ^ (k + 1) := one_le_pow₀ hr
  have hden_pos : 0 < 1 + r ^ (k + 1) := by positivity
  constructor
  · have hsplit : ∫ t in (0 : ℝ)..r, Real.sinh t ^ k =
        (∫ t in (0 : ℝ)..(r - 1 / 2), Real.sinh t ^ k) +
          (∫ t in (r - 1 / 2)..r, Real.sinh t ^ k) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable 0 (r - 1 / 2))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable (r - 1 / 2) r)
      ).symm
    have hfirst := integral_sinh_pow_nonneg k (r := r - 1 / 2) (by linarith)
    have hsec : 1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ k * Real.exp ((k : ℝ) * r) ≤
        ∫ t in (r - 1 / 2)..r, Real.sinh t ^ k := by
      have hconst : ∫ _ in (r - 1 / 2)..r, (Real.exp (r - 1 / 2) / 4) ^ k =
          1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ k * Real.exp ((k : ℝ) * r) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show r - (r - 1 / 2) = (1 / 2 : ℝ) by ring,
          show Real.exp (r - 1 / 2) / 4 = Real.exp (-(1 / 2 : ℝ)) / 4 * Real.exp r by
            rw [sub_eq_add_neg, Real.exp_add]; ring,
          mul_pow, ← Real.exp_nat_mul, mul_assoc]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable (r - 1 / 2) r)
        fun t ht ↦ pow_le_pow_left₀ (by positivity)
          (le_trans (by gcongr; exact ht.1) (exp_div_four_le_sinh (by linarith [ht.1]))) k
    have hfrac : r ^ (k + 1) / (1 + r ^ (k + 1)) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    calc 1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ k *
            (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r))
        ≤ 1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ k * (1 * Real.exp ((k : ℝ) * r)) := by gcongr
      _ = 1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ k * Real.exp ((k : ℝ) * r) := by ring
      _ ≤ ∫ t in (0 : ℝ)..r, Real.sinh t ^ k := by linarith
  · have hhi : ∫ t in (0 : ℝ)..r, Real.sinh t ^ k ≤
        (1 / 2 : ℝ) ^ k / (k : ℝ) * Real.exp ((k : ℝ) * r) := by
      calc ∫ t in (0 : ℝ)..r, Real.sinh t ^ k
          ≤ ∫ t in (0 : ℝ)..r, (1 / 2 : ℝ) ^ k * Real.exp ((k : ℝ) * t) := by
            refine intervalIntegral.integral_mono_on hr0.le
              ((by fun_prop : Continuous fun t : ℝ ↦ Real.sinh t ^ k).intervalIntegrable 0 r)
              ((by fun_prop : Continuous fun t : ℝ ↦
                (1 / 2 : ℝ) ^ k * Real.exp ((k : ℝ) * t)).intervalIntegrable 0 r) fun t ht ↦ ?_
            have h1 : Real.sinh t ^ k ≤ (Real.exp t / 2) ^ k :=
              pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr ht.1)
                (by rw [Real.sinh_eq]; linarith [Real.exp_pos (-t)]) k
            rwa [show Real.exp t / 2 = (1 / 2 : ℝ) * Real.exp t by ring, mul_pow,
              ← Real.exp_nat_mul] at h1
        _ = (1 / 2 : ℝ) ^ k * ∫ t in (0 : ℝ)..r, Real.exp ((k : ℝ) * t) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (1 / 2 : ℝ) ^ k * (Real.exp ((k : ℝ) * r) / (k : ℝ)) := by
            gcongr; exact integral_exp_mul_le hk
        _ = (1 / 2 : ℝ) ^ k / (k : ℝ) * Real.exp ((k : ℝ) * r) := by ring
    have hfrac : 1 ≤ 2 * (r ^ (k + 1) / (1 + r ^ (k + 1))) := by
      rw [mul_div_assoc', one_le_div hden_pos]; linarith
    calc ∫ t in (0 : ℝ)..r, Real.sinh t ^ k
        ≤ (1 / 2 : ℝ) ^ k / (k : ℝ) * (1 * Real.exp ((k : ℝ) * r)) := by simpa using hhi
      _ ≤ (1 / 2 : ℝ) ^ k / (k : ℝ) *
            (2 * (r ^ (k + 1) / (1 + r ^ (k + 1))) * Real.exp ((k : ℝ) * r)) := by gcongr
      _ = 2 * (1 / 2 : ℝ) ^ k / (k : ℝ) *
            (r ^ (k + 1) / (1 + r ^ (k + 1)) * Real.exp ((k : ℝ) * r)) := by ring

/-- **Sharp two-sided volume asymptotics** on `HyperbolicSpace n (-1)` (`2 ≤ n`): for every
center `x` and radius `r > 0`, the geodesic ball volume `(μHE[n] (Metric.ball x r)).toReal` is
uniformly comparable to `(r ^ n / (1 + r ^ n)) * exp ((n - 1) * r)`. -/
theorem exists_ball_volume_asymp {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (x : HyperbolicSpace n (-1)) {r : ℝ}, 0 < r →
      c₁ * (r ^ n / (1 + r ^ n) * Real.exp (((n : ℝ) - 1) * r)) ≤
        (μHE[n] (Metric.ball x r)).toReal ∧
      (μHE[n] (Metric.ball x r)).toReal ≤
        c₂ * (r ^ n / (1 + r ^ n) * Real.exp (((n : ℝ) - 1) * r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  let ω := TauCeti.roundSphereVolume m
  have hω : 0 < ω := TauCeti.roundSphereVolume_pos m
  let a₁ := min (1 / (((m : ℝ) + 1) * Real.exp (m : ℝ)))
    (1 / 2 * (Real.exp (-(1 / 2 : ℝ)) / 4) ^ m)
  let a₂ := max (2 * Real.cosh 1 ^ m / ((m : ℝ) + 1)) (2 * (1 / 2 : ℝ) ^ m / (m : ℝ))
  have ha₁ : 0 < a₁ := lt_min (by positivity) (by positivity)
  have ha₂ : 0 < a₂ := lt_max_of_lt_left (by positivity [Real.cosh_pos 1])
  refine ⟨ω * a₁, ω * a₂, mul_pos hω ha₁, mul_pos hω ha₂, fun x {r} hr ↦ ?_⟩
  rw [measure_ball_eq hn x hr.le, Nat.add_sub_cancel,
    ENNReal.toReal_ofReal (mul_nonneg hω.le (integral_sinh_pow_nonneg m hr.le)),
    show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring]
  set Φ := r ^ (m + 1) / (1 + r ^ (m + 1)) * Real.exp ((m : ℝ) * r)
  have hΦ : 0 ≤ Φ := by positivity
  rcases le_or_gt r 1 with hr1 | hr1
  · obtain ⟨hlo, hhi⟩ := integral_sinh_pow_small_bounds (k := m) hr hr1
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) hΦ).trans hlo) hω.le
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ)) hω.le
  · obtain ⟨hlo, hhi⟩ := integral_sinh_pow_large_bounds hm hr1.le
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hΦ).trans hlo) hω.le
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ)) hω.le

/-- Large-radius (`1 ≤ r`) exponential volume asymptotics (real-valued form) on
`HyperbolicSpace n (-1)` (`2 ≤ n`). -/
theorem exists_ball_volume_exp_asymp {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (x : HyperbolicSpace n (-1)) {r : ℝ}, 1 ≤ r →
      c₁ * Real.exp (((n : ℝ) - 1) * r) ≤ (μHE[n] (Metric.ball x r)).toReal ∧
      (μHE[n] (Metric.ball x r)).toReal ≤ c₂ * Real.exp (((n : ℝ) - 1) * r) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_ball_volume_asymp hn
  refine ⟨c₁ / 2, c₂, by positivity, hc₂, fun x {r} hr ↦ ?_⟩
  have hpow : 1 ≤ r ^ n := one_le_pow₀ hr
  have hden : 0 < 1 + r ^ n := by positivity
  obtain ⟨hlo, hhi⟩ := h x (zero_lt_one.trans_le hr)
  have hhalf : 1 / 2 ≤ r ^ n / (1 + r ^ n) := by rw [div_le_div_iff₀ zero_lt_two hden]; linarith
  have hle1 : r ^ n / (1 + r ^ n) ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · calc c₁ / 2 * Real.exp (((n : ℝ) - 1) * r)
        = c₁ * (1 / 2 * Real.exp (((n : ℝ) - 1) * r)) := by ring
      _ ≤ c₁ * (r ^ n / (1 + r ^ n) * Real.exp (((n : ℝ) - 1) * r)) := by gcongr
      _ ≤ (μHE[n] (Metric.ball x r)).toReal := hlo
  · calc (μHE[n] (Metric.ball x r)).toReal
        ≤ c₂ * (r ^ n / (1 + r ^ n) * Real.exp (((n : ℝ) - 1) * r)) := hhi
      _ ≤ c₂ * (1 * Real.exp (((n : ℝ) - 1) * r)) := by gcongr
      _ = c₂ * Real.exp (((n : ℝ) - 1) * r) := by ring

/-- Large-radius (`1 ≤ r`) exponential volume asymptotics (`ℝ≥0∞` form) on
`HyperbolicSpace n (-1)` (`2 ≤ n`). -/
theorem exists_ball_volume_exp_asymp_ennreal {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (x : HyperbolicSpace n (-1)) {r : ℝ}, 1 ≤ r →
      ENNReal.ofReal (c₁ * Real.exp (((n : ℝ) - 1) * r)) ≤ μHE[n] (Metric.ball x r) ∧
      μHE[n] (Metric.ball x r) ≤ ENNReal.ofReal (c₂ * Real.exp (((n : ℝ) - 1) * r)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_ball_volume_exp_asymp hn
  refine ⟨c₁, c₂, hc₁, hc₂, fun x {r} hr ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h x hr
  rw [← ENNReal.ofReal_toReal (measure_ball_lt_top hn x r).ne]
  exact ⟨ENNReal.ofReal_le_ofReal hlo, ENNReal.ofReal_le_ofReal hhi⟩

/-- Additive radius-shift bound on `HyperbolicSpace n (-1)` (`2 ≤ n`): for every `R₀ > 0` and
`δ ≥ 0`, there is `C > 0` such that `μHE[n] (ball x (r + δ)) ≤ ENNReal.ofReal C * μHE[n] (ball x r)`
uniformly for all `x` and `r ≥ R₀`. -/
theorem exists_measure_ball_add_le {n : ℕ} (hn : 2 ≤ n) {R₀ δ : ℝ} (hR₀ : 0 < R₀) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : HyperbolicSpace n (-1)) {r : ℝ}, R₀ ≤ r →
      μHE[n] (Metric.ball x (r + δ)) ≤ ENNReal.ofReal C * μHE[n] (Metric.ball x r) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_ball_volume_asymp hn
  let C := c₂ / c₁ * ((1 + R₀ ^ n) / R₀ ^ n) * Real.exp (((n : ℝ) - 1) * δ)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x {r} hr ↦ ?_⟩
  have hr0 : 0 < r := hR₀.trans_le hr
  obtain ⟨hlo, _⟩ := h x hr0
  obtain ⟨_, hhi⟩ := h x (by linarith : 0 < r + δ)
  have hfrac_le1 : (r + δ) ^ n / (1 + (r + δ) ^ n) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hfrac_ge : R₀ ^ n / (1 + R₀ ^ n) ≤ r ^ n / (1 + r ^ n) := by
    have hpow : R₀ ^ n ≤ r ^ n := pow_le_pow_left₀ hR₀.le hr n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hreal : (μHE[n] (Metric.ball x (r + δ))).toReal ≤ C * (μHE[n] (Metric.ball x r)).toReal := by
    have hexp_split : Real.exp (((n : ℝ) - 1) * (r + δ)) =
        Real.exp (((n : ℝ) - 1) * δ) * Real.exp (((n : ℝ) - 1) * r) := by
      rw [mul_add, Real.exp_add, mul_comm]
    calc (μHE[n] (Metric.ball x (r + δ))).toReal
        ≤ c₂ * ((r + δ) ^ n / (1 + (r + δ) ^ n) * Real.exp (((n : ℝ) - 1) * (r + δ))) := hhi
      _ ≤ c₂ * (1 * Real.exp (((n : ℝ) - 1) * (r + δ))) := by gcongr
      _ = C * (c₁ * (R₀ ^ n / (1 + R₀ ^ n) * Real.exp (((n : ℝ) - 1) * r))) := by
          dsimp only [C]; rw [hexp_split]
          field_simp [hc₁.ne', (pow_pos hR₀ n).ne', (by positivity : (1 + R₀ ^ n) ≠ 0)]
      _ ≤ C * (c₁ * (r ^ n / (1 + r ^ n) * Real.exp (((n : ℝ) - 1) * r))) := by gcongr
      _ ≤ C * (μHE[n] (Metric.ball x r)).toReal := by gcongr
  rw [← ENNReal.ofReal_toReal (measure_ball_lt_top hn x (r + δ)).ne,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top hn x r).ne, ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Local doubling on `HyperbolicSpace n (-1)` (`2 ≤ n`) up to any prescribed radius bound
`R : ℝ`. -/
theorem exists_local_doubling_const {n : ℕ} (hn : 2 ≤ n) (R : ℝ) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ (x : HyperbolicSpace n (-1)) {r : ℝ}, 0 < r → r ≤ R →
      μHE[n] (Metric.closedBall x (2 * r)) ≤ D * μHE[n] (Metric.closedBall x r) := by
  let D : ℝ≥0 := ⟨2 * (2 * Real.cosh R) ^ (n - 1), by positivity⟩
  have hD : 0 < D := by
    change (0 : ℝ) < 2 * (2 * Real.cosh R) ^ (n - 1); have := Real.cosh_pos R; positivity
  refine ⟨D, hD, fun x {r} hr0 hrR ↦ ?_⟩
  rw [measure_closedBall_eq hn x (mul_pos zero_lt_two hr0).le, measure_closedBall_eq hn x hr0.le,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg D)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := integral_sinh_pow_two_mul_le (n - 1) hr0.le hrR
  have hω := (TauCeti.roundSphereVolume_pos (n - 1)).le
  change TauCeti.roundSphereVolume (n - 1) * ∫ t in (0 : ℝ)..(2 * r), Real.sinh t ^ (n - 1) ≤
    2 * (2 * Real.cosh R) ^ (n - 1) *
      (TauCeti.roundSphereVolume (n - 1) * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1))
  exact (mul_le_mul_of_nonneg_left hle hω).trans_eq (by ring)

end VolumeAsymptotics

/-! ### 4. Poincaré Ball Model and Exact Curvature `-1` Distance Formula -/

section PoincareBallModel

/-- Stereographic projection from `HyperbolicSpace n (-1)` onto the open unit Poincaré ball in
`EuclideanSpace ℝ (Fin n)`, defined via `hyperboloidToPoincare`. -/
def toPoincareBall {n : ℕ} (p : HyperbolicSpace n (-1)) : EuclideanSpace ℝ (Fin n) :=
  (hyperboloidToPoincare p.val).1

/-- Definitional unfolding of `toPoincareBall`. -/
theorem toPoincareBall_def {n : ℕ} (p : HyperbolicSpace n (-1)) :
    toPoincareBall p = (hyperboloidToPoincare p.val).1 := by rfl

/-- Explicit hyperboloid stereographic formula `toPoincareBall p = (1 + p₀)⁻¹ • p_vec`. -/
theorem toPoincareBall_eq {n : ℕ} (p : HyperbolicSpace n (-1)) :
    toPoincareBall p =
      (1 + (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1)⁻¹ •
        (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2 := by
  rw [toPoincareBall_def, val_hyperboloidToPoincare, toHyperboloid_def]

/-- Every image point of `toPoincareBall` lies strictly inside the Euclidean unit ball. -/
theorem norm_toPoincareBall_lt_one {n : ℕ} (p : HyperbolicSpace n (-1)) :
    ‖toPoincareBall p‖ < 1 :=
  (hyperboloidToPoincare p.val).norm_lt_one

/-- `toPoincareBall` maps `HyperbolicSpace.origin` to `0`. -/
@[simp, grind =] theorem toPoincareBall_origin {n : ℕ} :
    toPoincareBall (origin : HyperbolicSpace n (-1)) = 0 := by simp [toPoincareBall_eq]

/-- Radial norm identity `‖toPoincareBall p‖ = tanh (dist origin p / 2)` in the Poincaré ball
model of curvature `-1`. -/
theorem norm_toPoincareBall_eq_tanh_half_dist {n : ℕ} (p : HyperbolicSpace n (-1)) :
    ‖toPoincareBall p‖ = Real.tanh (dist origin p / 2) := by
  set d := dist (origin : HyperbolicSpace n (-1)) p
  have hd_eq : d = dist (HyperboloidSpace.origin :
      HyperboloidSpace (EuclideanSpace ℝ (Fin n))) p.val := by
    rw [show d = dist (origin : HyperbolicSpace n (-1)) p from rfl,
      dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one, div_one, origin_def]
  have ht : (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 = Real.cosh d := by
    rw [hd_eq, toHyperboloid_def, HyperboloidSpace.cosh_dist_origin_left]
  have hx : ‖(p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2‖ = Real.sinh d := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr dist_nonneg)).mp ?_
    have hsq : (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 ^ 2 =
        1 + ‖(p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).2‖ ^ 2 := by
      rw [toHyperboloid_def]; exact p.val.time_sq
    rw [ht] at hsq; linarith [Real.cosh_sq_sub_sinh_sq d]
  have h1t : 0 < 1 + Real.cosh d := by linarith [Real.cosh_pos d]
  rw [toPoincareBall_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht ▸ h1t.le)), ht, hx]
  have hsinh : Real.sinh d = 2 * Real.sinh (d / 2) * Real.cosh (d / 2) := by
    have h := Real.sinh_two_mul (d / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at h
  have hcosh : 1 + Real.cosh d = 2 * Real.cosh (d / 2) ^ 2 := by
    have h := Real.cosh_two_mul (d / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.cosh_sq_sub_sinh_sq (d / 2)]
  rw [hsinh, hcosh, Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']

/-- **Exact curvature `-1` Poincaré ball distance formula**: for any
`p, q : HyperbolicSpace n (-1)`, `dist p q = 2 * artanh (‖u - v‖ / √(1 - 2⟪u, v⟫ + ‖u‖²‖v‖²))`
where `u = toPoincareBall p` and `v = toPoincareBall q`. -/
theorem dist_eq_two_mul_artanh_toPoincareBall {n : ℕ} (p q : HyperbolicSpace n (-1)) :
    dist p q =
      2 * Real.artanh (‖toPoincareBall p - toPoincareBall q‖ /
        Real.sqrt (1 - 2 * ⟪toPoincareBall p, toPoincareBall q⟫_ℝ +
          ‖toPoincareBall p‖ ^ 2 * ‖toPoincareBall q‖ ^ 2)) := by
  set u := toPoincareBall p; set v := toPoincareBall q
  have hu : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_toPoincareBall_lt_one p, norm_nonneg u]
  have hv : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_toPoincareBall_lt_one q, norm_nonneg v]
  set a := ‖u - v‖; set b := Real.sqrt ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))
  have hb : 0 < b := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hpyth : 1 - 2 * ⟪u, v⟫_ℝ + ‖u‖ ^ 2 * ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    have hns : a ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have hbs : b ^ 2 = (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) := Real.sq_sqrt (mul_pos hu hv).le
    linarith
  have hd : dist p q = 2 * Real.arsinh (a / b) := by
    rw [dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg, Real.sqrt_one, div_one,
      dist_hyperboloidToPoincare, Metric.PoincareBall.dist_eq, dist_eq_norm]
    rfl
  rw [hd]; congr 1
  set y := Real.arsinh (a / b)
  have hcosh_y : Real.cosh y = Real.sqrt (a ^ 2 + b ^ 2) / b := by
    rw [Real.cosh_arsinh, div_pow, one_add_div (pow_ne_zero 2 hb.ne'), add_comm (b ^ 2),
      Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  have htanh_y : Real.tanh y = a / Real.sqrt (1 - 2 * ⟪u, v⟫_ℝ + ‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, hcosh_y, hpyth,
      div_div_div_cancel_right₀ hb.ne']
  rw [← htanh_y, Real.artanh_tanh]

end PoincareBallModel

end SpaceForm.HyperbolicSpace
