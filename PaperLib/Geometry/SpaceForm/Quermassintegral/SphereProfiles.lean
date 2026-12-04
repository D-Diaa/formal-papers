module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.SliceCurvatures

import PaperLib.Geometry.SpaceForm.RadialArea.Sphere
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Space-Form Quermassintegrals: Curvature Integrals, Profiles, Duality, and Witnesses

Computation under standard Lean axioms of curvature integrals on model balls and coordinate slabs,
derivatives, strict monotonicity, and inverse mean-radius evaluations of model profiles $f_k$,
explicit polar duals of geodesic balls and slices, double-factorial limit formulas,
hemisphere/convexity sharpness in $\mathbb{S}^{n+1}$, and the wavy non-convex spacelike
area-threshold counterexample in $\mathbb{S}_+^{1,1}$.

## Main declarations

* **Exact curvature integrals**: `SpaceForm.euclideanCurvIntegral_geodesicBall`,
  `SpaceForm.sphereCurvIntegral_geodesicBall`, `SpaceForm.hypCurvIntegral_geodesicBall`,
  `SpaceForm.deSitterCurvIntegral_coordSlabConst`.
* **Model profile derivatives, limits, monotonicity, and mean radii**:
  `SpaceForm.hasDerivAt_euclideanBallProfile`, `SpaceForm.hasDerivAt_sphereBallProfile`,
  `SpaceForm.hasDerivAt_hypBallProfile`, `SpaceForm.hasDerivAt_deSitterSliceProfile`,
  `SpaceForm.strictMonoOn_euclideanBallProfile`, `SpaceForm.strictMonoOn_sphereBallProfile`,
  `SpaceForm.strictMonoOn_hypBallProfile`, `SpaceForm.strictMonoOn_deSitterSliceProfile`,
  `SpaceForm.euclideanMeanRadius_geodesicBall`, `SpaceForm.sphereMeanRadius_geodesicBall`,
  `SpaceForm.hypMeanRadius_geodesicBall`, `SpaceForm.deSitterMeanRadius_coordSlabConst`.
* **Polar duality**: `SpaceForm.sphereDual_geodesicBall`.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### 1. Exact Curvature Integrals on Model Balls and Coordinate Slices -/

/-- Exact $m$-th normalized curvature integral on a Euclidean geodesic sphere of radius `r > 0`
(`m ≤ n`). -/
theorem euclideanCurvIntegral_geodesicBall {n m : ℕ} (hm : m ≤ n) (z : EuclideanAmbient n)
    {r : ℝ} (hr : 0 < r) :
    euclideanCurvIntegral m (euclideanGeodesicBall z r) =
      TauCeti.roundSphereVolume n * r ^ (n - m) := by
  rw [euclideanCurvIntegral_def]
  have hcongr : Set.EqOn
      (fun p ↦ normElemSymm m
        (euclideanPrincipalCurvatures (euclideanGeodesicBall z r) p))
      (fun _ ↦ r⁻¹ ^ m) (frontier (euclideanGeodesicBall z r)) := fun p hp ↦ by
    have hκ : euclideanPrincipalCurvatures (euclideanGeodesicBall z r) p = fun _ ↦ r⁻¹ :=
      funext (euclideanPrincipalCurvatures_geodesicBall z hr hp)
    dsimp only; rw [hκ, normElemSymm_const hm]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_frontier hcongr,
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, ← euclideanArea_def,
    euclideanArea_geodesicBall z hr, inv_pow]
  have hrn : (r : ℝ) ^ n = r ^ (n - m) * r ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hrn]
  field_simp [(pow_pos hr m).ne']

/-- Exact $m$-th normalized curvature integral on a spherical geodesic sphere of radius
`0 < r < π / 2` (`1 ≤ n`, `m ≤ n`). -/
theorem sphereCurvIntegral_geodesicBall {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    (z : SphereAmbient n) {r : ℝ} (hr0 : 0 < r) (hr : r < Real.pi / 2) :
    sphereCurvIntegral m (sphereGeodesicBall z r) =
      TauCeti.roundSphereVolume n * (Real.sin r ^ (n - m) * Real.cos r ^ m) := by
  rw [sphereCurvIntegral_def]
  have hrpi : r < Real.pi := hr.trans (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 hrpi
  have hcongr : Set.EqOn
      (fun p ↦ normElemSymm m (spherePrincipalCurvatures (sphereGeodesicBall z r) p))
      (fun _ ↦ (Real.cos r / Real.sin r) ^ m) (frontier (sphereGeodesicBall z r)) :=
    fun p hp ↦ by
      have hκ : spherePrincipalCurvatures (sphereGeodesicBall z r) p =
          fun _ ↦ Real.cos r / Real.sin r :=
        funext (spherePrincipalCurvatures_geodesicBall z hr0 hrpi hp)
      dsimp only; rw [hκ, normElemSymm_const hm]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_frontier hcongr,
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, ← sphereArea_def,
    sphereArea_geodesicBall hn z hr0 hr, div_pow]
  have hsn : Real.sin r ^ n = Real.sin r ^ (n - m) * Real.sin r ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsn]
  field_simp [(pow_pos hsin m).ne']

/-- Exact $m$-th normalized curvature integral on a hyperbolic geodesic sphere of radius `r > 0`
(`1 ≤ n`, `m ≤ n`). -/
theorem hypCurvIntegral_geodesicBall {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (z : HypAmbient n)
    {r : ℝ} (hr : 0 < r) :
    hypCurvIntegral m (hypGeodesicBall z r) =
      TauCeti.roundSphereVolume n * (Real.sinh r ^ (n - m) * Real.cosh r ^ m) := by
  rw [hypCurvIntegral_def]
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hcongr : Set.EqOn
      (fun p ↦ normElemSymm m (hypPrincipalCurvatures (hypGeodesicBall z r) p))
      (fun _ ↦ (Real.cosh r / Real.sinh r) ^ m) (frontier (hypGeodesicBall z r)) :=
    fun p hp ↦ by
      have hκ : hypPrincipalCurvatures (hypGeodesicBall z r) p =
          fun _ ↦ Real.cosh r / Real.sinh r :=
        funext (hypPrincipalCurvatures_geodesicBall z hr hp)
      dsimp only; rw [hκ, normElemSymm_const hm]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_frontier hcongr,
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, ← hypArea_def,
    hypArea_geodesicBall hn z hr, div_pow]
  have hsn : Real.sinh r ^ n = Real.sinh r ^ (n - m) * Real.sinh r ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsn]
  field_simp [(pow_pos hsinh m).ne']

/-- Exact $m$-th normalized curvature integral on a constant-height de Sitter coordinate slice
`deSitterCoordSlabConst n s` (`s ≥ 0`, `m ≤ n`). -/
theorem deSitterCurvIntegral_coordSlabConst (n m : ℕ) (hm : m ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    deSitterCurvIntegral m (deSitterCoordSlabConst n s) =
      TauCeti.roundSphereVolume n * (Real.cosh s ^ (n - m) * Real.sinh s ^ m) := by
  rw [deSitterCurvIntegral_def]
  have hcosh : 0 < Real.cosh s := Real.cosh_pos s
  have hheight : deSitterRadialHeight (deSitterCoordSlabConst n s) = fun _ ↦ s :=
    funext fun θ ↦ by
      rw [deSitterCoordSlabConst_def, deSitterRadialHeight_coordSlab (fun _ ↦ hs)]
  have hfun : (fun θ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
      normElemSymm m (deSitterPrincipalCurvatures (deSitterCoordSlabConst n s) θ) *
        (Real.cosh (deSitterRadialHeight (deSitterCoordSlabConst n s) θ) ^ n *
          deSitterTilt (deSitterRadialHeight (deSitterCoordSlabConst n s)) θ)) =
      fun _ ↦ Real.tanh s ^ m * Real.cosh s ^ n := funext fun θ ↦ by
    have hκ : deSitterPrincipalCurvatures (deSitterCoordSlabConst n s) θ =
        fun _ ↦ Real.tanh s :=
      funext (deSitterPrincipalCurvatures_coordSlabConst n hs θ)
    rw [hκ, normElemSymm_const hm, hheight, deSitterTilt_const, mul_one]
  rw [hfun, integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal,
    Real.tanh_eq_sinh_div_cosh, div_pow]
  have hcn : Real.cosh s ^ n = Real.cosh s ^ (n - m) * Real.cosh s ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hcn]
  field_simp [(pow_pos hcosh m).ne']

/-! ### 2. Model Profile Formulas, Derivatives, Monotonicity, and Mean Radii -/

private lemma euclideanHausdorffMeasure_singleton_of_pos {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} (hn : 1 ≤ n) (x : X) :
    μHE[n] ({x} : Set X) = 0 := by
  have h1 : (μH[0] ({x} : Set X) : ℝ≥0∞) ≠ ⊤ :=
    ((Measure.hausdorffMeasure_le_one_of_subsingleton (d := 0)
      subsingleton_singleton le_rfl).trans_lt ENNReal.one_lt_top).ne
  have h0 : μH[(n : ℝ)] ({x} : Set X) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by positivity : (0 : ℝ) < n) {x}).resolve_right h1
  rw [Measure.euclideanHausdorffMeasure_def, _root_.smul_apply, h0, smul_zero]

/-- Closed-form Euclidean ball profile `f_k(s)` for `s > 0` (`k ≤ n`). -/
theorem euclideanBallProfile_eq_of_pos {n k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    euclideanBallProfile n k s =
      TauCeti.roundSphereVolume n / ((n : ℝ) + 1) * s ^ (n + 1 - k) := by
  rw [euclideanBallProfile_def]
  rcases k with _ | _ | m
  · simp [euclideanVol_geodesicBall 0 hs.le]
  · simp [euclideanArea_geodesicBall 0 hs]; ring
  · rw [euclideanQuermass_add_two, euclideanCurvIntegral_geodesicBall (by omega) 0 hs]
    rw [show n + 1 - (m + 2) = n - (m + 1) by omega]; ring

/-- At `s = 0`, `euclideanBallProfile n k 0 = 0` (`1 ≤ n` or `k = 0`). -/
@[simp, grind =] theorem euclideanBallProfile_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    euclideanBallProfile n k 0 = 0 := by
  rw [euclideanBallProfile_def, euclideanGeodesicBall_def, Metric.closedBall_zero]
  have hfr : frontier ({(0 : EuclideanAmbient n)} : Set (EuclideanAmbient n)) = {0} := by
    rw [isClosed_singleton.frontier_eq, interior_singleton, Set.sdiff_empty]
  have h0 : μHE[n] ({(0 : EuclideanAmbient n)} : Set (EuclideanAmbient n)) = 0 :=
    euclideanHausdorffMeasure_singleton_of_pos hn _
  rcases k with _ | _ | m
  · simp [euclideanVol_def]
  · simp [euclideanQuermass_one, euclideanArea_def, hfr, h0]
  · rw [euclideanQuermass_add_two, euclideanCurvIntegral_def, hfr,
      MeasureTheory.Measure.restrict_eq_zero.mpr h0, MeasureTheory.integral_zero_measure, mul_zero]

/-- Derivative of `euclideanBallProfile n k` for `s > 0` (`k ≤ n`). -/
theorem hasDerivAt_euclideanBallProfile {n k : ℕ} (hk : k ≤ n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (euclideanBallProfile n k)
      (((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) * (TauCeti.roundSphereVolume n * s ^ (n - k)))
      s := by
  have hcongr : euclideanBallProfile n k =ᶠ[𝓝 s] fun t ↦
      TauCeti.roundSphereVolume n / ((n : ℝ) + 1) * t ^ (n + 1 - k) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦
      euclideanBallProfile_eq_of_pos hk ht
  have hd : HasDerivAt (fun t : ℝ ↦ TauCeti.roundSphereVolume n / ((n : ℝ) + 1) *
      t ^ (n + 1 - k))
      (TauCeti.roundSphereVolume n / ((n : ℝ) + 1) *
        ((n + 1 - k : ℕ) * s ^ (n + 1 - k - 1))) s :=
    (hasDerivAt_pow (n + 1 - k) s).const_mul _
  refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hcast, show n + 1 - k - 1 = n - k by omega]; ring

/-- Continuity of `euclideanBallProfile n k` on `[0, ∞)` (`1 ≤ n`, `k ≤ n`). -/
theorem continuousOn_euclideanBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ContinuousOn (euclideanBallProfile n k) (Ici (0 : ℝ)) := by
  have heq : EqOn (euclideanBallProfile n k)
      (fun t ↦ TauCeti.roundSphereVolume n / ((n : ℝ) + 1) * t ^ (n + 1 - k))
      (Ici (0 : ℝ)) := by
    intro t ht; rcases ht.eq_or_lt with rfl | hpos
    · dsimp only
      rw [euclideanBallProfile_zero hn, zero_pow (by omega), mul_zero]
    · exact euclideanBallProfile_eq_of_pos hk hpos
  exact (by fun_prop : Continuous _).continuousOn.congr heq

/-- Strict monotonicity of `euclideanBallProfile n k` on `[0, ∞)` (`1 ≤ n`, `k ≤ n`). -/
theorem strictMonoOn_euclideanBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    StrictMonoOn (euclideanBallProfile n k) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuousOn_euclideanBallProfile hn hk)
    (f' := fun s ↦ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * s ^ (n - k))) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [interior_Ici] at hs
    exact (hasDerivAt_euclideanBallProfile hk hs).hasDerivWithinAt
  · rw [interior_Ici] at hs
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hs' : (0 : ℝ) < s := hs
    positivity

/-- Exact Euclidean mean radius of `euclideanGeodesicBall z r` for `r ≥ 0` (`1 ≤ n`, `k ≤ n`). -/
theorem euclideanMeanRadius_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (z : EuclideanAmbient n) {r : ℝ} (hr : 0 ≤ r) :
    euclideanMeanRadius n k (euclideanGeodesicBall z r) = r := by
  rw [euclideanMeanRadius_def]
  have hq : euclideanQuermass n k (euclideanGeodesicBall z r) = euclideanBallProfile n k r := by
    rw [euclideanBallProfile_def]
    rcases hr.eq_or_lt with rfl | hpos
    · simp only [euclideanGeodesicBall_def, Metric.closedBall_zero]
      have hfrz : frontier ({z} : Set (EuclideanAmbient n)) = {z} := by
        rw [isClosed_singleton.frontier_eq, interior_singleton, Set.sdiff_empty]
      have hz0 : μHE[n] ({z} : Set (EuclideanAmbient n)) = 0 :=
        euclideanHausdorffMeasure_singleton_of_pos hn z
      have hz_eq : euclideanQuermass n k ({z} : Set (EuclideanAmbient n)) = 0 := by
        rcases k with _ | _ | m
        · simp [euclideanVol_def]
        · simp [euclideanQuermass_one, euclideanArea_def, hfrz, hz0]
        · rw [euclideanQuermass_add_two, euclideanCurvIntegral_def, hfrz,
            MeasureTheory.Measure.restrict_eq_zero.mpr hz0, MeasureTheory.integral_zero_measure,
            mul_zero]
      rw [hz_eq, ← Metric.closedBall_zero (x := (0 : EuclideanAmbient n)),
        ← euclideanGeodesicBall_def, ← euclideanBallProfile_def, euclideanBallProfile_zero hn]
    · rcases k with _ | _ | m
      · simp [euclideanVol_geodesicBall _ hpos.le]
      · simp [euclideanArea_geodesicBall _ hpos]
      · rw [euclideanQuermass_add_two, euclideanQuermass_add_two,
          euclideanCurvIntegral_geodesicBall (by omega) z hpos,
          euclideanCurvIntegral_geodesicBall (by omega) 0 hpos]
  rw [hq]
  refine le_antisymm (csSup_le ⟨r, hr, le_rfl⟩ fun s hs ↦ ?_)
    (le_csSup ⟨r, fun s hs ↦ ?_⟩ ⟨hr, le_rfl⟩)
  · by_contra hlt; push Not at hlt
    exact absurd ((strictMonoOn_euclideanBallProfile hn hk) hr hs.1 hlt) (not_lt.mpr hs.2)
  · by_contra hlt; push Not at hlt
    exact absurd ((strictMonoOn_euclideanBallProfile hn hk) hr hs.1 hlt) (not_lt.mpr hs.2)

/-- At `s = 0`, `sphereBallProfile n k 0 = 0` (`1 ≤ n`, `k ≤ n`). -/
@[simp, grind =] theorem sphereBallProfile_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    sphereBallProfile n k 0 = 0 := by
  rw [sphereBallProfile_def, sphereGeodesicBall_def, Metric.closedBall_zero]
  have hfr : frontier ({(SphereSpace.northPole : SphereAmbient n)} : Set (SphereAmbient n)) ⊆
      {SphereSpace.northPole} := isClosed_singleton.frontier_subset
  have h0 : μHE[n] (frontier ({(SphereSpace.northPole : SphereAmbient n)} :
      Set (SphereAmbient n))) = 0 :=
    measure_mono_null hfr (euclideanHausdorffMeasure_singleton_of_pos hn _)
  have hv : μHE[n + 1] ({(SphereSpace.northPole : SphereAmbient n)} : Set (SphereAmbient n)) =
      0 :=
    euclideanHausdorffMeasure_singleton_of_pos (by omega) _
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [sphereVol_def, hv]
    · simp [sphereArea_def, h0]
    · have ih_m := ih m (by omega) (by omega)
      rw [sphereQuermass_add_two, sphereCurvIntegral_def,
        MeasureTheory.Measure.restrict_eq_zero.mpr h0, MeasureTheory.integral_zero_measure,
        ih_m, mul_zero, mul_zero, add_zero]

/-- Derivative of `sphereBallProfile n k` on `(0, π / 2)` (`1 ≤ n`, `k ≤ n`). -/
theorem hasDerivAt_sphereBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs : s < Real.pi / 2) :
    HasDerivAt (sphereBallProfile n k)
      (((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
        (TauCeti.roundSphereVolume n * (Real.sin s ^ (n - k) * Real.cos s ^ k))) s := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    rcases k with _ | _ | m
    · have hcongr : sphereBallProfile n 0 =ᶠ[𝓝 s] fun t ↦
          TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.sin u ^ n :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs) fun t ht ↦ by
          rw [sphereBallProfile_def, sphereQuermass_zero, sphereVol_geodesicBall hn _ ht.1 ht.2]
      have hd : HasDerivAt (fun t ↦ TauCeti.roundSphereVolume n *
          ∫ u in (0 : ℝ)..t, Real.sin u ^ n) (TauCeti.roundSphereVolume n * Real.sin s ^ n) s :=
        (intervalIntegral.integral_hasDerivAt_right
          ((by fun_prop : Continuous _).intervalIntegrable 0 s)
          ((by fun_prop : Continuous _).stronglyMeasurableAtFilter _ _)
          (by fun_prop : Continuous _).continuousAt).const_mul _
      refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
      simp [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
    · have hcongr : sphereBallProfile n 1 =ᶠ[𝓝 s] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sin t ^ n) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs) fun t ht ↦ by
          rw [sphereBallProfile_def, sphereQuermass_one, sphereArea_geodesicBall hn _ ht.1 ht.2]
      have hd : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 1)⁻¹ *
          (TauCeti.roundSphereVolume n * Real.sin t ^ n))
          (((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (n * Real.sin s ^ (n - 1) * Real.cos s))) s :=
        (((Real.hasDerivAt_sin s).pow n).const_mul _).const_mul _
      refine (hd.congr_of_eventuallyEq hcongr).congr_deriv ?_
      simp only [zero_add, Nat.cast_one, add_sub_cancel_right, pow_one]
      have hdiv : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hdiv]
    · have hm1 : m + 1 ≤ n := by omega
      have hcongr : sphereBallProfile n (m + 2) =ᶠ[𝓝 s] fun t ↦
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1))) +
          (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereBallProfile n m t :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs) fun t ht ↦ by
          rw [sphereBallProfile_def, sphereQuermass_add_two,
            sphereCurvIntegral_geodesicBall hn hm1 _ ht.1 ht.2, ← sphereBallProfile_def]
      have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1))
          ((↑(n - (m + 1)) * Real.sin s ^ (n - (m + 1) - 1) * Real.cos s) * Real.cos s ^ (m + 1) +
            Real.sin s ^ (n - (m + 1)) *
              (↑(m + 1) * Real.cos s ^ m * (-Real.sin s))) s := by
        have h1 : HasDerivAt (fun t ↦ Real.sin t ^ (n - (m + 1)))
            (↑(n - (m + 1)) * Real.sin s ^ (n - (m + 1) - 1) * Real.cos s) s :=
          (Real.hasDerivAt_sin s).pow (n - (m + 1))
        have h2 : HasDerivAt (fun t ↦ Real.cos t ^ (m + 1))
            (↑(m + 1) * Real.cos s ^ m * (-Real.sin s)) s :=
          ((Real.hasDerivAt_cos s).pow (m + 1)).congr_deriv (by simp)
        exact h1.mul h2
      have hd_ih := ih m (by omega) (by omega) hs0 hs
      have hd_sum :=
        ((hd1.const_mul (TauCeti.roundSphereVolume n)).const_mul ((n : ℝ) + 1)⁻¹).add
          (hd_ih.const_mul (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))))
      refine (hd_sum.congr_of_eventuallyEq hcongr).congr_deriv ?_
      have h1 : n - (m + 1) = (n - (m + 2)) + 1 := by omega
      have h2 : n - m = (n - (m + 2)) + 2 := by omega
      have h3 : n - (m + 1) - 1 = n - (m + 2) := by omega
      have hcast : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + 1) := by
        rw [Nat.cast_sub hm1, Nat.cast_add, Nat.cast_one]
      have hpos1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hpos2 : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
        linarith
      rw [hcast, h3, h1, h2]
      field_simp [hpos1, hpos2]
      simp only [Nat.cast_add]
      rw [show Real.sin s ^ (n - (m + 2) + 1) = Real.sin s ^ (n - (m + 2)) * Real.sin s by
          rw [pow_succ],
        show Real.sin s ^ (n - (m + 2) + 2) = Real.sin s ^ (n - (m + 2)) * Real.sin s ^ 2 by
          rw [pow_add],
        show Real.cos s ^ (m + 1) = Real.cos s ^ m * Real.cos s by rw [pow_succ],
        show Real.cos s ^ (m + 2) = Real.cos s ^ m * Real.cos s ^ 2 by rw [pow_add]]
      ring

/-- Continuity of `sphereBallProfile n k` on `[0, π / 2)` (`1 ≤ n`, `k ≤ n`). -/
theorem continuousOn_sphereBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ContinuousOn (sphereBallProfile n k) (Ico 0 (Real.pi / 2)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · have heq : EqOn (sphereBallProfile n 0)
          (fun t ↦ TauCeti.roundSphereVolume n * ∫ u in (0 : ℝ)..t, Real.sin u ^ n)
          (Ico 0 (Real.pi / 2)) := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [sphereBallProfile_zero hn hk]
        · rw [sphereBallProfile_def, sphereQuermass_zero, sphereVol_geodesicBall hn _ hpos ht.2]
      have hcont : Continuous (fun t ↦ TauCeti.roundSphereVolume n *
          ∫ u in (0 : ℝ)..t, Real.sin u ^ n) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0)
      exact hcont.continuousOn.congr heq
    · have heq : EqOn (sphereBallProfile n 1)
          (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sin t ^ n))
          (Ico 0 (Real.pi / 2)) := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [sphereBallProfile_zero hn hk, show n ≠ 0 by omega]
        · rw [sphereBallProfile_def, sphereQuermass_one, sphereArea_geodesicBall hn _ hpos ht.2]
      exact (by fun_prop : Continuous _).continuousOn.congr heq
    · have hm1 : m + 1 ≤ n := by omega
      have heq : EqOn (sphereBallProfile n (m + 2))
          (fun t ↦ ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
              (Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1))) +
            (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereBallProfile n m t)
          (Ico 0 (Real.pi / 2)) := fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hpos
        · simp [sphereBallProfile_zero hn hk, sphereBallProfile_zero hn (by omega : m ≤ n),
            show n - (m + 1) ≠ 0 by omega]
        · rw [sphereBallProfile_def, sphereQuermass_add_two,
            sphereCurvIntegral_geodesicBall hn hm1 _ hpos ht.2, ← sphereBallProfile_def]
      exact (((by fun_prop : Continuous _).continuousOn).add
        (continuousOn_const.mul (ih m (by omega) (by omega)))).congr heq

/-- Strict monotonicity of `sphereBallProfile n k` on `[0, π / 2)` (`1 ≤ n`, `k ≤ n`). -/
theorem strictMonoOn_sphereBallProfile {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    StrictMonoOn (sphereBallProfile n k) (Ico 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 (Real.pi / 2))
    (continuousOn_sphereBallProfile hn hk)
    (f' := fun s ↦ ((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 1) *
      (TauCeti.roundSphereVolume n * (Real.sin s ^ (n - k) * Real.cos s ^ k)))
    (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [interior_Ico] at hs
    exact (hasDerivAt_sphereBallProfile hn hk hs.1 hs.2).hasDerivWithinAt
  · rw [interior_Ico] at hs
    have h1 : (0 : ℝ) < (n : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk; linarith
    have h2 := TauCeti.roundSphereVolume_pos n
    have hsin : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_pos]))
    have hcos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
    positivity

private lemma norm_val_sub_val_sphere {n : ℕ} (x y : SphereAmbient n) :
    ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) - (y.val : EuclideanSpace ℝ (Fin (n + 2)))‖ =
      2 * |Real.sin (dist x y / 2)| := by
  have hcos : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = Real.cos (dist x y) := by
    simpa using (SphereSpace.cos_sqrt_mul_dist zero_lt_one x y).symm
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [@norm_sub_sq_real, x.norm_val, y.norm_val, hcos, mul_pow, sq_abs]
  have hsc : Real.cos (dist x y) = 1 - 2 * Real.sin (dist x y / 2) ^ 2 := by
    have := Real.cos_two_mul (dist x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith [Real.cos_sq_add_sin_sq (dist x y / 2)]
  linarith

private lemma sphere_closedBall_measure_ne_top (n : ℕ) (hn : 1 ≤ n) (r : ℝ) :
    μHE[n + 1] (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r) ≠ ⊤ := by
  have hfin_ball : ∀ y : SphereAmbient n, μHE[n + 1] (Metric.ball y (Real.pi / 4)) < ⊤ := by
    intro y
    have hsub : Metric.ball y (Real.pi / 4) ⊆ sphereGeodesicBall y (Real.pi / 4) := by
      rw [sphereGeodesicBall_def]; exact Metric.ball_subset_closedBall
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    have hv : (μHE[n + 1] (sphereGeodesicBall y (Real.pi / 4))).toReal =
        sphereVol (sphereGeodesicBall y (Real.pi / 4)) := by rw [sphereVol_def]
    have hpos : 0 < sphereVol (sphereGeodesicBall y (Real.pi / 4)) := by
      rw [sphereVol_geodesicBall hn y (by positivity) (by linarith [Real.pi_pos])]
      have h1 := TauCeti.roundSphereVolume_pos n
      have hint : 0 < ∫ t in (0 : ℝ)..(Real.pi / 4), Real.sin t ^ n := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin t ^ n).intervalIntegrable 0 _)
          (fun t ht ↦ ?_) (by positivity)
        have : 0 < Real.sin t :=
          Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
        exact pow_pos this n
      exact mul_pos h1 hint
    rw [← hv] at hpos
    exact lt_top_iff_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).2.ne
  have hc : IsCompact (Metric.closedBall (SphereSpace.northPole : SphereAmbient n) r) :=
    isCompact_closedBall _ _
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun y : SphereAmbient n ↦ Metric.ball y (Real.pi / 4))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
  refine ne_of_lt (lt_of_le_of_lt (measure_mono ht) ?_)
  exact measure_biUnion_lt_top t.finite_toSet (fun y _ ↦ hfin_ball y)

private lemma sphereArea_closedHemisphere_ge (n : ℕ) :
    TauCeti.roundSphereVolume n ≤
      sphereArea (sphereGeodesicBall (SphereSpace.northPole : SphereAmbient n) (Real.pi / 2)) := by
  let np : SphereAmbient n := SphereSpace.northPole
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let F := EuclideanSpace ℝ (Fin (n + 2))
  let valMap : SphereAmbient n → F := fun x ↦ (x.val : F)
  have hval_lip : LipschitzWith 1 valMap := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul]
    have hnorm := norm_val_sub_val_sphere x y
    have hsin : |Real.sin (dist x y / 2)| ≤ |dist x y / 2| := Real.abs_sin_le_abs
    have hle : dist (valMap x) (valMap y) = ‖(x.val : F) - (y.val : F)‖ := rfl
    rw [hle, hnorm, abs_div, abs_two, abs_of_nonneg dist_nonneg] at *
    linarith
  have hfr_eq : frontier (sphereGeodesicBall np (Real.pi / 2)) =
      {x : SphereAmbient n | (x.val : F) (Fin.last (n + 1)) = 0} := by
    rw [sphereGeodesicBall_def]
    ext x
    have hcos : ⟪(x.val : F), (np.val : F)⟫ = Real.cos (dist x np) := by
      simpa using (SphereSpace.cos_sqrt_mul_dist zero_lt_one x np).symm
    have hlast : ⟪(x.val : F), (np.val : F)⟫ = (x.val : F) (Fin.last (n + 1)) := by
      simp [np, SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right]
    have hle_pi : dist x np ≤ Real.pi := by
      simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one x np
    constructor
    · intro hx
      have hdist : dist x np = Real.pi / 2 := by
        have h1 : x ∈ Metric.closedBall np (Real.pi / 2) := closure_minimal subset_rfl
          isClosed_closedBall (frontier_subset_closure hx)
        have h3 : ¬ dist x np < Real.pi / 2 := fun hlt ↦
          hx.2 (Metric.ball_subset_interior_closedBall hlt)
        linarith [mem_closedBall.mp h1]
      change (x.val : F) (Fin.last (n + 1)) = 0
      rw [← hlast, hcos, hdist, Real.cos_pi_div_two]
    · intro hx
      change (x.val : F) (Fin.last (n + 1)) = 0 at hx
      have hdist : dist x np = Real.pi / 2 := by
        have hcos_eq : Real.cos (dist x np) = Real.cos (Real.pi / 2) := by
          rw [← hcos, hlast, hx, Real.cos_pi_div_two]
        exact Real.strictAntiOn_cos.injOn ⟨dist_nonneg, hle_pi⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq
      refine ⟨subset_closure (mem_closedBall.mpr hdist.le), fun hi ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
      let s := min (ε / 2) (Real.pi / 4)
      have hs0 : 0 < s := lt_min (half_pos hε) (by positivity)
      have hs_le : s ≤ Real.pi / 4 := min_le_right _ _
      have hs_pi : s ≤ Real.pi := hs_le.trans (by linarith [Real.pi_pos])
      have hy_norm : ‖Real.cos s • (x.val : F) - Real.sin s • (np.val : F)‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, @norm_sub_sq_real, norm_smul, norm_smul, x.norm_val, np.norm_val,
          mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hlast, hx, mul_zero, mul_zero, mul_zero,
          sub_zero]
        exact Real.cos_sq_add_sin_sq s
      let y : SphereAmbient n := ⟨⟨_, mem_sphere_zero_iff_norm.mpr hy_norm⟩⟩
      have hxy : ⟪(y.val : F), (x.val : F)⟫ = Real.cos s := by
        change ⟪Real.cos s • (x.val : F) - Real.sin s • (np.val : F), (x.val : F)⟫ =
          Real.cos s
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, x.norm_val, real_inner_comm, hlast, hx, mul_zero, sub_zero,
          one_pow, mul_one]
      have hdyx : dist y x = s := by
        have hcyx := SphereSpace.cos_sqrt_mul_dist zero_lt_one y x
        rw [Real.sqrt_one, one_mul, hxy] at hcyx
        have hle' : dist y x ≤ Real.pi := by
          simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one y x
        exact Real.strictAntiOn_cos.injOn ⟨dist_nonneg, hle'⟩ ⟨hs0.le, hs_pi⟩ hcyx
      have hy_in : y ∈ Metric.closedBall np (Real.pi / 2) :=
        interior_subset (hball (mem_ball.mpr (by
          rw [hdyx]; exact (min_le_left _ _).trans_lt (half_lt_self hε))))
      have hdynp : ⟪(y.val : F), (np.val : F)⟫ = -Real.sin s := by
        change ⟪Real.cos s • (x.val : F) - Real.sin s • (np.val : F), (np.val : F)⟫ =
          -Real.sin s
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, np.norm_val, hlast, hx, mul_zero, zero_sub, one_pow,
          mul_one]
      have hcnp := SphereSpace.cos_sqrt_mul_dist zero_lt_one y np
      rw [Real.sqrt_one, one_mul, hdynp] at hcnp
      have hle_pi2 : dist y np ≤ Real.pi / 2 := mem_closedBall.mp hy_in
      have hcos_nn : 0 ≤ Real.cos (dist y np) :=
        Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, dist_nonneg (x := y) (y := np)], hle_pi2⟩
      have hsin_pos : 0 < Real.sin s :=
        Real.sin_pos_of_pos_of_lt_pi hs0 (hs_le.trans_lt (by linarith [Real.pi_pos]))
      linarith
  have himg : sphereEquatorialLift '' Metric.sphere (0 : E) 1 =
      valMap '' frontier (sphereGeodesicBall np (Real.pi / 2)) := by
    rw [hfr_eq]; ext v; constructor
    · rintro ⟨u, hu, rfl⟩
      have hnv : ‖sphereEquatorialLift u‖ = 1 := by
        rw [SpaceForm.norm_sphereEquatorialLift, mem_sphere_zero_iff_norm.mp hu]
      refine ⟨⟨⟨sphereEquatorialLift u, mem_sphere_zero_iff_norm.mpr hnv⟩⟩, ?_, rfl⟩
      simp [sphereEquatorialLift_def]
    · rintro ⟨x, hx, rfl⟩
      let u : E := WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (x.val : F) i.castSucc)
      have hnu : ‖u‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        have h2 := x.norm_val
        have hsq : ‖(x.val : F)‖ ^ 2 = 1 := by rw [h2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
        have hx' : (x.val : F) (Fin.last (n + 1)) = 0 := hx
        rw [hx', norm_zero, zero_pow two_ne_zero, add_zero] at hsq
        rw [EuclideanSpace.norm_sq_eq]; simpa [u] using hsq
      refine ⟨u, mem_sphere_zero_iff_norm.mpr hnu, ?_⟩
      rw [sphereEquatorialLift_def]
      apply PiLp.ext; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact hx.symm
      · simp [Fin.snoc_castSucc, u]; rfl
  have hle := hval_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le
    (s := frontier (sphereGeodesicBall np (Real.pi / 2))) n
  simp only [ENNReal.coe_one, one_pow, one_mul] at hle
  rw [← himg] at hle
  let L : E →ₗᵢ[ℝ] F :=
    { toFun := sphereEquatorialLift
      map_add' := fun u v ↦ by
        apply PiLp.ext; intro i
        change (sphereEquatorialLift (u + v)).ofLp i =
          (sphereEquatorialLift u).ofLp i + (sphereEquatorialLift v).ofLp i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [sphereEquatorialLift_def]
        · simp [sphereEquatorialLift_def, Fin.snoc_castSucc]; rfl
      map_smul' := fun c u ↦ by
        apply PiLp.ext; intro i
        change (sphereEquatorialLift (c • u)).ofLp i = c * (sphereEquatorialLift u).ofLp i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [sphereEquatorialLift_def]
        · simp [sphereEquatorialLift_def, Fin.snoc_castSucc]; rfl
      norm_map' := SpaceForm.norm_sphereEquatorialLift }
  have hdimE : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
  have hL_meas : μHE[n] (sphereEquatorialLift '' Metric.sphere (0 : E) 1) =
      ENNReal.ofReal (TauCeti.roundSphereVolume n) := by
    change μHE[n] (L '' Metric.sphere (0 : E) 1) = _
    rw [L.isometry.euclideanHausdorffMeasure_image,
      TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdimE]
  rw [hL_meas] at hle
  have hfin : μHE[n] (frontier (sphereGeodesicBall np (Real.pi / 2))) ≠ ⊤ := by
    let eqMap : E → SphereAmbient n := fun u ↦
      if hu : ‖u‖ = 1 then
        ⟨⟨sphereEquatorialLift u,
          mem_sphere_zero_iff_norm.mpr (by rw [SpaceForm.norm_sphereEquatorialLift, hu])⟩⟩
      else np
    have hsurj : frontier (sphereGeodesicBall np (Real.pi / 2)) ⊆
        eqMap '' Metric.sphere (0 : E) 1 := by
      intro x hx
      have hvx : valMap x ∈ sphereEquatorialLift '' Metric.sphere (0 : E) 1 := by
        rw [himg]; exact mem_image_of_mem valMap hx
      rcases hvx with ⟨u, hu, hu_eq⟩
      refine ⟨u, hu, ?_⟩
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      apply SphereSpace.ext; apply Subtype.ext
      simp only [eqMap, hu1, ↓reduceDIte]
      exact hu_eq
    have hlip : LipschitzOnWith 3 eqMap (Metric.sphere (0 : E) 1) := by
      intro u hu v hv
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
      simp only [edist_dist, eqMap, hu1, hv1, ↓reduceDIte]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      set x_u : SphereAmbient n := ⟨⟨sphereEquatorialLift u,
        mem_sphere_zero_iff_norm.mpr (by rw [SpaceForm.norm_sphereEquatorialLift, hu1])⟩⟩
      set x_v : SphereAmbient n := ⟨⟨sphereEquatorialLift v,
        mem_sphere_zero_iff_norm.mpr (by rw [SpaceForm.norm_sphereEquatorialLift, hv1])⟩⟩
      set d := dist x_u x_v
      have hnorm := norm_val_sub_val_sphere x_u x_v
      have hle_pi : d ≤ Real.pi := by
        simpa [d] using SphereSpace.dist_le_pi_div_sqrt zero_lt_one x_u x_v
      have hd2 : d / 2 ≤ Real.pi / 2 := by linarith
      have hd0 : 0 ≤ d := dist_nonneg
      have hsin_lb : (d / 2) * (1 - (Real.pi / 2) ^ 2 / 6) ≤ Real.sin (d / 2) := by
        rcases eq_or_lt_of_le hd0 with hd0' | hd_pos
        · simp [← hd0']
        · have hgt := Real.sin_gt_sub_cube (half_pos hd_pos)
          have hsq : (d / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hd2 2
          nlinarith
      have hpi_bound : (1 : ℝ) / 3 ≤ 1 - (Real.pi / 2) ^ 2 / 6 := by
        have : Real.pi < 4 := Real.pi_lt_four
        nlinarith [sq_nonneg Real.pi]
      have h2sin : d / 3 ≤ 2 * |Real.sin (d / 2)| := by
        have hsnn : 0 ≤ Real.sin (d / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        rw [abs_of_nonneg hsnn]
        nlinarith
      have hdiff : ‖sphereEquatorialLift u - sphereEquatorialLift v‖ = dist u v := by
        change ‖L u - L v‖ = dist u v
        rw [← map_sub, L.norm_map, dist_eq_norm]
      change d ≤ (3 : NNReal) * dist u v
      push_cast
      have hnorm' : ‖sphereEquatorialLift u - sphereEquatorialLift v‖ =
          2 * |Real.sin (d / 2)| := hnorm
      linarith
    have hbound := (measure_mono hsurj).trans (hlip.euclideanHausdorffMeasure_image_le n)
    rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdimE] at hbound
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      ENNReal.ofReal_ne_top) hbound
  rw [sphereArea_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle

private lemma sphereCurvIntegral_closedHemisphere_of_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (z : SphereAmbient n) :
    sphereCurvIntegral m (sphereGeodesicBall z (Real.pi / 2)) = 0 := by
  rw [sphereCurvIntegral_def]
  have hcongr : Set.EqOn
      (fun p ↦ normElemSymm m
        (spherePrincipalCurvatures (sphereGeodesicBall z (Real.pi / 2)) p))
      (fun _ ↦ (0 : ℝ)) (frontier (sphereGeodesicBall z (Real.pi / 2))) := fun p hp ↦ by
    have hκ : spherePrincipalCurvatures (sphereGeodesicBall z (Real.pi / 2)) p = fun _ ↦ 0 := by
      ext i
      rw [spherePrincipalCurvatures_geodesicBall z Real.pi_div_two_pos
        (by linarith [Real.pi_pos]) hp, Real.cos_pi_div_two, zero_div]
    dsimp only
    rw [hκ, normElemSymm_const hmn, zero_pow (by omega)]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_frontier hcongr, integral_zero]

private lemma sin_pow_cos_pow_integral_gt {n m : ℕ} (hm : m + 2 ≤ n)
    {t : ℝ} (ht0 : 0 < t) (ht : t < Real.pi / 2) :
    Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1) <
      ((m : ℝ) + 1) * ∫ x in t..(Real.pi / 2), Real.sin x ^ (n - m) * Real.cos x ^ m := by
  have htpi : t < Real.pi := ht.trans (by linarith [Real.pi_pos])
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hftc : ((m : ℝ) + 1) * ∫ x in t..(Real.pi / 2), Real.sin x * Real.cos x ^ m =
      Real.cos t ^ (m + 1) := by
    have hd : ∀ x ∈ uIcc t (Real.pi / 2),
        HasDerivAt (fun y ↦ -(Real.cos y ^ (m + 1) / ((m : ℝ) + 1)))
          (Real.sin x * Real.cos x ^ m) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y ↦ Real.cos y ^ (m + 1))
          (↑(m + 1) * Real.cos x ^ m * (-Real.sin x)) x :=
        ((Real.hasDerivAt_cos x).pow (m + 1)).congr_deriv (by simp)
      refine (h1.div_const ((m : ℝ) + 1)).neg.congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero m), zero_div, neg_zero, zero_sub,
      neg_neg]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
  have hnm : n - m = (n - (m + 1)) + 1 := by omega
  have hlt_int : ∫ x in t..(Real.pi / 2),
      Real.sin t ^ (n - (m + 1)) * (Real.sin x * Real.cos x ^ m) <
      ∫ x in t..(Real.pi / 2), Real.sin x ^ (n - m) * Real.cos x ^ m := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (by fun_prop) (by fun_prop) (fun x hx ↦ ?_) ?_
    · rw [hnm, pow_succ, mul_assoc]
      have hsin_mono : Real.sin t ≤ Real.sin x :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], ht.le⟩
          ⟨by linarith [Real.pi_pos, ht0, hx.1], hx.2⟩ hx.1.le
      have hcos_nn : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht0, hx.1], hx.2⟩
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hsin_t.le hsin_mono (n - (m + 1)))
        (mul_nonneg (hsin_t.le.trans hsin_mono) (pow_nonneg hcos_nn _))
    · let x₀ := (t + Real.pi / 2) / 2
      have hx₀_gt : t < x₀ := by dsimp [x₀]; linarith
      have hx₀_lt : x₀ < Real.pi / 2 := by dsimp [x₀]; linarith
      refine ⟨x₀, ⟨hx₀_gt.le, hx₀_lt.le⟩, ?_⟩
      rw [hnm, pow_succ, mul_assoc]
      have hsin_lt : Real.sin t < Real.sin x₀ :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ht.le⟩
          ⟨by linarith [Real.pi_pos, ht0, hx₀_gt], hx₀_lt.le⟩ hx₀_gt
      have hsin_x₀ : 0 < Real.sin x₀ := hsin_t.trans hsin_lt
      have hcos_x₀ : 0 < Real.cos x₀ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht0, hx₀_gt], hx₀_lt⟩
      have hpow_lt : Real.sin t ^ (n - (m + 1)) < Real.sin x₀ ^ (n - (m + 1)) :=
        pow_lt_pow_left₀ hsin_lt hsin_t.le (by omega)
      exact mul_lt_mul_of_pos_right hpow_lt (mul_pos hsin_x₀ (pow_pos hcos_x₀ _))
  calc Real.sin t ^ (n - (m + 1)) * Real.cos t ^ (m + 1)
      = ((m : ℝ) + 1) * ∫ x in t..(Real.pi / 2),
          Real.sin t ^ (n - (m + 1)) * (Real.sin x * Real.cos x ^ m) := by
        rw [← hftc, intervalIntegral.integral_const_mul, mul_left_comm]
    _ < ((m : ℝ) + 1) * ∫ x in t..(Real.pi / 2), Real.sin x ^ (n - m) * Real.cos x ^ m :=
        mul_lt_mul_of_pos_left hlt_int (by positivity)

/-- Strict dominance of `sphereBallProfile n k (π / 2)` over `sphereBallProfile n k r` for
`0 ≤ r < π / 2` (`1 ≤ n`, `k ≤ n`). -/
theorem sphereBallProfile_lt_pi_div_two {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    sphereBallProfile n k r < sphereBallProfile n k (Real.pi / 2) := by
  induction k using Nat.strong_induction_on generalizing r with
  | ind k ih =>
    let r' := (r + Real.pi / 2) / 2
    have hr_lt_r' : r < r' := by dsimp [r']; linarith
    have hr'_lt_pi : r' < Real.pi / 2 := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := by dsimp [r']; linarith
    have hmono : sphereBallProfile n k r < sphereBallProfile n k r' :=
      strictMonoOn_sphereBallProfile hn hk ⟨hr0, hr⟩ ⟨hr'_pos.le, hr'_lt_pi⟩ hr_lt_r'
    rcases k with _ | _ | m
    · refine hmono.trans_le ?_
      rw [sphereBallProfile_def, sphereBallProfile_def, sphereQuermass_zero, sphereQuermass_zero,
        sphereVol_def, sphereVol_def, sphereGeodesicBall_def, sphereGeodesicBall_def]
      exact ENNReal.toReal_mono (sphere_closedBall_measure_ne_top n hn _)
        (measure_mono (Metric.closedBall_subset_closedBall hr'_lt_pi.le))
    · refine lt_trans hmono ?_
      rw [sphereBallProfile_def, sphereQuermass_one, sphereArea_geodesicBall hn _ hr'_pos hr'_lt_pi,
        sphereBallProfile_def, sphereQuermass_one]
      have hsin_lt : Real.sin r' < 1 := by
        have hlt : Real.sin r' < Real.sin (Real.pi / 2) :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hr'_lt_pi.le⟩
            ⟨by linarith [Real.pi_pos], le_rfl⟩ hr'_lt_pi
        simpa using hlt
      have hsin_pow : Real.sin r' ^ n < 1 :=
        pow_lt_one₀ (Real.sin_pos_of_pos_of_lt_pi hr'_pos
          (hr'_lt_pi.trans (by linarith [Real.pi_pos]))).le hsin_lt (by omega)
      have hω := TauCeti.roundSphereVolume_pos n
      have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      calc ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * Real.sin r' ^ n)
          < ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n * 1) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsin_pow hω) hinv
        _ = ((n : ℝ) + 1)⁻¹ * TauCeti.roundSphereVolume n := by rw [mul_one]
        _ ≤ ((n : ℝ) + 1)⁻¹ *
              sphereArea (sphereGeodesicBall SphereSpace.northPole (Real.pi / 2)) :=
            mul_le_mul_of_nonneg_left (sphereArea_closedHemisphere_ge n) hinv.le
    · have hm1 : m + 1 ≤ n := by omega
      have hc : (0 : ℝ) < ((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ)) := by
        have : (m : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : m < n + 1)
        positivity
      have hpi2_eq : sphereBallProfile n (m + 2) (Real.pi / 2) =
          (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereBallProfile n m (Real.pi / 2) := by
        rw [sphereBallProfile_def, sphereQuermass_add_two,
          sphereCurvIntegral_closedHemisphere_of_pos (by omega) hm1 _, mul_zero, zero_add,
          ← sphereBallProfile_def]
      have hint_gt := sin_pow_cos_pow_integral_gt hk hr'_pos hr'_lt_pi
      have hcont_int : Continuous (fun u : ℝ ↦ ((m : ℝ) + 1) *
          ∫ x in r'..u, Real.sin x ^ (n - m) * Real.cos x ^ m) :=
        continuous_const.mul (intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) r')
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
        (hcont_int.continuousAt.tendsto.eventually (lt_mem_nhds hint_gt))
      let u := max ((r' + Real.pi / 2) / 2) (Real.pi / 2 - δ / 2)
      have hr'_lt_u : r' < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hu_lt_pi : u < Real.pi / 2 := max_lt (by linarith) (by linarith)
      have hu_dist : dist u (Real.pi / 2) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt_pi), neg_sub]
        have : Real.pi / 2 - δ / 2 ≤ u := le_max_right _ _
        linarith
      have hu_gt : Real.sin r' ^ (n - (m + 1)) * Real.cos r' ^ (m + 1) <
          ((m : ℝ) + 1) * ∫ x in r'..u, Real.sin x ^ (n - m) * Real.cos x ^ m :=
        hδ_prop hu_dist
      have hftc_fm : sphereBallProfile n m u - sphereBallProfile n m r' =
          ((n : ℝ) + 1 - (m : ℝ)) / ((n : ℝ) + 1) * TauCeti.roundSphereVolume n *
            ∫ x in r'..u, Real.sin x ^ (n - m) * Real.cos x ^ m := by
        have hd : ∀ x ∈ uIcc r' u, HasDerivAt (sphereBallProfile n m)
            (((n : ℝ) + 1 - (m : ℝ)) / ((n : ℝ) + 1) * TauCeti.roundSphereVolume n *
              (Real.sin x ^ (n - m) * Real.cos x ^ m)) x := fun x hx ↦ by
          rw [uIcc_of_le hr'_lt_u.le] at hx
          exact (hasDerivAt_sphereBallProfile hn (by omega) (hr'_pos.trans_le hx.1)
            (hx.2.trans_lt hu_lt_pi)).congr_deriv (by ring)
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
      have ih_u : sphereBallProfile n m u < sphereBallProfile n m (Real.pi / 2) :=
        ih m (by omega) (by omega) (hr'_pos.trans hr'_lt_u).le hu_lt_pi
      have hr'_eq : sphereBallProfile n (m + 2) r' =
          ((n : ℝ) + 1)⁻¹ * (TauCeti.roundSphereVolume n *
            (Real.sin r' ^ (n - (m + 1)) * Real.cos r' ^ (m + 1))) +
          (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) * sphereBallProfile n m r' := by
        rw [sphereBallProfile_def, sphereQuermass_add_two,
          sphereCurvIntegral_geodesicBall hn hm1 _ hr'_pos hr'_lt_pi, ← sphereBallProfile_def]
      have hω : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
      have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnm_pos : (n : ℝ) + 1 - (m : ℝ) ≠ 0 := by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith
      have hscale :=
        mul_lt_mul_of_pos_left hu_gt (mul_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) hω)
      have hdiff_eq : ((n : ℝ) + 1)⁻¹ * TauCeti.roundSphereVolume n *
          (((m : ℝ) + 1) * ∫ x in r'..u, Real.sin x ^ (n - m) * Real.cos x ^ m) =
          (((m : ℝ) + 1) / ((n : ℝ) + 1 - (m : ℝ))) *
            (sphereBallProfile n m u - sphereBallProfile n m r') := by
        rw [hftc_fm]; field_simp [hnpos, hnm_pos]
      refine lt_trans hmono ?_
      rw [hr'_eq, hpi2_eq]
      nlinarith [mul_lt_mul_of_pos_left ih_u hc]

/-- Membership of `sphereMeanRadius n k K` in `[0, π / 2]`. -/
theorem sphereMeanRadius_mem_Icc {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (K : Set (SphereAmbient n))
    (h0 : 0 ≤ sphereQuermass n k K) :
    sphereMeanRadius n k K ∈ Icc (0 : ℝ) (Real.pi / 2) := by
  rw [sphereMeanRadius_def]
  have hne : {r ∈ Icc (0 : ℝ) (Real.pi / 2) |
      sphereBallProfile n k r ≤ sphereQuermass n k K}.Nonempty :=
    ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, by rwa [sphereBallProfile_zero hn hk]⟩
  refine ⟨le_csSup (bddAbove_Icc.mono (fun _ hr ↦ hr.1)) ?_, csSup_le hne fun _ hr ↦ hr.1.2⟩
  exact ⟨⟨le_rfl, Real.pi_div_two_pos.le⟩, by rwa [sphereBallProfile_zero hn hk]⟩

/-- Membership of `sphereMeanRadius n k K` in `(0, π / 2)` when `0 < W_k(K)` and `W_k(K)` is
dominated by `f_k(r)` for some `r ∈ [0, π / 2)`. -/
theorem sphereMeanRadius_mem_Ioo_of_exists {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : Set (SphereAmbient n)) (h0 : 0 < sphereQuermass n k K)
    (hlt : ∃ r ∈ Ico (0 : ℝ) (Real.pi / 2), sphereQuermass n k K ≤ sphereBallProfile n k r) :
    sphereMeanRadius n k K ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hmem := sphereMeanRadius_mem_Icc hn hk K h0.le
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro heq
    have hcont : ContinuousWithinAt (sphereBallProfile n k) (Ico 0 (Real.pi / 2)) 0 :=
      continuousOn_sphereBallProfile hn hk 0 ⟨le_rfl, Real.pi_div_two_pos⟩
    have hev := hcont.tendsto.eventually
      (gt_mem_nhds (by simpa [sphereBallProfile_zero hn hk] using h0))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
    let r := min (δ / 2) (Real.pi / 4)
    have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
    have hr_lt : r < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hr_dist : r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hr_in : r ∈ {s ∈ Icc (0 : ℝ) (Real.pi / 2) |
        sphereBallProfile n k s ≤ sphereQuermass n k K} :=
      ⟨⟨hr_pos.le, hr_lt.le⟩, (hδ_prop ⟨hr_dist, ⟨hr_pos.le, hr_lt⟩⟩).le⟩
    have hle : r ≤ sphereMeanRadius n k K := by
      rw [sphereMeanRadius_def]
      exact le_csSup (bddAbove_Icc.mono (fun _ hr ↦ hr.1)) hr_in
    linarith
  · obtain ⟨r₀, hr₀, hle_r₀⟩ := hlt
    have hle : sphereMeanRadius n k K ≤ r₀ := by
      rw [sphereMeanRadius_def]
      refine csSup_le ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩,
          by rw [sphereBallProfile_zero hn hk]; exact h0.le⟩ fun s hs ↦ ?_
      by_contra! hslt
      rcases eq_or_lt_of_le hs.1.2 with rfl | hslt_pi
      · have hpi := sphereBallProfile_lt_pi_div_two hn hk hr₀.1 hr₀.2
        linarith [hs.2]
      · exact absurd ((strictMonoOn_sphereBallProfile hn hk) hr₀ ⟨hs.1.1, hslt_pi⟩ hslt)
          (not_lt.mpr (hs.2.trans hle_r₀))
    intro heq
    linarith [hr₀.2]

/-- Inverse identity `f_k(ζ_k(K)) = W_k(K)` whenever `0 ≤ W_k(K) ≤ f_k(r)` for some
`r ∈ [0, π / 2)`. -/
theorem apply_sphereBallProfile_meanRadius_of_exists {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (K : Set (SphereAmbient n)) (h0 : 0 ≤ sphereQuermass n k K)
    (hlt : ∃ r ∈ Ico (0 : ℝ) (Real.pi / 2), sphereQuermass n k K ≤ sphereBallProfile n k r) :
    sphereBallProfile n k (sphereMeanRadius n k K) = sphereQuermass n k K := by
  obtain ⟨r₀, hr₀, hle_r₀⟩ := hlt
  have hmem := sphereMeanRadius_mem_Icc hn hk K h0
  have hle_r₀' : sphereMeanRadius n k K ≤ r₀ := by
    rw [sphereMeanRadius_def]
    refine csSup_le ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩,
        by rw [sphereBallProfile_zero hn hk]; exact h0⟩ fun s hs ↦ ?_
    by_contra! hslt
    rcases eq_or_lt_of_le hs.1.2 with rfl | hslt_pi
    · have hpi := sphereBallProfile_lt_pi_div_two hn hk hr₀.1 hr₀.2
      linarith [hs.2]
    · exact absurd ((strictMonoOn_sphereBallProfile hn hk) hr₀ ⟨hs.1.1, hslt_pi⟩ hslt)
        (not_lt.mpr (hs.2.trans hle_r₀))
  have hζ_lt : sphereMeanRadius n k K < Real.pi / 2 := hle_r₀'.trans_lt hr₀.2
  have hζ_mem : sphereMeanRadius n k K ∈ Ico (0 : ℝ) (Real.pi / 2) := ⟨hmem.1, hζ_lt⟩
  have hne : {s ∈ Icc (0 : ℝ) (Real.pi / 2) |
      sphereBallProfile n k s ≤ sphereQuermass n k K}.Nonempty :=
    ⟨0, ⟨le_rfl, Real.pi_div_two_pos.le⟩, by rwa [sphereBallProfile_zero hn hk]⟩
  have hle : sphereBallProfile n k (sphereMeanRadius n k K) ≤ sphereQuermass n k K := by
    by_contra! hgt
    have hcont : ContinuousWithinAt (sphereBallProfile n k) (Ico 0 (Real.pi / 2))
        (sphereMeanRadius n k K) :=
      continuousOn_sphereBallProfile hn hk _ hζ_mem
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
      (hcont.tendsto.eventually (lt_mem_nhds hgt))
    have hup : sphereMeanRadius n k K - δ / 2 < sphereMeanRadius n k K := by linarith
    obtain ⟨s, hs_in, hs_gt⟩ := exists_lt_of_lt_csSup hne hup
    have hs_lt_pi : s < Real.pi / 2 := hs_in.1.2.lt_of_ne fun hs_eq ↦ by
      rw [hs_eq] at hs_in
      have hpi := sphereBallProfile_lt_pi_div_two hn hk hr₀.1 hr₀.2
      linarith [hs_in.2]
    have hs_dist : s ∈ Metric.ball (sphereMeanRadius n k K) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      have hs_le : s ≤ sphereMeanRadius n k K := by
        rw [sphereMeanRadius_def]
        exact le_csSup (bddAbove_Icc.mono (fun _ hr ↦ hr.1)) hs_in
      rw [abs_of_nonneg (sub_nonneg.mpr hs_le)]; linarith
    have hs_gt' : sphereQuermass n k K < sphereBallProfile n k s :=
      hδ_prop ⟨hs_dist, ⟨hs_in.1.1, hs_lt_pi⟩⟩
    exact (not_lt.mpr hs_in.2) hs_gt'
  refine le_antisymm hle ?_
  by_contra! hlt'
  have hcont : ContinuousWithinAt (sphereBallProfile n k) (Ico 0 (Real.pi / 2))
      (sphereMeanRadius n k K) :=
    continuousOn_sphereBallProfile hn hk _ hζ_mem
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (hcont.tendsto.eventually (gt_mem_nhds hlt'))
  let s := min (sphereMeanRadius n k K + δ / 2) ((sphereMeanRadius n k K + Real.pi / 2) / 2)
  have hs_gt : sphereMeanRadius n k K < s := lt_min (by linarith) (by linarith)
  have hs_lt : s < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hs_dist : s ∈ Metric.ball (sphereMeanRadius n k K) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    have : s ≤ sphereMeanRadius n k K + δ / 2 := min_le_left _ _
    linarith
  have hs_in : s ∈ {t ∈ Icc (0 : ℝ) (Real.pi / 2) |
      sphereBallProfile n k t ≤ sphereQuermass n k K} :=
    ⟨⟨(hmem.1.trans hs_gt.le), hs_lt.le⟩,
      (hδ_prop ⟨hs_dist, ⟨hmem.1.trans hs_gt.le, hs_lt⟩⟩).le⟩
  have hs_le : s ≤ sphereMeanRadius n k K := by
    rw [sphereMeanRadius_def]
    exact le_csSup (bddAbove_Icc.mono (fun _ hr ↦ hr.1)) hs_in
  linarith

/-- Center-invariance of spherical quermassintegrals of geodesic balls (`0 ≤ r < π / 2`). -/
theorem sphereQuermass_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (z : SphereAmbient n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    sphereQuermass n k (sphereGeodesicBall z r) = sphereBallProfile n k r := by
  rw [sphereBallProfile_def]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases hr0.eq_or_lt with rfl | hpos
    · have h0z : μHE[n] (frontier (sphereGeodesicBall z 0)) = 0 := by
        rw [sphereGeodesicBall_def, Metric.closedBall_zero]
        exact measure_mono_null isClosed_singleton.frontier_subset
          (euclideanHausdorffMeasure_singleton_of_pos hn z)
      have hvz : μHE[n + 1] (sphereGeodesicBall z 0) = 0 := by
        rw [sphereGeodesicBall_def, Metric.closedBall_zero]
        exact euclideanHausdorffMeasure_singleton_of_pos (by omega) z
      have hz : sphereQuermass n k (sphereGeodesicBall z 0) = 0 := by
        rcases k with _ | _ | m
        · simp [sphereVol_def, hvz]
        · simp [sphereArea_def, h0z]
        · rw [sphereQuermass_add_two, sphereCurvIntegral_def,
            MeasureTheory.Measure.restrict_eq_zero.mpr h0z, MeasureTheory.integral_zero_measure,
            ih m (by omega) (by omega), ← sphereBallProfile_def,
            sphereBallProfile_zero hn (by omega), mul_zero, mul_zero, add_zero]
      rw [hz, ← sphereBallProfile_def, sphereBallProfile_zero hn hk]
    · rcases k with _ | _ | m
      · simp [sphereVol_geodesicBall hn _ hpos hr]
      · simp [sphereArea_geodesicBall hn _ hpos hr]
      · rw [sphereQuermass_add_two, sphereQuermass_add_two,
          sphereCurvIntegral_geodesicBall hn (by omega) z hpos hr,
          sphereCurvIntegral_geodesicBall hn (by omega) SphereSpace.northPole hpos hr,
          ih m (by omega) (by omega)]

/-- Exact spherical mean radius of `sphereGeodesicBall z r` for `0 ≤ r < π / 2` (`1 ≤ n`,
`k ≤ n`). -/
theorem sphereMeanRadius_geodesicBall {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (z : SphereAmbient n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi / 2) :
    sphereMeanRadius n k (sphereGeodesicBall z r) = r := by
  have hq := sphereQuermass_geodesicBall hn hk z hr0 hr
  rw [sphereMeanRadius_def, hq]
  refine le_antisymm (csSup_le ⟨r, ⟨hr0, hr.le⟩, le_rfl⟩ fun s hs ↦ ?_)
    (le_csSup (bddAbove_Icc.mono (fun _ hr ↦ hr.1)) ⟨⟨hr0, hr.le⟩, le_rfl⟩)
  by_contra! hgt
  rcases eq_or_lt_of_le hs.1.2 with rfl | hslt_pi
  · have hpi := sphereBallProfile_lt_pi_div_two hn hk hr0 hr
    linarith [hs.2]
  · exact absurd ((strictMonoOn_sphereBallProfile hn hk) ⟨hr0, hr⟩ ⟨hs.1.1, hslt_pi⟩ hgt)
      (not_lt.mpr hs.2)

/-! ### 3. Spherical Polar Duality of Geodesic Balls -/

private lemma mem_sphereGeodesicBall_iff {n : ℕ} {z x : SphereAmbient n} {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    x ∈ sphereGeodesicBall z r ↔
      Real.cos r ≤ ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
  rw [sphereGeodesicBall_def, mem_closedBall, ← SphereSpace.cos_sqrt_mul_dist one_pos x z,
    Real.sqrt_one, one_mul, Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
      ⟨dist_nonneg, by simpa using SphereSpace.dist_le_pi_div_sqrt one_pos x z⟩]

private lemma norm_sq_eq_one_iff_norm_eq_one {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 :=
  ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by
    rcases sq_eq_one_iff.mp h with h1 | h1
    · exact h1
    · linarith [norm_nonneg v]⟩

/-- Polar dual of a spherical geodesic ball of radius `0 < r < π / 2`:
`sphereDual (sphereGeodesicBall z r) = sphereGeodesicBall (-z) (π / 2 - r)`. -/
theorem sphereDual_geodesicBall {n : ℕ} (z : SphereAmbient n) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r < Real.pi / 2) :
    sphereDual (sphereGeodesicBall z r) = sphereGeodesicBall (-z) (Real.pi / 2 - r) := by
  have hrpi : r ≤ Real.pi := by linarith [Real.pi_pos]
  have hs0 : 0 ≤ Real.pi / 2 - r := by linarith
  have hspi : Real.pi / 2 - r ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)
  have hcos_pos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr2⟩
  ext y
  rw [mem_sphereDual_iff, mem_sphereGeodesicBall_iff hs0 hspi, Real.cos_pi_div_two_sub,
    SphereSpace.coe_val_neg, inner_neg_right]
  constructor
  · intro hy
    let b : ℝ := ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
      (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫
    let w : EuclideanSpace ℝ (Fin (n + 2)) :=
      (y.val : EuclideanSpace ℝ (Fin (n + 2))) - b • (z.val : EuclideanSpace ℝ (Fin (n + 2)))
    have hwz : ⟪w, (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 := by
      simp [w, b, inner_sub_left, real_inner_smul_left, z.norm_val]
    have hwsq : ‖w‖ ^ 2 = 1 - b ^ 2 := by
      have h1 : (y.val : EuclideanSpace ℝ (Fin (n + 2))) =
          b • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + w := by simp [w]
      have h2 := congrArg (fun v ↦ ‖v‖ ^ 2) h1
      rw [y.norm_val, one_pow, norm_add_sq_real, real_inner_smul_left, real_inner_comm, hwz,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, z.norm_val, mul_one,
        sq_abs] at h2
      linarith
    by_cases hw0 : w = 0
    · have hb1 : b ^ 2 = 1 := by rw [hw0, norm_zero, zero_pow two_ne_zero] at hwsq; linarith
      rcases sq_eq_one_iff.mp hb1 with hb | hb
      · exfalso
        have hzz := hy z ((mem_sphereGeodesicBall_iff hr0.le hrpi).mpr
          (by rw [real_inner_self_eq_norm_sq, z.norm_val, one_pow]; exact Real.cos_le_one r))
        rw [real_inner_comm] at hzz
        change b ≤ 0 at hzz
        linarith
      · change Real.sin r ≤ -b
        rw [hb]; linarith [Real.sin_le_one r]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin (n + 2)) := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      have huz : ⟪u, (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 := by
        simp [u, real_inner_smul_left, hwz]
      let xv : EuclideanSpace ℝ (Fin (n + 2)) :=
        Real.cos r • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + Real.sin r • u
      have hxv : ‖xv‖ = 1 := by
        rw [norm_sq_eq_one_iff_norm_eq_one, norm_add_sq_real, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm u, huz, mul_zero, mul_zero, mul_zero, add_zero,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, z.norm_val, hu, mul_one,
          mul_one, sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq r
      let x : SphereAmbient n := ⟨⟨xv, mem_sphere_zero_iff_norm.mpr hxv⟩⟩
      have hx_mem : x ∈ sphereGeodesicBall z r := by
        rw [mem_sphereGeodesicBall_iff hr0.le hrpi]
        change ⟪xv, (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≥ Real.cos r
        simp [xv, inner_add_left, real_inner_smul_left, z.norm_val, huz]
      have hxy := hy x hx_mem
      have hwu : ⟪w, u⟫ = ‖w‖ := by
        dsimp only [u]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div,
          div_eq_iff hwn.ne', sq]
      have hyu : ⟪u, (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = ‖w‖ := by
        have hy_dec : (y.val : EuclideanSpace ℝ (Fin (n + 2))) =
            b • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + w := by simp [w]
        rw [hy_dec, inner_add_right, real_inner_smul_right, huz, mul_zero, zero_add,
          real_inner_comm, hwu]
      have hineq : Real.cos r * b + Real.sin r * ‖w‖ ≤ 0 := by
        change ⟪xv, (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≤ 0 at hxy
        rw [show xv = Real.cos r • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + Real.sin r • u
          from rfl, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (y.val : EuclideanSpace ℝ (Fin (n + 2)))
            (z.val : EuclideanSpace ℝ (Fin (n + 2)))] at hxy
        change Real.cos r * b +
          Real.sin r * ⟪u, (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ ≤ 0
          at hxy
        rwa [hyu] at hxy
      have hb_nonpos : b ≤ 0 := by nlinarith [mul_nonneg hsin_pos.le hwn.le]
      have hsq : Real.sin r ^ 2 * ‖w‖ ^ 2 ≤ (-b) ^ 2 * Real.cos r ^ 2 := by
        have h1 : Real.sin r * ‖w‖ ≤ (-b) * Real.cos r := by linarith
        nlinarith [mul_nonneg hsin_pos.le hwn.le, mul_nonneg (neg_nonneg.mpr hb_nonpos) hcos_pos.le]
      rw [hwsq] at hsq
      have hsin_le_b : Real.sin r ^ 2 ≤ b ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq r]
      have hb_le : b ≤ -Real.sin r := by
        by_contra hlt
        push Not at hlt
        have : b ^ 2 < Real.sin r ^ 2 := by nlinarith [hb_nonpos, hsin_pos]
        linarith
      change Real.sin r ≤ -b
      linarith
  · intro hy x hx
    rw [mem_sphereGeodesicBall_iff hr0.le hrpi] at hx
    let a : ℝ := ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫
    let b : ℝ := ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
      (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫
    let u : EuclideanSpace ℝ (Fin (n + 2)) :=
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) - a • (z.val : EuclideanSpace ℝ (Fin (n + 2)))
    let w : EuclideanSpace ℝ (Fin (n + 2)) :=
      (y.val : EuclideanSpace ℝ (Fin (n + 2))) - b • (z.val : EuclideanSpace ℝ (Fin (n + 2)))
    have huz : ⟪u, (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 := by
      simp [u, a, inner_sub_left, real_inner_smul_left, z.norm_val]
    have hwz : ⟪w, (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = 0 := by
      simp [w, b, inner_sub_left, real_inner_smul_left, z.norm_val]
    have husq : ‖u‖ ^ 2 = 1 - a ^ 2 := by
      have h1 : (x.val : EuclideanSpace ℝ (Fin (n + 2))) =
          a • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + u := by simp [u]
      have h2 := congrArg (fun v ↦ ‖v‖ ^ 2) h1
      rw [x.norm_val, one_pow, norm_add_sq_real, real_inner_smul_left, real_inner_comm, huz,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, z.norm_val, mul_one,
        sq_abs] at h2
      linarith
    have hwsq : ‖w‖ ^ 2 = 1 - b ^ 2 := by
      have h1 : (y.val : EuclideanSpace ℝ (Fin (n + 2))) =
          b • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + w := by simp [w]
      have h2 := congrArg (fun v ↦ ‖v‖ ^ 2) h1
      rw [y.norm_val, one_pow, norm_add_sq_real, real_inner_smul_left, real_inner_comm, hwz,
        mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, z.norm_val, mul_one,
        sq_abs] at h2
      linarith
    have ha : Real.cos r ≤ a := hx
    have hb : b ≤ -Real.sin r := by linarith
    have hu_le : ‖u‖ ≤ Real.sin r := by
      have h1 : ‖u‖ ^ 2 ≤ Real.sin r ^ 2 := by
        rw [husq]; nlinarith [Real.sin_sq_add_cos_sq r, ha, hcos_pos]
      nlinarith [norm_nonneg u, hsin_pos]
    have hw_le : ‖w‖ ≤ Real.cos r := by
      have h1 : ‖w‖ ^ 2 ≤ Real.cos r ^ 2 := by
        rw [hwsq]; nlinarith [Real.sin_sq_add_cos_sq r, hb, hsin_pos]
      nlinarith [norm_nonneg w, hcos_pos]
    have hcs : ⟪u, w⟫ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
    have hxy_eq : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        (y.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ = a * b + ⟪u, w⟫ := by
      have h1 : (x.val : EuclideanSpace ℝ (Fin (n + 2))) =
          a • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + u := by simp [u]
      have h2 : (y.val : EuclideanSpace ℝ (Fin (n + 2))) =
          b • (z.val : EuclideanSpace ℝ (Fin (n + 2))) + w := by simp [w]
      rw [h1, h2, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, z.norm_val, one_pow, mul_one, real_inner_comm w, hwz,
        mul_zero, add_zero, huz, mul_zero, zero_add]
    rw [hxy_eq]
    have hprod1 : a * b ≤ Real.cos r * (-Real.sin r) := by nlinarith [hcos_pos, hsin_pos]
    have hprod2 : ‖u‖ * ‖w‖ ≤ Real.sin r * Real.cos r :=
      mul_le_mul hu_le hw_le (norm_nonneg w) hsin_pos.le
    linarith

end SpaceForm
