/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.PolarAction
public import PaperLib.Geometry.Riemannian.ProjectiveRoundMetric

import PaperLib.Geometry.Riemannian.GroveShiohama
import PaperLib.Geometry.Riemannian.GroveShiohamaFlow.Gluing
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume

/-!
# Grove–Shiohama Diameter Sphere Recognition, Half-Sphere Volume Criterion, and `RPⁿ` Sharpness

Pure-formalization under standard Lean axioms of the unconditional Grove–Shiohama diameter sphere
recognition theorem
(combining the Toponogov angle lemma from `GroveShiohama` with the distance flow gluing to
`TwistedSphere` and `Sⁿ` from `GroveShiohamaFlow.Gluing`), the sharp half-sphere Bishop–Gromov
volume-to-strict-diameter and volume-to-sphere recognition theorem, unconditional round-sphere
witnesses, and the sharpness geometry of `RPⁿ` on top of `ProjectiveRoundMetric`
(`Vol = V_1(π) / 2`, minimal totally geodesic `RP^{n-1} ↪ RPⁿ`, and concrete `n = 3` sharpness
witness).

## Main declarations

* `TauCeti.Manifold.nonempty_homeomorph_sphere_of_sectionalCurvature_ge_one_of_half_pi_lt_dist`:
  unconditional (under standard Lean axioms) Grove–Shiohama diameter sphere recognition theorem (`M
  ≃ₜ Sⁿ`).
* `TauCeti.Manifold.continuous_modelBallVolume`, `unitSphereVolume_eq_roundSphereVolume`,
  `modelBallVolume_pi_eq_roundSphereVolume`, `modelBallVolume_half_pi_eq_half_modelBallVolume_pi`,
  `exists_half_pi_lt_dist_of_half_modelBallVolume_lt_riemannianVolume`,
  `nonempty_homeomorph_sphere_of_half_modelBallVolume_lt_riemannianVolume`: half-sphere volume
  theorem and unconditional sphere recognition.
* `TauCeti.Manifold.nonempty_homeomorph_sphere_ofRiemannianMetric_sphere`,
  `exists_half_pi_lt_dist_ofRiemannianMetric_sphere`,
  `half_modelBallVolume_lt_riemannianVolume_sphere`: unconditional `Sⁿ` witnesses.
* `TauCeti.RealProjectiveSpace.riemannianTotalVolume_roundMetric_eq_half_modelBallVolume`,
  `riemannianVolume_roundMetric_univ_real_eq_half_modelBallVolume`: model-ball volume bridge.
* `TauCeti.RealProjectiveSpace.equatorHyperplane`, `_def`, `mem_equatorHyperplane_iff`,
  `equatorLinearIsometry`, `sphereEquatorIncl`, `equatorIncl`,
  `range_equatorIncl_eq_equatorHyperplane`, `isIsometricEmbedding_equatorIncl`,
  `isTotallyGeodesicImmersion_equatorIncl`,
  `isClosedConnectedMinimalSubmanifold_equatorHyperplane`, `three_sharpness_witness`:
  minimal totally geodesic `RP^{n-1} ↪ RPⁿ` and `n = 3` Grove–Shiohama sharpness witness.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold Real RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Unconditional Grove–Shiohama Diameter Sphere Theorem (under standard Lean axioms) -/

section GroveShiohamaTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Unconditional Grove–Shiohama diameter sphere theorem (under standard Lean axioms)**: every
complete
boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with sectional curvature `K ≥ 1` everywhere
and strict diameter `∃ p q : M, π / 2 < dist p q` is homeomorphic to the unit `n`-sphere `Sⁿ`. -/
theorem nonempty_homeomorph_sphere_of_sectionalCurvature_ge_one_of_half_pi_lt_dist
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hdiam : ∃ p q : M, Real.pi / 2 < dist p q) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) := by
  have : CompactSpace M :=
    (compactSpace_of_completeSpace_of_sectionalCurvature_ge hdim one_pos hK).1
  obtain ⟨p, q, hpq, hangle⟩ :=
    exists_dist_gt_and_forall_inner_curveVelocity_neg_of_sectionalCurvature_ge_one hdim hK hdiam
  exact nonempty_homeomorph_sphere_of_forall_inner_curveVelocity_neg hpq hangle

end GroveShiohamaTheorem

/-! ### 2. Half-Sphere Bishop–Gromov Volume-to-Strict-Diameter Theorem (in Lean with standard
axioms) -/

section HalfSphereVolume

/-- The model ball volume `R ↦ modelBallVolume n K R` is continuous on `ℝ`. -/
theorem continuous_modelBallVolume (n : ℕ) (K : ℝ) :
    Continuous (fun R ↦ modelBallVolume n K R) := by
  refine continuous_const.mul <| (intervalIntegral.continuous_primitive (fun a b ↦
    ((continuous_modelSine K).pow (n - 1)).intervalIntegrable a b) 0).comp ?_
  by_cases hK : 0 < K
  · rw [show modelBallRadius K = fun R ↦ min (max 0 R) (Real.pi / Real.sqrt K) from
      funext fun R ↦ by rw [modelBallRadius_def, ite_eq_left hK]]
    exact (continuous_const.max continuous_id).min continuous_const
  · rw [show modelBallRadius K = fun R ↦ max 0 R from
      funext fun R ↦ by rw [modelBallRadius_def, ite_eq_right hK]]
    exact continuous_const.max continuous_id

/-- Right-continuity of `R ↦ modelBallVolume n 1 R` at `π / 2`. -/
theorem tendsto_modelBallVolume_nhdsGT_half_pi (n : ℕ) :
    Tendsto (fun R ↦ modelBallVolume n 1 R) (𝓝[>] (Real.pi / 2))
      (𝓝 (modelBallVolume n 1 (Real.pi / 2))) :=
  ((continuous_modelBallVolume n 1).continuousAt).tendsto.mono_left nhdsWithin_le_nhds

/-- For `1 ≤ n`, the Euclidean unit sphere volume `unitSphereVolume n` equals
`TauCeti.roundSphereVolume (n - 1)`. -/
theorem unitSphereVolume_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    unitSphereVolume n = TauCeti.roundSphereVolume (n - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hzero := modelBallVolume_zero_curvature hn zero_le_one
  rw [modelBallVolume_def, modelBallRadius_of_nonpos le_rfl zero_le_one] at hzero
  simp_rw [modelSine_zero_left] at hzero
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  rw [integral_pow, zero_pow (by omega), sub_zero, one_pow, hn1, one_div,
    mul_inv_eq_iff_eq_mul₀ (by positivity)] at hzero
  have h1 := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere_real_apply_univ
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace_fin, Measure.real] at h1
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, hn1]; linarith

/-- For `1 ≤ n`, `modelBallVolume n 1 π` equals `TauCeti.roundSphereVolume n`. -/
theorem modelBallVolume_pi_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    modelBallVolume n 1 Real.pi = TauCeti.roundSphereVolume n := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let z₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr
    ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0)⟩
  have hpol := TauCeti.integral_comp_sphereDist_riemannianVolume (E := E) hn z₀ (fun _ ↦ (1 : ℝ))
  have hlhs : ∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ)
      ∂riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1) = TauCeti.roundSphereVolume n := by
    rw [integral_const, smul_eq_mul, mul_one, ← TauCeti.riemannianTotalVolume_def,
      TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume]
  rw [modelBallVolume_def, modelBallRadius_of_pos zero_lt_one Real.pi_pos.le, Real.sqrt_one,
    div_one, min_self, show (fun r ↦ (modelSine 1 r) ^ (n - 1)) = fun r ↦ Real.sin r ^ (n - 1)
      from funext fun r ↦ by simp [modelSine_of_pos zero_lt_one],
    unitSphereVolume_eq_roundSphereVolume hn]
  simp only [smul_eq_mul, mul_one] at hpol
  rw [hlhs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    at hpol
  exact hpol.symm

/-- For every `n : ℕ`, `modelBallVolume n 1 (π / 2) = (1 / 2) * modelBallVolume n 1 π`. -/
theorem modelBallVolume_half_pi_eq_half_modelBallVolume_pi (n : ℕ) :
    modelBallVolume n 1 (Real.pi / 2) = (1 / 2 : ℝ) * modelBallVolume n 1 Real.pi := by
  let f : ℝ → ℝ := fun r ↦ Real.sin r ^ (n - 1)
  have hf : Continuous f := Real.continuous_sin.pow (n - 1)
  have hsplit : (∫ r in (0 : ℝ)..Real.pi, f r) =
      (∫ r in (0 : ℝ)..(Real.pi / 2), f r) + (∫ r in (Real.pi / 2)..Real.pi, f r) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (Real.pi / 2)) (hf.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hsymm : (∫ r in (Real.pi / 2)..Real.pi, f r) = ∫ r in (0 : ℝ)..(Real.pi / 2), f r := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left f Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    rw [← hcomp]; simp [f, Real.sin_pi_sub]
  rw [modelBallVolume_def, modelBallVolume_def, modelBallRadius_of_pos zero_lt_one (by positivity),
    Real.sqrt_one, div_one, min_eq_left (by linarith [Real.pi_pos]),
    modelBallRadius_of_pos zero_lt_one Real.pi_pos.le, Real.sqrt_one, div_one, min_self,
    show (fun r ↦ (modelSine 1 r) ^ (n - 1)) = f from
      funext fun r ↦ by simp [f, modelSine_of_pos zero_lt_one]]
  change unitSphereVolume n * (∫ r in (0 : ℝ)..(Real.pi / 2), f r) =
    (1 / 2 : ℝ) * (unitSphereVolume n * (∫ r in (0 : ℝ)..Real.pi, f r))
  rw [hsplit, hsymm]; ring

section VolumeToDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Under standard Lean axioms, half-sphere Bishop–Gromov volume-to-strict-diameter theorem**:
on a complete
connected boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with `Ric ≥ (n - 1) g`, if
`(1 / 2) * V_1(π) < Vol(M)`, then `∃ p q : M, π / 2 < dist p q`. -/
theorem exists_half_pi_lt_dist_of_half_modelBallVolume_lt_riemannianVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hvol : (1 / 2 : ℝ) * modelBallVolume (Module.finrank ℝ E) 1 Real.pi <
      (TauCeti.riemannianVolume I M).real Set.univ) :
    ∃ p q : M, Real.pi / 2 < dist p q := by
  have : CompactSpace M := compactSpace_of_completeSpace_of_ricciTensor_ge hdim one_pos
    (fun x w ↦ by simpa only [mul_one] using hRic x w)
  by_contra hdiam; push Not at hdiam
  obtain ⟨p⟩ := (inferInstance : ConnectedSpace M).toNonempty
  have hle_half : (TauCeti.riemannianVolume I M).real Set.univ ≤
      modelBallVolume (Module.finrank ℝ E) 1 (Real.pi / 2) := by
    refine ge_of_tendsto (tendsto_modelBallVolume_nhdsGT_half_pi (Module.finrank ℝ E))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun R hR ↦ ?_))
    rw [show Set.univ = Metric.ball p R from Set.ext fun q ↦ by
      simpa [dist_comm] using (hdiam p q).trans_lt hR]
    exact riemannianVolume_ball_le_modelBallVolume hdim (K := 1)
      (fun x w ↦ by simpa only [mul_one] using hRic x w) p (by linarith [Real.pi_pos, hR.out])
  rw [modelBallVolume_half_pi_eq_half_modelBallVolume_pi] at hle_half; linarith

/-- **Under standard Lean axioms, volume-to-sphere unconditional recognition theorem**: on a
complete connected
boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with `K ≥ 1` and
`(1 / 2) * V_1(π) < Vol(M)`, `M` is homeomorphic to `Sⁿ`. -/
theorem nonempty_homeomorph_sphere_of_half_modelBallVolume_lt_riemannianVolume
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      1 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v)
    (hvol : (1 / 2 : ℝ) * modelBallVolume (Module.finrank ℝ E) 1 Real.pi <
      (TauCeti.riemannianVolume I M).real Set.univ) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1) :=
  nonempty_homeomorph_sphere_of_sectionalCurvature_ge_one_of_half_pi_lt_dist hdim hK
    (exists_half_pi_lt_dist_of_half_modelBallVolume_lt_riemannianVolume hdim (fun x w ↦ by
      simpa only [mul_one] using (leviCivitaConnection I M).le_ricciTensor_of_le_sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) (hK x) w) hvol)

end VolumeToDiameter

end HalfSphereVolume

/-! ### 3. Unconditional standard Lean axioms Round Sphere Witnesses -/

section SphereWitnesses

/-- Active strict-diameter and constant-curvature witness on `Sⁿ` (`2 ≤ n`) with its intrinsic
Riemannian metric `MetricSpace.ofRiemannianMetric`. -/
theorem exists_half_pi_lt_dist_ofRiemannianMetric_sphere {n : ℕ} (hn : 2 ≤ n) :
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
    let ms : MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      @CompleteSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ms.toUniformSpace ∧
      @IsRiemannianManifold (EuclideanSpace ℝ (Fin n)) _ _ (EuclideanSpace ℝ (Fin n)) _
        (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) _
        ms.toPseudoEMetricSpace _ _ ∧
      (∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
          (u v : TangentSpace (𝓡 n) x), LinearIndependent ℝ ![u, v] →
        1 ≤ (leviCivitaConnection (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 n)) x u v) ∧
      (∃ p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Real.pi / 2 < @dist _ ms.toDist p q) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  refine ⟨inferInstance, inferInstance,
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ),
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 n) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl),
    fun x u v huv ↦ by rw [((TauCeti.hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).hasSectionalCurvatureAt
      x).sectionalCurvature_eq u v huv], ?_⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  refine ⟨p, -p, ?_⟩
  have hriem := @edist_dist _ ms.toPseudoMetricSpace p (-p)
  change Manifold.riemannianEDist (𝓡 n) p (-p) = _ at hriem
  rw [TauCeti.riemannianEDist_neg_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
    (by omega) p] at hriem
  have hfin := congrArg ENNReal.toReal hriem
  rw [ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal (@dist_nonneg _ ms.toPseudoMetricSpace p (-p))] at hfin
  change Real.pi / 2 < @dist _ ms.toDist p (-p); rw [← hfin]; linarith [Real.pi_pos]

/-- Unconditional witness under standard Lean axioms on `Sⁿ` (`2 ≤ n`) equipped with its intrinsic
Riemannian
metric `MetricSpace.ofRiemannianMetric`: applying the unconditional Grove–Shiohama theorem yields
`Sⁿ ≃ₜ Sⁿ`. -/
theorem nonempty_homeomorph_sphere_ofRiemannianMetric_sphere {n : ℕ} (hn : 2 ≤ n) :
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
    Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1))) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
  let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 n)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  obtain ⟨_, _, _, hriem, hK, hdiam⟩ := exists_half_pi_lt_dist_ofRiemannianMetric_sphere hn
  exact @nonempty_homeomorph_sphere_of_sectionalCurvature_ge_one_of_half_pi_lt_dist
    (EuclideanSpace ℝ (Fin n)) _ _ _ (EuclideanSpace ℝ (Fin n)) _ (𝓡 n) _
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ms _ _ _ _ hriem _
    (by rw [finrank_euclideanSpace_fin]; exact hn) hK hdiam

/-- On `Sⁿ` (`1 ≤ n`), the Riemannian volume equals `modelBallVolume n 1 π`, strictly exceeding
`(1 / 2) * modelBallVolume n 1 π`. -/
theorem half_modelBallVolume_lt_riemannianVolume_sphere {n : ℕ} (hn : 1 ≤ n) :
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    (TauCeti.riemannianVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real Set.univ =
        modelBallVolume n 1 Real.pi ∧
      (1 / 2 : ℝ) * modelBallVolume n 1 Real.pi <
        (TauCeti.riemannianVolume (𝓡 n)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real Set.univ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hvol : (TauCeti.riemannianVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).real Set.univ =
      modelBallVolume n 1 Real.pi := by
    rw [← TauCeti.riemannianTotalVolume_def,
      TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume,
      modelBallVolume_pi_eq_roundSphereVolume hn]
  exact ⟨hvol, hvol ▸ by linarith [modelBallVolume_pos (K := 1) (R := Real.pi) hn Real.pi_pos]⟩

end SphereWitnesses

end TauCeti.Manifold

/-! ### 4. Constant-Curvature-1 `RPⁿ` Geometry and Sharpness Counterexample (`diam = π / 2`) -/

namespace TauCeti.RealProjectiveSpace

open TauCeti.Manifold

section VolumeBridge

/-- For `1 ≤ n`, the total Riemannian volume of `RPⁿ` with `roundMetric n` equals
`(1 / 2) * modelBallVolume n 1 π`. -/
theorem riemannianTotalVolume_roundMetric_eq_half_modelBallVolume {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.riemannianTotalVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n)) =
      (1 / 2 : ℝ) * TauCeti.Manifold.modelBallVolume n 1 Real.pi := by
  rw [riemannianTotalVolume_roundMetric hn, modelBallVolume_pi_eq_roundSphereVolume hn]

/-- Real-valued mass formulation of `riemannianTotalVolume_roundMetric_eq_half_modelBallVolume`. -/
theorem riemannianVolume_roundMetric_univ_real_eq_half_modelBallVolume {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.riemannianVolume (𝓡 n) (TauCeti.WithMetric (roundMetric n))).real Set.univ =
      (1 / 2 : ℝ) * TauCeti.Manifold.modelBallVolume n 1 Real.pi := by
  rw [riemannianVolume_roundMetric_univ_real hn, modelBallVolume_pi_eq_roundSphereVolume hn]

end VolumeBridge

section MinimalTotallyGeodesicHypersurface

private lemma inner_single_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪v, EuclideanSpace.single 0 1⟫ = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- The equatorial hypersurface `{[x] | x 0 = 0}` inside `TauCeti.WithMetric (roundMetric n)`. -/
def equatorHyperplane (n : ℕ) : Set (TauCeti.WithMetric (roundMetric n)) :=
  {y | ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    (p : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 ∧ projWithMetric n p = y}

/-- Definitional unfolding of `equatorHyperplane`. -/
theorem equatorHyperplane_def (n : ℕ) :
    equatorHyperplane n =
      {y | ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (p : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 ∧ projWithMetric n p = y} := rfl

/-- Membership characterization for `equatorHyperplane`. -/
@[simp]
theorem mem_equatorHyperplane_iff (n : ℕ) (y : TauCeti.WithMetric (roundMetric n)) :
    y ∈ equatorHyperplane n ↔
      ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        (p : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 ∧ projWithMetric n p = y := Iff.rfl

/-- Linear isometric embedding `ℝⁿ ↪ ℝⁿ⁺¹` (`2 ≤ n`) prepending a zero `0`-th coordinate. -/
def equatorLinearIsometry (n : ℕ) (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin ((n - 1) + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toLinearMap :=
    { toFun := fun v ↦ (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm
        (Fin.cons 0 fun j : Fin n ↦ v (Fin.cast (by omega) j))
      map_add' := fun u v ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c v ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
  norm_map' := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_apply, PiLp.toLp_apply,
      Fin.cons_zero, Fin.cons_succ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    exact Fintype.sum_equiv (finCongr (by omega : n = (n - 1) + 1))
      (fun j ↦ (v (Fin.cast (by omega) j)) ^ 2) (fun i ↦ (v i) ^ 2) fun j ↦ by simp

/-- Equatorial unit-sphere inclusion `S^{n-1} ↪ Sⁿ` (`2 ≤ n`). -/
def sphereEquatorIncl (n : ℕ) (hn : 2 ≤ n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n - 1) + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun p ↦ ⟨equatorLinearIsometry n hn (p : EuclideanSpace ℝ (Fin ((n - 1) + 1))), by
    rw [mem_sphere_zero_iff_norm, (equatorLinearIsometry n hn).norm_map,
      mem_sphere_zero_iff_norm.mp p.2]⟩

/-- The equatorial isometric inclusion `RP^{n-1} ↪ RPⁿ` (`2 ≤ n`), descending from the
equatorial sphere inclusion `S^{n-1} ↪ Sⁿ`. -/
def equatorIncl (n : ℕ) (hn : 2 ≤ n) :
    TauCeti.WithMetric (roundMetric (n - 1)) → TauCeti.WithMetric (roundMetric n) :=
  fun y ↦ projWithMetric n (sphereEquatorIncl n hn (surjInv (surjective_projWithMetric (n - 1)) y))

private lemma tangentSpaceCast_comp {n : ℕ} (a b c : TauCeti.WithMetric (roundMetric n))
    (v : TangentSpace (𝓡 n) a) :
    tangentSpaceCast (𝓡 n) b c (tangentSpaceCast (𝓡 n) a b v) =
      tangentSpaceCast (𝓡 n) a c v := rfl

private lemma inner_tangentSpaceCast {n : ℕ} {a b : TauCeti.WithMetric (roundMetric n)}
    (hab : a = b) (u v : TangentSpace (𝓡 n) a) :
    inner ℝ (tangentSpaceCast (𝓡 n) a b u) (tangentSpaceCast (𝓡 n) a b v) =
      inner ℝ u v := by subst hab; rfl

private theorem projDescent_contMDiff {n m : ℕ}
    {fRP : TauCeti.WithMetric (roundMetric n) → TauCeti.WithMetric (roundMetric m)}
    {fS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hfS : ContMDiff (𝓡 n) (𝓡 m) ∞ fS)
    (hcomm : ∀ p, fRP (projWithMetric n p) = projWithMetric m (fS p)) :
    ContMDiff (𝓡 n) (𝓡 m) ∞ fRP := by
  intro y₀; obtain ⟨p₀, rfl⟩ := surjective_projWithMetric n y₀
  let loc := isLocalDiffeomorph_projWithMetric n p₀
  have hev : fRP =ᶠ[𝓝 (projWithMetric n p₀)] projWithMetric m ∘ fS ∘ loc.localInverse := by
    filter_upwards [loc.localInverse.open_source.mem_nhds loc.localInverse_mem_source] with y hy
    rw [Function.comp_apply, Function.comp_apply, ← hcomm (loc.localInverse y),
      loc.localInverse_right_inv hy]
  exact (((isLocalRiemannianIsometry_projWithMetric m).contMDiff.comp hfS).contMDiffAt.comp
    (projWithMetric n p₀) (loc.contMDiffAt_localInverse.of_le le_top)).congr_of_eventuallyEq hev

private theorem projDescent_mfderiv_comp_apply {n m : ℕ}
    {fRP : TauCeti.WithMetric (roundMetric n) → TauCeti.WithMetric (roundMetric m)}
    {fS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hfRP : ContMDiff (𝓡 n) (𝓡 m) ∞ fRP) (hfS : ContMDiff (𝓡 n) (𝓡 m) ∞ fS)
    (hcomm : ∀ p, fRP (projWithMetric n p) = projWithMetric m (fS p))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 n) p) :
    tangentSpaceCast (𝓡 m) (fRP (projWithMetric n p)) (projWithMetric m (fS p))
        (mfderiv (𝓡 n) (𝓡 m) fRP (projWithMetric n p)
          (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) p u)) =
      mfderiv (𝓡 m) (𝓡 m) (projWithMetric m) (fS p) (mfderiv (𝓡 n) (𝓡 m) fS p u) := by
  have h1 := DFunLike.congr_fun (mfderiv_comp p (hfRP.mdifferentiableAt (by simp))
    ((isLocalRiemannianIsometry_projWithMetric n).mdifferentiableAt p)) u
  have h2 := DFunLike.congr_fun (mfderiv_comp p
    ((isLocalRiemannianIsometry_projWithMetric m).mdifferentiableAt (fS p))
    (hfS.mdifferentiableAt (by simp))) u
  have h3 : ∀ (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        TauCeti.WithMetric (roundMetric m)), fRP ∘ projWithMetric n = g →
      tangentSpaceCast (𝓡 m) ((fRP ∘ projWithMetric n) p) (g p)
        (mfderiv (𝓡 n) (𝓡 m) (fRP ∘ projWithMetric n) p u) =
        mfderiv (𝓡 n) (𝓡 m) g p u := by rintro g rfl; rfl
  change tangentSpaceCast (𝓡 m) _ _ (((mfderiv (𝓡 n) (𝓡 m) fRP (projWithMetric n p)).comp
    (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) p)) u) =
    ((mfderiv (𝓡 m) (𝓡 m) (projWithMetric m) (fS p)).comp (mfderiv (𝓡 n) (𝓡 m) fS p)) u
  rw [← h1, ← h2]; exact h3 (projWithMetric m ∘ fS) (funext hcomm)

private theorem equatorIncl_projWithMetric (n : ℕ) (hn : 2 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n - 1) + 1))) 1) :
    equatorIncl n hn (projWithMetric (n - 1) p) = projWithMetric n (sphereEquatorIncl n hn p) := by
  dsimp only [equatorIncl]
  rcases (projWithMetric_eq_projWithMetric_iff (n - 1) _ p).1
      (surjInv_eq (surjective_projWithMetric (n - 1)) (projWithMetric (n - 1) p)) with h | h
  · rw [h]
  · rw [h, show sphereEquatorIncl n hn (-p) = -sphereEquatorIncl n hn p from
      Subtype.ext (by simp [sphereEquatorIncl]), projWithMetric_neg]

/-- The range of `equatorIncl n hn` equals the equatorial hypersurface `equatorHyperplane n`. -/
theorem range_equatorIncl_eq_equatorHyperplane (n : ℕ) (hn : 2 ≤ n) :
    Set.range (equatorIncl n hn) = equatorHyperplane n := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩; obtain ⟨p, rfl⟩ := surjective_projWithMetric (n - 1) z
    exact ⟨sphereEquatorIncl n hn p, by simp [sphereEquatorIncl, equatorLinearIsometry],
      (equatorIncl_projWithMetric n hn p).symm⟩
  · rintro ⟨q, hq0, rfl⟩
    let v₀ : EuclideanSpace ℝ (Fin ((n - 1) + 1)) :=
      (WithLp.equiv 2 (Fin ((n - 1) + 1) → ℝ)).symm fun i ↦
        (q : EuclideanSpace ℝ (Fin (n + 1))) (Fin.succ (Fin.cast (by omega) i))
    have hv₀_eq : equatorLinearIsometry n hn v₀ = (q : EuclideanSpace ℝ (Fin (n + 1))) := by
      ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
      · simpa [equatorLinearIsometry] using hq0.symm
      · simp [equatorLinearIsometry, v₀]
    refine ⟨projWithMetric (n - 1) ⟨v₀, by
      rw [mem_sphere_zero_iff_norm, ← (equatorLinearIsometry n hn).norm_map, hv₀_eq,
        mem_sphere_zero_iff_norm.mp q.2]⟩, ?_⟩
    rw [equatorIncl_projWithMetric]; exact congrArg (projWithMetric n) (Subtype.ext hv₀_eq)

private theorem sphereEquatorIncl_contMDiff (n : ℕ) (hn : 2 ≤ n)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)] :
    ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ (sphereEquatorIncl n hn) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin ((n - 1) + 1))) = (n - 1) + 1) := ⟨by simp⟩
  exact (((equatorLinearIsometry n hn).toContinuousLinearMap.contDiff.comp_contMDiff
    contMDiff_coe_sphere).codRestrict_sphere (n := n) fun p ↦
      (sphereEquatorIncl n hn p).2).of_le le_top

private theorem mvfderiv_sphereEquatorIncl (n : ℕ) (hn : 2 ≤ n)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1)]
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n - 1) + 1))) 1)
    (w : TangentSpace (𝓡 (n - 1)) p) :
    mvfderiv (𝓡 n) Subtype.val (sphereEquatorIncl n hn p)
        (mfderiv (𝓡 (n - 1)) (𝓡 n) (sphereEquatorIncl n hn) p w) =
      equatorLinearIsometry n hn (mvfderiv (𝓡 (n - 1)) Subtype.val p w) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin ((n - 1) + 1))) = (n - 1) + 1) := ⟨by simp⟩
  rw [← mvfderiv_comp_apply p (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero)
    ((sphereEquatorIncl_contMDiff n hn).mdifferentiableAt (by simp))]
  change mvfderiv (𝓡 (n - 1))
    ((equatorLinearIsometry n hn).toContinuousLinearMap ∘ Subtype.val) p w = _
  rw [PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt
    (equatorLinearIsometry n hn).toContinuousLinearMap.hasFDerivAt
    (contMDiff_coe_sphere.mdifferentiableAt one_ne_zero) w]; rfl

/-- `equatorIncl n hn` is a `C^∞` isometric embedding `RP^{n-1} ↪ RPⁿ` for `2 ≤ n`. -/
theorem isIsometricEmbedding_equatorIncl (n : ℕ) (hn : 2 ≤ n) :
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding (𝓡 (n - 1)) (𝓡 n) ∞ (equatorIncl n hn) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin ((n - 1) + 1))) = (n - 1) + 1) := ⟨by simp⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hfS_cmd := sphereEquatorIncl_contMDiff n hn
  have hlocT := isLocalRiemannianIsometry_projWithMetric n
  have hlocR := isLocalRiemannianIsometry_projWithMetric (n - 1)
  have hcmd : ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ (equatorIncl n hn) :=
    projDescent_contMDiff hfS_cmd (equatorIncl_projWithMetric n hn)
  have hinner (y : TauCeti.WithMetric (roundMetric (n - 1))) (v w : TangentSpace (𝓡 (n - 1)) y) :
      inner ℝ (mfderiv (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn) y v)
          (mfderiv (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn) y w) = inner ℝ v w := by
    obtain ⟨p, rfl⟩ := surjective_projWithMetric (n - 1) y
    obtain ⟨e, he⟩ := hlocR.exists_linearIsometryEquiv_eq_mfderiv p
    obtain ⟨u₁, rfl⟩ := e.surjective v; obtain ⟨u₂, rfl⟩ := e.surjective w
    have h12₁ := projDescent_mfderiv_comp_apply hcmd hfS_cmd (equatorIncl_projWithMetric n hn) p u₁
    have h12₂ := projDescent_mfderiv_comp_apply hcmd hfS_cmd (equatorIncl_projWithMetric n hn) p u₂
    rw [← inner_tangentSpaceCast (equatorIncl_projWithMetric n hn p) _ _, he, he, h12₁, h12₂,
      hlocT.inner_mfderiv, TauCeti.inner_tangentSpace_sphere, mvfderiv_sphereEquatorIncl,
      mvfderiv_sphereEquatorIncl, (equatorLinearIsometry n hn).inner_map_map,
      ← TauCeti.inner_tangentSpace_sphere, ← hlocR.inner_mfderiv, ← he, ← he]
  have hinj : Injective (equatorIncl n hn) := fun y₁ y₂ h12 ↦ by
    obtain ⟨p₁, rfl⟩ := surjective_projWithMetric (n - 1) y₁
    obtain ⟨p₂, rfl⟩ := surjective_projWithMetric (n - 1) y₂
    rw [equatorIncl_projWithMetric, equatorIncl_projWithMetric,
      projWithMetric_eq_projWithMetric_iff] at h12
    rw [projWithMetric_eq_projWithMetric_iff]
    rcases h12 with h | h
    · exact Or.inl (Subtype.ext ((equatorLinearIsometry n hn).injective (congrArg Subtype.val h)))
    · exact Or.inr (Subtype.ext ((equatorLinearIsometry n hn).injective
        (by simpa [sphereEquatorIncl] using congrArg Subtype.val h)))
  exact PaperLib.Geometry.Riemannian.isIsometricEmbedding_of_isIsometricImmersion_of_injective
    ((isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).2 ⟨hcmd, hinner⟩) hinj

private theorem equatorIncl_immersionSecondFundamentalFormDiag_eq_zero
    {n : ℕ} (hn : 2 ≤ n) (y : TauCeti.WithMetric (roundMetric (n - 1)))
    (u : TangentSpace (𝓡 (n - 1)) y) :
    immersionSecondFundamentalFormDiag (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn) y u = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin ((n - 1) + 1))) = (n - 1) + 1) := ⟨by simp⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let E := EuclideanSpace ℝ (Fin (n + 1)); let e₀ : E := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0
    simp [e₀, h] at h1
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ e₀)ᗮ.reflection
  let ΦS := LinearIsometryEquiv.unitSphereRiemannianIsometry (n := n) (k := n) R
  let Φ : TauCeti.WithMetric (roundMetric n) → TauCeti.WithMetric (roundMetric n) :=
    fun z ↦ projWithMetric n (ΦS (surjInv (surjective_projWithMetric n) z))
  have hΦ_proj (q : Metric.sphere (0 : E) 1) :
      Φ (projWithMetric n q) = projWithMetric n (ΦS q) := by
    dsimp only [Φ]
    rcases (projWithMetric_eq_projWithMetric_iff n _ q).1
        (surjInv_eq (surjective_projWithMetric n) (projWithMetric n q)) with h | h
    · rw [h]
    · rw [h, show ΦS (-q) = -ΦS q from Subtype.ext (by simp [ΦS]), projWithMetric_neg]
  have hΦ_invol (z : TauCeti.WithMetric (roundMetric n)) : Φ (Φ z) = z := by
    obtain ⟨q, rfl⟩ := surjective_projWithMetric n z
    rw [hΦ_proj q, hΦ_proj (ΦS q),
      show ΦS (ΦS q) = q from Subtype.ext (by simp [ΦS, R, Submodule.reflection_reflection])]
  have hlocT := isLocalRiemannianIsometry_projWithMetric n
  have hlocR := isLocalRiemannianIsometry_projWithMetric (n - 1)
  have hΦ_cmd : ContMDiff (𝓡 n) (𝓡 n) ∞ Φ := projDescent_contMDiff (fS := ⇑ΦS) ΦS.contMDiff hΦ_proj
  have hΦ_mf := projDescent_mfderiv_comp_apply (fS := ⇑ΦS) hΦ_cmd ΦS.contMDiff hΦ_proj
  have hΦ_iso : TauCeti.IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) Φ := by
    have hleft (z : TauCeti.WithMetric (roundMetric n)) (a : TangentSpace (𝓡 n) z) :
        tangentSpaceCast (𝓡 n) (Φ (Φ z)) z
          (mfderiv (𝓡 n) (𝓡 n) Φ (Φ z) (mfderiv (𝓡 n) (𝓡 n) Φ z a)) = a := by
      have hm := DFunLike.congr_fun (mfderiv_comp z
        (hΦ_cmd.mdifferentiable (by simp) (Φ z)) (hΦ_cmd.mdifferentiable (by simp) z)) a
      have hid : ∀ g : TauCeti.WithMetric (roundMetric n) → TauCeti.WithMetric (roundMetric n),
          g = id → tangentSpaceCast (𝓡 n) (g z) z (mfderiv (𝓡 n) (𝓡 n) g z a) = a := by
        rintro g rfl; simp [mfderiv_id]
      rw [← ContinuousLinearMap.comp_apply, ← hm]; exact hid (Φ ∘ Φ) (funext hΦ_invol)
    refine
      { contMDiff := hΦ_cmd
        isInvertible_mfderiv := fun z ↦
          ⟨{ toLinearMap := (mfderiv (𝓡 n) (𝓡 n) Φ z).toLinearMap
             invFun := fun b ↦
               tangentSpaceCast (𝓡 n) (Φ (Φ z)) z (mfderiv (𝓡 n) (𝓡 n) Φ (Φ z) b)
             continuous_toFun := (mfderiv (𝓡 n) (𝓡 n) Φ z).continuous
             continuous_invFun := ((tangentSpaceCast (𝓡 n) (Φ (Φ z)) z).toContinuousLinearMap.comp
               (mfderiv (𝓡 n) (𝓡 n) Φ (Φ z))).continuous
             left_inv := hleft z
             right_inv := fun b ↦
               (show ∀ {a c : TauCeti.WithMetric (roundMetric n)} (h : a = c) w,
                 tangentSpaceCast (𝓡 n) (Φ a) (Φ c) (mfderiv (𝓡 n) (𝓡 n) Φ a w) =
                   mfderiv (𝓡 n) (𝓡 n) Φ c (tangentSpaceCast (𝓡 n) a c w) from by
                 rintro a _ rfl w; rfl) (hΦ_invol z) _ |>.symm.trans (hleft (Φ z) b) }, rfl⟩
        inner_mfderiv := fun z v w ↦ by
          obtain ⟨q, rfl⟩ := surjective_projWithMetric n z
          obtain ⟨e, he⟩ := hlocT.exists_linearIsometryEquiv_eq_mfderiv q
          obtain ⟨v₁, rfl⟩ := e.surjective v; obtain ⟨w₁, rfl⟩ := e.surjective w
          rw [← inner_tangentSpaceCast (hΦ_proj q) _ _, he, he, hΦ_mf q v₁, hΦ_mf q w₁,
            hlocT.inner_mfderiv, ΦS.inner_mfderiv, ← hlocT.inner_mfderiv, ← he, ← he] }
  have hf_emb := isIsometricEmbedding_equatorIncl n hn
  have hΦ_fix (z : TauCeti.WithMetric (roundMetric (n - 1))) :
      Φ (equatorIncl n hn z) = equatorIncl n hn z := by
    obtain ⟨p, rfl⟩ := surjective_projWithMetric (n - 1) z
    rw [equatorIncl_projWithMetric, hΦ_proj,
      show ΦS (sphereEquatorIncl n hn p) = sphereEquatorIncl n hn p from Subtype.ext (by
        rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
        exact Submodule.reflection_mem_subspace_eq_self <| by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_single_zero]
          simp [sphereEquatorIncl, equatorLinearIsometry])]
  obtain ⟨p, rfl⟩ := surjective_projWithMetric (n - 1) y
  let fp := sphereEquatorIncl n hn p
  have he₀_orth : e₀ ∈ (ℝ ∙ (fp : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_single_zero]
    simp [fp, sphereEquatorIncl, equatorLinearIsometry]
  let ν₀S : TangentSpace (𝓡 n) fp := (TauCeti.sphereTangentEquiv fp).symm ⟨e₀, he₀_orth⟩
  have hν₀S_mvf : mvfderiv (𝓡 n) Subtype.val fp ν₀S = e₀ := by
    have h1 := TauCeti.coe_sphereTangentEquiv_apply fp ν₀S
    rw [LinearIsometryEquiv.apply_symm_apply] at h1; rw [mvfderiv_apply_eq_mfderiv_apply, ← h1]
  have hν₀S_ne : ν₀S ≠ 0 := fun h0 ↦ he₀_ne (by rw [← hν₀S_mvf, h0, map_zero])
  let z := equatorIncl n hn (projWithMetric (n - 1) p)
  let ν₀ : TangentSpace (𝓡 n) z :=
    tangentSpaceCast (𝓡 n) (projWithMetric n fp) z (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp ν₀S)
  have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ hν₀S_ne <| hlocT.mfderiv_injective fp <| by
    rw [← map_zero (tangentSpaceCast (𝓡 n) (projWithMetric n fp) z)] at h0
    exact ((tangentSpaceCast (𝓡 n) (projWithMetric n fp) z).injective h0).trans (map_zero _).symm
  have hν₀_mem : ν₀ ∈ (LinearMap.range (mfderiv (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn)
      (projWithMetric (n - 1) p)).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    obtain ⟨e, he⟩ := hlocR.exists_linearIsometryEquiv_eq_mfderiv p
    obtain ⟨u₁, rfl⟩ := e.surjective w
    have h12 := projDescent_mfderiv_comp_apply hf_emb.contMDiff (sphereEquatorIncl_contMDiff n hn)
      (equatorIncl_projWithMetric n hn) p u₁
    change inner ℝ (mfderiv (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn)
      (projWithMetric (n - 1) p) (e u₁)) ν₀ = 0
    rw [← inner_tangentSpaceCast (equatorIncl_projWithMetric n hn p) _ _, he, h12,
      tangentSpaceCast_comp]
    change inner ℝ ((mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp)
        ((mfderiv (𝓡 (n - 1)) (𝓡 n) (sphereEquatorIncl n hn) p) u₁))
      ((mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp) ν₀S) = 0
    rw [hlocT.inner_mfderiv, TauCeti.inner_tangentSpace_sphere, hν₀S_mvf,
      mvfderiv_sphereEquatorIncl, inner_single_zero]; simp [equatorLinearIsometry]
  have hν₀_neg : mfderiv (𝓡 n) (𝓡 n) Φ z ν₀ = -ν₀ := by
    have hfixS : ΦS fp = fp := Subtype.ext (by
      rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
      exact Submodule.reflection_mem_subspace_eq_self <|
        Submodule.mem_orthogonal_singleton_iff_inner_right.2 <| (real_inner_comm _ _).trans
          (Submodule.mem_orthogonal_singleton_iff_inner_right.1 he₀_orth))
    have hnegS : tangentSpaceCast (𝓡 n) (ΦS fp) fp (mfderiv (𝓡 n) (𝓡 n) ΦS fp ν₀S) = -ν₀S := by
      apply injective_mvfderiv_subtypeVal_sphere fp
      have hcs_aux : ∀ {q'} (hq : q' = fp) (w : TangentSpace (𝓡 n) q'), mvfderiv (𝓡 n) Subtype.val
          q' w = mvfderiv (𝓡 n) Subtype.val fp (tangentSpaceCast (𝓡 n) q' fp w) := by
        rintro q' rfl w; rfl
      rw [← hcs_aux hfixS (mfderiv (𝓡 n) (𝓡 n) ΦS fp ν₀S)]
      have hstep :=
        LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv (n := n) (k := n) R fp ν₀S
      rw [← LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := n) (k := n) R,
        hν₀S_mvf] at hstep
      exact hstep.trans (by
        rw [Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
          (Submodule.mem_span_singleton_self e₀), map_neg, hν₀S_mvf])
    have hstep_proj : tangentSpaceCast (𝓡 n) (projWithMetric n (ΦS fp)) (projWithMetric n fp)
        (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) (ΦS fp) (mfderiv (𝓡 n) (𝓡 n) ΦS fp ν₀S)) =
        -mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp ν₀S := by
      have aux : ∀ {q'} (hq : q' = fp) (w : TangentSpace (𝓡 n) q'),
          tangentSpaceCast (𝓡 n) q' fp w = -ν₀S →
          tangentSpaceCast (𝓡 n) (projWithMetric n q') (projWithMetric n fp)
            (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) q' w) =
            -mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp ν₀S := by
        rintro q' rfl w hw; change w = _ at hw; rw [hw, map_neg]; rfl
      exact aux hfixS _ hnegS
    have hstep_z : tangentSpaceCast (𝓡 n) (projWithMetric n (ΦS fp)) z
        (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) (ΦS fp) (mfderiv (𝓡 n) (𝓡 n) ΦS fp ν₀S)) =
        -ν₀ := by
      have h1 := congrArg (tangentSpaceCast (𝓡 n) (projWithMetric n fp) z) hstep_proj
      rw [tangentSpaceCast_comp, map_neg] at h1; exact h1
    have heq : projWithMetric n fp = z := (equatorIncl_projWithMetric n hn p).symm
    have hz_fix : Φ z = z := hΦ_fix _
    have hcast_mf : ∀ {a b : TauCeti.WithMetric (roundMetric n)} (hab : a = b)
        (w : TangentSpace (𝓡 n) a), mfderiv (𝓡 n) (𝓡 n) Φ b (tangentSpaceCast (𝓡 n) a b w) =
          tangentSpaceCast (𝓡 n) (Φ a) (Φ b) (mfderiv (𝓡 n) (𝓡 n) Φ a w) := by
      rintro a _ rfl w; rfl
    have hcast_id : ∀ {a b : TauCeti.WithMetric (roundMetric n)} (hab : a = b)
        (w : TangentSpace (𝓡 n) b), tangentSpaceCast (𝓡 n) b a w = (w : TangentSpace (𝓡 n) a) := by
      rintro a _ rfl w; rfl
    have hs1 := hcast_mf heq (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp ν₀S)
    have hs2 : tangentSpaceCast (𝓡 n) (Φ (projWithMetric n fp)) (Φ z)
          (mfderiv (𝓡 n) (𝓡 n) Φ (projWithMetric n fp)
            (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) fp ν₀S)) =
        tangentSpaceCast (𝓡 n) (projWithMetric n (ΦS fp)) (Φ z)
          (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) (ΦS fp) (mfderiv (𝓡 n) (𝓡 n) ΦS fp ν₀S)) := by
      have h1 := congrArg (tangentSpaceCast (𝓡 n) (projWithMetric n (ΦS fp)) (Φ z)) (hΦ_mf fp ν₀S)
      rw [tangentSpaceCast_comp] at h1; exact h1
    have hs3 : tangentSpaceCast (𝓡 n) (projWithMetric n (ΦS fp)) (Φ z)
          (mfderiv (𝓡 n) (𝓡 n) (projWithMetric n) (ΦS fp) (mfderiv (𝓡 n) (𝓡 n) ΦS fp ν₀S)) =
        tangentSpaceCast (𝓡 n) z (Φ z) (-ν₀) := by rw [← hstep_z, tangentSpaceCast_comp]
    exact hs1.trans (hs2.trans (hs3.trans (hcast_id hz_fix (-ν₀))))
  exact immersionSecondFundamentalFormDiag_eq_zero_of_reflection_codim_one (𝓡 (n - 1)) (𝓡 n)
    hΦ_iso (hf_emb.contMDiff.of_le (by simp)) hΦ_fix
    (hf_emb.isIsometricImmersion.mfderiv_injective _) (by simp; omega) hν₀_mem hν₀_ne hν₀_neg u

/-- `equatorIncl n hn : RP^{n-1} ↪ RPⁿ` (`2 ≤ n`) is a totally geodesic isometric immersion. -/
theorem isTotallyGeodesicImmersion_equatorIncl (n : ℕ) (hn : 2 ≤ n) :
    PaperLib.Geometry.Riemannian.IsTotallyGeodesicImmersion
      (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin ((n - 1) + 1))) = (n - 1) + 1) := ⟨by simp⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hf_emb := isIsometricEmbedding_equatorIncl n hn
  have hf2 : ContMDiff (𝓡 (n - 1)) (𝓡 n) 2 (equatorIncl n hn) := hf_emb.contMDiff.of_le (by simp)
  refine ⟨hf_emb.isIsometricImmersion.of_le (by simp), fun y u v ↦ ?_⟩
  have hdiag (w : TangentSpace (𝓡 (n - 1)) y) :
      manifoldSecondFundamentalForm (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn) y w w = 0 := by
    rw [manifoldSecondFundamentalForm_self_eq_starProjection_acceleration (hf2 y) w,
      ← immersionSecondFundamentalFormDiag_def]
    exact equatorIncl_immersionSecondFundamentalFormDiag_eq_zero hn y w
  have hsum : (0 : TangentSpace (𝓡 n) (equatorIncl n hn y)) =
      (2 : ℝ) • manifoldSecondFundamentalForm (𝓡 (n - 1)) (𝓡 n) (equatorIncl n hn) y u v := by
    rw [← hdiag (u + v), manifoldSecondFundamentalForm_add_left (hf2 y),
      manifoldSecondFundamentalForm_add_right (hf2 y),
      manifoldSecondFundamentalForm_add_right (hf2 y), hdiag u, hdiag v, zero_add, add_zero,
      manifoldSecondFundamentalForm_symm (hf2 y) v u, two_smul]
  exact (smul_eq_zero.mp hsum.symm).resolve_left two_ne_zero

/-- For `2 ≤ n`, `equatorHyperplane n` is a closed connected `(n - 1)`-dimensional minimal
submanifold of `TauCeti.WithMetric (roundMetric n)`. -/
theorem isClosedConnectedMinimalSubmanifold_equatorHyperplane (n : ℕ) (hn : 2 ≤ n) :
    IsClosedConnectedMinimalSubmanifold (𝓡 n) (TauCeti.WithMetric (roundMetric n))
      (n - 1) (equatorHyperplane n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin ((n - 1) + 1))) = (n - 1) + 1) := ⟨by simp⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hne : Nonempty (TauCeti.WithMetric (roundMetric (n - 1))) :=
    ⟨projWithMetric (n - 1) (instNonemptySphere (n - 1)).some⟩
  refine isClosedConnectedMinimalSubmanifold_of_isIsometricEmbedding
    (isIsometricEmbedding_equatorIncl n hn) (range_equatorIncl_eq_equatorHyperplane n hn)
    fun y ↦ ?_
  rw [immersionMeanCurvature_def]
  exact Finset.sum_eq_zero fun i _ ↦ equatorIncl_immersionSecondFundamentalFormDiag_eq_zero hn y _

end MinimalTotallyGeodesicHypersurface

section DimensionThreeWitness

/-- **Concrete `n = 3` sharpness witness for Grove–Shiohama diameter sphere recognition**:
`RP³` equipped with `roundMetric 3` is a compact connected smooth complete `3`-manifold of
constant sectional curvature `1`, Ricci tensor `2 g`, diameter `π / 2`, Riemannian volume
`(1 / 2) * modelBallVolume 3 1 π`, non-homeomorphic to `S³`, containing the closed connected
minimal totally geodesic hypersurface `RP² ↪ RP³`. -/
theorem three_sharpness_witness :
    let ms := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 3) (TauCeti.WithMetric (roundMetric 3))
    2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧
    CompactSpace (TauCeti.WithMetric (roundMetric 3)) ∧
    ConnectedSpace (TauCeti.WithMetric (roundMetric 3)) ∧
    @CompleteSpace (TauCeti.WithMetric (roundMetric 3)) ms.toUniformSpace ∧
    @IsRiemannianManifold _ _ _ _ _ (𝓡 3) _ _ ms.toPseudoEMetricSpace _ _ ∧
    (leviCivitaConnection (𝓡 3)
      (TauCeti.WithMetric (roundMetric 3))).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 3)) 1 ∧
    (∀ (y : TauCeti.WithMetric (roundMetric 3)) (u v : TangentSpace (𝓡 3) y),
      (leviCivitaConnection (𝓡 3) (TauCeti.WithMetric (roundMetric 3))).ricciTensor y u v =
        (2 : ℝ) * inner ℝ u v) ∧
    (∀ p q : TauCeti.WithMetric (roundMetric 3), @dist _ ms.toDist p q ≤ Real.pi / 2) ∧
    (∃ p q : TauCeti.WithMetric (roundMetric 3), @dist _ ms.toDist p q = Real.pi / 2) ∧
    @Metric.diam _ ms.toPseudoMetricSpace Set.univ = Real.pi / 2 ∧
    (TauCeti.riemannianVolume (𝓡 3) (TauCeti.WithMetric (roundMetric 3))).real Set.univ =
      (1 / 2 : ℝ) * TauCeti.Manifold.modelBallVolume 3 1 Real.pi ∧
    ¬ Nonempty (TauCeti.WithMetric (roundMetric 3) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    IsClosedConnectedMinimalSubmanifold (𝓡 3) (TauCeti.WithMetric (roundMetric 3)) 2
      (equatorHyperplane 3) := by
  intro ms
  refine ⟨by simp, inferInstance, inferInstance,
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ),
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 3) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl),
    hasConstantSectionalCurvature_roundMetric 3,
    fun y u v ↦ by rw [ricciTensor_roundMetric 3 y u v]; norm_num,
    dist_roundMetric_le_half_pi (n := 3) (by omega),
    exists_dist_roundMetric_eq_half_pi (n := 3) (by omega),
    diam_roundMetric_eq_half_pi (n := 3) (by omega),
    riemannianVolume_roundMetric_univ_real_eq_half_modelBallVolume (n := 3) (by omega),
    not_nonempty_homeomorph_withMetric_roundMetric_sphere (n := 3) (by omega),
    isClosedConnectedMinimalSubmanifold_equatorHyperplane 3 (by omega)⟩

end DimensionThreeWitness

end TauCeti.RealProjectiveSpace

end
