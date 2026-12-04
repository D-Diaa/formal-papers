/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.AsymptoticVolume
public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.GuntherComparison

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# Günther Comparison Witnesses and Sharpness Counterexamples

Domain-authentic non-vacuity and hypothesis-sharpness results for
`PaperLib.Geometry.Riemannian.GuntherComparison`:

1. **`gunther_euclidean_witness`**: on the complete flat 2-plane `EuclideanSpace ℝ (Fin 2)` (`sec =
   0`, `injectivityRadius = ⊤`), Günther's geodesic ball volume comparison holds with exact
   equality `modelBallVolume 2 0 1 = Vol_g(B(0, 1))`.
2. **`gunther_sharpness_flatTorus`**: on the compact flat 2-torus
   `TauCeti.WithMetric (UnitAddTorus.flatMetric 2)` (which has `sec = 0` everywhere and total volume
   `1`), Günther's lower bound fails at radius `R = 2 > injectivityRadius`
   (`Vol_g(B(x₀, 2)) ≤ 1 < 4 ≤ modelBallVolume 2 0 2`), proving sharpness of
   `ENNReal.ofReal R ≤ injectivityRadius`.
3. **`gunther_sharpness_unitTwoSphere`**: on the round unit 2-sphere `Metric.sphere 0 1 ⊂ ℝ³`
   (which has constant sectional curvature `1`, violating `sec ≤ 0`), Bishop–Gromov gives
   `Vol_g(B(p, 2)) ≤ V₁(2) < V₀(2)`, proving sharpness of the sectional-curvature upper bound.

## Main declarations (in `Manifold`)

* `sectionalCurvature_euclideanTwo_eq_zero`, `injectivityRadius_euclideanTwo_eq_top`,
  `gunther_euclidean_witness`.
* `sectionalCurvature_flatTorusTwo_eq_zero`, `riemannianVolume_flatTorusTwo_univ`,
  `riemannianVolume_ball_flatTorusTwo_le_one`, `four_le_modelBallVolume_two_zero_two`,
  `gunther_sharpness_flatTorus`.
* `injectivityRadius_unitTwoSphere_eq_pi`,
  `riemannianVolume_ball_unitTwoSphere_le_modelBallVolume_one`,
  `gunther_sharpness_unitTwoSphere`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology
open scoped PaperLib.Geometry.Riemannian

noncomputable section

namespace Manifold

private theorem riemannianVolume_euclideanSpace (n : ℕ) :
    TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) = volume := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Measure.ext fun s hs ↦ ?_
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓡 n) (M := EuclideanSpace ℝ (Fin n))
    rfl hs injective_id.injOn (fun _ _ ↦ mdifferentiableAt_id) (fun _ ↦ 1)
  have hjac (x : EuclideanSpace ℝ (Fin n)) :
      TauCeti.riemannianJacobian (I := 𝓡 n) b (@id (EuclideanSpace ℝ (Fin n))) x = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv (𝓡 n) (𝓡 n) (@id (EuclideanSpace ℝ (Fin n))) x (b i)) = 1 := by
      ext i j; rw [Matrix.gram_apply, Matrix.one_apply, mfderiv_id]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  simp only [image_id, setLIntegral_one, mul_one] at hcov
  rw [hcov, setLIntegral_congr_fun hs (fun x _ ↦ by rw [hjac x, ENNReal.ofReal_one]),
    setLIntegral_one, OrthonormalBasis.addHaar_eq_volume]

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` has identically zero sectional curvature. -/
theorem sectionalCurvature_euclideanTwo_eq_zero :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (u w : TangentSpace (𝓡 2) x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x u w = 0 := fun x u w hli ↦
  ((TauCeti.hasConstantSectionalCurvature_euclideanSpace 1).hasSectionalCurvatureAt
    x).sectionalCurvature_eq u w hli

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` has infinite injectivity radius. -/
theorem injectivityRadius_euclideanTwo_eq_top :
    injectivityRadius (𝓡 2) (EuclideanSpace ℝ (Fin 2)) = ⊤ := by
  rw [injectivityRadius_def, iInf_eq_top]
  intro p
  rw [injectivityRadiusAt_def, iInf_eq_top]
  intro v
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  let t : ℝ := max 1 (c.toReal + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hct : c < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt hc)]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr
      (by dsimp [t]; linarith [le_max_right 1 (c.toReal + 1)])
  have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hdist : dist p (riemannianExp (𝓡 2) (EuclideanSpace ℝ (Fin 2)) p (t • v.1)) = t := by
    rw [riemannianExp_model_space, dist_self_add_right,
      ← norm_tangentSpace_vectorSpace (x := p), norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact (congrArg (t * ·) hv).trans (mul_one t)
  exact hct.trans_le (le_cutTime_of_dist_eq ht_pos.le hdist)

/-- **Domain-authentic Euclidean witness**: on `EuclideanSpace ℝ (Fin 2)`, `sec = 0`,
`injectivityRadius = ⊤`, and Günther comparison holds with equality at `R = 1`. -/
theorem gunther_euclidean_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (ENNReal.ofReal (1 : ℝ) ≤
        injectivityRadius (𝓡 2) (EuclideanSpace ℝ (Fin 2))) ∧
      modelBallVolume 2 0 1 ≤
        (TauCeti.riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) ∧
      modelBallVolume 2 0 1 =
        (TauCeti.riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) := by
  have hcurv : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (u w : TangentSpace (𝓡 2) x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x u w ≤ 0 := fun x u w hli ↦
    le_of_eq (sectionalCurvature_euclideanTwo_eq_zero x u w hli)
  have hinj := injectivityRadius_euclideanTwo_eq_top
  have hle := modelBallVolume_le_riemannianVolume_ball_of_le_injectivityRadius
    (I := 𝓡 2) (M := EuclideanSpace ℝ (Fin 2))
    (by rw [finrank_euclideanSpace_fin]; norm_num) hcurv 0 zero_le_one (by rw [hinj]; exact le_top)
  have heq : modelBallVolume 2 0 1 =
      (TauCeti.riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) := by
    rw [modelBallVolume_zero_curvature (by norm_num) zero_le_one,
      riemannianVolume_euclideanSpace 2, Measure.real]
  exact ⟨inferInstance, by rw [hinj]; exact le_top,
    by simpa only [finrank_euclideanSpace_fin] using hle, heq⟩

/-- The flat unit 2-torus `TauCeti.WithMetric (UnitAddTorus.flatMetric 2)` has identically zero
sectional curvature. -/
theorem sectionalCurvature_flatTorusTwo_eq_zero :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T2Space M := (TauCeti.WithMetric.homeomorph _).symm.t2Space
    ∀ (x : M) (u w : TangentSpace J₂ x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection J₂ M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J₂) x u w = 0 := by
  intro J₂ M _ x u w hli
  let fE : EuclideanSpace ℝ (Fin 2) → M :=
    TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric 2) ∘ UnitAddTorus.ofEuclidean 2
  have hsurj : Function.Surjective fE := fun z ↦ by
    obtain ⟨y, hy⟩ := UnitAddTorus.surjective_ofEuclidean 2 z.ofWithMetric
    exact ⟨y, TauCeti.WithMetric.ofWithMetric_injective hy⟩
  have hmfd : ∀ y : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡 2) J₂ fE y = mfderiv (𝓡 2) J₂ (UnitAddTorus.ofEuclidean 2) y := fun y ↦ by
    rw [mfderiv_comp y
      (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := UnitAddTorus.flatMetric 2)
        (UnitAddTorus.ofEuclidean 2 y)).mdifferentiableAt
      ((UnitAddTorus.contMDiff_ofEuclidean (∞ : ℕ∞ω)).mdifferentiableAt (by simp)),
      TauCeti.WithMetric.mfderiv_toWithMetric (g := UnitAddTorus.flatMetric 2)]
    rfl
  have hE : TauCeti.IsLocalRiemannianIsometry (𝓡 2) J₂ fE := by
    refine
      { contMDiff := TauCeti.WithMetric.contMDiff_toWithMetric.comp
          (UnitAddTorus.contMDiff_ofEuclidean ∞)
        isInvertible_mfderiv := fun y ↦ by
          rw [hmfd y]
          exact (UnitAddTorus.isLocalDiffeomorph_ofEuclidean ∞ y).isInvertible_mfderiv (by simp)
        inner_mfderiv := fun y v₁ v₂ ↦ ?_ }
    let vE : EuclideanSpace ℝ (Fin 2) := v₁
    let wE : EuclideanSpace ℝ (Fin 2) := v₂
    rw [TauCeti.WithMetric.inner_def]
    refine (UnitAddTorus.flatMetric_inner (fE y).ofWithMetric _ _).trans ?_
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have hv : (mfderiv (𝓡 2) J₂ fE y v₁ : Fin 2 → ℝ) = vE.ofLp :=
      (congrFun (congrArg DFunLike.coe (hmfd y)) v₁).trans
        (UnitAddTorus.mfderiv_ofEuclidean_apply y vE)
    have hw : (mfderiv (𝓡 2) J₂ fE y v₂ : Fin 2 → ℝ) = wE.ofLp :=
      (congrFun (congrArg DFunLike.coe (hmfd y)) v₂).trans
        (UnitAddTorus.mfderiv_ofEuclidean_apply y wE)
    rw [hv, hw]
    change ∑ i, vE.ofLp i * wE.ofLp i = inner ℝ vE wE
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  obtain ⟨y, rfl⟩ := hsurj x
  let Ly : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace J₂ (fE y) := mfderiv (𝓡 2) J₂ fE y
  have hsurjE : Function.Surjective Ly := (hE.isInvertible_mfderiv y).surjective
  obtain ⟨u0, hu0⟩ := hsurjE u
  obtain ⟨w0, hw0⟩ := hsurjE w
  have hsec := hE.sectionalCurvature_mfderiv y u0 w0
  change (leviCivitaConnection J₂ M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection J₂) (fE y) u w = 0
  rw [← hu0, ← hw0]
  change (leviCivitaConnection J₂ M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection J₂) (fE y)
      (mfderiv (𝓡 2) J₂ fE y u0) (mfderiv (𝓡 2) J₂ fE y w0) = 0
  rw [hsec]
  have hli0 : LinearIndependent ℝ ![u0, w0] := by
    refine LinearIndependent.of_comp Ly.toLinearMap ?_
    have hfm : Ly.toLinearMap ∘ ![u0, w0] = ![u, w] := by
      ext i; fin_cases i <;> simp [Ly, hu0, hw0]
    rwa [hfm]
  exact sectionalCurvature_euclideanTwo_eq_zero y u0 w0 hli0

/-- The flat unit 2-torus `TauCeti.WithMetric (UnitAddTorus.flatMetric 2)` has total Riemannian
volume `1`. -/
theorem riemannianVolume_flatTorusTwo_univ :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    TauCeti.riemannianVolume J₂ M Set.univ = 1 := by
  intro J₂ M
  let _ := UnitAddTorus.flatRiemannianBundle 2
  let _ := UnitAddTorus.flatIsContMDiffRiemannianBundle 2
  let _ := UnitAddTorus.flatIsContinuousRiemannianBundle 2
  have hmp := (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric 2))
    |>.measurePreserving_riemannianVolume (I := J₂) (I' := J₂)
    (fun x v w ↦ by
      rw [TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.inner_def,
        UnitAddTorus.inner_flatTorus]
      exact (UnitAddTorus.flatMetric_inner x.ofWithMetric _ _).symm)
  calc TauCeti.riemannianVolume J₂ M univ
      = TauCeti.riemannianVolume J₂ (UnitAddTorus (Fin 2)) univ := by
        rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, preimage_univ]
    _ = 1 := UnitAddTorus.riemannianVolume_flatMetric_univ

/-- On the flat unit 2-torus, every geodesic ball of radius `2` has Riemannian volume at most
`1`. -/
theorem riemannianVolume_ball_flatTorusTwo_le_one
    (x₀ : TauCeti.WithMetric (UnitAddTorus.flatMetric 2)) :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    let _ : ConnectedSpace M :=
      (TauCeti.WithMetric.homeomorph _).symm.connectedSpace_iff.mp inferInstance
    let ms : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric J₂ M
    (TauCeti.riemannianVolume J₂ M).real (@Metric.ball M ms.toPseudoMetricSpace x₀ 2) ≤ 1 := by
  intro J₂ M _ _ ms
  have huniv := riemannianVolume_flatTorusTwo_univ
  calc (TauCeti.riemannianVolume J₂ M).real (@Metric.ball M ms.toPseudoMetricSpace x₀ 2)
      ≤ (TauCeti.riemannianVolume J₂ M).real univ :=
        measureReal_mono (subset_univ _) (by rw [huniv]; exact ENNReal.one_ne_top)
    _ = 1 := by rw [Measure.real, huniv, ENNReal.toReal_one]

/-- The 2-dimensional flat model ball of radius `2` has volume at least `4` (since it contains the
open square `(-1, 1)²`). -/
theorem four_le_modelBallVolume_two_zero_two :
    (4 : ℝ) ≤ modelBallVolume 2 0 2 := by
  have hcube : {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Ioo (-1 : ℝ) 1} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hsq : ‖z‖ ^ 2 < 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0 : ‖z 0‖ ^ 2 < 1 := by
        have h0a := abs_lt.mpr (hz 0)
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (z.ofLp 0)]
      have h1 : ‖z 1‖ ^ 2 < 1 := by
        have h1a := abs_lt.mpr (hz 1)
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (z.ofLp 1)]
      rw [Fin.sum_univ_two]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg z) zero_le_two).mp hsq
  have hvol_cube :
      (volume {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Ioo (-1 : ℝ) 1}).toReal = 4 := by
    let eL := EuclideanSpace.equiv (Fin 2) ℝ
    have hmp_eL : MeasurePreserving eL
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (Fin 2 → ℝ)) :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Ioo (-1 : ℝ) 1
    have hpre : eL ⁻¹' S = {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Ioo (-1 : ℝ) 1} := by
      ext z; simp [S, eL]
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hvol_pi : (volume S).toReal = 4 := by
      rw [show S = Set.univ.pi fun _ : Fin 2 ↦ Ioo (-1 : ℝ) 1 from rfl,
        MeasureTheory.volume_pi_pi]
      simp [Real.volume_Ioo]
      norm_num
    rw [← hvol_pi, ← hmp_eL.measure_preimage hS_meas.nullMeasurableSet, hpre]
  have hvol_ball : 4 ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)).toReal := by
    rw [← hvol_cube]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hcube)
  rw [modelBallVolume_zero_curvature (by omega) (by norm_num)]
  exact hvol_ball

/-- **Injectivity-radius sharpness counterexample on the flat 2-torus**: on
`TauCeti.WithMetric (UnitAddTorus.flatMetric 2)` (a compact, boundaryless, flat 2D Riemannian
manifold of total volume `1`), Günther's lower bound fails at radius `R = 2 > injectivityRadius`
because `1 < 4 ≤ modelBallVolume 2 0 2`. -/
theorem gunther_sharpness_flatTorus
    (x₀ : TauCeti.WithMetric (UnitAddTorus.flatMetric 2)) :
    let J₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
    let M := TauCeti.WithMetric (UnitAddTorus.flatMetric 2)
    let _ : T3Space M := (TauCeti.WithMetric.homeomorph _).symm.t3Space
    let _ : ConnectedSpace M :=
      (TauCeti.WithMetric.homeomorph _).symm.connectedSpace_iff.mp inferInstance
    let ms : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric J₂ M
    (∀ (x : M) (u w : TangentSpace J₂ x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection J₂ M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J₂) x u w ≤ 0) ∧
      (TauCeti.riemannianVolume J₂ M).real (@Metric.ball M ms.toPseudoMetricSpace x₀ 2) <
        modelBallVolume 2 0 2 := by
  intro J₂ M _ _ ms
  refine ⟨fun x u w hli ↦ le_of_eq (sectionalCurvature_flatTorusTwo_eq_zero x u w hli), ?_⟩
  linarith [riemannianVolume_ball_flatTorusTwo_le_one x₀, four_le_modelBallVolume_two_zero_two]

private theorem sectionalCurvature_unitTwoSphere_eq_one :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    ∀ (x : S2) (u w : TangentSpace (𝓡 2) x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection (𝓡 2) S2).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) x u w = 1 := by
  intro _ S2 x u w hli
  exact ((TauCeti.hasConstantSectionalCurvature_sphere
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).hasSectionalCurvatureAt x).sectionalCurvature_eq
    u w hli

private theorem ricciTensor_unitTwoSphere_ge :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    ∀ (x : S2) (w : TangentSpace (𝓡 2) x),
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (1 : ℝ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection (𝓡 2) S2).ricciTensor x w w := by
  intro _ S2 x w
  exact (leviCivitaConnection (𝓡 2) S2).le_ricciTensor_of_le_sectionalCurvature
    (isMetricCompatible_leviCivitaConnection (𝓡 2))
    (fun u v hli ↦ (sectionalCurvature_unitTwoSphere_eq_one x u v hli).ge) w

/-- The round unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` has injectivity
radius equal to `π` (and in particular `2 ≤ inj(S²)`). -/
theorem injectivityRadius_unitTwoSphere_eq_pi :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 2 + 1)
    let _ : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    injectivityRadius (𝓡 2) S2 = ENNReal.ofReal Real.pi ∧
      ENNReal.ofReal (2 : ℝ) ≤ injectivityRadius (𝓡 2) S2 := by
  intro _ S2 _ ms
  have hc : @CompleteSpace S2 ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hr : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hcut (p : S2) (v : Metric.sphere (0 : TangentSpace (𝓡 2) p) 1) :
      @cutTime (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) S2 ms _ _ _ _
        p v.1 = ENNReal.ofReal Real.pi := by
    refine le_antisymm ?_ ?_
    · have hle := @cutTime_le_pi_div_sqrt (EuclideanSpace ℝ (Fin 2)) _ _ _
        (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) S2 ms _ _ _ _ _ hr hc
        (by rw [finrank_euclideanSpace_fin]) 1 one_pos ricciTensor_unitTwoSphere_ge p v.1
      rwa [Real.sqrt_one, div_one] at hle
    · refine le_of_forall_lt fun c hc_lt ↦ ?_
      have hc_ne : c ≠ ⊤ := ne_top_of_lt hc_lt
      have hc_real : c.toReal < Real.pi :=
        (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp (by rwa [ENNReal.ofReal_toReal hc_ne])
      let t : ℝ := (c.toReal + Real.pi) / 2
      have ht_pos : 0 < t := by
        dsimp only [t]; linarith [ENNReal.toReal_nonneg (a := c), Real.pi_pos]
      have ht_lt : t < Real.pi := by dsimp only [t]; linarith
      have hct : c < ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_toReal hc_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by dsimp only [t]; linarith)
      have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      have hnorm : ‖t • v.1‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv, mul_one]
      have hnd : IsNormalDomain (𝓡 2) S2 p (Metric.ball 0 Real.pi) :=
        TauCeti.isNormalDomain_ball_unitSphere p Real.pi_pos le_rfl
      have hmem : t • v.1 ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) Real.pi := by
        rw [mem_ball_zero_iff, hnorm]
        exact ht_lt
      have hdist : @dist S2 ms.toDist p
          (riemannianExp (𝓡 2) S2 p (t • v.1)) = t := by
        have h := @IsNormalDomain.dist_riemannianExp_eq_of_mem_ball (EuclideanSpace ℝ (Fin 2))
          _ _ (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ _ S2 ms _ _ _ _ hr p
          (Metric.ball 0 Real.pi) Real.pi (t • v.1) hnd Subset.rfl hmem
        exact h.trans hnorm
      exact hct.trans_le
        (@le_cutTime_of_dist_eq (EuclideanSpace ℝ (Fin 2)) _ _ _ (EuclideanSpace ℝ (Fin 2)) _
          (𝓡 2) S2 ms _ _ _ _ p v.1 t ht_pos.le hdist)
  have hS2_ne : Nonempty S2 :=
    ⟨⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by
      rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0⟩⟩
  have hunit_ne (p : S2) : Nonempty (Metric.sphere (0 : TangentSpace (𝓡 2) p) 1) := by
    let w : TangentSpace (𝓡 2) p := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hw_ne : w ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    refine ⟨⟨‖w‖⁻¹ • w, ?_⟩⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw]
  have hinj : injectivityRadius (𝓡 2) S2 = ENNReal.ofReal Real.pi := by
    rw [injectivityRadius_def]
    have hAt (p : S2) : injectivityRadiusAt (𝓡 2) S2 p = ENNReal.ofReal Real.pi := by
      have := hunit_ne p
      rw [injectivityRadiusAt_def]
      simp_rw [hcut p]
      exact iInf_const
    simp_rw [hAt]
    exact iInf_const
  exact ⟨hinj, by rw [hinj]; exact ENNReal.ofReal_le_ofReal Real.two_le_pi⟩

/-- On the round unit 2-sphere, Bishop–Gromov bounds every radius-`2` geodesic ball by
`modelBallVolume 2 1 2`, which is strictly less than the Euclidean model volume
`modelBallVolume 2 0 2`. -/
theorem riemannianVolume_ball_unitTwoSphere_le_modelBallVolume_one :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 2 + 1)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    ∀ p : S2,
      (TauCeti.riemannianVolume (𝓡 2) S2).real (@Metric.ball S2 ms.toPseudoMetricSpace p 2) ≤
        modelBallVolume 2 1 2 ∧
      modelBallVolume 2 1 2 < modelBallVolume 2 0 2 := by
  intro _ S2 _ ms p
  have hc : @CompleteSpace S2 ms.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ ms.toUniformSpace).mpr
      (@IsCompact.isComplete _ ms.toUniformSpace (s := Set.univ) isCompact_univ)
  have hr : @IsRiemannianManifold (EuclideanSpace ℝ (Fin 2)) _ _ (EuclideanSpace ℝ (Fin 2)) _
      (𝓡 2) S2 _ ms.toPseudoEMetricSpace _ _ :=
    @IsRiemannianManifold.mk _ _ _ _ _ (𝓡 2) _ _ ms.toPseudoEMetricSpace _ _ (fun _ _ ↦ rfl)
  have hbg := @riemannianVolume_ball_le_modelBallVolume (EuclideanSpace ℝ (Fin 2)) _ _ _
    (EuclideanSpace ℝ (Fin 2)) _ (𝓡 2) _ S2 ms _ _ _ _ hr hc _ _ _ _
    (by rw [finrank_euclideanSpace_fin]) 1 ricciTensor_unitTwoSphere_ge p 2 (by norm_num)
  rw [finrank_euclideanSpace_fin] at hbg
  have hstrict : modelBallVolume 2 1 2 < modelBallVolume 2 0 2 := by
    rw [modelBallVolume_def, modelBallVolume_def,
      modelBallRadius_of_pos one_pos (by norm_num : (0 : ℝ) ≤ 2),
      modelBallRadius_of_nonpos le_rfl (by norm_num : (0 : ℝ) ≤ 2),
      min_eq_left (by rw [Real.sqrt_one, div_one]; linarith [Real.two_le_pi])]
    refine mul_lt_mul_of_pos_left ?_ (unitSphereVolume_pos (by norm_num))
    simp only [Nat.reduceSub, pow_one, modelSine_zero_left]
    have hint1 : ContinuousOn (fun r : ℝ ↦ modelSine 1 r) (Icc 0 2) :=
      (continuous_modelSine 1).continuousOn
    have hint2 : ContinuousOn (fun r : ℝ ↦ r) (Icc 0 2) := continuous_id.continuousOn
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0 : ℝ) < 2) hint1 hint2 ?_ ?_
    · intro r hr_mem
      rw [modelSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one]
      exact (Real.sin_lt hr_mem.1).le
    · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [modelSine_of_pos one_pos, Real.sqrt_one, one_mul, div_one]
      exact Real.sin_lt zero_lt_one
  exact ⟨hbg, hstrict⟩

/-- **Sectional-curvature upper bound sharpness counterexample on `S²`**: on the round unit
2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (with constant curvature `1`, violating
`sec ≤ 0`), Bishop–Gromov gives `Vol(B(p, 2)) ≤ V₁(2) < V₀(2)`, so Günther's `K = 0` lower bound
fails despite `2 ≤ π = inj(S²)`. -/
theorem gunther_sharpness_unitTwoSphere :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : ConnectedSpace S2 := TauCeti.connectedSpace_euclideanSphere (by omega : 1 < 2 + 1)
    let ms : MetricSpace S2 := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) S2
    ∀ p : S2,
      (∀ (x : S2) (u w : TangentSpace (𝓡 2) x), LinearIndependent ℝ ![u, w] →
        (leviCivitaConnection (𝓡 2) S2).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection (𝓡 2)) x u w = 1) ∧
      (TauCeti.riemannianVolume (𝓡 2) S2).real (@Metric.ball S2 ms.toPseudoMetricSpace p 2) <
        modelBallVolume 2 0 2 := by
  intro _ S2 _ ms p
  obtain ⟨hbg, hstrict⟩ := riemannianVolume_ball_unitTwoSphere_le_modelBallVolume_one p
  exact ⟨sectionalCurvature_unitTwoSphere_eq_one, hbg.trans_lt hstrict⟩

end Manifold

end

