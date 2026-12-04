/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.AsymptoticVolume
public import PaperLib.Geometry.Riemannian.FlatTorus
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.EuclideanSplitting
import PaperLib.Geometry.Riemannian.PositiveSpaceForm
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Global Euclidean Rigidity of Flat Manifolds with Positive Asymptotic Volume Ratio

Pure formalization under standard Lean axioms of **global Euclidean rigidity** for complete
boundaryless smooth flat Riemannian manifolds with strictly positive asymptotic volume ratio
(`AVR(M, g) > 0`), together with model-space sharpness witnesses (`ℝⁿ` with `AVR = 1` vs.
`ℝ × 𝕋²` with `AVR = 0`).

All public declarations live in `namespace PaperLib.Geometry.Riemannian`.

## Main definitions

- `realProdUnitAddTorusMetric`: canonical flat product `C^∞` Riemannian metric `g_ℝ ⊕ g_{𝕋²}` on
  `ℝ × UnitAddTorus (Fin 2)`.

## Main results

- `exists_riemannianIsometry_euclideanSpace_of_flat_of_asymptoticVolumeRatio_pos`: global Euclidean
  rigidity of complete connected boundaryless flat `n`-manifolds (`2 ≤ n`) with `AVR(M, g) > 0`.
- `asymptoticVolumeRatio_euclideanSpace`: `AVR(ℝⁿ) = 1` for `2 ≤ n`.
- `realProdUnitAddTorusMetric_def`, `realProdUnitAddTorusMetric_inner`,
  `asymptoticVolumeRatio_real_prod_unitAddTorus_eq_zero`: flat cylinder-torus product metric API and
  noncompact flat sharpness witness `ℝ × 𝕋²` with `AVR = 0`.

## References

- G. de Rham, *Sur la réductibilité d'un espace de Riemann*, *Comment. Math. Helv.* **26** (1952),
  328–344, `doi:10.1007/bf02564308`.
- J. Cheeger and D. Gromoll, *The splitting theorem for manifolds of nonnegative Ricci curvature*,
  *J. Differential Geom.* **6** (1971), 119–128, `doi:10.4310/jdg/1214430220`.
- L. S. Charlap, *Bieberbach Groups and Flat Manifolds*, Springer, New York, 1986,
  `doi:10.1007/978-1-4613-8687-2`.
- T. Sakai, *Riemannian Geometry*, Transl. Math. Monogr. **149**, American Mathematical Society,
  1996, `doi:10.1090/mmono/149`.
- J. A. Wolf, *Spaces of Constant Curvature*, 6th ed., American Mathematical Society, 2010,
  `doi:10.1090/chel/372`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module _root_.Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal
  RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Flat positive-AVR Euclidean rigidity -/

section FlatPositiveAVRRigidity

private lemma riemannianJacobian_eq_one_of_isLocalRiemannianIsometry {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : EuclideanSpace ℝ (Fin n) → M} (hf : IsLocalRiemannianIsometry (𝓡 n) I f)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.riemannianJacobian (I := I) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis f x = 1 := by
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  have hgram : Matrix.gram ℝ (fun i : Fin n ↦
      mfderiv (𝓡 n) I f x ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i)) = 1 := by
    ext i j
    rw [Matrix.gram_apply, Matrix.one_apply]
    let v_i : TangentSpace (𝓡 n) x := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i
    let v_j : TangentSpace (𝓡 n) x := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j
    exact (hf.inner_mfderiv x v_i v_j).trans
      ((orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j)
  rw [hgram, Matrix.det_one, Real.sqrt_one]

private lemma riemannianVolume_image_le_of_isLocalRiemannianIsometry {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : EuclideanSpace ℝ (Fin n) → M} (hf : IsLocalRiemannianIsometry (𝓡 n) I f)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    MeasurableSet (f '' S) ∧ TauCeti.riemannianVolume I M (f '' S) ≤ volume S := by
  have hf_diffeo : IsLocalDiffeomorph (𝓡 n) I 1 f :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq (hf.contMDiff.of_le (by simp)) le_rfl
      hf.isInvertible_mfderiv
  have hex_open : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ InjOn f U := fun x ↦ by
    obtain ⟨t, ht_nhds, hinj_t⟩ := (hf_diffeo x).exists_mem_nhds_injOn
    obtain ⟨U, hUt, hUo, hxU⟩ := _root_.mem_nhds_iff.1 ht_nhds
    exact ⟨U, hUo, hxU, hinj_t.mono hUt⟩
  choose U_of hU_open hxU hinj_U using hex_open
  obtain ⟨C, hC_cnt, hC_cov⟩ := LindelofSpace.elim_nhds_subcover U_of
    fun x ↦ (hU_open x).mem_nhds (hxU x)
  have _ : Countable C := hC_cnt.to_subtype
  have _ : Nonempty C := by
    by_contra! hemp
    obtain ⟨x, hxC, -⟩ := mem_iUnion₂.mp (hC_cov ▸ mem_univ (0 : EuclideanSpace ℝ (Fin n)))
    exact hemp.false ⟨x, hxC⟩
  obtain ⟨g_idx, hg_surj⟩ := exists_surjective_nat C
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ U_of (g_idx m).1
  have hU_m (m : ℕ) : IsOpen (U m) := hU_open _
  have hinj_m (m : ℕ) : InjOn f (U m) := hinj_U _
  have hU_iUnion : (⋃ m : ℕ, U m) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨y, hyC, hxy⟩ := mem_iUnion₂.mp (hC_cov ▸ mem_univ x)
    obtain ⟨m, hm⟩ := hg_surj ⟨y, hyC⟩
    exact ⟨m, by simpa [U, hm] using hxy⟩
  let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ S ∩ disjointed U m
  have hD_sub (m : ℕ) : D m ⊆ U m := inter_subset_right.trans (disjointed_subset U m)
  have hD_meas (m : ℕ) : MeasurableSet (D m) :=
    hS.inter (MeasurableSet.disjointed (fun k ↦ (hU_m k).measurableSet) m)
  have hD_disj : Pairwise (Disjoint on D) :=
    (disjoint_disjointed U).mono fun i j hij ↦ hij.mono inter_subset_right inter_subset_right
  have hD_iUnion : (⋃ m : ℕ, D m) = S := by
    rw [show (⋃ m, D m) = S ∩ ⋃ m, disjointed U m from (inter_iUnion _ _).symm,
      iUnion_disjointed, hU_iUnion, inter_univ]
  have himg_m (m : ℕ) : MeasurableSet (f '' D m) ∧
      TauCeti.riemannianVolume I M (f '' D m) = volume (D m) := by
    let Φ := (hf_diffeo.isLocalDiffeomorphOn (U m)).partialDiffeomorphOfInjOn (hU_m m) (hinj_m m)
    have hΦ_coe : (⇑Φ : EuclideanSpace ℝ (Fin n) → M) = f :=
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
    have hriem := Φ.map_withDensity_riemannianJacobian (by simp)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    have hwd : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar.restrict Φ.source).withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian
          (I := I) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x)) =
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (U m) := by
      rw [OrthonormalBasis.addHaar_eq_volume, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
      have hcongr : ∫⁻ x in s ∩ U m, ENNReal.ofReal (TauCeti.riemannianJacobian
            (I := I) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x) ∂volume =
          ∫⁻ _ in s ∩ U m, (1 : ENNReal) ∂volume :=
        setLIntegral_congr_fun (hs.inter (hU_m m).measurableSet) fun x _ ↦ by
          rw [hΦ_coe, riemannianJacobian_eq_one_of_isLocalRiemannianIsometry hf x,
            ENNReal.ofReal_one]
      rw [hcongr, setLIntegral_one, Measure.restrict_apply hs]
    rw [hwd, hΦ_coe, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target] at hriem
    have himg_eq : f '' D m = Φ.target ∩ Φ.symm ⁻¹' D m := by
      ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨x, hxD, rfl⟩
        have hxS : x ∈ Φ.source := by simpa [Φ] using hD_sub m hxD
        have hleft := Φ.left_inv hxS; rw [hΦ_coe] at hleft
        exact ⟨by simpa [← hΦ_coe] using Φ.map_source hxS, hleft.symm ▸ hxD⟩
      · rintro ⟨hyT, hinv⟩
        refine ⟨Φ.symm y, hinv, ?_⟩
        simpa [hΦ_coe] using Φ.right_inv hyT
    have hmeas_img : MeasurableSet (f '' D m) := by
      rw [himg_eq, ← Subtype.image_preimage_coe]
      exact (MeasurableEmbedding.subtype_coe Φ.open_target.measurableSet).measurableSet_image.mpr
        (Φ.contMDiffOn_invFun.continuousOn.domRestrict.measurable (hD_meas m))
    have hpre_D : f ⁻¹' (f '' D m) ∩ U m = D m := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_image]
      refine ⟨fun ⟨⟨z, hzD, hzx⟩, hxU⟩ ↦ ?_, fun hxD ↦ ⟨⟨x, hxD, rfl⟩, hD_sub m hxD⟩⟩
      rwa [← hinj_m m (hD_sub m hzD) hxU hzx]
    have heval := congrArg (fun μ : Measure M ↦ μ (f '' D m)) hriem
    rw [Measure.map_apply hf.contMDiff.continuous.measurable hmeas_img,
      Measure.restrict_apply' (hU_m m).measurableSet, hpre_D, Measure.restrict_apply hmeas_img,
      inter_eq_left.mpr (image_mono (hD_sub m))] at heval
    exact ⟨hmeas_img, heval.symm⟩
  have hfS : f '' S = ⋃ m : ℕ, f '' D m := by rw [← hD_iUnion, image_iUnion]
  refine ⟨hfS ▸ MeasurableSet.iUnion fun m ↦ (himg_m m).1, ?_⟩
  calc TauCeti.riemannianVolume I M (f '' S)
      = TauCeti.riemannianVolume I M (⋃ m : ℕ, f '' D m) := by rw [hfS]
    _ ≤ ∑' m : ℕ, TauCeti.riemannianVolume I M (f '' D m) := measure_iUnion_le _
    _ = ∑' m : ℕ, volume (D m) := by simp_rw [(himg_m _).2]
    _ = volume (⋃ m : ℕ, D m) := (measure_iUnion hD_disj hD_meas).symm
    _ = volume S := by rw [hD_iUnion]

private lemma ball_subset_image_ball_of_isLocalRiemannianIsometry {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {f : EuclideanSpace ℝ (Fin n) → M} (hf : IsLocalRiemannianIsometry (𝓡 n) I f)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Metric.ball (f c) r ⊆ f '' Metric.ball c r := by
  have _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let _ : IsManifold (𝓡 n) 2 (EuclideanSpace ℝ (Fin n)) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro q hq
  rw [Metric.mem_ball, dist_comm] at hq
  have hexp_univ : expDomain I M (f c) = univ := expDomain_eq_univ_of_completeSpace (I := I) (f c)
  obtain ⟨w, hwq, hwnorm⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp_univ q
  obtain ⟨L_c, hLc⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv c
  let u : EuclideanSpace ℝ (Fin n) := L_c.symm w
  have hfu : mfderiv (𝓡 n) I f c u = w := by rw [← hLc]; exact L_c.apply_symm_apply w
  have hu_norm : ‖u‖ = dist (f c) q := by
    have h1 : ‖u‖ = ‖L_c.symm w‖ := by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; rfl
    exact h1.trans ((L_c.symm.norm_map w).trans hwnorm)
  let σ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c + t • u
  have hσ_from : IsGeodesicCurveOnFrom (𝓡 n) σ univ c u := isGeodesicCurveOnFrom_add_smul c u
  have hfσ_from : IsGeodesicCurveOnFrom I (f ∘ σ) univ (f c) w := by
    refine ⟨hf.isGeodesicCurveOn_comp hσ_from.isGeodesicCurveOn, mem_univ 0, ?_⟩
    have htm := tangentMap_curveVelocityLiftWithin (I := 𝓡 n) (J := I) (u := univ)
      (hf.mdifferentiableAt (σ 0)) (hσ_from.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
      uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hσ_from.initial_eq] at htm
    exact htm.symm.trans (congrArg (TotalSpace.mk' E (f c)) hfu)
  have hfc_u : f (c + u) = q := by
    simpa [σ, one_smul, ← riemannianExp_def, hwq] using (hfσ_from.eq_maximalGeodesic_of_univ 1).symm
  refine ⟨c + u, ?_, hfc_u⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]; exact hq

private lemma isParallelSubbundle_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [IsManifold I ∞ P]
    [RiemannianBundle (fun x : P ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : P ↦ TangentSpace I x)] :
    IsParallelSubbundle I (fun x : P ↦ (⊤ : Submodule ℝ (TangentSpace I x)))
      (Module.finrank ℝ E) := by
  rw [isParallelSubbundle_iff]
  intro x₀
  obtain ⟨U₀, hU₀_open, hx₀_U₀, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (n := ∞)
      (V := fun x : P ↦ TangentSpace I x) x₀
  obtain ⟨ρ, -, hρ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (hU₀_open.mem_nhds hx₀_U₀)
  obtain ⟨W, hW_nhds, hW_one⟩ := Filter.eventually_iff_exists_mem.mp ρ.eventuallyEq_one
  obtain ⟨U, hUW, hU_open, hx₀_U⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hW_nhds
    (hU₀_open.mem_nhds hx₀_U₀))
  let V : Fin (Module.finrank ℝ E) → Π y : P, TangentSpace I y := fun i y ↦ ρ y • u i y
  have hV_sm (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (V i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU₀_open hρ_supp (hu_frame.contMDiffOn i)
  refine ⟨U, V, hU_open, hx₀_U, hV_sm, fun y hy ↦ ?_⟩
  have hVy : (fun i ↦ V i y) = fun i ↦ u i y := funext fun i ↦ by simp [V, hW_one y (hUW hy).1]
  rw [hVy]
  exact ⟨hu_orth y (hUW hy).2, top_le_iff.mp (hu_frame.generating (hUW hy).2),
    fun _ _ ↦ Submodule.mem_top⟩

private lemma exists_riemannianIsometry_euclideanSpace_of_simplyConnected_flat
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
    [ConnectedSpace M'] [SimplyConnectedSpace M'] [IsManifold I ∞ M']
    [RiemannianBundle (fun x' : M' ↦ TangentSpace I x')]
    [IsContMDiffRiemannianBundle I ∞ E (fun x' : M' ↦ TangentSpace I x')]
    [IsRiemannianManifold I M'] [CompleteSpace M']
    (hdim : Module.finrank ℝ E = n)
    (hflat : ∀ x' : M', (leviCivitaConnection I M').curvatureTensor x' = 0) :
    Nonempty (RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M') := by
  have hdim' : Module.finrank ℝ E = 0 + n := by rw [hdim, zero_add]
  have htop : IsParallelSubbundle I (fun x' : M' ↦ (⊤ : Submodule ℝ (TangentSpace I x'))) n := by
    simpa [hdim] using isParallelSubbundle_top (I := I) (P := M')
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, -⟩ :=
    exists_euclidean_prod_isometry_of_isParallelSubbundle_flat (I := I) (M := M')
      (n := 0) (m := n) hdim' htop (fun x' u w v _ ↦ by simp [hflat x'])
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have hN_open_sing : ∀ y : N, IsOpen ({y} : Set N) := fun y ↦ by
    have hsrc_eq : (chartAt (EuclideanSpace ℝ (Fin 0)) y).source = {y} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [mem_singleton_iff.mp hz]; exact mem_chart_source _ y⟩
      rw [mem_singleton_iff]
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) y).injOn hz (mem_chart_source _ y)
        (Subsingleton.elim _ _)
    rw [← hsrc_eq]; exact (chartAt (EuclideanSpace ℝ (Fin 0)) y).open_source
  have hy₀_univ : ({y₀} : Set N) = univ :=
    (isClopen_iff.mp ⟨isClosed_singleton, hN_open_sing y₀⟩).resolve_left
      (singleton_nonempty y₀).ne_empty
  have hN_eq : ∀ y : N, y = y₀ := fun y ↦ mem_singleton_iff.mp (hy₀_univ.symm ▸ mem_univ y)
  let Ψ₀ : RiemannianIsometry (𝓡 n) ((𝓡 n).prod (𝓡 0))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n) × N) :=
    { toEquiv :=
        { toFun := fun z ↦ (z, y₀), invFun := Prod.fst
          left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (hN_eq y).symm }
      contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
      contMDiff_invFun := contMDiff_fst
      inner_mfderiv' := fun z v w ↦ by
        let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × N := fun x ↦ (x, y₀)
        change inner ℝ (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 0)) g₀ z v)
          (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 0)) g₀ z w) = inner ℝ v w
        have hg₀_d : MDiffAt g₀ z :=
          ((contMDiff_id (n := ∞)).prodMk contMDiff_const).mdifferentiableAt (by simp)
        have hfst : ∀ u, (tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓡 0) (g₀ z)
            (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 0)) g₀ z u)).1 = u := fun u ↦ by
          rw [tangentSpaceProdEquiv_apply]
          have h := mfderiv_comp_apply z (mdifferentiableAt_fst (I := 𝓡 n) (I' := 𝓡 0)) hg₀_d u
          rw [mfderiv_fst, show Prod.fst ∘ g₀ = id from rfl, mfderiv_id] at h
          exact h.symm
        have hsnd : ∀ u, (tangentSpaceProdEquiv (I := 𝓡 n) (J := 𝓡 0) (g₀ z)
            (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡 0)) g₀ z u)).2 = 0 := fun u ↦
          (tangentSpaceCastModel (𝓡 0) y₀).injective (Subsingleton.elim _ _)
        rw [inner_tangentSpace_prod, hfst v, hfst w, hsnd v, hsnd w, inner_zero_left, add_zero] }
  exact ⟨Ψ₀.trans Φ⟩

private lemma exists_axis_of_fixedPointFree_isometry {n : ℕ}
    (γ : RiemannianIsometry (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hfix : ∀ x : EuclideanSpace ℝ (Fin n), γ x ≠ x) :
    ∃ (c v : EuclideanSpace ℝ (Fin n))
      (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      v ≠ 0 ∧ Q v = v ∧
      (∀ (k : ℤ) (u : EuclideanSpace ℝ (Fin n)),
        ((γ : Isom (𝓡 n) (EuclideanSpace ℝ (Fin n))) ^ k) (c + u) = c + (Q ^ k) u + k • v) := by
  let E_n := EuclideanSpace ℝ (Fin n)
  let γ_aff : E_n ≃ᵃⁱ[ℝ] E_n := γ.toAffineIsometryEquiv
  let Q : E_n ≃ₗᵢ[ℝ] E_n := γ_aff.linearIsometryEquiv
  let b : E_n := γ 0
  have hγ_eq : ∀ x : E_n, γ x = Q x + b := fun x ↦ by
    have h1 : Q (x -ᵥ 0) = γ_aff x -ᵥ γ_aff 0 := γ_aff.map_vsub x 0
    simp only [Q, γ_aff, b, vsub_eq_sub, sub_zero,
      TauCeti.RiemannianIsometry.coe_toAffineIsometryEquiv] at h1 ⊢
    exact sub_eq_iff_eq_add.mp h1.symm
  let L : E_n →ₗ[ℝ] E_n := LinearMap.id - Q.toLinearEquiv.toLinearMap
  let K : Submodule ℝ E_n := LinearMap.ker L
  have hmem_K : ∀ z : E_n, z ∈ K ↔ Q z = z := fun z ↦ by
    simp only [K, L, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact eq_comm
  have hL_orth : ∀ u : E_n, L u ∈ Kᗮ := fun u ↦ by
    rw [K.mem_orthogonal]; intro z hz
    have hQz : Q z = z := (hmem_K z).mp hz
    calc ⟪z, L u⟫_ℝ = ⟪z, u⟫_ℝ - ⟪z, Q u⟫_ℝ := inner_sub_right z u (Q u)
      _ = ⟪z, u⟫_ℝ - ⟪Q z, Q u⟫_ℝ := by rw [hQz]
      _ = 0 := by rw [Q.inner_map_map, sub_self]
  let T : Kᗮ →ₗ[ℝ] Kᗮ := (L.comp Kᗮ.subtype).codRestrict Kᗮ fun u ↦ hL_orth u.1
  have hT_inj : Injective T := fun u₁ u₂ h12 ↦ by
    have huK : (u₁ - u₂).1 ∈ K := by
      rw [LinearMap.mem_ker]
      exact congrArg Subtype.val (show T (u₁ - u₂) = 0 by rw [map_sub, h12, sub_self])
    exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp ((u₁ - u₂).2 (u₁ - u₂).1 huK)))
  obtain ⟨c_sub, hc_eq⟩ := LinearMap.injective_iff_surjective.mp hT_inj
    ⟨b - K.starProjection b, Submodule.sub_starProjection_mem_orthogonal b⟩
  let v : E_n := K.starProjection b
  let c : E_n := c_sub.1
  have hQv : Q v = v := (hmem_K v).mp (K.starProjection_apply_mem b)
  have hQsymm_v : Q.symm v = v := Q.injective (by simp [hQv])
  have hc_L : c - Q c = b - v := congrArg Subtype.val hc_eq
  have hb_decomp : b = v + (c - Q c) := by
    simpa [add_sub_cancel] using congrArg (v + ·) hc_L.symm
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hfix c (by rw [hγ_eq c, hb_decomp, hv0, zero_add, add_sub_cancel])
  have hγ_cu : ∀ u : E_n, γ (c + u) = c + (Q u + v) := fun u ↦ by
    rw [hγ_eq (c + u), map_add, hb_decomp]; abel
  have hγ_inv : ∀ w : E_n, γ.symm (c + w) = c + (Q.symm w - v) := fun w ↦
    EquivLike.injective γ (by
      rw [γ.apply_symm_apply, hγ_cu, map_sub, Q.apply_symm_apply, hQv]; abel)
  have hQ_pow_v : ∀ k : ℤ, (Q ^ k) v = v := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add_one]; change (Q ^ (m : ℤ)) (Q v) = v; rwa [hQv]
    | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      change (Q ^ (-(m : ℤ))) (Q.symm v) = v; rwa [hQsymm_v]
  refine ⟨c, v, Q, hv_ne, hQv, fun k ↦ ?_⟩
  induction k using Int.induction_on with
  | zero => intro u; simp
  | succ m ih =>
    intro u
    rw [zpow_add_one, TauCeti.RiemannianIsometry.mul_apply, hγ_cu, ih, zpow_add_one]
    have hQp : ((Q ^ (m : ℤ)) * Q) u = (Q ^ (m : ℤ)) (Q u) := rfl
    rw [map_add, hQ_pow_v, hQp, add_zsmul, one_zsmul]; abel
  | pred m ih =>
    intro u
    rw [sub_eq_add_neg (-(m : ℤ)) 1, zpow_add, zpow_neg_one,
      TauCeti.RiemannianIsometry.mul_apply,
      show ((γ : Isom (𝓡 n) E_n)⁻¹) (c + u) = γ.symm (c + u) from rfl, hγ_inv, ih,
      zpow_add, zpow_neg_one]
    have hQp : ((Q ^ (-(m : ℤ))) * Q⁻¹) u = (Q ^ (-(m : ℤ))) (Q.symm u) := rfl
    rw [map_sub, hQ_pow_v, hQp, add_zsmul, neg_one_zsmul]; abel

private lemma exists_slab_of_fixedPointFree_isometry {n : ℕ} (hn : 1 ≤ n)
    (γ : RiemannianIsometry (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hfix : ∀ x : EuclideanSpace ℝ (Fin n), γ x ≠ x) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (C_vol : ℝ) (S : ℝ → Set (EuclideanSpace ℝ (Fin n))),
      0 < C_vol ∧ (∀ r : ℝ, MeasurableSet (S r)) ∧
      (∀ r : ℝ, 0 < r → ∀ x ∈ Metric.ball c r,
        ∃ k : ℤ, ((γ : Isom (𝓡 n) (EuclideanSpace ℝ (Fin n))) ^ k) x ∈ S r) ∧
      (∀ r : ℝ, 0 < r → volume (S r) ≤ ENNReal.ofReal (C_vol * r ^ (n - 1))) := by
  let E_n := EuclideanSpace ℝ (Fin n)
  obtain ⟨c, v, Q, hv_ne, hQv, hγ_pow⟩ := exists_axis_of_fixedPointFree_isometry γ hfix
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  have hQ_pow_v : ∀ k : ℤ, (Q ^ k) v = v := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [zpow_add_one]; change (Q ^ (m : ℤ)) (Q v) = v; rwa [hQv]
    | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      change (Q ^ (-(m : ℤ))) (Q.symm v) = v
      rwa [show Q.symm v = v from Q.injective (by simp [hQv])]
  let i₀ : Fin n := ⟨0, by omega⟩
  have hv_on : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ ‖v‖⁻¹ • v) :=
    ⟨fun _ ↦ by
      rw [Set.domRestrict_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hv_pos.ne'],
     fun {a b} hab ↦ absurd (Subtype.ext (a.2.trans b.2.symm)) hab⟩
  obtain ⟨b_orth, hb_i₀⟩ := hv_on.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b_orth i₀ = ‖v‖⁻¹ • v := hb_i₀ i₀ rfl
  let T_coord : E_n → (Fin n → ℝ) := fun x ↦
    (EuclideanSpace.equiv (Fin n) ℝ) (b_orth.repr (x - c))
  have hT_mp : MeasurePreserving T_coord (volume : Measure E_n)
      (volume : Measure (Fin n → ℝ)) := by
    have hmp1 : MeasurePreserving (fun x : E_n ↦ x - c) volume volume := by
      simpa only [sub_eq_neg_add] using measurePreserving_add_left volume (-c)
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).comp
      (b_orth.repr.measurePreserving.comp hmp1)
  let Box : ℝ → Set (Fin n → ℝ) := fun r ↦
    Set.univ.pi fun i : Fin n ↦ if i = i₀ then Icc 0 ‖v‖ else Icc (-r) r
  let S : ℝ → Set E_n := fun r ↦ T_coord ⁻¹' Box r
  have hBox_meas (r : ℝ) : MeasurableSet (Box r) :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc
  refine ⟨c, ‖v‖ * 2 ^ (n - 1), S, by positivity,
    fun r ↦ (hBox_meas r).preimage hT_mp.measurable, fun r _hr x hx ↦ ?_, fun r hr ↦ ?_⟩
  · set u : E_n := x - c with hu_def
    have hu_norm : ‖u‖ < r := by simpa [hu_def, Metric.mem_ball, dist_eq_norm] using hx
    let m : ℤ := ⌊⟪u, v⟫_ℝ / ‖v‖ ^ 2⌋
    refine ⟨-m, ?_⟩
    let u' : E_n := (Q ^ (-m)) u + (-(m : ℝ)) • v
    have hpow_x : ((γ : Isom (𝓡 n) E_n) ^ (-m)) x = c + u' := by
      have hxc : x = c + u := by rw [hu_def, add_sub_cancel]
      rw [hxc, hγ_pow (-m) u, ← Int.cast_smul_eq_zsmul ℝ (-m) v, Int.cast_neg, add_assoc]
    change T_coord (((γ : Isom (𝓡 n) E_n) ^ (-m)) x) ∈ Box r
    rw [hpow_x]
    intro i _
    have hcoord : T_coord (c + u') i = ⟪b_orth i, u'⟫_ℝ := by
      change (b_orth.repr (c + u' - c)).ofLp i = _
      rw [add_sub_cancel_left, b_orth.repr_apply_apply]
    rw [hcoord]
    have hQu_v : ⟪(Q ^ (-m)) u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
      calc ⟪(Q ^ (-m)) u, v⟫_ℝ = ⟪(Q ^ (-m)) u, (Q ^ (-m)) v⟫_ℝ := by rw [hQ_pow_v (-m)]
        _ = ⟪u, v⟫_ℝ := (Q ^ (-m)).inner_map_map u v
    have hu'_v : ⟪u', v⟫_ℝ = ⟪u, v⟫_ℝ - (m : ℝ) * ‖v‖ ^ 2 := by
      dsimp only [u']
      rw [inner_add_left, hQu_v, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    dsimp only
    split_ifs with hi
    · rw [hi, hb0, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hu'_v]
      have hlo : 0 ≤ ⟪u, v⟫_ℝ - (m : ℝ) * ‖v‖ ^ 2 := by
        have := (le_div_iff₀ hv_sq_pos).mp (Int.floor_le (⟪u, v⟫_ℝ / ‖v‖ ^ 2)); linarith
      have hhi : ⟪u, v⟫_ℝ - (m : ℝ) * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have := (div_lt_iff₀ hv_sq_pos).mp (Int.lt_floor_add_one (⟪u, v⟫_ℝ / ‖v‖ ^ 2)); linarith
      refine ⟨mul_nonneg (inv_nonneg.mpr hv_pos.le) hlo, ?_⟩
      calc ‖v‖⁻¹ * (⟪u, v⟫_ℝ - (m : ℝ) * ‖v‖ ^ 2)
          ≤ ‖v‖⁻¹ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hv_pos.le)
        _ = ‖v‖ := by rw [sq, inv_mul_cancel_left₀ hv_pos.ne']
    · have hw_orth : ⟪b_orth i, v⟫_ℝ = 0 := by
        have hv_eq : v = ‖v‖ • b_orth i₀ := by
          rw [hb0, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        rw [hv_eq, inner_smul_right, b_orth.orthonormal.2 hi, mul_zero]
      set α : ℝ := ⟪u, v⟫_ℝ / ‖v‖ ^ 2
      have hproj_eq : ⟪b_orth i, u'⟫_ℝ = ⟪b_orth i, (Q ^ (-m)) (u - α • v)⟫_ℝ := by
        dsimp only [u']
        rw [(Q ^ (-m)).map_sub u (α • v), (Q ^ (-m)).map_smul α v, hQ_pow_v (-m),
          inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hw_orth,
          mul_zero, mul_zero, sub_zero, add_zero]
      have hperp_le : ‖u - α • v‖ ≤ ‖u‖ := by
        have horth_uv : ⟪u - α • v, α • v⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq]
          dsimp only [α]; field_simp [hv_sq_pos.ne']; ring
        have hpyth : ‖u‖ ^ 2 = ‖u - α • v‖ ^ 2 + ‖α • v‖ ^ 2 := by
          conv_lhs => rw [(sub_add_cancel u (α • v)).symm]
          rw [norm_add_sq_real, horth_uv, mul_zero, add_zero]
        nlinarith [sq_nonneg ‖α • v‖, norm_nonneg u, norm_nonneg (u - α • v)]
      refine abs_le.mp (hproj_eq ▸ ?_)
      calc |⟪b_orth i, (Q ^ (-m)) (u - α • v)⟫_ℝ|
          ≤ ‖b_orth i‖ * ‖(Q ^ (-m)) (u - α • v)‖ := abs_real_inner_le_norm _ _
        _ = ‖u - α • v‖ := by rw [b_orth.orthonormal.1 i, one_mul, (Q ^ (-m)).norm_map]
        _ ≤ r := hperp_le.trans hu_norm.le
  · rw [show S r = T_coord ⁻¹' Box r from rfl,
      hT_mp.measure_preimage (hBox_meas r).nullMeasurableSet,
      show (volume : Measure (Fin n → ℝ)) (Box r) =
        ∏ i : Fin n, volume (if i = i₀ then Icc (0 : ℝ) ‖v‖ else Icc (-r) r) from volume_pi_pi _]
    have hprod : (∏ i : Fin n, volume (if i = i₀ then Icc (0 : ℝ) ‖v‖ else Icc (-r) r)) =
        ENNReal.ofReal (‖v‖ * 2 ^ (n - 1) * r ^ (n - 1)) := by
      cases n with
      | zero => omega
      | succ m =>
        rw [show i₀ = 0 from rfl, Fin.prod_univ_succ]
        simp only [↓reduceIte, Fin.succ_ne_zero, Real.volume_Icc, sub_zero, sub_neg_eq_add,
          ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
        rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r) m, ← ENNReal.ofReal_mul hv_pos.le,
          mul_pow, ← mul_assoc]
    exact hprod.le

/-- **Flat positive-AVR global Euclidean rigidity**: every complete, connected, Hausdorff,
boundaryless smooth Riemannian `n`-manifold `(M, g)` (`2 ≤ n`) with vanishing Riemann curvature
tensor (`R_g ≡ 0`) and strictly positive asymptotic volume ratio (`0 < asymptoticVolumeRatio I M`)
is globally smoothly Riemannian-isometric to `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_flat_of_asymptoticVolumeRatio_pos
    {n : ℕ} (hn : 2 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = n)
    (hflat : ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0)
    (havr : 0 < asymptoticVolumeRatio I M) :
    Nonempty (RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M) := by
  obtain ⟨M', _, _, _, _, _, _, _, _, _, _, p_cov, hp_cov, hp_surj, hp_loc⟩ :=
    exists_universalCover_localRiemannianIsometry (I := I) (M := M)
  have hflat_M' : ∀ x' : M', (leviCivitaConnection I M').curvatureTensor x' = 0 := fun x' ↦ by
    ext u w v
    have hcurv := hp_loc.mfderiv_curvatureTensor x' u w v
    rw [hflat (p_cov x')] at hcurv
    simp only [LinearMap.zero_apply] at hcurv
    apply hp_loc.mfderiv_injective x'
    rw [hcurv]
    simp only [LinearMap.zero_apply, map_zero]
  obtain ⟨Ψ⟩ := exists_riemannianIsometry_euclideanSpace_of_simplyConnected_flat hdim hflat_M'
  let E_n := EuclideanSpace ℝ (Fin n)
  let f : E_n → M := p_cov ∘ Ψ
  have hf_surj : Surjective f := hp_surj.comp (EquivLike.surjective Ψ)
  have hf_loc : IsLocalRiemannianIsometry (𝓡 n) I f := hp_loc.comp Ψ.isLocalRiemannianIsometry
  have hf_diffeo : IsLocalDiffeomorph (𝓡 n) I ∞ f :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf_loc.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hf_loc.isInvertible_mfderiv
  have hf_cov : IsCoveringMap f := hp_cov.comp_homeomorph Ψ.toDiffeomorph.toHomeomorph
  by_cases hinj : Injective f
  · have hbij : Bijective f := ⟨hinj, hf_surj⟩
    let φ := hf_diffeo.diffeomorphOfBijective hbij
    have hφ_coe : ⇑φ = f := IsLocalDiffeomorph.coe_diffeomorphOfBijective hf_diffeo hbij
    exact ⟨{ toDiffeomorph := φ
             inner_mfderiv' := fun x v w ↦ by
               change inner ℝ (mfderiv (𝓡 n) I φ x v) (mfderiv (𝓡 n) I φ x w) = inner ℝ v w
               rw [hφ_coe]; exact hf_loc.inner_mfderiv x v w }⟩
  · exfalso
    obtain ⟨x₀, y₀, hfxy, hxy_ne⟩ : ∃ x₀ y₀ : E_n, f x₀ = f y₀ ∧ x₀ ≠ y₀ := by
      unfold Function.Injective at hinj; push Not at hinj; exact hinj
    obtain ⟨h_deck, hh_x₀, hfh⟩ :=
      IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
        hf_cov hf_cov (e₀ := x₀) (f₀ := y₀) rfl hfxy.symm
    have hfh_symm : f ∘ h_deck.symm = f := funext fun z ↦ by
      simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using
        (congrFun hfh (h_deck.symm z)).symm
    have hh_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ h_deck :=
      ContMDiff.of_comp_isLocalDiffeomorph hf_diffeo h_deck.continuous
        (by rw [hfh]; exact hf_loc.contMDiff)
    have hh_symm_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ h_deck.symm :=
      ContMDiff.of_comp_isLocalDiffeomorph hf_diffeo h_deck.symm.continuous
        (by rw [hfh_symm]; exact hf_loc.contMDiff)
    let γ : RiemannianIsometry (𝓡 n) (𝓡 n) E_n E_n :=
      { toEquiv := h_deck.toEquiv, contMDiff_toFun := hh_sm, contMDiff_invFun := hh_symm_sm
        inner_mfderiv' := fun x v w ↦ by
          change inner ℝ (mfderiv (𝓡 n) (𝓡 n) h_deck x v) (mfderiv (𝓡 n) (𝓡 n) h_deck x w) =
            inner ℝ v w
          have h1 : inner ℝ (mfderiv (𝓡 n) I f x v) (mfderiv (𝓡 n) I f x w) =
              inner ℝ (mfderiv (𝓡 n) I (f ∘ h_deck) x v)
                (mfderiv (𝓡 n) I (f ∘ h_deck) x w) := by rw [hfh]
          rw [← hf_loc.inner_mfderiv x, h1,
            mfderiv_comp_apply x (hf_loc.mdifferentiableAt (h_deck x))
              (hh_sm.mdifferentiableAt (by simp)),
            mfderiv_comp_apply x (hf_loc.mdifferentiableAt (h_deck x))
              (hh_sm.mdifferentiableAt (by simp)),
            hf_loc.inner_mfderiv (h_deck x)] }
    have hf_γ : ∀ x : E_n, f (γ x) = f x := congrFun hfh
    have hfix : ∀ z : E_n, γ z ≠ z := fun z hzz ↦
      hxy_ne ((congrFun
        (hf_cov.eq_of_comp_eq h_deck.continuous continuous_id hfh z hzz) x₀).symm.trans hh_x₀)
    have hf_γ_pow : ∀ (k : ℤ) (x : E_n), f (((γ : Isom (𝓡 n) E_n) ^ k) x) = f x := fun k ↦ by
      induction k using Int.induction_on with
      | zero => intro x; simp
      | succ m ih => intro x; rw [zpow_add_one, TauCeti.RiemannianIsometry.mul_apply, ih, hf_γ]
      | pred m ih =>
        intro x
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, TauCeti.RiemannianIsometry.mul_apply, ih]
        change f (γ.symm x) = f x; rw [← hf_γ (γ.symm x), γ.apply_symm_apply]
    obtain ⟨c, C_vol, S, hC_pos, hS_meas, hS_lift, hS_vol⟩ :=
      exists_slab_of_fixedPointFree_isometry (by omega : 1 ≤ n) γ hfix
    have hRic_M : ∀ (x : M) (w : TangentSpace I x),
        0 ≤ (leviCivitaConnection I M).ricciTensor x w w := fun x w ↦ by
      rw [ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x (hflat x)]; simp
    have hdim_M : 2 ≤ Module.finrank ℝ E := by rw [hdim]; exact hn
    set ω_c : ℝ := unitSphereVolume n / n
    have hω_pos : 0 < ω_c :=
      div_pos (unitSphereVolume_pos (by omega)) (by exact_mod_cast (show 0 < n by omega))
    have hub_ratio : ∀ᶠ r : ℝ in atTop,
        ballVolumeRatio I M (f c) r ≤ (C_vol / ω_c) * (1 / r) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hball_sub : Metric.ball (f c) r ⊆ f '' S r := fun q hq ↦ by
        obtain ⟨x, hx_ball, rfl⟩ :=
          ball_subset_image_ball_of_isLocalRiemannianIsometry hf_loc c r hq
        obtain ⟨k, hkS⟩ := hS_lift r hr x hx_ball
        exact ⟨((γ : Isom (𝓡 n) E_n) ^ k) x, hkS, hf_γ_pow k x⟩
      obtain ⟨_, hfS_le⟩ :=
        riemannianVolume_image_le_of_isLocalRiemannianIsometry hf_loc (hS_meas r)
      have hvol_real : (TauCeti.riemannianVolume I M (Metric.ball (f c) r)).toReal ≤
          C_vol * r ^ (n - 1) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_pos.le (pow_nonneg hr.le _))
          ((measure_mono hball_sub).trans (hfS_le.trans (hS_vol r hr)))
      have hV_eq : modelBallVolume (Module.finrank ℝ E) 0 r = ω_c * r ^ n := by
        rw [hdim, modelBallVolume_zero_eq (by omega) hr.le]
      have hpow_n : r ^ n = r ^ (n - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [ballVolumeRatio_def, hV_eq]
      calc (TauCeti.riemannianVolume I M (Metric.ball (f c) r)).toReal / (ω_c * r ^ n)
          ≤ (C_vol * r ^ (n - 1)) / (ω_c * r ^ n) :=
            div_le_div_of_nonneg_right hvol_real (mul_nonneg hω_pos.le (pow_nonneg hr.le n))
        _ = (C_vol / ω_c) * (1 / r) := by
            rw [hpow_n]; field_simp [hω_pos.ne', hr.ne', pow_ne_zero (n - 1) hr.ne']
    have ht_zero : Tendsto (fun r : ℝ ↦ (C_vol / ω_c) * (1 / r)) atTop (𝓝 0) := by
      simpa only [one_div, mul_zero] using
        (tendsto_const_nhds (x := C_vol / ω_c)).mul tendsto_inv_atTop_zero
    have havr_le_zero : asymptoticVolumeRatio I M ≤ 0 :=
      le_of_tendsto_of_tendsto
        (tendsto_ballVolumeRatio_asymptoticVolumeRatio hdim_M hRic_M (f c)) ht_zero hub_ratio
    linarith

end FlatPositiveAVRRigidity

/-! ### 2. Concrete model-space calibration and sharpness witnesses -/

section SharpnessWitnesses

private lemma riemannianVolume_euclideanSpace_eq_volume (n : ℕ) :
    TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) = volume := by
  have hiso : IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (@id (EuclideanSpace ℝ (Fin n))) :=
    { contMDiff := contMDiff_id
      isInvertible_mfderiv := fun _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, by simp⟩
      inner_mfderiv := fun _ _ _ ↦ by simp }
  have hdiffeo : IsLocalDiffeomorph (𝓡 n) (𝓡 n) 1 (@id (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_id (n := 1)) le_rfl
      hiso.isInvertible_mfderiv
  let Φ := (hdiffeo.isLocalDiffeomorphOn univ).partialDiffeomorphOfInjOn isOpen_univ
    injective_id.injOn
  have hΦ_coe : (⇑Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = id :=
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
  have hriem := Φ.map_withDensity_riemannianJacobian (by simp)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hwd : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar.restrict Φ.source).withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian
        (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x)) = volume := by
    rw [OrthonormalBasis.addHaar_eq_volume, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source,
      Measure.restrict_univ]
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs]
    have hcongr : ∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian
          (I := 𝓡 n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Φ x) ∂volume =
        ∫⁻ _ in s, (1 : ENNReal) ∂volume :=
      setLIntegral_congr_fun hs fun x _ ↦ by
        rw [hΦ_coe, riemannianJacobian_eq_one_of_isLocalRiemannianIsometry hiso x,
          ENNReal.ofReal_one]
    rw [hcongr, setLIntegral_one]
  rw [hwd, hΦ_coe, Measure.map_id, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target,
    image_id, Measure.restrict_univ] at hriem
  exact hriem.symm

/-- On standard Euclidean space `ℝⁿ` (`2 ≤ n`), the asymptotic volume ratio equals `1`. -/
theorem asymptoticVolumeRatio_euclideanSpace {n : ℕ} (hn : 2 ≤ n) :
    asymptoticVolumeRatio (𝓡 n) (EuclideanSpace ℝ (Fin n)) = 1 := by
  let p₀ : EuclideanSpace ℝ (Fin n) := Classical.arbitrary (EuclideanSpace ℝ (Fin n))
  have hratio_one : ∀ r : ℝ, 0 < r →
      ballVolumeRatio (𝓡 n) (EuclideanSpace ℝ (Fin n)) p₀ r = 1 := fun r hr ↦ by
    have hV_pos : 0 < modelBallVolume n 0 r := modelBallVolume_pos (by omega) hr
    rw [ballVolumeRatio_def, finrank_euclideanSpace_fin,
      riemannianVolume_euclideanSpace_eq_volume n, Measure.addHaar_ball_center volume p₀ r,
      ← modelBallVolume_zero_curvature (by omega) hr.le, div_self hV_pos.ne']
  have himg : ballVolumeRatio (𝓡 n) (EuclideanSpace ℝ (Fin n)) p₀ '' Set.Ioi (0 : ℝ) = {1} := by
    ext y; simp only [mem_image, mem_Ioi, mem_singleton_iff]
    exact ⟨fun ⟨r, hr, hry⟩ ↦ hry.symm.trans (hratio_one r hr),
      fun hy ↦ ⟨1, zero_lt_one, (hratio_one 1 zero_lt_one).trans hy.symm⟩⟩
  rw [asymptoticVolumeRatio_def, asymptoticVolumeRatioAt_def, himg, csInf_singleton]

/-- Canonical flat product `C^∞` Riemannian metric `g_ℝ ⊕ g_{𝕋²}` on `ℝ × UnitAddTorus (Fin 2)`. -/
def realProdUnitAddTorusMetric :
    ContMDiffRiemannianMetric ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) ∞
      (ℝ × (Fin 2 → ℝ))
      (fun x : ℝ × UnitAddTorus (Fin 2) ↦
        TangentSpace ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) x) :=
  ((riemannianMetricVectorSpace ℝ).ofLE le_top).prodTangentSpace (UnitAddTorus.flatMetric 2)

/-- Definitional unfolding of `PaperLib.Geometry.Riemannian.realProdUnitAddTorusMetric`. -/
theorem realProdUnitAddTorusMetric_def :
    realProdUnitAddTorusMetric =
      ((riemannianMetricVectorSpace ℝ).ofLE le_top).prodTangentSpace (UnitAddTorus.flatMetric 2) :=
  (rfl)

/-- Fiberwise inner product of `realProdUnitAddTorusMetric` on `ℝ × UnitAddTorus (Fin 2)`. -/
@[simp]
theorem realProdUnitAddTorusMetric_inner (p : ℝ × UnitAddTorus (Fin 2))
    (v w : TangentSpace ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) p) :
    realProdUnitAddTorusMetric.inner p v w =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
          NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 +
        ∑ j : Fin 2, (tangentSpaceProdEquiv p v).2 j * (tangentSpaceProdEquiv p w).2 j := by
  rw [realProdUnitAddTorusMetric_def, ContMDiffRiemannianMetric.prodTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner]
  have h1 : (riemannianMetricVectorSpace ℝ).inner p.1
      (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 =
      NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1 *
        NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1 := by
    change inner ℝ (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1)
        (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1) = _
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have h2 := UnitAddTorus.flatMetric_inner p.2
    (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2
  rw [h1, h2]

/-- `WithMetric realProdUnitAddTorusMetric` is a `T₃` topological space. -/
instance instT3SpaceRealProdUnitAddTorus :
    T3Space (TauCeti.WithMetric realProdUnitAddTorusMetric) :=
  (TauCeti.WithMetric.homeomorph realProdUnitAddTorusMetric).symm.t3Space

/-- `WithMetric realProdUnitAddTorusMetric` is connected. -/
instance instConnectedSpaceRealProdUnitAddTorus :
    ConnectedSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) :=
  (TauCeti.WithMetric.homeomorph realProdUnitAddTorusMetric).symm.connectedSpace_iff.mp
    inferInstance

/-- Riemannian `MetricSpace` structure on `WithMetric realProdUnitAddTorusMetric`, sharing the
manifold topology of `ℝ × UnitAddTorus (Fin 2)` definitionally. -/
instance instMetricSpaceRealProdUnitAddTorus :
    MetricSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) :=
  TauCeti.MetricSpace.ofRiemannianMetric
    ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
    (TauCeti.WithMetric realProdUnitAddTorusMetric)

/-- `WithMetric realProdUnitAddTorusMetric` satisfies `IsRiemannianManifold`. -/
instance instIsRiemannianManifoldRealProdUnitAddTorus :
    IsRiemannianManifold ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
      (TauCeti.WithMetric realProdUnitAddTorusMetric) := inferInstance

private abbrev cylModel :
    ModelWithCorners ℝ (ℝ × (Fin 2 → ℝ)) (ModelProd ℝ (ModelPi fun _ : Fin 2 ↦ ℝ)) :=
  (𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))

private def cylProj₀ (x : EuclideanSpace ℝ (Fin 3)) : ℝ × UnitAddTorus (Fin 2) :=
  (x.ofLp 0, UnitAddTorus.ofEuclidean 2 (WithLp.toLp 2 (fun j : Fin 2 ↦ x.ofLp j.succ)))

private def cylProj (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.WithMetric realProdUnitAddTorusMetric :=
  TauCeti.WithMetric.toWithMetric realProdUnitAddTorusMetric (cylProj₀ x)

private lemma surjective_cylProj : Surjective cylProj := fun q ↦ by
  obtain ⟨w, hw⟩ := UnitAddTorus.surjective_ofEuclidean 2 q.ofWithMetric.2
  refine ⟨WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) q.ofWithMetric.1 (fun j ↦ w.ofLp j)), ?_⟩
  apply (TauCeti.WithMetric.ofWithMetric_inj).mp
  refine Prod.ext (by simp [cylProj, cylProj₀]) ?_
  dsimp only [cylProj, cylProj₀, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  simp only [Fin.cons_succ]
  rw [← hw]

private def cylLinEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x.ofLp 0, fun j ↦ x.ofLp j.succ)
      invFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 p.2)
      left_inv := fun x ↦ by
        apply WithLp.ofLp_injective; ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by ext j; simp)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }

private lemma contMDiff_cylProj : ContMDiff (𝓡 3) cylModel ∞ cylProj := by
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ x.ofLp j.succ)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext j; simp
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext j; simp }
  exact TauCeti.WithMetric.contMDiff_toWithMetric.comp <|
    (contMDiff_iff_contDiff.mpr L₁.contDiff).prodMk
      ((UnitAddTorus.contMDiff_ofEuclidean ∞).comp (contMDiff_iff_contDiff.mpr L₂.contDiff))

private lemma hasMFDerivAt_cylProj (x : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓡 3) cylModel cylProj x cylLinEquiv.toContinuousLinearMap := by
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ x.ofLp j.succ)
        map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext j; simp
        map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext j; simp }
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) L₁ x L₁ := L₁.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.ofEuclidean 2 ∘ L₂) x
      ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp L₂) :=
    (UnitAddTorus.hasMFDerivAt_ofEuclidean (L₂ x)).comp x L₂.hasFDerivAt.hasMFDerivAt
  have h0 : HasMFDerivAt (𝓡 3) cylModel cylProj₀ x cylLinEquiv.toContinuousLinearMap :=
    (h1.prodMk h2).congr_mfderiv (by ext v <;> rfl)
  exact ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric (cylProj₀ x)).comp x h0).congr_mfderiv
    (ContinuousLinearMap.id_comp _)

private lemma isLocalRiemannianIsometry_cylProj :
    IsLocalRiemannianIsometry (𝓡 3) cylModel cylProj :=
  { contMDiff := contMDiff_cylProj
    isInvertible_mfderiv := fun x ↦ ⟨cylLinEquiv, (hasMFDerivAt_cylProj x).mfderiv.symm⟩
    inner_mfderiv := fun x v w ↦ by
      rw [(hasMFDerivAt_cylProj x).mfderiv, TauCeti.WithMetric.inner_def]
      let v' : TangentSpace cylModel (cylProj x) := cylLinEquiv v
      let w' : TangentSpace cylModel (cylProj x) := cylLinEquiv w
      have hv_eq : mfderiv cylModel cylModel TauCeti.WithMetric.ofWithMetric (cylProj x) v' = v' :=
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply (cylProj x) v'
      have hw_eq : mfderiv cylModel cylModel TauCeti.WithMetric.ofWithMetric (cylProj x) w' = w' :=
        TauCeti.WithMetric.mfderiv_ofWithMetric_apply (cylProj x) w'
      change realProdUnitAddTorusMetric.inner (cylProj x).ofWithMetric
        (mfderiv cylModel cylModel TauCeti.WithMetric.ofWithMetric (cylProj x) v')
        (mfderiv cylModel cylModel TauCeti.WithMetric.ofWithMetric (cylProj x) w') = inner ℝ v w
      rw [hv_eq, hw_eq]
      let v'' : TangentSpace cylModel (cylProj x).ofWithMetric := cylLinEquiv v
      let w'' : TangentSpace cylModel (cylProj x).ofWithMetric := cylLinEquiv w
      change realProdUnitAddTorusMetric.inner (cylProj x).ofWithMetric v'' w'' = inner ℝ v w
      rw [realProdUnitAddTorusMetric_inner, tangentSpaceProdEquiv_apply,
        tangentSpaceProdEquiv_apply, NormedSpace.fromTangentSpace_apply,
        NormedSpace.fromTangentSpace_apply]
      let v₀ : EuclideanSpace ℝ (Fin 3) := NormedSpace.fromTangentSpace x v
      let w₀ : EuclideanSpace ℝ (Fin 3) := NormedSpace.fromTangentSpace x w
      change v₀.ofLp 0 * w₀.ofLp 0 +
          ∑ j : Fin 2, v₀.ofLp j.succ * w₀.ofLp j.succ = inner ℝ v₀ w₀
      rw [Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, RCLike.inner_apply, conj_trivial]
      ring }

private lemma curvatureTensor_cylProj_eq_zero (x : EuclideanSpace ℝ (Fin 3))
    (v₁ v₂ v₃ : TangentSpace (𝓡 3) x) :
    (leviCivitaConnection cylModel (TauCeti.WithMetric realProdUnitAddTorusMetric)).curvatureTensor
        (cylProj x) (mfderiv (𝓡 3) cylModel cylProj x v₁)
        (mfderiv (𝓡 3) cylModel cylProj x v₂) (mfderiv (𝓡 3) cylModel cylProj x v₃) = 0 := by
  have h := (isLocalRiemannianIsometry_cylProj.mfderiv_curvatureTensor x v₁ v₂ v₃).symm
  rw [curvatureTensor_leviCivitaConnection_model_space x] at h
  simp only [LinearMap.zero_apply, map_zero] at h
  exact h

private lemma curvatureTensor_realProdUnitAddTorus_eq_zero
    (p : TauCeti.WithMetric realProdUnitAddTorusMetric) :
    (leviCivitaConnection cylModel (TauCeti.WithMetric realProdUnitAddTorusMetric)).curvatureTensor
      p = 0 := by
  obtain ⟨x, rfl⟩ := surjective_cylProj p
  refine LinearMap.ext fun u₁ ↦ LinearMap.ext fun u₂ ↦ LinearMap.ext fun u₃ ↦ ?_
  obtain ⟨v₁, rfl⟩ := isLocalRiemannianIsometry_cylProj.mfderiv_surjective x u₁
  obtain ⟨v₂, rfl⟩ := isLocalRiemannianIsometry_cylProj.mfderiv_surjective x u₂
  obtain ⟨v₃, rfl⟩ := isLocalRiemannianIsometry_cylProj.mfderiv_surjective x u₃
  exact curvatureTensor_cylProj_eq_zero x v₁ v₂ v₃

private lemma completeSpace_realProdUnitAddTorus :
    CompleteSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) := by
  let M_cyl := TauCeti.WithMetric realProdUnitAddTorusMetric
  let p₀ : M_cyl := cylProj 0
  rw [completeSpace_iff_isGeodesicallyCompleteAt (I := cylModel) p₀,
    isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
  intro w; obtain ⟨v, hfv⟩ := isLocalRiemannianIsometry_cylProj.mfderiv_surjective 0 w
  let _ : IsManifold (𝓡 3) 2 (EuclideanSpace ℝ (Fin 3)) := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold cylModel 2 M_cyl := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 3) 1 (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle cylModel 1 (ℝ × (Fin 2 → ℝ))
      (fun y : M_cyl ↦ TangentSpace cylModel y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let v₀ : EuclideanSpace ℝ (Fin 3) :=
    NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3)) v
  let σ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (0 : EuclideanSpace ℝ (Fin 3)) + t • v₀
  have hσ_from := isGeodesicCurveOnFrom_add_smul (0 : EuclideanSpace ℝ (Fin 3)) v₀
  have hπσ_from : IsGeodesicCurveOnFrom cylModel (cylProj ∘ σ) (Ioo (-1) 2) p₀ w := by
    refine ⟨(isLocalRiemannianIsometry_cylProj.isGeodesicCurveOn_comp
        hσ_from.isGeodesicCurveOn).mono
      isOpen_Ioo.uniqueDiffOn (subset_univ _), ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
    have htm := tangentMap_curveVelocityLiftWithin (I := 𝓡 3) (J := cylModel) (u := univ)
      (isLocalRiemannianIsometry_cylProj.mdifferentiableAt (σ 0))
      (hσ_from.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
      uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hσ_from.initial_eq,
      curveVelocityWithin_univ] at htm
    have hv₀ : ((NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3))).symm v₀ :
        TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))) = v := rfl
    have hmk : (⟨0, (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3))).symm v₀⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = ⟨0, v⟩ :=
      TotalSpace.ext rfl (heq_of_eq hv₀)
    change tangentMap (𝓡 3) cylModel cylProj
      ⟨0, (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3))).symm v₀⟩ = _ at htm
    rw [hmk] at htm
    have htm0 : tangentMap (𝓡 3) cylModel cylProj ⟨0, v⟩ = ⟨p₀, w⟩ :=
      TotalSpace.ext rfl (heq_of_eq hfv)
    exact htm.symm.trans htm0
  exact hπσ_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩

private lemma not_compactSpace_realProdUnitAddTorus :
    ¬ CompactSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) := fun hcp ↦ by
  have hcp_prod : CompactSpace (ℝ × UnitAddTorus (Fin 2)) :=
    (TauCeti.WithMetric.homeomorph realProdUnitAddTorusMetric).compactSpace
  have h_univ_R : (Prod.fst : ℝ × UnitAddTorus (Fin 2) → ℝ) '' univ = univ :=
    image_univ_of_surjective fun t ↦ ⟨(t, 0), rfl⟩
  have hcR : IsCompact (univ : Set ℝ) := h_univ_R ▸ hcp_prod.isCompact_univ.image continuous_fst
  obtain ⟨R, hR⟩ := hcR.isBounded.subset_closedBall (0 : ℝ)
  have hmem := hR (mem_univ (|R| + 1))
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos (by positivity : 0 < |R| + 1)] at hmem
  linarith [le_abs_self R]

/-- **Sharpness witness `ℝ × UnitAddTorus (Fin 2)`**: equipped with the Riemannian product metric
`realProdUnitAddTorusMetric = g_ℝ ⊕ g_{𝕋²}` and its induced Riemannian distance (via
`TauCeti.WithMetric` so Mathlib's `L^∞` product metric on `ℝ × UnitAddTorus (Fin 2)` does not
shadow the `L^2` Riemannian distance), `ℝ × UnitAddTorus (Fin 2)` is a complete, connected,
non-compact, flat smooth Riemannian `3`-manifold with `AVR = 0`, witnessing sharpness of `0 < AVR`
in `exists_riemannianIsometry_euclideanSpace_of_flat_of_asymptoticVolumeRatio_pos`. -/
theorem asymptoticVolumeRatio_real_prod_unitAddTorus_eq_zero :
    CompleteSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) ∧
    ConnectedSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) ∧
    ¬ CompactSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) ∧
    (∀ x : TauCeti.WithMetric realProdUnitAddTorusMetric,
      (leviCivitaConnection ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
        (TauCeti.WithMetric realProdUnitAddTorusMetric)).curvatureTensor x = 0) ∧
    asymptoticVolumeRatio ((𝓘(ℝ, ℝ)).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)))
      (TauCeti.WithMetric realProdUnitAddTorusMetric) = 0 := by
  have _ : CompleteSpace (TauCeti.WithMetric realProdUnitAddTorusMetric) :=
    completeSpace_realProdUnitAddTorus
  refine ⟨completeSpace_realProdUnitAddTorus, inferInstance,
    not_compactSpace_realProdUnitAddTorus, curvatureTensor_realProdUnitAddTorus_eq_zero, ?_⟩
  let M_cyl := TauCeti.WithMetric realProdUnitAddTorusMetric
  let p₀ : M_cyl := cylProj 0
  have hdim_cyl : Module.finrank ℝ (ℝ × (Fin 2 → ℝ)) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  have hRic : ∀ (x : M_cyl) (w : TangentSpace cylModel x),
      0 ≤ (leviCivitaConnection cylModel M_cyl).ricciTensor x w w := fun x w ↦ by
    rw [ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
      (curvatureTensor_realProdUnitAddTorus_eq_zero x)]
    simp
  have hub : ∀ᶠ r : ℝ in atTop,
      ballVolumeRatio cylModel M_cyl p₀ r ≤ (27 / (2 * Real.pi)) * (1 / r ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    let P_r : Set (Fin 3 → ℝ) :=
      Set.univ.pi fun i : Fin 3 ↦ if i.1 = 0 then Ioo (-r) r else Ioo (-1) 2
    have hPr_meas : MeasurableSet P_r :=
      MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioo
    let Box_r : Set (EuclideanSpace ℝ (Fin 3)) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' P_r
    have hBox_meas : MeasurableSet Box_r := hPr_meas.preimage (MeasurableEquiv.measurable _)
    have hball_sub : Metric.ball p₀ r ⊆ cylProj '' Box_r := fun q hq ↦ by
      obtain ⟨x, hx_ball, rfl⟩ :=
        ball_subset_image_ball_of_isLocalRiemannianIsometry isLocalRiemannianIsometry_cylProj 0 r hq
      have hx0_lt : |x.ofLp 0| < r := by
        have h1 : ‖x.ofLp 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
        have h2 : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        simpa [Real.norm_eq_abs] using h1.trans_lt h2
      let x' : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 (Fin.cons (x.ofLp 0) (fun j : Fin 2 ↦ Int.fract (x.ofLp j.succ)))
      refine ⟨x', fun i _ ↦ ?_, ?_⟩
      · change x'.ofLp i ∈ if i.1 = 0 then Ioo (-r) r else Ioo (-1) 2
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.val_zero, ↓reduceIte, x', Fin.cons_zero]
          exact abs_lt.mp hx0_lt
        · intro j
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, x', Fin.cons_succ]
          exact ⟨by linarith [Int.fract_nonneg (x.ofLp j.succ)],
            by linarith [Int.fract_lt_one (x.ofLp j.succ)]⟩
      · apply (TauCeti.WithMetric.toWithMetric_inj realProdUnitAddTorusMetric).mpr
        refine Prod.ext rfl ?_; ext j
        simp only [cylProj₀, UnitAddTorus.ofEuclidean_apply, x', Fin.cons_succ]
        rw [Int.fract, QuotientAddGroup.mk_sub]
        have hk0 : ((⌊x.ofLp j.succ⌋ : ℝ) : UnitAddCircle) = 0 :=
          (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (⌊x.ofLp j.succ⌋ : ℝ))).mpr
            ⟨⌊x.ofLp j.succ⌋, by ring⟩
        rw [hk0, sub_zero]
    obtain ⟨_, hvol_img⟩ := riemannianVolume_image_le_of_isLocalRiemannianIsometry
      isLocalRiemannianIsometry_cylProj hBox_meas
    have hBox_vol : volume Box_r = ENNReal.ofReal (18 * r) := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
      rw [show Box_r = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' P_r from rfl,
        hmp.measure_preimage hPr_meas.nullMeasurableSet,
        show volume P_r = _ from volume_pi_pi _, Fin.prod_univ_three]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, Fin.val_two, one_ne_zero,
        OfNat.ofNat_ne_zero, Real.volume_Ioo, sub_neg_eq_add]
      have hr2 : 0 ≤ r + r := by linarith
      rw [show (2 : ℝ) + 1 = 3 by norm_num, ← ENNReal.ofReal_mul hr2,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hvol_real : (TauCeti.riemannianVolume cylModel M_cyl (Metric.ball p₀ r)).toReal ≤ 18 * r :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono hball_sub).trans (hvol_img.trans hBox_vol.le))
    rw [ballVolumeRatio_def, hdim_cyl, modelBallVolume_three_zero hr.le]
    calc (TauCeti.riemannianVolume cylModel M_cyl (Metric.ball p₀ r)).toReal /
          (4 / 3 * Real.pi * r ^ 3)
        ≤ (18 * r) / (4 / 3 * Real.pi * r ^ 3) :=
          div_le_div_of_nonneg_right hvol_real (by positivity)
      _ = (27 / (2 * Real.pi)) * (1 / r ^ 2) := by field_simp [Real.pi_pos.ne', hr.ne']; ring
  have ht0 : Tendsto (fun r : ℝ ↦ (27 / (2 * Real.pi)) * (1 / r ^ 2)) atTop (𝓝 0) := by
    simpa only [one_div, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := 27 / (2 * Real.pi))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hle0 : asymptoticVolumeRatio cylModel M_cyl ≤ 0 :=
    le_of_tendsto_of_tendsto
      (tendsto_ballVolumeRatio_asymptoticVolumeRatio (by rw [hdim_cyl]; omega) hRic p₀) ht0 hub
  exact le_antisymm hle0 (asymptoticVolumeRatio_nonneg cylModel M_cyl)

end SharpnessWitnesses

end PaperLib.Geometry.Riemannian
