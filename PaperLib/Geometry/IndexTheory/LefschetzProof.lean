/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BoxLefschetz
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import TauCeti.Geometry.Manifold.IsManifold.InteriorChart
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.LinearAlgebra.Determinant

/-!
# Proof of the Atiyah–Bott de Rham Lefschetz Fixed-Point Theorem

We reduce the de Rham Lefschetz fixed-point theorem on an arbitrary closed smooth manifold `M`
(modeled on an arbitrary `ModelWithCorners ℝ E H` with `[BoundarylessManifold I M]`) to the
box-union trace formula `TauCeti.boxLefschetz_trace_eq_sum_signs`:

1. **Interior model (`InteriorModel`)**: Since every point of `[BoundarylessManifold I M]` lies in
   the interior of the model range, composing charts with `I.interiorChart` equips `M` with a
   smoothly diffeomorphic atlas modeled on `𝓘(ℝ, E)`.
2. **Diffeomorphism invariance & block determinants**: Conjugating `f` by a diffeomorphism
   preserves `FiniteDimensional` of `H^*_dR`, `deRhamLefschetzNumber`, nondegeneracy, and
   `localLefschetzDet`. Passing to a tubular retraction preserves `det(I - df_x)` via a block
   projection splitting `det(I - ι ∘ L ∘ π) = det(I - L)`.
3. **Concentric open-box cover**: Any compact subset `K` of an open subset `W ⊆ ℝ^N` admits finite
   unions of open boxes `V ≤ U ⊆ W` with `K ⊆ V` and a uniform `ε₀`-collar around `closure V`.
4. **Tubular lift**: Embedding a nonempty closed manifold into `ℝ^N` and retracting a tubular
   neighborhood `W` onto `M` lifts `f` to `F : U → V`, matching `H^*_dR` traces (via cyclicity of
   trace) and fixed-point signs, concluding `TauCeti.atiyahBott_deRham_lefschetz_fixedPoint_proof`.

## Main declarations

* `TauCeti.atiyahBott_deRham_lefschetz_fixedPoint_proof`: complete proof in Lean with standard
  axioms of the de Rham
  Atiyah–Bott Lefschetz fixed-point theorem for closed smooth manifolds.
-/

public section

noncomputable section

open Set Filter TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Interior Atlas Modeled on `𝓘(ℝ, E)` for Boundaryless Manifolds -/

section InteriorModelSection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- Wrapper type equipping a boundaryless manifold `(I, M)` with an `E`-valued interior atlas
modeled on `𝓘(ℝ, E)`. -/
private structure InteriorModel (I : ModelWithCorners ℝ E H) (M : Type*) where
  /-- Underlying point of `M`. -/
  val : M

variable {M : Type*} [TopologicalSpace M]

private instance instTopologicalSpaceInteriorModel :
    TopologicalSpace (InteriorModel I M) :=
  TopologicalSpace.induced InteriorModel.val ‹TopologicalSpace M›

/-- Canonical homeomorphism between `InteriorModel I M` and `M`. -/
private def interiorModelHomeo : InteriorModel I M ≃ₜ M where
  toFun := InteriorModel.val
  invFun := InteriorModel.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instCompactSpaceInteriorModel [CompactSpace M] :
    CompactSpace (InteriorModel I M) :=
  (interiorModelHomeo I).symm.compactSpace

private instance instT2SpaceInteriorModel [T2Space M] :
    T2Space (InteriorModel I M) where
  t2 x y hxy := by
    have hval : x.val ≠ y.val := fun h ↦ hxy (by cases x; cases y; cases h; rfl)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hval
    exact ⟨InteriorModel.val ⁻¹' u, InteriorModel.val ⁻¹' v,
      hu.preimage (interiorModelHomeo I).continuous,
      hv.preimage (interiorModelHomeo I).continuous, hxu, hyv,
      huv.preimage InteriorModel.val⟩

private instance instNonemptyInteriorModel [Nonempty M] :
    Nonempty (InteriorModel I M) :=
  ⟨⟨Classical.arbitrary M⟩⟩

/-- Lift a chart `e : OpenPartialHomeomorph M H` to an `E`-valued chart on `InteriorModel I M`
via `I.interiorChart`. -/
private def liftChart (e : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph (InteriorModel I M) E :=
  ((interiorModelHomeo I).toOpenPartialHomeomorph.trans e).trans I.interiorChart

private theorem liftChart_apply (e : OpenPartialHomeomorph M H) (x : InteriorModel I M) :
    liftChart I e x = I (e x.val) := by
  simp [liftChart, interiorModelHomeo]

private theorem liftChart_symm_apply (e : OpenPartialHomeomorph M H) (y : E) :
    (liftChart I e).symm y = ⟨e.symm (I.symm y)⟩ := by
  simp [liftChart, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, interiorModelHomeo]

private theorem liftChart_target (e : OpenPartialHomeomorph M H) :
    (liftChart I e).target = interior (range I) ∩ I.symm ⁻¹' e.target := by
  ext y
  simp [liftChart, interiorModelHomeo]

private theorem liftChart_source (e : OpenPartialHomeomorph M H) :
    (liftChart I e).source =
      InteriorModel.val ⁻¹' (e.source ∩ e ⁻¹' (I ⁻¹' interior (range I))) := by
  ext x
  simp [liftChart, interiorModelHomeo]

private instance instChartedSpaceInteriorModel [ChartedSpace H M] [BoundarylessManifold I M] :
    ChartedSpace E (InteriorModel I M) where
  atlas := liftChart I '' atlas H M
  chartAt x := liftChart I (chartAt H x.val)
  mem_chart_source x := by
    have hmem : extChartAt I x.val x.val ∈ interior (extChartAt I x.val).target :=
      I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := x.val))
    have hint : I (chartAt H x.val x.val) ∈ interior (range I) := by
      have hsub : (extChartAt I x.val).target ⊆ range I := by
        rw [extChartAt_target]
        exact inter_subset_right
      exact interior_mono hsub hmem
    rw [liftChart_source]
    exact ⟨mem_chart_source H x.val, hint⟩
  chart_mem_atlas x := ⟨chartAt H x.val, chart_mem_atlas H x.val, rfl⟩

private theorem chartAt_interiorModel [ChartedSpace H M] [BoundarylessManifold I M]
    (x : InteriorModel I M) :
    chartAt E x = liftChart I (chartAt H x.val) := rfl

private theorem contDiffOn_liftChart_symm_trans [ChartedSpace H M] [IsManifold I ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M H} (he₁ : e₁ ∈ atlas H M) (he₂ : e₂ ∈ atlas H M) :
    ContDiffOn ℝ ∞ ((liftChart I e₁).symm.trans (liftChart I e₂))
      ((liftChart I e₁).symm.trans (liftChart I e₂)).source := by
  have hcompat : ContDiffOn ℝ ∞ (I ∘ (e₁.symm.trans e₂) ∘ I.symm)
      (I.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range I) :=
    (HasGroupoid.compatible (G := contDiffGroupoid ∞ I) he₁ he₂).1
  have hsub : ((liftChart I e₁).symm.trans (liftChart I e₂)).source ⊆
      I.symm ⁻¹' (e₁.symm.trans e₂).source ∩ range I := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      liftChart_target, liftChart_source, mem_inter_iff, mem_preimage,
      liftChart_symm_apply] at hy
    exact ⟨⟨hy.1.2, hy.2.1⟩, interior_subset hy.1.1⟩
  refine (hcompat.mono hsub).congr fun y _ ↦ ?_
  rw [OpenPartialHomeomorph.trans_apply, liftChart_symm_apply, liftChart_apply]
  rfl

private instance instIsManifoldInteriorModel [ChartedSpace H M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] :
    IsManifold 𝓘(ℝ, E) ∞ (InteriorModel I M) where
  compatible := by
    rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using contDiffOn_liftChart_symm_trans I he₁ he₂
    · have h21 := contDiffOn_liftChart_symm_trans I he₂ he₁
      have hsymm : ((liftChart I e₁).symm.trans (liftChart I e₂)).symm =
          (liftChart I e₂).symm.trans (liftChart I e₁) := by
        simp [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
      simpa [contDiffPregroupoid, hsymm] using h21

/-- Canonical smooth diffeomorphism `M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ InteriorModel I M` for a boundaryless
smooth manifold `(I, M)`. -/
private def interiorModelDiffeomorph [ChartedSpace H M] [BoundarylessManifold I M] :
    M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ InteriorModel I M where
  toEquiv := (interiorModelHomeo I).symm.toEquiv
  contMDiff_toFun x := by
    rw [contMDiffAt_iff]
    refine ⟨(interiorModelHomeo I).symm.continuous.continuousAt, ?_⟩
    have hmem_int : extChartAt I x x ∈ interior (extChartAt I x).target :=
      I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    have htgt_nhds : (extChartAt I x).target ∈ 𝓝[range I] (extChartAt I x x) :=
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hmem_int)
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [htgt_nhds] with y hy
      rw [extChartAt_target] at hy
      change chartAt E (⟨x⟩ : InteriorModel I M) ⟨(chartAt H x).symm (I.symm y)⟩ = y
      rw [chartAt_interiorModel, liftChart_apply, (chartAt H x).right_inv hy.1, I.right_inv hy.2]
    · change chartAt E (⟨x⟩ : InteriorModel I M) ⟨(chartAt H x).symm (I.symm (I (chartAt H x x)))⟩ =
        I (chartAt H x x)
      rw [chartAt_interiorModel, liftChart_apply, I.left_inv,
        (chartAt H x).left_inv (mem_chart_source H x)]
  contMDiff_invFun x := by
    rw [contMDiffAt_iff]
    refine ⟨(interiorModelHomeo I).continuous.continuousAt, ?_⟩
    have htgt_nhds : (chartAt E x).target ∈
        𝓝[range 𝓘(ℝ, E)] (extChartAt 𝓘(ℝ, E) x x) :=
      nhdsWithin_le_nhds ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [htgt_nhds] with y hy
      rw [chartAt_interiorModel, liftChart_target] at hy
      change I (chartAt H x.val ((chartAt E x).symm y).val) = y
      rw [chartAt_interiorModel, liftChart_symm_apply, (chartAt H x.val).right_inv hy.2,
        I.right_inv (interior_subset hy.1)]
    · change I (chartAt H x.val ((chartAt E x).symm (chartAt E x x)).val) = chartAt E x x
      rw [chartAt_interiorModel, liftChart_apply, liftChart_symm_apply, I.left_inv,
        (chartAt H x.val).left_inv (mem_chart_source H x.val)]

end InteriorModelSection

/-! ### 2. Block-Projection Determinant and Diffeomorphism Invariance -/

section LinearAndDiffeo

/-- Chain rule for `mfderiv` applied to a vector, allowing a rewrite `f x = y` of the intermediate
basepoint. -/
private theorem mfderiv_comp_apply_of_eq
    {E H E' H' E'' H'' M M' M'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace M''] [ChartedSpace H'' M'']
    {f : M → M'} {g : M' → M''} {x : M} {y : M'} (hy : f x = y)
    (hg : MDifferentiableAt I' I'' g y) (hf : MDifferentiableAt I I' f x)
    (v : TangentSpace I x) :
    mfderiv I I'' (g ∘ f) x v = mfderiv I' I'' g y (mfderiv I I' f x v) := by
  subst hy
  rw [mfderiv_comp x hg hf, ContinuousLinearMap.comp_apply]

/-- If `π ∘ ι = id` on finite-dimensional real vector spaces, then for every endomorphism `L` on
the smaller space, `det (id - ι ∘ L ∘ π) = det (id - L)`. -/
private theorem det_id_sub_comp_of_leftInverse
    {A B : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    (L : A →ₗ[ℝ] A) (ι : A →ₗ[ℝ] B) (π : B →ₗ[ℝ] A)
    (hπι : π.comp ι = LinearMap.id) :
    LinearMap.det (LinearMap.id - ι.comp (L.comp π)) =
      LinearMap.det (LinearMap.id - L) := by
  have hπι_apply (a : A) : π (ι a) = a := LinearMap.congr_fun hπι a
  let e : (A × LinearMap.ker π) ≃ₗ[ℝ] B :=
    { toFun := fun p ↦ ι p.1 + p.2.1
      invFun := fun b ↦
        (π b, ⟨b - ι (π b), by rw [LinearMap.mem_ker, map_sub, hπι_apply, sub_self]⟩)
      left_inv := fun ⟨a, w, hw⟩ ↦ by
        ext
        · simp [hπι_apply, LinearMap.mem_ker.mp hw]
        · simp [hπι_apply, LinearMap.mem_ker.mp hw]
      right_inv := fun b ↦ by simp
      map_add' := fun p q ↦ by simp [map_add]; abel
      map_smul' := fun c p ↦ by simp [map_smul, smul_add] }
  have hconj : LinearMap.id - ι.comp (L.comp π) =
      (e : A × LinearMap.ker π →ₗ[ℝ] B) ∘ₗ
        ((LinearMap.id - L).prodMap
          (LinearMap.id : LinearMap.ker π →ₗ[ℝ] LinearMap.ker π)) ∘ₗ
        (e.symm : B →ₗ[ℝ] A × LinearMap.ker π) := by
    ext b
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    change b - ι (L (π b)) = ι (π b - L (π b)) + (b - ι (π b))
    rw [map_sub]
    abel
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

section DiffeoInvariance

variable {E H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E H')
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

omit [FiniteDimensional ℝ E] in
/-- Conjugating a smooth self-map by a diffeomorphism preserves `deRhamLefschetzNumber` once
cohomology is finite-dimensional. -/
private theorem deRhamLefschetzNumber_diffeomorph_conj
    (Φ : M ≃ₘ⟮I, I'⟯ M') (f : M → M) (hf : ContMDiff I I ∞ f)
    (hfd' : ∀ k, FiniteDimensional ℝ (deRhamCohomology I' M' k)) :
    deRhamLefschetzNumber I f hf =
      deRhamLefschetzNumber I' (Φ ∘ f ∘ Φ.symm)
        ((Φ.contMDiff.comp hf).comp Φ.symm.contMDiff) := by
  let f' := Φ ∘ f ∘ Φ.symm
  have hf' : ContMDiff I' I' ∞ f' := (Φ.contMDiff.comp hf).comp Φ.symm.contMDiff
  rw [deRhamLefschetzNumber_def, deRhamLefschetzNumber_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have _ := hfd' k
  let e := deRhamCohomology.equivOfDiffeomorph Φ k
  have _ : FiniteDimensional ℝ (deRhamCohomology I M k) := Module.Finite.equiv e
  have hcomm : f' ∘ Φ = Φ ∘ f := funext fun x ↦ by simp [f']
  have hmap : deRhamCohomology.map f hf k =
      ((e : deRhamCohomology I' M' k →ₗ[ℝ] deRhamCohomology I M k).comp
        (deRhamCohomology.map f' hf' k)).comp
        (e.symm : deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I' M' k) := by
    have h1 : (deRhamCohomology.map Φ Φ.contMDiff k).comp (deRhamCohomology.map f' hf' k) =
        (deRhamCohomology.map f hf k).comp (deRhamCohomology.map Φ Φ.contMDiff k) := by
      rw [← deRhamCohomology.map_comp Φ f' Φ.contMDiff hf' k,
        ← deRhamCohomology.map_comp f Φ hf Φ.contMDiff k]
      simp only [hcomm]
    ext c
    have h2 := LinearMap.congr_fun h1 (e.symm c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 ⊢
    rw [← deRhamCohomology.equivOfDiffeomorph_apply Φ k,
      ← deRhamCohomology.equivOfDiffeomorph_apply Φ k] at h2
    change e (deRhamCohomology.map f' hf' k (e.symm c)) =
      deRhamCohomology.map f hf k (e (e.symm c)) at h2
    rw [e.apply_symm_apply] at h2
    exact h2.symm
  rw [hmap, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
  have hid : (e.symm : deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I' M' k).comp
      (e : deRhamCohomology I' M' k →ₗ[ℝ] deRhamCohomology I M k) = LinearMap.id :=
    LinearMap.ext fun c ↦ e.symm_apply_apply c
  rw [hid, LinearMap.id_comp]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- Conjugating a smooth self-map by a diffeomorphism preserves `localLefschetzDet` at
corresponding fixed points. -/
private theorem localLefschetzDet_diffeomorph_conj
    (Φ : M ≃ₘ⟮I, I'⟯ M') (f : M → M) (hf : ContMDiff I I ∞ f)
    (x : {x // f x = x}) :
    localLefschetzDet I' (Φ ∘ f ∘ Φ.symm) ⟨Φ x.1, by simp [x.2]⟩ =
      localLefschetzDet I f x := by
  let f' := Φ ∘ f ∘ Φ.symm
  let y : {y // f' y = y} := ⟨Φ x.1, by simp [f', x.2]⟩
  have hΦ : MDifferentiableAt I I' Φ x.1 := Φ.contMDiff.mdifferentiableAt (by simp)
  have hΦinv : MDifferentiableAt I' I Φ.symm (Φ x.1) := Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hf_at : MDifferentiableAt I I f x.1 := hf.mdifferentiableAt (by simp)
  have hleft (v : TangentSpace I x.1) :
      mfderiv I' I Φ.symm (Φ x.1) (mfderiv I I' Φ x.1 v) = v := by
    have hcomp := mfderiv_comp_apply_of_eq (rfl : Φ x.1 = Φ x.1) hΦinv hΦ v
    have hid : (Φ.symm ∘ Φ) = id := funext Φ.symm_apply_apply
    rw [hid, mfderiv_id] at hcomp
    exact hcomp.symm
  have hright (v : TangentSpace I' (Φ x.1)) :
      mfderiv I I' Φ x.1 (mfderiv I' I Φ.symm (Φ x.1) v) = v := by
    have hcomp := mfderiv_comp_apply_of_eq (Φ.symm_apply_apply x.1) hΦ hΦinv v
    have hid : (Φ ∘ Φ.symm) = id := funext Φ.apply_symm_apply
    rw [hid, mfderiv_id] at hcomp
    exact hcomp.symm
  let e : TangentSpace I x.1 ≃ₗ[ℝ] TangentSpace I' (Φ x.1) :=
    LinearEquiv.ofLinearMap (mfderiv I I' Φ x.1).toLinearMap
      (mfderiv I' I Φ.symm (Φ x.1)).toLinearMap
      (LinearMap.ext hright) (LinearMap.ext hleft)
  have hconj : LinearMap.id - fixedPointDerivative I' f' y =
      (e : TangentSpace I x.1 →ₗ[ℝ] TangentSpace I' (Φ x.1)) ∘ₗ
        (LinearMap.id - fixedPointDerivative I f x) ∘ₗ
        (e.symm : TangentSpace I' (Φ x.1) →ₗ[ℝ] TangentSpace I x.1) := by
    ext v
    have h1 : mfderiv I' I (f ∘ Φ.symm) (Φ x.1) v =
        mfderiv I I f x.1 (mfderiv I' I Φ.symm (Φ x.1) v) :=
      mfderiv_comp_apply_of_eq (Φ.symm_apply_apply x.1) hf_at hΦinv v
    have hfΦinv : MDifferentiableAt I' I (f ∘ Φ.symm) (Φ x.1) := by
      have hff : MDifferentiableAt I I f (Φ.symm (Φ x.1)) := by
        simpa only [Φ.symm_apply_apply] using hf_at
      exact hff.comp (Φ x.1) hΦinv
    have h2 : mfderiv I' I' f' y.1 v =
        mfderiv I I' Φ x.1 (mfderiv I I f x.1 (mfderiv I' I Φ.symm (Φ x.1) v)) := by
      have hcomp := mfderiv_comp_apply_of_eq (by simp [x.2] : (f ∘ Φ.symm) (Φ x.1) = x.1)
        hΦ hfΦinv v
      simpa only [f', y, h1] using hcomp
    have hfp : fixedPointDerivative I' f' y v = e (fixedPointDerivative I f x (e.symm v)) := by
      rw [fixedPointDerivative_apply, h2]
      change mfderiv I I' Φ x.1 (mfderiv I I f x.1 (e.symm v)) =
        mfderiv I I' Φ x.1 (fixedPointDerivative I f x (e.symm v))
      rw [fixedPointDerivative_apply]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_sub, e.apply_symm_apply, hfp]
  rw [localLefschetzDet_def, localLefschetzDet_def, hconj, LinearMap.det_conj]

end DiffeoInvariance

end LinearAndDiffeo

/-! ### 3. Concentric Open-Box Cover of a Compact Subset of an Open Set in `ℝ^N` -/

section ConcentricBoxCover

/-- Coordinatewise `L^∞` bound implies Euclidean norm bound `‖z‖ ≤ (N + 1) * c`. -/
private theorem euclidean_norm_le_of_forall_abs_le {N : ℕ}
    (z : EuclideanSpace ℝ (Fin N)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i : Fin N, |z i| ≤ c) :
    ‖z‖ ≤ ((N : ℝ) + 1) * c := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsum : ∑ i : Fin N, ‖z i‖ ^ 2 ≤ ∑ _i : Fin N, c ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (z i), h i]
  have hcard : (∑ _i : Fin N, c ^ 2) = (N : ℝ) * c ^ 2 := by simp
  have hN : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  calc ∑ i : Fin N, ‖z i‖ ^ 2
      ≤ (N : ℝ) * c ^ 2 := by linarith
    _ ≤ ((N : ℝ) + 1) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg c)
    _ = (((N : ℝ) + 1) * c) ^ 2 := by ring

/-- Membership characterization for `listBoxUnion`. -/
private theorem mem_listBoxUnion_iff {N : ℕ} (L : List (OpenBox N))
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ listBoxUnion L ↔ ∃ B ∈ L, x ∈ B.toOpens := by
  induction L with
  | nil => simp [listBoxUnion_nil]
  | cons B L ih =>
    rw [listBoxUnion_cons]
    simp only [Opens.mem_sup, List.mem_cons, exists_eq_or_imp, ih]

/-- The closure of a finite union of open boxes is contained in the union of their closures. -/
private theorem closure_listBoxUnion_subset {N : ℕ} (L : List (OpenBox N)) :
    closure (listBoxUnion L : Set (EuclideanSpace ℝ (Fin N))) ⊆
      ⋃ B ∈ L, closure (B.toOpens : Set (EuclideanSpace ℝ (Fin N))) := by
  induction L with
  | nil => simp [listBoxUnion_nil]
  | cons B L ih =>
    rw [listBoxUnion_cons, Opens.coe_sup, closure_union]
    intro y hy
    rcases hy with hyB | hyL
    · exact Set.mem_iUnion₂.mpr ⟨B, List.mem_cons_self, hyB⟩
    · obtain ⟨B', hB', hyB'⟩ := Set.mem_iUnion₂.mp (ih hyL)
      exact Set.mem_iUnion₂.mpr ⟨B', List.mem_cons_of_mem B hB', hyB'⟩

/-- Axis-aligned open cube centered at `x` with half-side `s > 0`. -/
private def centeredBox {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) {s : ℝ} (hs : 0 < s) :
    OpenBox N where
  lower i := x i - s
  upper i := x i + s
  lt i := by linarith

private theorem mem_centeredBox_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    {s : ℝ} (hs : 0 < s) :
    x ∈ (centeredBox x hs).toOpens :=
  ((centeredBox x hs).mem_toOpens x).mpr fun i ↦ ⟨by dsimp [centeredBox]; linarith,
    by dsimp [centeredBox]; linarith⟩

private theorem closedBall_subset_double_centeredBox {N : ℕ} (x : EuclideanSpace ℝ (Fin N))
    {s : ℝ} (hs : 0 < s) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ closure ((centeredBox x hs).toOpens : Set (EuclideanSpace ℝ (Fin N)))) :
    Metric.closedBall y (s / 2) ⊆
      ((centeredBox x (by linarith : 0 < 2 * s)).toOpens : Set (EuclideanSpace ℝ (Fin N))) := by
  have hcl : ((centeredBox x hs).toOpens : Set (EuclideanSpace ℝ (Fin N))) ⊆
      ⋂ i : Fin N, {z : EuclideanSpace ℝ (Fin N) | x i - s ≤ z i ∧ z i ≤ x i + s} := by
    intro z hz
    rw [Set.mem_iInter]
    intro i
    have hi := ((centeredBox x hs).mem_toOpens z).mp hz i
    exact ⟨le_of_lt hi.1, le_of_lt hi.2⟩
  have hisClosed : IsClosed (⋂ i : Fin N,
      {z : EuclideanSpace ℝ (Fin N) | x i - s ≤ z i ∧ z i ≤ x i + s}) :=
    isClosed_iInter fun i ↦
      (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
        (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
  have hy_box := Set.mem_iInter.mp (closure_minimal hcl hisClosed hy)
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  refine ((centeredBox x (by linarith : 0 < 2 * s)).mem_toOpens z).mpr fun i ↦ ?_
  have hcoord : |z i - y i| ≤ s / 2 := by
    have hle : ‖(z - y) i‖ ≤ ‖z - y‖ := PiLp.norm_apply_le (z - y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
    exact le_trans hle hz
  have habs := abs_le.mp hcoord
  have hyi : x i - s ≤ y i ∧ y i ≤ x i + s := hy_box i
  dsimp [centeredBox]
  exact ⟨by linarith, by linarith⟩

/-- **Concentric open-box cover.** Every compact subset `K` of an open set `W ⊆ ℝ^N` admits finite
unions of open boxes `V ≤ U ⊆ W` with `K ⊆ V` and a uniform `ε₀`-collar around `closure V`. -/
private theorem exists_concentric_box_cover {N : ℕ}
    {K W : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ (LU LV : List (OpenBox N)) (ε₀ : ℝ), 0 < ε₀ ∧
      K ⊆ (listBoxUnion LV : Set (EuclideanSpace ℝ (Fin N))) ∧
      listBoxUnion LV ≤ listBoxUnion LU ∧
      (listBoxUnion LU : Set (EuclideanSpace ℝ (Fin N))) ⊆ W ∧
      ∀ y ∈ closure (listBoxUnion LV : Set (EuclideanSpace ℝ (Fin N))),
        Metric.closedBall y ε₀ ⊆ (listBoxUnion LU : Set (EuclideanSpace ℝ (Fin N))) := by
  classical
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ W :=
    fun x ↦ Metric.isOpen_iff.mp hW x.1 (hKW x.2)
  choose r hr_pos hr_sub using hrad
  let s (x : K) : ℝ := r x / (3 * ((N : ℝ) + 1))
  have hs_pos (x : K) : 0 < s x := div_pos (hr_pos x) (by positivity)
  let BV (x : K) : OpenBox N := centeredBox x.1 (hs_pos x)
  let BU (x : K) : OpenBox N := centeredBox x.1 (by linarith [hs_pos x] : 0 < 2 * s x)
  have hBU_sub (x : K) : (BU x).toOpens.carrier ⊆ W := by
    intro z hz
    refine hr_sub x (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm]
    have hcoord : ∀ i : Fin N, |(z - x.1) i| ≤ 2 * s x := fun i ↦ by
      have hi := ((BU x).mem_toOpens z).mp hz i
      rw [PiLp.sub_apply, abs_le]
      dsimp [BU, centeredBox] at hi
      exact ⟨by linarith, by linarith⟩
    have hnorm := euclidean_norm_le_of_forall_abs_le (z - x.1) (by linarith [hs_pos x]) hcoord
    have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hcalc : ((N : ℝ) + 1) * (2 * s x) = 2 / 3 * r x := by
      dsimp [s]; field_simp [hden]
    linarith [hr_pos x]
  have hcover : K ⊆ ⋃ x : K, ((BV x).toOpens : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_centeredBox_self x (hs_pos ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ((BV x).toOpens : Set _))
    (fun x ↦ (BV x).toOpens.isOpen) hcover
  let LV : List (OpenBox N) := t.toList.map BV
  let LU : List (OpenBox N) := t.toList.map BU
  let ε₀ : ℝ := if h : t.Nonempty then t.inf' h (fun x ↦ s x / 2) else 1
  have hε₀_pos : 0 < ε₀ := by
    by_cases h : t.Nonempty
    · simp only [ε₀, h, ↓reduceDIte, Finset.lt_inf'_iff]
      intro x _; linarith [hs_pos x]
    · simp [ε₀, h]
  have hε₀_le : ∀ x ∈ t, ε₀ ≤ s x / 2 := fun x hx ↦ by
    have hne : t.Nonempty := ⟨x, hx⟩
    simp only [ε₀, hne, ↓reduceDIte]
    exact Finset.inf'_le (f := fun x ↦ s x / 2) hx
  refine ⟨LU, LV, ε₀, hε₀_pos, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hz)
    exact (mem_listBoxUnion_iff LV z).mpr
      ⟨BV x, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, hzx⟩
  · intro z hz
    obtain ⟨B, hB, hzB⟩ := (mem_listBoxUnion_iff LV z).mp hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    have hzBU : z ∈ (BU x).toOpens := ((BU x).mem_toOpens z).mpr fun i ↦ by
      have hi := ((BV x).mem_toOpens z).mp hzB i
      dsimp [BV, BU, centeredBox] at hi ⊢
      exact ⟨by linarith [hs_pos x], by linarith [hs_pos x]⟩
    exact (mem_listBoxUnion_iff LU z).mpr ⟨BU x, List.mem_map.mpr ⟨x, hx, rfl⟩, hzBU⟩
  · intro z hz
    obtain ⟨B, hB, hzB⟩ := (mem_listBoxUnion_iff LU z).mp hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
    exact hBU_sub x hzB
  · intro y hy z hz
    obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.mp (closure_listBoxUnion_subset LV hy)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hB
    have hz_half : z ∈ Metric.closedBall y (s x / 2) :=
      Metric.closedBall_subset_closedBall (hε₀_le x (Finset.mem_toList.mp hx)) hz
    have hzBU := closedBall_subset_double_centeredBox x.1 (hs_pos x) hyB hz_half
    exact (mem_listBoxUnion_iff LU z).mpr ⟨BU x, List.mem_map.mpr ⟨x, hx, rfl⟩, hzBU⟩

end ConcentricBoxCover

/-! ### 4. Tubular Lift to Box Unions and Main Theorem -/

section MainProof

/-- **Atiyah–Bott de Rham Lefschetz fixed-point theorem** for a nonempty closed smooth manifold
modeled on `𝓘(ℝ, E)`. -/
private theorem atiyahBott_deRham_lefschetz_fixedPoint_modelSpace
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Nonempty M]
    (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt 𝓘(ℝ, E) f x.1)
    (s : Finset {x // f x = x}) (hs : ∀ x : {x // f x = x}, x ∈ s) :
    (∀ k, FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, E) M k)) ∧
      deRhamLefschetzNumber 𝓘(ℝ, E) f hf =
        ∑ x ∈ s, (localLefschetzSign 𝓘(ℝ, E) f x : ℝ) := by
  obtain ⟨N, ⟨emb⟩⟩ :=
    SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨W, hW_open, hrange_W, _, r, hr_smooth, hr_emb⟩ :=
    SmoothEmbedding.exists_contMDiffOn_retraction emb isOpen_univ (subset_univ _)
  obtain ⟨LU, LV, ε₀, hε₀, hK_V, hVU, hU_W, hball⟩ :=
    exists_concentric_box_cover (isCompact_range emb.contMDiff.continuous) hW_open hrange_W
  let U := listBoxUnion LU
  let V := listBoxUnion LV
  let rU : U → M := fun u ↦ r u.1
  have hrU : ContMDiff (𝓡 N) 𝓘(ℝ, E) ∞ rU :=
    hr_smooth.comp_contMDiff contMDiff_subtype_val fun u ↦ hU_W u.2
  let iV : M → V := fun x ↦ ⟨emb x, hK_V ⟨x, rfl⟩⟩
  have hiV : ContMDiff 𝓘(ℝ, E) (𝓡 N) ∞ iV :=
    (ContMDiff.subtypeVal_comp_iff V iV).mp emb.contMDiff
  let iU : M → U := fun x ↦ Opens.inclusion hVU (iV x)
  have hiU : ContMDiff 𝓘(ℝ, E) (𝓡 N) ∞ iU := (contMDiff_inclusion hVU).comp hiV
  have hrU_iU : ∀ x : M, rU (iU x) = x := hr_emb
  let F : U → V := fun u ↦ iV (f (rU u))
  have hF : ContMDiff (𝓡 N) (𝓡 N) ∞ F := hiV.comp (hf.comp hrU)
  let Ftilde : U → U := boxSelfMap hVU F
  have hFtilde : ContMDiff (𝓡 N) (𝓡 N) ∞ Ftilde := contMDiff_boxSelfMap hVU F hF
  have hFtilde_eq : Ftilde = iU ∘ f ∘ rU := funext fun u ↦ boxSelfMap_apply hVU F u
  -- 1. Cohomology finite-dimensionality via surjectivity of `iU^* : H^k(U) → H^k(M)`.
  have hret_coh (k : ℕ) :
      (deRhamCohomology.map iU hiU k).comp (deRhamCohomology.map rU hrU k) = LinearMap.id := by
    rw [← deRhamCohomology.map_comp iU rU hiU hrU k]
    have hcomp : rU ∘ iU = id := funext hrU_iU
    simpa only [hcomp] using deRhamCohomology.map_id (I := 𝓘(ℝ, E)) (M := M) k
  have hfdM : ∀ k, FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, E) M k) := fun k ↦ by
    have _ := finiteDimensional_deRhamCohomology_listBoxUnion LU k
    have hsurj : Function.Surjective (deRhamCohomology.map iU hiU k) := fun c ↦
      ⟨deRhamCohomology.map rU hrU k c, LinearMap.congr_fun (hret_coh k) c⟩
    exact Module.Finite.of_surjective (deRhamCohomology.map iU hiU k) hsurj
  -- 2. Dimension bound `finrank ℝ E ≤ N` from `drU ∘ diU = id`.
  have hdim_le : Module.finrank ℝ E ≤ N := by
    let x₀ : M := Classical.arbitrary M
    have hleft (v : TangentSpace 𝓘(ℝ, E) x₀) :
        mfderiv (𝓡 N) 𝓘(ℝ, E) rU (iU x₀) (mfderiv 𝓘(ℝ, E) (𝓡 N) iU x₀ v) = v := by
      have hcomp := mfderiv_comp_apply_of_eq (rfl : iU x₀ = iU x₀)
        (hrU.mdifferentiableAt (by simp)) (hiU.mdifferentiableAt (by simp)) v
      have hid : rU ∘ iU = id := funext hrU_iU
      rw [hid, mfderiv_id] at hcomp
      exact hcomp.symm
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 N) iU x₀).toLinearMap :=
      fun v₁ v₂ hv ↦ by
        rw [← hleft v₁, ← hleft v₂]
        exact congrArg (mfderiv (𝓡 N) 𝓘(ℝ, E) rU (iU x₀)) hv
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [finrank_euclideanSpace_fin] using hle
  -- 3. Trace equality `tr(Ftilde^* | H^q(U)) = tr(f^* | H^q(M))` for all `q`.
  have htr_eq (q : ℕ) :
      LinearMap.trace ℝ (deRhamCohomology (𝓡 N) U q) (deRhamCohomology.map Ftilde hFtilde q) =
        LinearMap.trace ℝ (deRhamCohomology 𝓘(ℝ, E) M q) (deRhamCohomology.map f hf q) := by
    have _ := finiteDimensional_deRhamCohomology_listBoxUnion LU q
    have _ := hfdM q
    have hfac : deRhamCohomology.map Ftilde hFtilde q =
        (deRhamCohomology.map rU hrU q).comp
          ((deRhamCohomology.map f hf q).comp (deRhamCohomology.map iU hiU q)) := by
      rw [← deRhamCohomology.map_comp f iU hf hiU q,
        ← deRhamCohomology.map_comp rU (iU ∘ f) hrU (hiU.comp hf) q]
      simp only [hFtilde_eq, Function.comp_assoc]
    rw [hfac, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hret_coh q, LinearMap.comp_id]
  -- 4. Fixed-point correspondence and local determinant equality.
  have hfix_img (x : {x // f x = x}) : Ftilde (iU x.1) = iU x.1 := by
    rw [hFtilde_eq]
    simp only [Function.comp_apply, hrU_iU, x.2]
  have hfix_ret (u : {u : U // Ftilde u = u}) : f (rU u.1) = rU u.1 ∧ iU (rU u.1) = u.1 := by
    have hu : iU (f (rU u.1)) = u.1 := (congrFun hFtilde_eq u.1).symm.trans u.2
    have hf_r : f (rU u.1) = rU u.1 := by
      have := congrArg rU hu
      rwa [hrU_iU] at this
    exact ⟨hf_r, by rwa [hf_r] at hu⟩
  have hdet_eq (x : {x // f x = x}) :
      localLefschetzDet (𝓡 N) Ftilde ⟨iU x.1, hfix_img x⟩ =
        localLefschetzDet 𝓘(ℝ, E) f x := by
    let ιL : TangentSpace 𝓘(ℝ, E) x.1 →ₗ[ℝ] TangentSpace (𝓡 N) (iU x.1) :=
      (mfderiv 𝓘(ℝ, E) (𝓡 N) iU x.1).toLinearMap
    let πL : TangentSpace (𝓡 N) (iU x.1) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x.1 :=
      (mfderiv (𝓡 N) 𝓘(ℝ, E) rU (iU x.1)).toLinearMap
    have hπι : πL.comp ιL = LinearMap.id := LinearMap.ext fun v ↦ by
      have hcomp := mfderiv_comp_apply_of_eq (rfl : iU x.1 = iU x.1)
        (hrU.mdifferentiableAt (by simp)) (hiU.mdifferentiableAt (by simp)) v
      have hid : rU ∘ iU = id := funext hrU_iU
      rw [hid, mfderiv_id] at hcomp
      exact hcomp.symm
    have hfp_eq : fixedPointDerivative (𝓡 N) Ftilde ⟨iU x.1, hfix_img x⟩ =
        ιL.comp ((fixedPointDerivative 𝓘(ℝ, E) f x).comp πL) := by
      ext v
      rw [fixedPointDerivative_apply]
      have h1 : mfderiv (𝓡 N) 𝓘(ℝ, E) (f ∘ rU) (iU x.1) v =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x.1 (mfderiv (𝓡 N) 𝓘(ℝ, E) rU (iU x.1) v) :=
        mfderiv_comp_apply_of_eq (hrU_iU x.1) (hf.mdifferentiableAt (by simp))
          (hrU.mdifferentiableAt (by simp)) v
      have hfrU : MDifferentiableAt (𝓡 N) 𝓘(ℝ, E) (f ∘ rU) (iU x.1) :=
        (hf.comp hrU).mdifferentiableAt (by simp)
      have h2 : mfderiv (𝓡 N) (𝓡 N) (iU ∘ f ∘ rU) (iU x.1) v =
          mfderiv 𝓘(ℝ, E) (𝓡 N) iU x.1
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x.1 (mfderiv (𝓡 N) 𝓘(ℝ, E) rU (iU x.1) v)) := by
        have hcomp := mfderiv_comp_apply_of_eq
          (by simp [hrU_iU, x.2] : (f ∘ rU) (iU x.1) = x.1)
          (hiU.mdifferentiableAt (by simp)) hfrU v
        rwa [h1] at hcomp
      have h3 : mfderiv (𝓡 N) (𝓡 N) Ftilde (iU x.1) v =
          mfderiv (𝓡 N) (𝓡 N) (iU ∘ f ∘ rU) (iU x.1) v := by
        rw [hFtilde_eq]
      rw [h3, h2]
      change mfderiv 𝓘(ℝ, E) (𝓡 N) iU x.1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x.1 (πL v)) =
        mfderiv 𝓘(ℝ, E) (𝓡 N) iU x.1 (fixedPointDerivative 𝓘(ℝ, E) f x (πL v))
      rw [fixedPointDerivative_apply]
    rw [localLefschetzDet_def, localLefschetzDet_def, hfp_eq]
    exact det_id_sub_comp_of_leftInverse (fixedPointDerivative 𝓘(ℝ, E) f x) ιL πL hπι
  have hnd_box : ∀ u : {u : U // Ftilde u = u}, IsNondegenerateFixedPt (𝓡 N) Ftilde u.1 := by
    intro u
    obtain ⟨hf_r, hiU_r⟩ := hfix_ret u
    let x : {x // f x = x} := ⟨rU u.1, hf_r⟩
    have hu_eq : u = ⟨iU x.1, hfix_img x⟩ := Subtype.ext hiU_r.symm
    rw [hu_eq]
    refine (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨iU x.1, hfix_img x⟩
      (hFtilde.mdifferentiableAt (by simp))).mpr ?_
    rw [hdet_eq x]
    exact (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero x
      (hf.mdifferentiableAt (by simp))).mp (hnd x)
  -- 5. Combine trace truncation and `boxLefschetz_trace_eq_sum_signs`.
  refine ⟨hfdM, ?_⟩
  have hbox := boxLefschetz_trace_eq_sum_signs LU LV hVU hε₀ hball F hF hnd_box
  have hsum_lhs : deRhamLefschetzNumber 𝓘(ℝ, E) f hf =
      ∑ q ∈ Finset.range (N + 1), (-1 : ℝ) ^ q *
        LinearMap.trace ℝ (deRhamCohomology (𝓡 N) U q)
          (deRhamCohomology.map Ftilde hFtilde q) := by
    rw [deRhamLefschetzNumber_def]
    simp_rw [htr_eq]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdim_le)) fun q _ hq ↦ ?_
    have hgt : Module.finrank ℝ E < q := by
      rw [Finset.mem_range] at hq
      omega
    have _ : Subsingleton (deRhamCohomology 𝓘(ℝ, E) M q) :=
      subsingleton_deRhamCohomology_of_finrank_lt 𝓘(ℝ, E) M hgt
    have hzero : deRhamCohomology.map f hf q = 0 :=
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hzero, map_zero, mul_zero]
  rw [hsum_lhs, hbox]
  let finFix := finite_fixedPoints_boxSelfMap hVU (isCompact_closure_listBoxUnion LV)
    hε₀ hball F hF hnd_box
  refine (Finset.sum_nbij
    (fun x : {x // f x = x} ↦
      (⟨iU x.1, (Set.Finite.mem_toFinset finFix).mpr (hfix_img x)⟩ :
        {u // u ∈ finFix.toFinset}))
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun x₁ _ x₂ _ h ↦ Subtype.ext <| by
      have hv : iU x₁.1 = iU x₂.1 := congrArg Subtype.val h
      have := congrArg rU hv
      rwa [hrU_iU, hrU_iU] at this)
    (fun u _ ↦ by
      have hu_fix : Ftilde u.1 = u.1 := (Set.Finite.mem_toFinset finFix).mp u.2
      obtain ⟨hf_r, hiU_r⟩ := hfix_ret ⟨u.1, hu_fix⟩
      refine ⟨⟨rU u.1, hf_r⟩, hs ⟨rU u.1, hf_r⟩, Subtype.ext hiU_r⟩)
    (fun x _ ↦ ?_)).symm
  congr 1
  have hd : localLefschetzDet (𝓡 N) (boxSelfMap hVU F) ⟨iU x.1, hfix_img x⟩ =
      localLefschetzDet 𝓘(ℝ, E) f x := hdet_eq x
  rw [localLefschetzSign_def, localLefschetzSign_def, hd]

/-- Complete proof under standard Lean axioms of the Atiyah–Bott de Rham Lefschetz fixed-point
theorem on any
closed smooth manifold `M`, parameterized by any finset containing all fixed points of `f`. -/
theorem atiyahBott_deRham_lefschetz_fixedPoint_proof
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] (f : M → M) (hf : ContMDiff I I ∞ f)
    (hnd : ∀ x : {x // f x = x}, IsNondegenerateFixedPt I f x.1)
    (s : Finset {x // f x = x}) (hs : ∀ x : {x // f x = x}, x ∈ s) :
    (∀ k, FiniteDimensional ℝ (deRhamCohomology I M k)) ∧
      deRhamLefschetzNumber I f hf =
        ∑ x ∈ s, (localLefschetzSign I f x : ℝ) := by
  rcases isEmpty_or_nonempty M with hEmpty | hNonempty
  · have hsub : ∀ k, Subsingleton (deRhamCohomology I M k) := fun k ↦
      ⟨fun a b ↦ by
        obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I k a
        obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I k b
        exact congrArg _ (Subtype.ext (Subtype.ext (funext fun x ↦ hEmpty.elim x)))⟩
    refine ⟨fun k ↦ by have _ := hsub k; infer_instance, ?_⟩
    have hlhs : deRhamLefschetzNumber I f hf = 0 := by
      rw [deRhamLefschetzNumber_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have _ := hsub k
      have hzero : deRhamCohomology.map f hf k = 0 :=
        LinearMap.ext fun _ ↦ Subsingleton.elim _ _
      rw [hzero, map_zero, mul_zero]
    have hrhs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hEmpty.false x.1
    rw [hlhs, hrhs, Finset.sum_empty]
  · classical
    let Φ := interiorModelDiffeomorph I (M := M)
    let f' : InteriorModel I M → InteriorModel I M := Φ ∘ f ∘ Φ.symm
    have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f' :=
      (Φ.contMDiff.comp hf).comp Φ.symm.contMDiff
    have hnd' : ∀ y : {y // f' y = y}, IsNondegenerateFixedPt 𝓘(ℝ, E) f' y.1 := fun y ↦ by
      let x : {x // f x = x} := ⟨Φ.symm y.1, by
        have hy := y.2
        have := congrArg Φ.symm hy
        simpa [f'] using this⟩
      have hy_eq : y = ⟨Φ x.1, by simp [f', x.2]⟩ := Subtype.ext (by simp [x])
      rw [hy_eq]
      refine (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero _
        (hf'.mdifferentiableAt (by simp))).mpr ?_
      rw [localLefschetzDet_diffeomorph_conj I 𝓘(ℝ, E) Φ f hf x]
      exact (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero x
        (hf.mdifferentiableAt (by simp))).mp (hnd x)
    let mapFix : {x // f x = x} → {y // f' y = y} := fun x ↦ ⟨Φ x.1, by simp [f', x.2]⟩
    let s' : Finset {y // f' y = y} := s.image mapFix
    have hs' : ∀ y : {y // f' y = y}, y ∈ s' := fun y ↦ by
      let x : {x // f x = x} := ⟨Φ.symm y.1, by
        have := congrArg Φ.symm y.2
        simpa [f'] using this⟩
      exact Finset.mem_image.mpr ⟨x, hs x, Subtype.ext (by simp [mapFix, x])⟩
    obtain ⟨hfd', htr'⟩ :=
      atiyahBott_deRham_lefschetz_fixedPoint_modelSpace f' hf' hnd' s' hs'
    have hfd : ∀ k, FiniteDimensional ℝ (deRhamCohomology I M k) := fun k ↦ by
      have _ := hfd' k
      exact Module.Finite.equiv (deRhamCohomology.equivOfDiffeomorph Φ k)
    refine ⟨hfd, ?_⟩
    rw [deRhamLefschetzNumber_diffeomorph_conj I 𝓘(ℝ, E) Φ f hf hfd', htr']
    refine (Finset.sum_nbij mapFix
      (fun x hx ↦ Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (fun x₁ _ x₂ _ h ↦ Subtype.ext (Φ.injective (congrArg Subtype.val h)))
      (fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨x, hx, rfl⟩)
      (fun x _ ↦ ?_)).symm
    congr 1
    have hd : localLefschetzDet 𝓘(ℝ, E) f' (mapFix x) = localLefschetzDet I f x :=
      localLefschetzDet_diffeomorph_conj I 𝓘(ℝ, E) Φ f hf x
    rw [localLefschetzSign_def, localLefschetzSign_def, hd]

end MainProof

end TauCeti
