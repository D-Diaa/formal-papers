module

public import PaperLib.Geometry.GeometricFlowsMinMax.PerelmanEntropy
public import PaperLib.Geometry.GeometricFlowsMinMax.SpherePinching
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Parabolic Scaling of Perelman's Entropy, $\mu$-Functional, and $\kappa$-Noncollapsing

Building on Perelman's $\mathcal{W}$-entropy (`TauCeti.Manifold.perelmanWFunctional`) and the
metric-indexed manifold carrier `TauCeti.WithMetric`, this module formalizes Perelman's unit-mass
normalization and $\mu$-functional, constant-rescaling volume scaling, Riemannian isometry
invariance across arbitrary finite-dimensional model spaces, parabolic homothety and
diffeomorphism invariance of $(\mathcal{W}, \mu)$, and Perelman's local $\kappa$-noncollapsing
predicate with (under standard Lean axioms) Euclidean witnesses.

## Main declarations

- `TauCeti.Manifold.IsPerelmanNormalized`, `TauCeti.Manifold.perelmanMuFunctional`
- `TauCeti.Manifold.riemannianVolume_rescale_const`,
  `TauCeti.Manifold.riemannianVolume_withMetric_rescale_const`
- `TauCeti.Manifold.perelmanWFunctional_comp_isometry`,
  `TauCeti.Manifold.isPerelmanNormalized_comp_isometry_iff`,
  `TauCeti.Manifold.perelmanMuFunctional_eq_of_isometry`
- `TauCeti.Manifold.perelmanWFunctional_rescale_pullback`,
  `TauCeti.Manifold.isPerelmanNormalized_rescale_pullback_iff`,
  `TauCeti.Manifold.perelmanMuFunctional_rescale_pullback`
- `TauCeti.Manifold.IsKappaNoncollapsed`
- `TauCeti.Manifold.isPerelmanNormalized_gaussianConjugatePotential`,
  `TauCeti.Manifold.not_isPerelmanNormalized_zero_real`,
  `TauCeti.Manifold.isKappaNoncollapsed_real`,
  `TauCeti.Manifold.not_isKappaNoncollapsed_real_three`
-/

@[expose] public section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti.WithMetric Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Unit-mass normalization and Perelman's $\mu$-functional -/

section NormalizationAndMu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Perelman unit-mass normalization**: $f \in C^\infty(M)$ has $\mu_g$-integrable conjugate-heat
density $(4\pi\tau)^{-n/2} e^{-f}$ and $\mathcal{W}$-density with total mass $1$. -/
def IsPerelmanNormalized (f : M → ℝ) (τ : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
    Integrable (fun x ↦ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x))
      (riemannianVolume I M) ∧
    Integrable (perelmanWDensity I f τ) (riemannianVolume I M) ∧
    ∫ x, (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
      ∂riemannianVolume I M = 1

theorem isPerelmanNormalized_def (f : M → ℝ) (τ : ℝ) :
    IsPerelmanNormalized I M f τ =
      (ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
        Integrable (fun x ↦ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x))
          (riemannianVolume I M) ∧
        Integrable (perelmanWDensity I f τ) (riemannianVolume I M) ∧
        ∫ x, (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
          ∂riemannianVolume I M = 1) := rfl

@[grind =] theorem isPerelmanNormalized_iff {f : M → ℝ} {τ : ℝ} :
    IsPerelmanNormalized I M f τ ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
        Integrable (fun x ↦ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x))
          (riemannianVolume I M) ∧
        Integrable (perelmanWDensity I f τ) (riemannianVolume I M) ∧
        ∫ x, (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
          ∂riemannianVolume I M = 1 := Iff.rfl

/-- **Perelman's $\mu$-functional**:
$\mu_g(\tau) = \inf\{\mathcal{W}_g(f, \tau) \mid \mathrm{IsPerelmanNormalized}(f, \tau)\}$. -/
def perelmanMuFunctional (τ : ℝ) : ℝ :=
  sInf ((fun f : M → ℝ ↦ perelmanWFunctional I f τ) '' {f : M → ℝ | IsPerelmanNormalized I M f τ})

theorem perelmanMuFunctional_def (τ : ℝ) :
    perelmanMuFunctional I M τ =
      sInf ((fun f : M → ℝ ↦ perelmanWFunctional I f τ) ''
        {f : M → ℝ | IsPerelmanNormalized I M f τ}) := rfl

variable {I M} in
/-- Every normalized test potential upper-bounds $\mu_g(\tau)$ when values are bounded below. -/
theorem perelmanMuFunctional_le {f : M → ℝ} {τ : ℝ} (hf : IsPerelmanNormalized I M f τ)
    (hbdd : BddBelow ((fun u : M → ℝ ↦ perelmanWFunctional I u τ) ''
      {u : M → ℝ | IsPerelmanNormalized I M u τ})) :
    perelmanMuFunctional I M τ ≤ perelmanWFunctional I f τ := csInf_le hbdd ⟨f, hf, rfl⟩

end NormalizationAndMu

/-! ### 2. Constant-rescaling volume law and Riemannian isometry invariance -/

section VolumeScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]

/-- Constant-rescaling volume law on `TauCeti.WithMetric`: multiplying $g$ by $c > 0$ scales the
Riemannian volume by $c^{n/2}$ (transported along the identity between metric-indexed copies). -/
theorem riemannianVolume_withMetric_rescale_const
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    riemannianVolume I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) / 2)) •
        (riemannianVolume I (WithMetric g)).map
          fun x ↦ WithMetric.toWithMetric
            (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x.ofWithMetric := by
  rw [WithMetric.riemannianVolume_rescale, withDensity_const, Measure.map_smul]
  exact (WithMetric.continuous_toWithMetric.comp
    WithMetric.continuous_ofWithMetric).measurable.aemeasurable

/-- **Constant-rescaling law for Riemannian volume**: multiplying a metric $g$ on $M$ by $c > 0$
scales `riemannianVolume I M` by $c^{n/2}$. -/
theorem riemannianVolume_rescale_const [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        instIsContinuousRiemannianBundle
          (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toContinuousRiemannianMetric
      riemannianVolume I M) =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) / 2)) •
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
          let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
            instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
          riemannianVolume I M) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hm₁ := (WithMetric.measurePreserving_ofWithMetric g').map_eq
  have hm₂ := (WithMetric.measurePreserving_ofWithMetric g).map_eq
  have hι : Measurable (fun x : WithMetric g ↦ WithMetric.toWithMetric g' x.ofWithMetric) :=
    (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
  have hmap : Measure.map (WithMetric.ofWithMetric : WithMetric g' → M)
      (riemannianVolume I (WithMetric g')) =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) / 2)) •
        Measure.map (WithMetric.ofWithMetric : WithMetric g → M)
          (riemannianVolume I (WithMetric g)) := by
    rw [riemannianVolume_withMetric_rescale_const g hc, Measure.map_smul,
      Measure.map_map WithMetric.continuous_ofWithMetric.measurable hι]
    · rfl
    · exact WithMetric.continuous_ofWithMetric.measurable.aemeasurable
  exact hm₁.symm.trans (hmap.trans (congrArg _ hm₂))

end VolumeScaling

section IsometryInvariance

open _root_.FiberBundle Riemannian.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private theorem chartVolumeDensity_eq_abs_det_mul_of_isometry [IsManifold I 1 M] [IsManifold J 1 N]
    (Φ : RiemannianIsometry I J M N) (A : E ≃L[ℝ] F) {α x : M} {β : N}
    (hxα : x ∈ (chartAt H α).source) (hxβ : Φ x ∈ (chartAt H' β).source) :
    chartVolumeDensity (I := I) α x =
      |(A.symm.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
          mfderiv I J Φ x ∘L
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x) :
            E →L[ℝ] E).det| *
        |(Module.finBasis ℝ F).det
          (((Module.finBasis ℝ E).map A.toLinearEquiv).reindex
            (finCongr A.toLinearEquiv.finrank_eq))| *
        chartVolumeDensity (I := J) β (Φ x) := by
  have hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxα
  have hβ : Φ x ∈ (trivializationAt F (TangentSpace J) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxβ
  set bE := Module.finBasis ℝ E; set bF := Module.finBasis ℝ F
  set e : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ F) :=
    finCongr A.toLinearEquiv.finrank_eq
  set cF := (bE.map A.toLinearEquiv).reindex e
  set bα := (trivializationAt E (TangentSpace I) α).basisAt bE hα
  set bβ := (trivializationAt F (TangentSpace J) β).basisAt bF hβ
  set bβ' := (trivializationAt F (TangentSpace J) β).basisAt cF hβ
  set L : E →L[ℝ] E := A.symm.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
    mfderiv I J Φ x ∘L mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)
  have hmat₁ : LinearMap.toMatrix bα bβ' (mfderiv I J Φ x).toLinearMap =
      (LinearMap.toMatrix bE bE L.toLinearMap).submatrix e.symm id := by
    ext k i
    simp only [Matrix.submatrix_apply, id_eq, LinearMap.toMatrix_apply, bα, bβ', cF,
      Trivialization.basisAt, Module.Basis.map_apply, Module.Basis.map_repr,
      Module.Basis.repr_reindex_apply, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_apply]
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
      ← Trivialization.symmL_apply (R := ℝ) _ hα, TangentBundle.symmL_trivializationAt hxα,
      TangentBundle.continuousLinearMapAt_trivializationAt hxβ]
    rfl
  have hmat₂ : bβ.toMatrix bβ' = bF.toMatrix cF := by
    ext k i
    simp only [bβ, bβ', Trivialization.basisAt, Module.Basis.toMatrix_apply, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_symm_apply,
      (trivializationAt F (TangentSpace J) β).apply_mk_symm hβ]
  have hmat : LinearMap.toMatrix bα bβ (mfderiv I J Φ x).toLinearMap =
      (bF.toMatrix cF) * (LinearMap.toMatrix bE bE L.toLinearMap).submatrix e.symm id := by
    rw [← hmat₁, ← hmat₂, ← LinearMap.toMatrix_id_eq_basis_toMatrix, ← LinearMap.toMatrix_comp,
      LinearMap.id_comp]
  have hform : innerₗ (TangentSpace I x) = LinearMap.BilinForm.comp
      (innerₗ (TangentSpace J (Φ x))) (mfderiv I J Φ x).toLinearMap
      (mfderiv I J Φ x).toLinearMap := by ext v w; simp [Φ.inner_mfderiv]
  have hsub_det : ((LinearMap.toMatrix bα bβ (mfderiv I J Φ x).toLinearMap).submatrix e id).det =
      bF.det cF * L.det := by
    have hm : ((bF.toMatrix cF) *
        (LinearMap.toMatrix bE bE L.toLinearMap).submatrix e.symm id).submatrix e id =
        ((bF.toMatrix cF).submatrix e e) * (LinearMap.toMatrix bE bE L.toLinearMap) := by
      ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply]
    rw [hmat, hm, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Module.Basis.det_apply,
      LinearMap.det_toMatrix, ContinuousLinearMap.det]
  have hdet : (chartGramMatrix (I := I) α x).det =
      (L.det * bF.det cF) ^ 2 * (chartGramMatrix (I := J) β (Φ x)).det := by
    have hgram_eq : chartGramMatrix (I := I) α x =
        Matrix.transpose ((LinearMap.toMatrix bα bβ (mfderiv I J Φ x).toLinearMap).submatrix e id) *
          ((chartGramMatrix (I := J) β (Φ x)).submatrix e e) *
          ((LinearMap.toMatrix bα bβ (mfderiv I J Φ x).toLinearMap).submatrix e id) := by
      rw [chartGramMatrix_eq_toMatrix α hα, chartGramMatrix_eq_toMatrix β hβ, hform,
        LinearMap.BilinForm.toMatrix_comp bβ bα]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
      rw [← Equiv.sum_comp e]
    rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hsub_det,
      Matrix.det_submatrix_equiv_self]
    ring
  rw [chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    chartVolumeDensity_def]

private theorem chartRiemannianVolume_image_of_isometry [IsManifold I 1 M] [IsManifold J 1 N]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) (A : E ≃L[ℝ] F) {α : M} {β : N} {s : Set M}
    (hs : MeasurableSet s) (hΦs : MeasurableSet (Φ '' s))
    (hsα : s ⊆ (chartAt H α).source) (hsβ : MapsTo Φ s (chartAt H' β).source) :
    chartRiemannianVolume (I := J) β (Φ '' s) = chartRiemannianVolume (I := I) α s := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE
  let _ : MeasurableSpace F := extChartAtMeasurableSpaceE
  let _ : BorelSpace F := extChartAtBorelSpaceE
  have hsα' : s ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have hsβ' : Φ '' s ⊆ (extChartAt J β).source := by
    rw [extChartAt_source]; exact hsβ.image_subset
  rw [chartRiemannianVolume_apply β hΦs, chartRiemannianVolume_apply α hs,
    inter_eq_left.2 hsα', inter_eq_left.2 hsβ']
  set bE := Module.finBasis ℝ E; set bF := Module.finBasis ℝ F
  set e : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ F) :=
    finCongr A.toLinearEquiv.finrank_eq
  set cF := (bE.map A.toLinearEquiv).reindex e
  have hdet_ne : bF.det cF ≠ 0 := (bF.isUnit_det cF).ne_zero
  have hhaar : bF.addHaar = (|bF.det cF|).toNNReal • Measure.map A bE.addHaar := by
    rw [Module.Basis.map_addHaar, ← Module.Basis.addHaar_reindex _ e]
    have hc : cF.addHaar = (|bF.det cF|⁻¹).toNNReal • bF.addHaar := by
      rw [Module.Basis.addHaar_eq_iff, smul_apply, Module.Basis.coe_parallelepiped,
        Measure.addHaar_parallelepiped, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal.eq_1,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [hdet_ne]
    rw [hc, smul_smul, ← Real.toNNReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hdet_ne), Real.toNNReal_one, one_smul]
  have hA : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  set B := extChartAt J β '' (Φ '' s); set S := extChartAt I α '' s
  have hS : MeasurableSet S := hs.image_extChartAt α hsα'
  have hS_range : S ⊆ range I := (image_mono hsα').trans
    ((extChartAt I α).image_source_eq_target.subset.trans (extChartAt_target_subset_range α))
  rw [hhaar, Measure.restrict_smul, lintegral_smul_measure, hA.restrict_map, hA.lintegral_map]
  let h : E → E := A.symm ∘ extChartAt J β ∘ Φ ∘ (extChartAt I α).symm
  have him : h '' S = A ⁻¹' B := by
    ext z; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simp only [h, Function.comp_apply, (extChartAt I α).left_inv (hsα' hx), mem_preimage,
        ContinuousLinearEquiv.apply_symm_apply]
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨extChartAt I α x, mem_image_of_mem _ hx, ?_⟩
      simp only [h, Function.comp_apply, (extChartAt I α).left_inv (hsα' hx)]
      exact A.injective (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy)
  have hinjh : InjOn h S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ heq
    simp only [h, Function.comp_apply, (extChartAt I α).left_inv (hsα' hx),
      (extChartAt I α).left_inv (hsα' hx')] at heq
    rw [Φ.injective ((extChartAt J β).injOn (hsβ' (mem_image_of_mem Φ hx))
      (hsβ' (mem_image_of_mem Φ hx')) (A.symm.injective heq))]
  have hderiv (x : M) (hx : x ∈ s) :
      HasFDerivWithinAt h
        (A.symm.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
          mfderiv I J Φ x ∘L
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x) :
            E →L[ℝ] E) (range I) (extChartAt I α x) :=
    A.symm.hasFDerivAt.comp_hasFDerivWithinAt _
      ((Φ.mdifferentiableAt x).hasMFDerivAt.hasFDerivWithinAt_of_mem_source (hsα hx) (hsβ hx))
  rw [← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul bE.addHaar hS
    (f' := fun z ↦ fderivWithin ℝ h (range I) z)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hderiv x hx).differentiableWithinAt.hasFDerivWithinAt.mono hS_range)
    hinjh, ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun hS ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only [Function.comp_apply]
  rw [(hderiv x hx).fderivWithin (I.uniqueDiffOn _ (hS_range (mem_image_of_mem _ hx))),
    (extChartAt I α).left_inv (hsα' hx)]
  simp only [h, Function.comp_apply, (extChartAt I α).left_inv (hsα' hx),
    ContinuousLinearEquiv.apply_symm_apply,
    (extChartAt J β).left_inv (hsβ' (mem_image_of_mem Φ hx))]
  rw [chartVolumeDensity_eq_abs_det_mul_of_isometry Φ A (hsα hx) (hsβ hx),
    ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal.eq_1]
  ring

/-- **Isometry invariance of Riemannian volume across arbitrary model spaces**: any smooth
Riemannian isometry $\Phi : M \to N$ preserves the Riemannian volume measure. -/
theorem measurePreserving_riemannianVolume_of_isometry [IsManifold I 1 M] [IsManifold J 1 N]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) :
    MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume J N) := by
  rcases isEmpty_or_nonempty M with hEmpty | hne
  · have : IsEmpty N := Φ.symm.toEquiv.isEmpty
    exact ⟨Φ.toDiffeomorph.toHomeomorph.measurable, Subsingleton.elim _ _⟩
  · obtain ⟨x₀⟩ := hne
    let A : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq
      (Φ.mfderivToLinearIsometryEquiv x₀).toLinearEquiv.finrank_eq
    let ψ : M ≃ₜ N := Φ.toDiffeomorph.toHomeomorph
    refine ⟨ψ.measurable, eq_riemannianVolume_iff.2 fun β ↦ ?_⟩
    set S := (chartAt H' β).source
    have hS : MeasurableSet S := (chartAt H' β).open_source.measurableSet
    change (Measure.map ψ (riemannianVolume I M)).restrict S = _
    rw [Measure.restrict_map ψ.measurable hS]
    suffices h : (riemannianVolume I M).restrict (ψ ⁻¹' S) =
        (chartRiemannianVolume (I := J) β).map ψ.symm by
      rw [h, Measure.map_map ψ.measurable ψ.symm.measurable, ψ.self_comp_symm, Measure.map_id]
    obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
      (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
    refine Measure.ext_of_biUnion_eq_univ ht hcover fun α _ ↦ ?_
    ext s hs
    have hsα : MeasurableSet (s ∩ (chartAt H α).source) :=
      hs.inter (chartAt H α).open_source.measurableSet
    have hA : MeasurableSet (s ∩ (chartAt H α).source ∩ ψ ⁻¹' S) :=
      hsα.inter (hS.preimage ψ.measurable)
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Measure.restrict_apply hsα,
      Measure.map_apply ψ.symm.measurable hsα, ← chartRiemannianVolume_restrict_source β,
      Measure.restrict_apply' hS, Homeomorph.preimage_symm, ← image_inter_preimage,
      riemannianVolume_apply_of_subset (inter_subset_left.trans inter_subset_right)]
    exact (chartRiemannianVolume_image_of_isometry Φ A hA
      (by
        change MeasurableSet (ψ '' _)
        rw [ψ.image_eq_preimage_symm]
        exact hA.preimage ψ.symm.measurable)
      (inter_subset_left.trans inter_subset_right) (fun _ hx ↦ hx.2)).symm

/-- A Riemannian isometry preserves `‖mgradient‖` of every real function (without assuming
differentiability). -/
theorem norm_mgradient_comp_isometry [IsManifold I 1 M] [IsManifold J 1 N]
    (Φ : RiemannianIsometry I J M N) (f : N → ℝ) (x : M) :
    ‖mgradient I (f ∘ Φ) x‖ = ‖mgradient J f (Φ x)‖ := by
  by_cases hf : MDifferentiableAt J 𝓘(ℝ) f (Φ x)
  · rw [← Φ.norm_mfderiv x, Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp hf]
  · have hcomp : ¬ MDifferentiableAt I 𝓘(ℝ) (f ∘ Φ) x := fun h ↦
      hf ((show f = (f ∘ Φ) ∘ Φ.symm by ext y; simp) ▸
        (show MDifferentiableAt I 𝓘(ℝ) (f ∘ Φ) (Φ.symm (Φ x)) by simpa using h).comp (Φ x)
          (Φ.symm.mdifferentiableAt (Φ x)))
    have hz₁ : mgradient I (f ∘ Φ) x = 0 :=
      (eq_mgradient_iff.mpr fun v ↦ by
        simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hcomp]).symm
    have hz₂ : mgradient J f (Φ x) = 0 :=
      (eq_mgradient_iff.mpr fun v ↦ by
        simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf]).symm
    rw [hz₁, hz₂, norm_zero, norm_zero]

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Pointwise isometry invariance of `perelmanWDensity`. -/
theorem perelmanWDensity_comp_isometry (Φ : RiemannianIsometry I J M N) (f : N → ℝ) (τ : ℝ)
    (x : M) : perelmanWDensity I (f ∘ Φ) τ x = perelmanWDensity J f τ (Φ x) := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
    (Φ.mfderivToLinearIsometryEquiv x).toLinearEquiv.finrank_eq
  rw [perelmanWDensity_def, perelmanWDensity_def,
    ← Φ.isLocalRiemannianIsometry.scalarCurvature_map x, norm_mgradient_comp_isometry Φ f x, hdim]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- **Isometry invariance of Perelman's $\mathcal{W}$-entropy**. -/
@[simp]
theorem perelmanWFunctional_comp_isometry (Φ : RiemannianIsometry I J M N) (f : N → ℝ) (τ : ℝ) :
    perelmanWFunctional I (f ∘ Φ) τ = perelmanWFunctional J f τ := by
  have hmp := measurePreserving_riemannianVolume_of_isometry Φ
  rw [perelmanWFunctional_def, perelmanWFunctional_def,
    ← hmp.integral_comp Φ.toDiffeomorph.toHomeomorph.measurableEmbedding (perelmanWDensity J f τ)]
  exact integral_congr_ae (Filter.Eventually.of_forall (perelmanWDensity_comp_isometry Φ f τ))

/-- **Isometry invariance of Perelman's unit-mass normalization**. -/
@[simp]
theorem isPerelmanNormalized_comp_isometry_iff (Φ : RiemannianIsometry I J M N) (f : N → ℝ)
    (τ : ℝ) : IsPerelmanNormalized I M (f ∘ Φ) τ ↔ IsPerelmanNormalized J N f τ := by
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ Φ) ↔ ContMDiff J 𝓘(ℝ, ℝ) ∞ f :=
    ⟨fun h ↦ (show f = (f ∘ Φ) ∘ Φ.symm by ext y; simp) ▸ h.comp Φ.symm.toDiffeomorph.contMDiff,
      fun h ↦ h.comp Φ.toDiffeomorph.contMDiff⟩
  rcases isEmpty_or_nonempty M with hEmpty | hne
  · have : IsEmpty N := Φ.symm.toEquiv.isEmpty
    have hmM : riemannianVolume I M = 0 := Subsingleton.elim _ _
    have hmN : riemannianVolume J N = 0 := Subsingleton.elim _ _
    simp [isPerelmanNormalized_iff, hsm, hmM, hmN]
  · obtain ⟨x₀⟩ := hne
    have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
      (Φ.mfderivToLinearIsometryEquiv x₀).toLinearEquiv.finrank_eq
    have hmp := measurePreserving_riemannianVolume_of_isometry Φ
    have hemb : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    let dN : N → ℝ := fun y ↦ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ F : ℝ) / 2) * Real.exp (-f y)
    have hdens : (fun x : M ↦ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(f ∘ Φ) x)) = dN ∘ Φ := by ext x; simp [dN, hdim]
    have hw : perelmanWDensity I (f ∘ Φ) τ = (perelmanWDensity J f τ) ∘ Φ :=
      funext (perelmanWDensity_comp_isometry Φ f τ)
    have hint : (∫ x : M, dN (Φ x) ∂riemannianVolume I M) = ∫ y : N, dN y ∂riemannianVolume J N :=
      hmp.integral_comp hemb dN
    rw [isPerelmanNormalized_iff, isPerelmanNormalized_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hsm.mp h1, ?_, ?_, ?_⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hsm.mpr h1, ?_, ?_, ?_⟩⟩
    · exact (hmp.integrable_comp_emb hemb).mp (hdens ▸ h2)
    · exact (hmp.integrable_comp_emb hemb).mp (hw ▸ h3)
    · rw [← hint]; simpa only [dN, Function.comp_apply, hdim] using h4
    · rw [hdens]; exact (hmp.integrable_comp_emb hemb).mpr h2
    · rw [hw]; exact (hmp.integrable_comp_emb hemb).mpr h3
    · simpa only [dN, Function.comp_apply, hdim] using hint.trans h4

/-- **Isometry invariance of Perelman's $\mu$-functional**. -/
theorem perelmanMuFunctional_eq_of_isometry (Φ : RiemannianIsometry I J M N) (τ : ℝ) :
    perelmanMuFunctional I M τ = perelmanMuFunctional J N τ := by
  rw [perelmanMuFunctional_def, perelmanMuFunctional_def]; congr 1; ext val; constructor
  · rintro ⟨fM, hfM, rfl⟩
    have hcomp : (fM ∘ Φ.symm) ∘ Φ = fM := by ext x; simp
    refine ⟨fM ∘ Φ.symm, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hfM ⊢
      rwa [← isPerelmanNormalized_comp_isometry_iff Φ (fM ∘ Φ.symm) τ, hcomp]
    · dsimp only; rw [← perelmanWFunctional_comp_isometry Φ (fM ∘ Φ.symm) τ, hcomp]
  · rintro ⟨fN, hfN, rfl⟩
    exact ⟨fN ∘ Φ, (isPerelmanNormalized_comp_isometry_iff Φ fN τ).mpr hfN,
      perelmanWFunctional_comp_isometry Φ fN τ⟩

end IsometryInvariance

/-! ### 3. Parabolic homothety scaling and diffeomorphism pullback invariance -/

section ParabolicScalingAndPullback

private theorem rpow_perelman_scale (n : ℝ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    c ^ (n / 2) * (4 * Real.pi * (c * τ)) ^ (-n / 2) = (4 * Real.pi * τ) ^ (-n / 2) := by
  have h4πτ : 0 < 4 * Real.pi * τ := by positivity
  rw [show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
    Real.mul_rpow hc.le h4πτ.le, ← mul_assoc, ← Real.rpow_add hc,
    show n / 2 + -n / 2 = 0 by ring, Real.rpow_zero, one_mul]

section RescaleConst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem scalarCurvature_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : WithMetric g) :
    (CovariantDerivative.leviCivitaConnection I (WithMetric g)).scalarCurvature x =
      g.scalarCurvature x.ofWithMetric := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    instIsContMDiffRiemannianBundle g
  let Φ : RiemannianIsometry I I (WithMetric g) M :=
    { toDiffeomorph := WithMetric.diffeomorph g ∞
      inner_mfderiv' := fun y v w ↦ by
        rw [WithMetric.coe_diffeomorph]; exact (WithMetric.inner_def y v w).symm }
  rw [ContMDiffRiemannianMetric.scalarCurvature_def,
    ← Φ.isLocalRiemannianIsometry.scalarCurvature_map x]
  change (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
    ((WithMetric.diffeomorph g ∞) x) = _
  rw [WithMetric.coe_diffeomorph]

/-- Pointwise parabolic scaling identity for `perelmanWDensity` under
$(g, \tau) \mapsto (c g, c\tau)$. -/
theorem perelmanWDensity_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (f : M → ℝ) (x : M) :
    c ^ ((Module.finrank ℝ E : ℝ) / 2) *
        perelmanWDensity I
          (f ∘ WithMetric.ofWithMetric :
            WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) → ℝ)
          (c * τ)
          (WithMetric.toWithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) x) =
      perelmanWDensity I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ
        (WithMetric.toWithMetric g x) := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hscal : (CovariantDerivative.leviCivitaConnection I (WithMetric g')).scalarCurvature
        (WithMetric.toWithMetric g' x) =
      c⁻¹ * (CovariantDerivative.leviCivitaConnection I (WithMetric g)).scalarCurvature
        (WithMetric.toWithMetric g x) := by
    rw [scalarCurvature_withMetric, scalarCurvature_withMetric]
    exact g.scalarCurvature_rescale_const hc x
  have hgrad : ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ)
        (WithMetric.toWithMetric g' x)‖ ^ 2 =
      c⁻¹ * ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ)
        (WithMetric.toWithMetric g x)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact WithMetric.inner_mgradient_rescale (g := g) (hf := contMDiff_const)
      (hf_pos := fun _ ↦ hc) f f x
  rw [perelmanWDensity_def, perelmanWDensity_def, hscal, hgrad]
  set R := (CovariantDerivative.leviCivitaConnection I (WithMetric g)).scalarCurvature
    (WithMetric.toWithMetric g x)
  set G := ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ)
    (WithMetric.toWithMetric g x)‖ ^ 2
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have htau : c * τ * (c⁻¹ * R + c⁻¹ * G) = τ * (R + G) := by have := hc.ne'; field_simp
  rw [htau]; simp only [Function.comp_apply]
  calc c ^ (n / 2) * ((τ * (R + G) + f x - n) *
          (4 * Real.pi * (c * τ)) ^ (-n / 2) * Real.exp (-f x))
      = (τ * (R + G) + f x - n) * (c ^ (n / 2) * (4 * Real.pi * (c * τ)) ^ (-n / 2)) *
          Real.exp (-f x) := by ring
    _ = _ := by rw [rpow_perelman_scale n hc hτ]

variable [LindelofSpace M]

/-- **Parabolic homothety scaling invariance of $\mathcal{W}$**:
$\mathcal{W}_{c g}(f, c\tau) = \mathcal{W}_g(f, \tau)$ for $c, \tau > 0$. -/
theorem perelmanWFunctional_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (f : M → ℝ) :
    perelmanWFunctional I
        (f ∘ WithMetric.ofWithMetric :
          WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) → ℝ) (c * τ) =
      perelmanWFunctional I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  rw [perelmanWFunctional_def, perelmanWFunctional_def]
  have hvol := WithMetric.integral_riemannianVolume_rescale (g := g) (f := fun _ ↦ c)
    (hf := contMDiff_const) (hf_pos := fun _ ↦ hc)
    (fun y ↦ perelmanWDensity I (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ)
      (c * τ) (WithMetric.toWithMetric g' y))
  change (∫ x : WithMetric g',
      perelmanWDensity I (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ) (c * τ)
        (WithMetric.toWithMetric g' x.ofWithMetric) ∂riemannianVolume I (WithMetric g')) = _
  rw [hvol]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simpa only [smul_eq_mul, WithMetric.toWithMetric_ofWithMetric] using
      perelmanWDensity_rescale_const g hc hτ f x.ofWithMetric)

/-- **Parabolic homothety scaling invariance of Perelman's unit-mass normalization**. -/
theorem isPerelmanNormalized_rescale_const_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (f : M → ℝ) :
    IsPerelmanNormalized I
        (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc))
        (f ∘ WithMetric.ofWithMetric) (c * τ) ↔
      IsPerelmanNormalized I (WithMetric g) (f ∘ WithMetric.ofWithMetric) τ := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  let ι : WithMetric g → WithMetric g' := fun x ↦ WithMetric.toWithMetric g' x.ofWithMetric
  have hι_emb : MeasurableEmbedding ι :=
    .of_measurable_inverse
      (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
      (by rw [range_eq_univ.2 fun y ↦ ⟨WithMetric.toWithMetric g y.ofWithMetric, rfl⟩]; exact .univ)
      (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
      fun _ ↦ rfl
  set α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hα : 0 < α := Real.rpow_pos_of_pos hc _
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hvol : riemannianVolume I (WithMetric g') =
      ENNReal.ofReal α • (riemannianVolume I (WithMetric g)).map ι :=
    riemannianVolume_withMetric_rescale_const g hc
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ) ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) :=
    ⟨fun h ↦ (show (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) =
        (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ) ∘
          WithMetric.diffeomorphWithMetric g g' ∞ by
        ext x; simp [WithMetric.diffeomorphWithMetric_apply]) ▸
      h.comp (WithMetric.diffeomorphWithMetric g g' ∞).contMDiff,
    fun h ↦ (show (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ) =
        (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) ∘
          WithMetric.diffeomorphWithMetric g' g ∞ by
        ext x; simp [WithMetric.diffeomorphWithMetric_apply]) ▸
      h.comp (WithMetric.diffeomorphWithMetric g' g ∞).contMDiff⟩
  have hint_iff {u : WithMetric g' → ℝ} {v : WithMetric g → ℝ} (huv : ∀ x, α * u (ι x) = v x) :
      Integrable u (riemannianVolume I (WithMetric g')) ↔
        Integrable v (riemannianVolume I (WithMetric g)) := by
    rw [hvol, integrable_smul_measure hα0 ENNReal.ofReal_ne_top, hι_emb.integrable_map_iff,
      ← integrable_const_mul_iff hα.ne'.isUnit]
    exact integrable_congr (Filter.Eventually.of_forall huv)
  have hd_eq (x : WithMetric g) :
      α * ((4 * Real.pi * (c * τ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(f ∘ WithMetric.ofWithMetric) (ι x))) =
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(f ∘ WithMetric.ofWithMetric) x) := by
    simp only [ι, Function.comp_apply, α]; rw [← mul_assoc, rpow_perelman_scale _ hc hτ]
  have hw_eq (x : WithMetric g) :
      α * perelmanWDensity I (f ∘ WithMetric.ofWithMetric : WithMetric g' → ℝ) (c * τ) (ι x) =
        perelmanWDensity I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ x := by
    simpa only [ι, WithMetric.toWithMetric_ofWithMetric] using
      perelmanWDensity_rescale_const g hc hτ f x.ofWithMetric
  have hint : (∫ x : WithMetric g',
        (4 * Real.pi * (c * τ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(f ∘ WithMetric.ofWithMetric) x) ∂riemannianVolume I (WithMetric g')) =
      ∫ x : WithMetric g, (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(f ∘ WithMetric.ofWithMetric) x) ∂riemannianVolume I (WithMetric g) := by
    rw [hvol, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hα.le,
      hι_emb.integral_map, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hd_eq)
  change IsPerelmanNormalized I (WithMetric g') _ _ ↔ _
  rw [isPerelmanNormalized_iff, isPerelmanNormalized_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨hsm.mp h1, (hint_iff hd_eq).mp h2, (hint_iff hw_eq).mp h3, hint ▸ h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨hsm.mpr h1, (hint_iff hd_eq).mpr h2, (hint_iff hw_eq).mpr h3, hint.symm ▸ h4⟩⟩

/-- **Parabolic homothety scaling invariance of Perelman's $\mu$-functional**:
$\mu_{c g}(c\tau) = \mu_g(\tau)$ for $c, \tau > 0$. -/
theorem perelmanMuFunctional_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    perelmanMuFunctional I
        (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) (c * τ) =
      perelmanMuFunctional I (WithMetric g) τ := by
  let g' := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  rw [perelmanMuFunctional_def, perelmanMuFunctional_def]; congr 1; ext val; constructor
  · rintro ⟨f', hf', rfl⟩
    let f : M → ℝ := f' ∘ WithMetric.toWithMetric g'
    refine ⟨f ∘ WithMetric.ofWithMetric, ?_, (perelmanWFunctional_rescale_const g hc hτ f).symm⟩
    simp only [Set.mem_ofPred_eq] at hf' ⊢
    exact (isPerelmanNormalized_rescale_const_iff g hc hτ f).mp hf'
  · rintro ⟨f₀, hf₀, rfl⟩
    let f : M → ℝ := f₀ ∘ WithMetric.toWithMetric g
    refine ⟨f ∘ WithMetric.ofWithMetric, ?_, perelmanWFunctional_rescale_const g hc hτ f⟩
    simp only [Set.mem_ofPred_eq] at hf₀ ⊢
    exact (isPerelmanNormalized_rescale_const_iff g hc hτ f).mpr hf₀

end RescaleConst

section PullbackRescale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [LindelofSpace N]

private def withMetricPullbackIsometry (φ : M ≃ₘ^∞⟮I, J⟯ N)
    {hφ : ContMDiff I J ((∞ : ℕ∞ω) + 1) φ} {hinj : ∀ x, Function.Injective (mfderiv I J φ x)}
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) :
    RiemannianIsometry I J (WithMetric (g.pullback φ hφ hinj)) (WithMetric g) where
  toDiffeomorph := (WithMetric.diffeomorph (g.pullback φ hφ hinj) ∞).trans
    (φ.trans (WithMetric.diffeomorph g ∞).symm)
  inner_mfderiv' x v w := by
    have hcoe : ⇑((WithMetric.diffeomorph (g.pullback φ hφ hinj) ∞).trans
        (φ.trans (WithMetric.diffeomorph g ∞).symm)) =
        WithMetric.toWithMetric g ∘ φ ∘ WithMetric.ofWithMetric := by ext y; simp
    rw [hcoe]
    have hd := ((WithMetric.hasMFDerivAt_toWithMetric (g := g) (φ x.ofWithMetric)).comp x
      (((φ.contMDiff.mdifferentiable (by simp) x.ofWithMetric).hasMFDerivAt).comp x
        (WithMetric.hasMFDerivAt_ofWithMetric x))).mfderiv
    rw [WithMetric.inner_def, WithMetric.inner_def, ContMDiffRiemannianMetric.pullback_inner,
      WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply, hd]
    rfl

omit [T2Space M] [LindelofSpace M] [T2Space N] [LindelofSpace N] in
private theorem withMetricPullbackIsometry_apply (φ : M ≃ₘ^∞⟮I, J⟯ N)
    {hφ : ContMDiff I J ((∞ : ℕ∞ω) + 1) φ} {hinj : ∀ x, Function.Injective (mfderiv I J φ x)}
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (x : WithMetric (g.pullback φ hφ hinj)) :
    withMetricPullbackIsometry φ g x = WithMetric.toWithMetric g (φ x.ofWithMetric) := by
  change ((WithMetric.diffeomorph (g.pullback φ hφ hinj) ∞).trans
    (φ.trans (WithMetric.diffeomorph g ∞).symm)) x = _
  simp

/-- **Parabolic homothety scaling and diffeomorphism invariance of $\mathcal{W}$**:
$\mathcal{W}(c\,\varphi^* g, f \circ \varphi, c\tau) = \mathcal{W}(g, f, \tau)$ for $c, \tau > 0$
and any smooth diffeomorphism $\varphi : M \simeq^\infty N$. -/
theorem perelmanWFunctional_rescale_pullback
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (φ : M ≃ₘ^∞⟮I, J⟯ N)
    {hφ : ContMDiff I J ((∞ : ℕ∞ω) + 1) φ} {hinj : ∀ x, Function.Injective (mfderiv I J φ x)}
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (f : N → ℝ) :
    perelmanWFunctional I
        ((f ∘ φ) ∘ WithMetric.ofWithMetric :
          WithMetric ((g.pullback φ hφ hinj).rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) → ℝ)
        (c * τ) =
      perelmanWFunctional J (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ := by
  rw [perelmanWFunctional_rescale_const (g.pullback φ hφ hinj) hc hτ (f ∘ φ)]
  have hcomp : ((f ∘ φ) ∘ WithMetric.ofWithMetric : WithMetric (g.pullback φ hφ hinj) → ℝ) =
      (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) ∘ withMetricPullbackIsometry φ g := by
    ext x; simp [withMetricPullbackIsometry_apply]
  rw [hcomp]
  exact perelmanWFunctional_comp_isometry (withMetricPullbackIsometry φ g)
    (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ

/-- **Parabolic homothety scaling and diffeomorphism invariance of Perelman's unit-mass
normalization**. -/
theorem isPerelmanNormalized_rescale_pullback_iff
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (φ : M ≃ₘ^∞⟮I, J⟯ N)
    {hφ : ContMDiff I J ((∞ : ℕ∞ω) + 1) φ} {hinj : ∀ x, Function.Injective (mfderiv I J φ x)}
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) (f : N → ℝ) :
    IsPerelmanNormalized I
        (WithMetric ((g.pullback φ hφ hinj).rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc))
        ((f ∘ φ) ∘ WithMetric.ofWithMetric) (c * τ) ↔
      IsPerelmanNormalized J (WithMetric g) (f ∘ WithMetric.ofWithMetric) τ := by
  rw [isPerelmanNormalized_rescale_const_iff (g.pullback φ hφ hinj) hc hτ (f ∘ φ)]
  have hcomp : ((f ∘ φ) ∘ WithMetric.ofWithMetric : WithMetric (g.pullback φ hφ hinj) → ℝ) =
      (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) ∘ withMetricPullbackIsometry φ g := by
    ext x; simp [withMetricPullbackIsometry_apply]
  rw [hcomp]
  exact isPerelmanNormalized_comp_isometry_iff (withMetricPullbackIsometry φ g)
    (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) τ

/-- **Parabolic homothety scaling and diffeomorphism invariance of Perelman's $\mu$-functional**:
$\mu(c\,\varphi^* g, c\tau) = \mu(g, \tau)$ for $c, \tau > 0$ and any smooth diffeomorphism
$\varphi : M \simeq^\infty N$. -/
theorem perelmanMuFunctional_rescale_pullback
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (φ : M ≃ₘ^∞⟮I, J⟯ N)
    {hφ : ContMDiff I J ((∞ : ℕ∞ω) + 1) φ} {hinj : ∀ x, Function.Injective (mfderiv I J φ x)}
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) :
    perelmanMuFunctional I
        (WithMetric ((g.pullback φ hφ hinj).rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc))
        (c * τ) =
      perelmanMuFunctional J (WithMetric g) τ := by
  rw [perelmanMuFunctional_rescale_const (g.pullback φ hφ hinj) hc hτ]
  exact perelmanMuFunctional_eq_of_isometry (withMetricPullbackIsometry φ g) τ

end PullbackRescale

end ParabolicScalingAndPullback

/-! ### 4. Perelman's $\kappa$-noncollapsing predicate and flat-space witnesses -/

section KappaNoncollapsing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [T3Space M] [PreconnectedSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Perelman's $\kappa$-noncollapsing below scale $\rho$**: $\kappa > 0$, $\rho > 0$, and every
geodesic ball $B_g(x, r)$ ($0 < r < \rho$) with compact closure on which the Levi-Civita curvature
tensor satisfies $\|R_g(u, v)w\| \le r^{-2}\|u\|\|v\|\|w\|$ has volume at least $\kappa r^n$. -/
def IsKappaNoncollapsed (κ ρ : ℝ) : Prop :=
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  0 < κ ∧ 0 < ρ ∧
    ∀ x : M, ∀ r : ℝ, 0 < r → r < ρ →
      IsCompact (closure (Metric.ball x r)) →
      (∀ y ∈ Metric.ball x r, ∀ u v w : TangentSpace I y,
        ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor y u v w‖ ≤
          r⁻¹ ^ 2 * ‖u‖ * ‖v‖ * ‖w‖) →
      κ * r ^ Module.finrank ℝ E ≤ (riemannianVolume I M (Metric.ball x r)).toReal

theorem isKappaNoncollapsed_def (κ ρ : ℝ) :
    IsKappaNoncollapsed I M κ ρ =
      (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M;
        0 < κ ∧ 0 < ρ ∧
          ∀ x : M, ∀ r : ℝ, 0 < r → r < ρ →
            IsCompact (closure (Metric.ball x r)) →
            (∀ y ∈ Metric.ball x r, ∀ u v w : TangentSpace I y,
              ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor y u v w‖ ≤
                r⁻¹ ^ 2 * ‖u‖ * ‖v‖ * ‖w‖) →
            κ * r ^ Module.finrank ℝ E ≤ (riemannianVolume I M (Metric.ball x r)).toReal) := rfl

@[grind =] theorem isKappaNoncollapsed_iff {κ ρ : ℝ} :
    IsKappaNoncollapsed I M κ ρ ↔
      (let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M;
        0 < κ ∧ 0 < ρ ∧
          ∀ x : M, ∀ r : ℝ, 0 < r → r < ρ →
            IsCompact (closure (Metric.ball x r)) →
            (∀ y ∈ Metric.ball x r, ∀ u v w : TangentSpace I y,
              ‖(CovariantDerivative.leviCivitaConnection I M).curvatureTensor y u v w‖ ≤
                r⁻¹ ^ 2 * ‖u‖ * ‖v‖ * ‖w‖) →
            κ * r ^ Module.finrank ℝ E ≤ (riemannianVolume I M (Metric.ball x r)).toReal) := Iff.rfl

variable {I M} in
/-- Monotonicity of `IsKappaNoncollapsed` in smaller positive $(\kappa', \rho')$. -/
theorem IsKappaNoncollapsed.mono {κ κ' ρ ρ' : ℝ} (h : IsKappaNoncollapsed I M κ ρ)
    (hκ' : 0 < κ') (hκ : κ' ≤ κ) (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ) :
    IsKappaNoncollapsed I M κ' ρ' := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  rcases h with ⟨-, -, hvol⟩
  exact ⟨hκ', hρ', fun x r hr hr' hcomp hcurv ↦
    (mul_le_mul_of_nonneg_right hκ (pow_nonneg hr.le _)).trans
      (hvol x r hr (hr'.trans_le hρ) hcomp hcurv)⟩

end KappaNoncollapsing

section FlatSpaceWitnesses

private theorem integrable_norm_sq_mul_rexp_neg_mul_sq_norm_flat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : ℝ} (hb : 0 < b) : Integrable (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)) volume := by
  have hdom : Integrable (fun y : E ↦ (2 / b) * Real.exp (-(b / 2) * ‖y‖ ^ 2)) volume :=
    (integrable_rexp_neg_mul_sq_norm (E := E) (half_pos hb)).const_mul (2 / b)
  have hcont : Continuous (fun y : E ↦ ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)) :=
    (continuous_norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  have hexp : (b / 2) * ‖y‖ ^ 2 ≤ Real.exp ((b / 2) * ‖y‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * ‖y‖ ^ 2)]
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hsq : ‖y‖ ^ 2 ≤ (2 / b) * Real.exp ((b / 2) * ‖y‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (div_nonneg (by positivity : (0 : ℝ) ≤ 2) hb.le)
    have h2 : (2 / b) * ((b / 2) * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by have := hb.ne'; field_simp
    linarith
  calc ‖y‖ ^ 2 * Real.exp (-b * ‖y‖ ^ 2)
      ≤ ((2 / b) * Real.exp ((b / 2) * ‖y‖ ^ 2)) * Real.exp (-b * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = (2 / b) * Real.exp (-(b / 2) * ‖y‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Positive non-vacuity witness for `IsPerelmanNormalized`**: on any finite-dimensional real
inner product space $E$, the Euclidean Gaussian conjugate-heat potential $f_{x_0, \sigma, \tau}$
satisfies `IsPerelmanNormalized` for all $x_0 \in E$ and $\sigma, \tau > 0$. -/
theorem isPerelmanNormalized_gaussianConjugatePotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x₀ : E) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    IsPerelmanNormalized 𝓘(ℝ, E) E (gaussianConjugatePotential x₀ σ τ) τ := by
  set n : ℝ := (Module.finrank ℝ E : ℝ); set b : ℝ := (4 * σ)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set Kσ : ℝ := (4 * Real.pi * σ) ^ (-n / 2)
  have hdens (x : E) :
      (4 * Real.pi * τ) ^ (-n / 2) * Real.exp (-gaussianConjugatePotential x₀ σ τ x) =
        Kσ * Real.exp (-b * ‖x - x₀‖ ^ 2) := by
    have hστ : 0 < σ / τ := div_pos hσ hτ
    have hexp : Real.exp (-gaussianConjugatePotential x₀ σ τ x) =
        (σ / τ) ^ (-n / 2) * Real.exp (-b * ‖x - x₀‖ ^ 2) := by
      rw [gaussianConjugatePotential_def,
        show -(‖x - x₀‖ ^ 2 / (4 * σ) + n / 2 * Real.log (σ / τ)) =
          (-n / 2) * Real.log (σ / τ) + (-b * ‖x - x₀‖ ^ 2) by dsimp [b]; ring,
        Real.exp_add, Real.rpow_def_of_pos hστ, mul_comm (Real.log (σ / τ)) (-n / 2)]
    have hscale : (4 * Real.pi * τ) ^ (-n / 2) * (σ / τ) ^ (-n / 2) = Kσ := by
      dsimp [Kσ]; rw [← Real.mul_rpow (by positivity) hστ.le]; congr 1
      have := hτ.ne'; field_simp
    rw [hexp, ← mul_assoc, hscale]
  have hint_exp := (integrable_rexp_neg_mul_sq_norm (E := E) hb).comp_sub_right x₀
  have hint_sq := (integrable_norm_sq_mul_rexp_neg_mul_sq_norm_flat (E := E) hb).comp_sub_right x₀
  have hWpt (x : E) : perelmanWDensity 𝓘(ℝ, E) (gaussianConjugatePotential x₀ σ τ) τ x =
      (Kσ * (τ / (4 * σ ^ 2) + 1 / (4 * σ))) * (‖x - x₀‖ ^ 2 * Real.exp (-b * ‖x - x₀‖ ^ 2)) +
        (Kσ * (n / 2 * Real.log (σ / τ) - n)) * Real.exp (-b * ‖x - x₀‖ ^ 2) := by
    rw [perelmanWDensity_def, scalarCurvature_leviCivitaConnection_model_space, zero_add,
      norm_sq_mgradient_gaussianConjugatePotential, mul_assoc, hdens,
      gaussianConjugatePotential_def]
    ring
  refine ⟨contMDiff_gaussianConjugatePotential x₀ σ τ, ?_, ?_,
    integral_gaussianConjugatePotential_eq_one x₀ hσ hτ⟩
  · rw [riemannianVolume_model_space]
    exact (hint_exp.const_mul Kσ).congr (Filter.Eventually.of_forall fun x ↦ (hdens x).symm)
  · rw [riemannianVolume_model_space]
    exact ((hint_sq.const_mul _).add (hint_exp.const_mul _)).congr
      (Filter.Eventually.of_forall fun x ↦ (hWpt x).symm)

/-- **Non-tautology witness for `IsPerelmanNormalized`**: on flat $\mathbb{R}$, the zero potential
fails `IsPerelmanNormalized` at every scale $\tau \in \mathbb{R}$. -/
theorem not_isPerelmanNormalized_zero_real (τ : ℝ) :
    ¬ IsPerelmanNormalized 𝓘(ℝ, ℝ) ℝ (0 : ℝ → ℝ) τ := by
  rintro ⟨-, -, -, hint⟩
  rw [riemannianVolume_model_space] at hint
  simp only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one, integral_const, Measure.real,
    Real.volume_univ, ENNReal.toReal_top, zero_smul, zero_ne_one] at hint

private theorem metricBall_ofRiemannianMetric_model_space {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (r : ℝ) :
    @Metric.ball E (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E).toPseudoMetricSpace x r =
      Metric.ball x r := by
  ext y
  change @dist E (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E).toDist y x < r ↔ dist y x < r
  have hd : @dist E (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E).toDist y x = dist y x := by
    change (_root_.Manifold.riemannianEDist 𝓘(ℝ, E) y x).toReal = dist y x
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) y x, dist_edist]
  rw [hd]

/-- **Positive non-vacuity witness for `IsKappaNoncollapsed`**: flat $\mathbb{R}$ is
$2$-noncollapsed below every positive scale $\rho > 0$. -/
theorem isKappaNoncollapsed_real {ρ : ℝ} (hρ : 0 < ρ) :
    IsKappaNoncollapsed 𝓘(ℝ, ℝ) ℝ 2 ρ := by
  rw [isKappaNoncollapsed_iff]
  refine ⟨zero_lt_two, hρ, fun x r hr _ _ _ ↦ ?_⟩
  rw [metricBall_ofRiemannianMetric_model_space, riemannianVolume_model_space, Real.volume_ball,
    ENNReal.toReal_ofReal (by positivity), Module.finrank_self, pow_one]

/-- **Non-tautology witness for `IsKappaNoncollapsed`**: flat $\mathbb{R}$ fails
$3$-noncollapsing below scale $\rho = 2$. -/
theorem not_isKappaNoncollapsed_real_three :
    ¬ IsKappaNoncollapsed 𝓘(ℝ, ℝ) ℝ 3 2 := by
  rw [isKappaNoncollapsed_iff]
  rintro ⟨-, -, hvol⟩
  have hcomp : IsCompact (closure (@Metric.ball ℝ
      (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ) ℝ).toPseudoMetricSpace 0 1)) := by
    rw [metricBall_ofRiemannianMetric_model_space, closure_ball (0 : ℝ) one_ne_zero]
    exact isCompact_closedBall 0 1
  have hcurv : ∀ y ∈ @Metric.ball ℝ
      (TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ) ℝ).toPseudoMetricSpace 0 1,
      ∀ u v w : TangentSpace 𝓘(ℝ, ℝ) y,
        ‖(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).curvatureTensor y u v w‖ ≤
          (1 : ℝ)⁻¹ ^ 2 * ‖u‖ * ‖v‖ * ‖w‖ := fun y _ u v w ↦ by
    rw [curvatureTensor_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, norm_zero, inv_one, one_pow, one_mul]
    positivity
  have hle := hvol 0 1 zero_lt_one one_lt_two hcomp hcurv
  rw [metricBall_ofRiemannianMetric_model_space, riemannianVolume_model_space, Real.volume_ball,
    ENNReal.toReal_ofReal (by positivity), Module.finrank_self, pow_one] at hle
  linarith

end FlatSpaceWitnesses

end TauCeti.Manifold

end
