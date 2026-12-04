/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.NormalFourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Tangential Fourier Characterization of Harmonic and Curl-Free Half-Space Fields

This module proves, for any finite-dimensional nontrivial real inner product space $E$ on the
normal upper half-space $H_E = \{(t, y') \in \mathbb{R} \times E : t > 0\}$, as well as for the
three-dimensional specialization $H = H_{\mathbb{R}^2} \subset \mathrm{Half3}$, under standard
Lean axioms:

1. **Exponential tangential Fourier characterization of harmonic $L^2(H_E)$ fields**
   (`exists_tangentialFourier_of_harmonic_normalHalfSpace`, specialized to
   `exists_tangentialFourier_of_harmonic_halfSpace`): every distributionally harmonic function
   $g \in L^2(H_E; \mathbb{C})$ has tangential Fourier transform
   $\mathbf{1}_{t > 0} c(\xi') e^{-2\pi \|\xi'\| t}$ almost everywhere on $\mathbb{R} \times E$,
   with $c : E \to \mathbb{C}$ strongly measurable.
2. **Amplitude identity for curl-free harmonic vector fields**
   (`tangentialFourier_curlFree_normalHalfSpace`, specialized to
   `tangentialFourier_curlFree_halfSpace`): if a distributionally curl-free vector field
   $g$ on $H_E$ has components with exponential tangential Fourier profiles $c_a(\xi')
   e^{-2\pi \|\xi'\| t}$, then the tangential amplitudes satisfy
   $c_{\mathrm{some}\, m}(\xi') = -(i \langle \xi', b_m \rangle / \|\xi'\|) c_{\mathrm{none}}(\xi')$
   almost everywhere on $E$.

## Main definitions

* `PaperLib.Analysis.StokesOseenExterior.normalHalfSpaceSet`,
  `PaperLib.Analysis.StokesOseenExterior.extZeroNormalHalfSpace`,
  `PaperLib.Analysis.StokesOseenExterior.tangentialFourierL2On`,
  `PaperLib.Analysis.StokesOseenExterior.normalHalfSpaceBasis`: general-dimension half-space
  zero-extension, tangential $L^2$ Fourier transform, and adapted orthonormal basis.
* `PaperLib.Analysis.StokesOseenExterior.IsHarmonicOnNormalHalfSpace`,
  `PaperLib.Analysis.StokesOseenExterior.IsCurlFreeOnNormalHalfSpace`: distributional harmonicity
  and full irrotationality ($\partial_j g_k = \partial_k g_j$ for all coordinate pairs) on $H_E$.
* `PaperLib.Analysis.StokesOseenExterior.IsHarmonicOnHalfSpace`,
  `PaperLib.Analysis.StokesOseenExterior.IsCurlFreeOnHalfSpace`: specializations to the
  three-dimensional half-space `halfSpaceSet` in `Half3`.

## References

* Seiji Ukai, *A solution formula for the Stokes equation in $\mathbb{R}^n_+$*, Comm. Pure Appl.
  Math. **40** (1987), no. 5, 611–621.
* Hideo Kozono, *Global $L^n$-solution and its decay property for the Navier-Stokes equations in
  half-space $\mathbb{R}^n_+$*, J. Differential Equations **79** (1989), no. 1, 79–88.
* Loukas Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, 2014.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Real InnerProductSpace FourierTransform SchwartzMap LineDeriv
  Laplacian Distributions Topology

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE

/-! ## Section 1: General-Dimension Normal Half-Space Infrastructure -/

/-- Open normal upper half-space $\{(t, y') \in \mathbb{R} \times E : t > 0\}$ inside
`WithLp 2 (ℝ × E)`. -/
abbrev normalHalfSpaceSet (E : Type*) [TopologicalSpace E] : Set (WithLp 2 (ℝ × E)) :=
  (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))

section NormalHalfSpaceInfra

private def normalHalfSpaceVec {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) : Option ι → WithLp 2 (ℝ × E)
  | none => WithLp.toLp 2 ((1 : ℝ), (0 : E))
  | some m => WithLp.toLp 2 ((0 : ℝ), b m)

private lemma normalHalfSpaceVec_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    Orthonormal ℝ (normalHalfSpaceVec b) := by
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · cases k with
    | none => nlinarith [norm_nonneg (normalHalfSpaceVec b none),
        (show ‖normalHalfSpaceVec b none‖ ^ 2 = 1 by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp [normalHalfSpaceVec])]
    | some m => nlinarith [norm_nonneg (normalHalfSpaceVec b (some m)),
        (show ‖normalHalfSpaceVec b (some m)‖ ^ 2 = 1 by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp [normalHalfSpaceVec, b.orthonormal.1 m])]
  · cases j <;> cases k
    · exact (hjk rfl).elim
    · simp [normalHalfSpaceVec, WithLp.prod_inner_apply]
    · simp [normalHalfSpaceVec, WithLp.prod_inner_apply]
    · simp [normalHalfSpaceVec, WithLp.prod_inner_apply, b.orthonormal.2 (hjk <| congrArg some ·)]

private lemma normalHalfSpaceVec_span {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    ⊤ ≤ Submodule.span ℝ (Set.range (normalHalfSpaceVec b)) := by
  intro y _; have hsum : ∑ m : ι, ⟪b m, y.snd⟫_ℝ • normalHalfSpaceVec b (some m) =
      WithLp.toLp 2 ((0 : ℝ), ∑ m : ι, ⟪b m, y.snd⟫_ℝ • b m) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).injective
    ext <;> simp [normalHalfSpaceVec, Prod.fst_sum, Prod.snd_sum]
  rw [show y = y.fst • normalHalfSpaceVec b none +
      ∑ m : ι, ⟪b m, y.snd⟫_ℝ • normalHalfSpaceVec b (some m) from by
    rw [hsum, b.sum_repr' y.snd]; apply (WithLp.ext_iff 2).2; ext <;> simp [normalHalfSpaceVec]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩))
    (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨some m, rfl⟩))

/-- Orthonormal basis of `WithLp 2 (ℝ × E)` extending an orthonormal basis `b` of `E` with the
unit normal vector `(1, 0)` at `none` and `(0, b m)` at `some m`. -/
def normalHalfSpaceBasis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    OrthonormalBasis (Option ι) ℝ (WithLp 2 (ℝ × E)) :=
  OrthonormalBasis.mk (normalHalfSpaceVec_orthonormal b) (normalHalfSpaceVec_span b)

@[simp]
theorem normalHalfSpaceBasis_none {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    normalHalfSpaceBasis b none = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
  dsimp only [normalHalfSpaceBasis]; rw [OrthonormalBasis.coe_mk]; rfl

@[simp]
theorem normalHalfSpaceBasis_some {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (m : ι) :
    normalHalfSpaceBasis b (some m) = WithLp.toLp 2 ((0 : ℝ), b m) := by
  dsimp only [normalHalfSpaceBasis]; rw [OrthonormalBasis.coe_mk]; rfl

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_normalHalfSpaceSet : MeasurableSet (normalHalfSpaceSet E) :=
  (normalHalfSpace (E := E) 0).isOpen.measurableSet

private lemma volume_preserving_normal_ofLp :
    MeasurePreserving (@WithLp.ofLp 2 (ℝ × E)) volume (volume.prod volume) :=
  (Measure.volume_eq_prod (α := ℝ) (β := E)).symm ▸ WithLp.volume_preserving_ofLp ℝ E

private lemma volume_preserving_normal_toLp :
    MeasurePreserving (@WithLp.toLp 2 (ℝ × E)) (volume.prod volume) volume :=
  (Measure.volume_eq_prod (α := ℝ) (β := E)).symm ▸ WithLp.volume_preserving_toLp ℝ E

private lemma measurableEmbedding_normal_toLp : MeasurableEmbedding (@WithLp.toLp 2 (ℝ × E)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph.measurableEmbedding

private lemma qmp_normal_fst :
    QuasiMeasurePreserving (fun y : WithLp 2 (ℝ × E) ↦ y.fst) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp (volume_preserving_normal_ofLp E).quasiMeasurePreserving

private lemma qmp_normal_snd :
    QuasiMeasurePreserving (fun y : WithLp 2 (ℝ × E) ↦ y.snd) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp (volume_preserving_normal_ofLp E).quasiMeasurePreserving

/-- Extension by zero from $L^p(H_E; \mathbb{C})$ to $L^p(\mathbb{R} \times E; \mathbb{C})$. -/
def extZeroNormalHalfSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict (normalHalfSpaceSet E)) →L[ℂ]
      Lp ℂ p (volume : Measure (WithLp 2 (ℝ × E))) :=
  let hS := (measurableSet_normalHalfSpaceSet E).nullMeasurableSet
  let mk0 (u : Lp ℂ p (volume.restrict (normalHalfSpaceSet E))) :
      Lp ℂ p (volume : Measure (WithLp 2 (ℝ × E))) :=
    ((memLp_indicator_iff_restrict hS).2 (Lp.memLp u)).toLp
      ((normalHalfSpaceSet E).indicator (u : WithLp 2 (ℝ × E) → ℂ))
  LinearMap.mkContinuous ({
    toFun := mk0
    map_add' := fun f g ↦ Lp.ext (by
      filter_upwards [((memLp_indicator_iff_restrict hS).2 (Lp.memLp (f + g))).coeFn_toLp,
        ((memLp_indicator_iff_restrict hS).2 (Lp.memLp f)).coeFn_toLp,
        ((memLp_indicator_iff_restrict hS).2 (Lp.memLp g)).coeFn_toLp,
        (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_normalHalfSpaceSet E)).1
          (Lp.coeFn_add f g), Lp.coeFn_add (mk0 f) (mk0 g)] with x hx1 hx2 hx3 hxg hxa
      rw [hx1, hxg, hxa, Pi.add_apply, hx2, hx3]
      by_cases hx : x ∈ normalHalfSpaceSet E <;> simp [hx])
    map_smul' := fun c f ↦ Lp.ext (by
      filter_upwards [((memLp_indicator_iff_restrict hS).2 (Lp.memLp (c • f))).coeFn_toLp,
        ((memLp_indicator_iff_restrict hS).2 (Lp.memLp f)).coeFn_toLp,
        (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_normalHalfSpaceSet E)).1
          (Lp.coeFn_smul c f), Lp.coeFn_smul c (mk0 f)] with x hx1 hx2 hxc hxs
      simp only [RingHom.id_apply] at hxs ⊢; rw [hx1, hxc, hxs, Pi.smul_apply, hx2]
      by_cases hx : x ∈ normalHalfSpaceSet E <;> simp [hx]) } : _ →ₗ[ℂ] _) 1 (fun f ↦ by
    change ‖mk0 f‖ ≤ 1 * ‖f‖; rw [one_mul, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae ((memLp_indicator_iff_restrict hS).2 (Lp.memLp f)).coeFn_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict hS])

theorem coeFn_extZeroNormalHalfSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (normalHalfSpaceSet E))) :
    (extZeroNormalHalfSpace E p f : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      (normalHalfSpaceSet E).indicator (f : WithLp 2 (ℝ × E) → ℂ) :=
  ((memLp_indicator_iff_restrict (measurableSet_normalHalfSpaceSet E).nullMeasurableSet).2
    (Lp.memLp f)).coeFn_toLp

private def halfProdL2On :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure E)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (Lp.compMeasurePreservingₗᵢ ℂ _ (volume_preserving_normal_toLp E)).toLinearMap
      (Lp.compMeasurePreservingₗᵢ ℂ _ (volume_preserving_normal_ofLp E)).toLinearMap
      (by ext1 f; exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans
          ((volume_preserving_normal_toLp E).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving f _))))
      (by ext1 f; exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans
          ((volume_preserving_normal_ofLp E).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving f _))))
    norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ _ (volume_preserving_normal_toLp E)).norm_map }

private def tensorLp2On (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))) := (halfProdL2On E).symm (Lp.prodMul f₁ f₂)

private lemma coeFn_tensorLp2On (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure E)) :
    (tensorLp2On E f₁ f₂ : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun y ↦ (f₁ : ℝ → ℂ) y.fst * (f₂ : E → ℂ) y.snd :=
  (Lp.coeFn_compMeasurePreserving _ (volume_preserving_normal_ofLp E)).trans
    ((volume_preserving_normal_ofLp E).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul f₁ f₂))

private lemma inner_tensorLp2On (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure E)) (h : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))) :
    ⟪tensorLp2On E f₁ f₂, h⟫_ℂ =
      ∫ y : WithLp 2 (ℝ × E),
        star ((f₁ : ℝ → ℂ) y.fst * (f₂ : E → ℂ) y.snd) * (h : WithLp 2 (ℝ × E) → ℂ) y := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorLp2On E f₁ f₂] with y hy
  simp only [RCLike.inner_apply', RCLike.star_def, hy]

private lemma eq_zero_of_forall_inner_tensorLp2On
    {h : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))}
    (hz : ∀ (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure E)),
      ⟪tensorLp2On E f₁ f₂, h⟫_ℂ = 0) : h = 0 := by
  apply (halfProdL2On E).injective; rw [map_zero]
  have hz' : ∀ (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure E)),
      ⟪Lp.prodMul f₁ f₂, halfProdL2On E h⟫_ℂ = 0 := fun f₁ f₂ ↦ by
    rw [show Lp.prodMul f₁ f₂ = halfProdL2On E (tensorLp2On E f₁ f₂) from
        ((halfProdL2On E).apply_symm_apply _).symm, (halfProdL2On E).inner_map_map, hz f₁ f₂]
  exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero (halfProdL2On E h) (by norm_num)
    (by norm_num) (fun _ _ hs' ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hs'.ne)
    (fun s hs hs' ↦ setIntegral_eq_zero_of_forall_inner hz' s hs hs')).trans
    (Lp.coeFn_zero ℂ 2 _).symm)

private noncomputable def prodTangentialFourierL2On :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure E)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure E)) :=
  let b₁ := (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose_spec.choose
  let b₂ := (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))).choose_spec.choose
  (HilbertBasis.prod b₁ b₂).repr.trans (HilbertBasis.prod b₁
    (HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ E ℂ).symm.trans b₂.repr))).repr.symm

private lemma prodTangentialFourierL2On_prodMul (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure E)) :
    prodTangentialFourierL2On E (Lp.prodMul f₁ f₂) =
      Lp.prodMul f₁ (Lp.fourierTransformₗᵢ E ℂ f₂) := by
  let b₁ := (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose_spec.choose
  let b₂ := (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))).choose_spec.choose
  let b₂' := HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ E ℂ).symm.trans b₂.repr)
  have hb₂' : ∀ j, b₂' j = Lp.fourierTransformₗᵢ E ℂ (b₂ j) := fun j ↦ by
    refine ext_inner_right ℂ fun u ↦ ?_; rw [← b₂'.repr_apply_apply]
    change b₂.repr ((Lp.fourierTransformₗᵢ E ℂ).symm u) j = _
    rw [b₂.repr_apply_apply, ← (Lp.fourierTransformₗᵢ E ℂ).inner_map_map,
      (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply]
  apply (HilbertBasis.prod b₁ b₂').repr.injective; ext ⟨i, j⟩
  rw [prodTangentialFourierL2On, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  simp only [HilbertBasis.repr_apply_apply, HilbertBasis.prod_apply, Lp.inner_prodMul,
    hb₂' j, (Lp.fourierTransformₗᵢ E ℂ).inner_map_map]; rfl

/-- The unitary tangential Fourier transform on $L^2(\mathbb{R} \times E; \mathbb{C})$ acting in
the tangential variable $y' \in E$ and preserving the normal coordinate $t \in \mathbb{R}$. -/
def tangentialFourierL2On :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E))) :=
  (halfProdL2On E).trans ((prodTangentialFourierL2On E).trans (halfProdL2On E).symm)

private lemma tangentialFourierL2On_tensorLp2On (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure E)) :
    tangentialFourierL2On E (tensorLp2On E f₁ f₂) =
      tensorLp2On E f₁ (Lp.fourierTransformₗᵢ E ℂ f₂) := by
  apply (halfProdL2On E).injective
  simp only [tangentialFourierL2On, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, tensorLp2On, prodTangentialFourierL2On_prodMul]

private lemma tangentialFourierL2On_extZero_of_nonpos
    (g : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))) :
    ∀ᵐ y ∂(volume : Measure (WithLp 2 (ℝ × E))), ¬0 < y.fst →
      (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) : WithLp 2 (ℝ × E) → ℂ) y = 0 := by
  let u := tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g)
  let S : Set (WithLp 2 (ℝ × E)) := {y | ¬0 < y.fst}
  have hS : MeasurableSet S := ((measurableSet_Iic (a := (0 : ℝ))).preimage (measurable_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.measurable)).congr (by
      ext y; simp [S, not_lt])
  let uS := ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)
  have huS : uS = 0 := eq_zero_of_forall_inner_tensorLp2On E fun f₁ f₂ ↦ by
    let f₁S := ((Lp.memLp f₁).indicator (measurableSet_Iic (a := (0 : ℝ))).nullMeasurableSet).toLp
      ((Iic (0 : ℝ)).indicator f₁)
    have hf₁S := ((Lp.memLp f₁).indicator
      (measurableSet_Iic (a := (0 : ℝ))).nullMeasurableSet).coeFn_toLp
    have hL : ⟪tensorLp2On E f₁ f₂, uS⟫_ℂ = ⟪tensorLp2On E f₁S f₂, u⟫_ℂ := by
      rw [inner_tensorLp2On, inner_tensorLp2On]; refine integral_congr_ae ?_
      filter_upwards [((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
        (qmp_normal_fst E).ae_eq_comp hf₁S] with y hy1 hy2
      change (f₁S : ℝ → ℂ) y.fst = (Iic (0 : ℝ)).indicator f₁ y.fst at hy2
      rw [hy1, hy2]; by_cases hy : y.fst ≤ 0 <;> simp [S, hy]
    rw [hL, show f₂ = Lp.fourierTransformₗᵢ E ℂ ((Lp.fourierTransformₗᵢ E ℂ).symm f₂) by simp,
      ← tangentialFourierL2On_tensorLp2On, (tangentialFourierL2On E).inner_map_map,
      inner_tensorLp2On]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_extZeroNormalHalfSpace E g, (qmp_normal_fst E).ae_eq_comp hf₁S]
      with y hy1 hy2
    change (f₁S : ℝ → ℂ) y.fst = (Iic (0 : ℝ)).indicator f₁ y.fst at hy2
    rw [hy1, hy2]; by_cases hy : 0 < y.fst
    · simp [not_le.2 hy]
    · simp [normalHalfSpaceSet, mem_normalHalfSpace, hy]
  filter_upwards [((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))] with y hy1 hy2 hy
  have h0 : (uS : WithLp 2 (ℝ × E) → ℂ) y = 0 := by rw [huS]; exact hy2
  rw [← h0, hy1, Set.indicator_of_mem (hy : y ∈ S)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def tensorSchwartzOn (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) : 𝓢(WithLp 2 (ℝ × E), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E) (SchwartzMap.prodSMul ψ η)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tensorSchwartzOn_apply (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) (y : WithLp 2 (ℝ × E)) :
    tensorSchwartzOn E ψ η y = ψ y.fst • η y.snd := by
  simp [tensorSchwartzOn, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.prodSMul_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_tensorSchwartzOn_subset {ψ : 𝓢(ℝ, ℝ)}
    (hψ : tsupport (ψ : ℝ → ℝ) ⊆ Ioi 0) (η : 𝓢(E, ℂ)) :
    tsupport (tensorSchwartzOn E ψ η : WithLp 2 (ℝ × E) → ℂ) ⊆ normalHalfSpaceSet E := by
  have hcl : IsClosed {y : WithLp 2 (ℝ × E) | y.fst ∈ tsupport (ψ : ℝ → ℝ)} :=
    (isClosed_tsupport _).preimage
      (continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous)
  have hsub : Function.support (tensorSchwartzOn E ψ η : WithLp 2 (ℝ × E) → ℂ) ⊆
      {y : WithLp 2 (ℝ × E) | y.fst ∈ tsupport (ψ : ℝ → ℝ)} := fun y hy ↦
    subset_tsupport (ψ : ℝ → ℝ) fun h0 ↦ hy (by simp [tensorSchwartzOn_apply, h0])
  exact (closure_minimal hsub hcl).trans fun y hy ↦ by
    simpa [normalHalfSpaceSet, mem_normalHalfSpace] using hψ hy

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lineDerivOp_tensorSchwartzOn (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) (t₀ : ℝ) (v₀ : E) :
    ∂_{WithLp.toLp 2 (t₀, v₀)} (tensorSchwartzOn E ψ η) =
      tensorSchwartzOn E (∂_{t₀} ψ) η + tensorSchwartzOn E ψ (∂_{v₀} η) := by
  ext y
  have hderiv := (SchwartzMap.prodSMul ψ η).differentiableAt.hasFDerivAt.comp y
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).hasFDerivAt
  change LineDeriv.lineDerivOp (WithLp.toLp 2 (t₀, v₀)) (tensorSchwartzOn E ψ η) y = _
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (⇑(SchwartzMap.prodSMul ψ η) ∘ ⇑(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E)) y
      (WithLp.toLp 2 (t₀, v₀)) = _
  rw [hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hl := congrArg (fun f : 𝓢(ℝ × E, ℂ) ↦ f y.ofLp) (SchwartzMap.lineDerivOp_prodSMul ψ η t₀ v₀)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hl; simpa [tensorSchwartzOn_apply] using hl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lineDerivOp_tensorSchwartzOn_zero (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) :
    ∂_{WithLp.toLp 2 ((1 : ℝ), (0 : E))} (tensorSchwartzOn E ψ η) =
      tensorSchwartzOn E (∂_{(1 : ℝ)} ψ) η := by
  rw [lineDerivOp_tensorSchwartzOn, show (∂_{(0 : E)} η : 𝓢(E, ℂ)) = 0 from by
    ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simp]; ext y; simp [tensorSchwartzOn_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lineDerivOp_tensorSchwartzOn_tang (v : E) (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) :
    ∂_{WithLp.toLp 2 ((0 : ℝ), v)} (tensorSchwartzOn E ψ η) =
      tensorSchwartzOn E ψ (∂_{v} η) := by
  rw [lineDerivOp_tensorSchwartzOn, show (∂_{(0 : ℝ)} ψ : 𝓢(ℝ, ℝ)) = 0 from by
    ext t; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simp]; ext y; simp [tensorSchwartzOn_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_tensorSchwartzOn (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) :
    Δ (tensorSchwartzOn E ψ η) =
      tensorSchwartzOn E (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ)) η + tensorSchwartzOn E ψ (Δ η) := by
  let b := stdOrthonormalBasis ℝ E
  rw [SchwartzMap.laplacian_eq_sum (normalHalfSpaceBasis b), SchwartzMap.laplacian_eq_sum b,
    Fintype.sum_option]
  simp only [normalHalfSpaceBasis_none, normalHalfSpaceBasis_some,
    lineDerivOp_tensorSchwartzOn_zero, lineDerivOp_tensorSchwartzOn_tang]
  ext y; simp [tensorSchwartzOn_apply, Finset.smul_sum]

private lemma toLp_tensorSchwartzOn (ψ : 𝓢(ℝ, ℝ)) (η : 𝓢(E, ℂ)) :
    (tensorSchwartzOn E ψ η).toLp 2 volume =
      tensorLp2On E ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume)
        (η.toLp 2 volume) := by
  apply Lp.ext; filter_upwards [(tensorSchwartzOn E ψ η).coeFn_toLp 2 volume,
    coeFn_tensorLp2On E ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume)
      (η.toLp 2 volume),
    (qmp_normal_fst E).ae_eq_comp
      ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).coeFn_toLp 2 volume),
    (qmp_normal_snd E).ae_eq_comp (η.coeFn_toLp 2 volume)] with y h1 h2 h3 h4
  rw [h1, h2]; simp only [Function.comp_apply] at h3 h4; rw [h3, h4, tensorSchwartzOn_apply]
  change (ψ y.fst : ℂ) * η y.snd = _; simp [SchwartzMap.postcompCLM_apply]

private lemma ae_ne_zero_volume [Nontrivial E] : ∀ᵐ ξ' ∂(volume : Measure E), ξ' ≠ 0 := by
  rw [ae_iff]; simp

private lemma integrable_norm_sq_div_of_exponentialOn [Nontrivial E]
    {U : WithLp 2 (ℝ × E) → ℂ} {c : E → ℂ} (hU2 : MemLp U 2 volume)
    (hU : U =ᵐ[volume] fun y ↦ if 0 < y.fst then
      c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) :
    Integrable (fun ξ' : E ↦ ‖c ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) volume := by
  have hprod : MemLp (fun z : ℝ × E ↦ if 0 < z.1 then
      c z.2 * (Real.exp (-(2 * π * ‖z.2‖ * z.1)) : ℂ) else 0) 2 (volume.prod volume) :=
    (hU2.ae_eq hU).comp_measurePreserving (volume_preserving_normal_toLp E)
  refine ((memLp_two_iff_integrable_sq_norm hprod.aestronglyMeasurable).1
    hprod).integral_prod_right.congr ?_
  filter_upwards [ae_ne_zero_volume E] with ξ' hξ'
  have hk : 0 < 2 * π * ‖ξ'‖ := by positivity
  have h1 : ∫ t : ℝ, ‖if 0 < t then c ξ' * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) else 0‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), ‖c ξ'‖ ^ 2 * Real.exp (-(4 * π * ‖ξ'‖) * t) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); by_cases ht : 0 < t
    · simp only [ht, ite_true, Set.indicator_of_mem (mem_Ioi.2 ht), norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    · simp [ht]
  rw [h1, integral_const_mul, integral_exp_mul_Ioi (by linarith : -(4 * π * ‖ξ'‖) < 0) 0]
  simp only [mul_zero, Real.exp_zero, div_neg]; ring

private lemma aestronglyMeasurable_intervalIntegral_oneOn {f : ℝ × E → ℂ}
    (hf : AEStronglyMeasurable f (volume.prod volume)) :
    AEStronglyMeasurable (fun z : ℝ × E ↦ ∫ r in (1 : ℝ)..z.1, f (r, z.2))
      (volume.prod volume) := by
  have h1 (z : ℝ × E) : (∫ r in (1 : ℝ)..z.1, f (r, z.2)) =
      ∫ r : ℝ, (if 1 ≤ z.1 then (Ioc 1 z.1).indicator (fun r ↦ f (r, z.2)) r
        else -(Ioc z.1 1).indicator (fun r ↦ f (r, z.2)) r) := by
    by_cases hz : 1 ≤ z.1
    · simp [intervalIntegral.integral_of_le hz, integral_indicator measurableSet_Ioc, hz]
    · simp [hz, integral_neg, integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_ge (not_le.1 hz).le]
  have hm_f : AEStronglyMeasurable (fun p : (ℝ × E) × ℝ ↦ f (p.2, p.1.2))
      ((volume.prod volume).prod volume) :=
    hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd.comp
      (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc volume volume volume)).quasiMeasurePreserving)
  let S1 : Set ((ℝ × E) × ℝ) := {p | 1 ≤ p.1.1 ∧ 1 < p.2 ∧ p.2 ≤ p.1.1}
  let S2 : Set ((ℝ × E) × ℝ) := {p | p.1.1 < 1 ∧ p.1.1 < p.2 ∧ p.2 ≤ 1}
  have hS1 : MeasurableSet S1 := (measurableSet_le measurable_const
    (measurable_fst.comp measurable_fst)).inter ((measurableSet_lt measurable_const
      measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
  have hS2 : MeasurableSet S2 := (measurableSet_lt (measurable_fst.comp measurable_fst)
    measurable_const).inter ((measurableSet_lt (measurable_fst.comp measurable_fst)
      measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  have hm_ind : AEStronglyMeasurable (fun p : (ℝ × E) × ℝ ↦
      if 1 ≤ p.1.1 then (Ioc 1 p.1.1).indicator (fun r ↦ f (r, p.1.2)) p.2
      else -(Ioc p.1.1 1).indicator (fun r ↦ f (r, p.1.2)) p.2)
      ((volume.prod volume).prod volume) :=
    ((hm_f.indicator hS1).add (hm_f.neg.indicator hS2)).congr (Eventually.of_forall fun p ↦ by
      by_cases h11 : 1 ≤ p.1.1
      · have hp2 : p ∉ S2 := fun h ↦ not_lt.2 h11 h.1; by_cases h22 : p.2 ∈ Ioc 1 p.1.1
        · simp [S1, h11, h22.1, h22.2, hp2]
        · simp [S1, h11, h22, hp2, show p ∉ S1 from fun h ↦ h22 ⟨h.2.1, h.2.2⟩]
      · have hp1 : p ∉ S1 := fun h ↦ h11 h.1; by_cases h22 : p.2 ∈ Ioc p.1.1 1
        · simp [S2, not_le.1 h11, h22.1, h22.2, hp1, h11]
        · simp [S2, h11, h22, hp1, show p ∉ S2 from fun h ↦ h22 ⟨h.2.1, h.2.2⟩])
  exact hm_ind.integral_prod_right'.congr (Eventually.of_forall fun z ↦ (h1 z).symm)

end NormalHalfSpaceInfra

/-! ## Section 2: General-Dimension Harmonic and Curl-Free Half-Space Theorems -/

section NormalHalfSpaceHarmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A function $g \in L^2(H_E; \mathbb{C})$ is weakly harmonic on $H_E$ if its zero extension
pairs to $0$ against $\Delta \varphi$ for every real Schwartz function $\varphi$ supported in
$H_E$. -/
@[expose] def IsHarmonicOnNormalHalfSpace
    (g : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))) : Prop :=
  ∀ φ : 𝓢(WithLp 2 (ℝ × E), ℝ),
    tsupport (φ : WithLp 2 (ℝ × E) → ℝ) ⊆ normalHalfSpaceSet E →
    ∫ y : WithLp 2 (ℝ × E), ((Δ φ : 𝓢(WithLp 2 (ℝ × E), ℝ)) y : ℂ) *
      (extZeroNormalHalfSpace E 2 g : WithLp 2 (ℝ × E) → ℂ) y = 0

/-- A vector field $g : \mathrm{Option}\,\iota \to L^2(H_E; \mathbb{C})$ is weakly curl-free on
$H_E$ if $\partial_j g_k = \partial_k g_j$ distributionally on $H_E$ for every pair of basis
directions $j, k \in \mathrm{Option}\,\iota$. -/
@[expose] def IsCurlFreeOnNormalHalfSpace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (g : Option ι → Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))) : Prop :=
  ∀ (j k : Option ι) (φ : 𝓢(WithLp 2 (ℝ × E), ℝ)),
    tsupport (φ : WithLp 2 (ℝ × E) → ℝ) ⊆ normalHalfSpaceSet E →
    ∫ y : WithLp 2 (ℝ × E),
        ((∂_{normalHalfSpaceBasis b j} φ : 𝓢(WithLp 2 (ℝ × E), ℝ)) y : ℂ) *
          (extZeroNormalHalfSpace E 2 (g k) : WithLp 2 (ℝ × E) → ℂ) y =
      ∫ y : WithLp 2 (ℝ × E),
        ((∂_{normalHalfSpaceBasis b k} φ : 𝓢(WithLp 2 (ℝ × E), ℝ)) y : ℂ) *
          (extZeroNormalHalfSpace E 2 (g j) : WithLp 2 (ℝ × E) → ℂ) y

@[simp]
theorem isHarmonicOnNormalHalfSpace_zero :
    IsHarmonicOnNormalHalfSpace (0 : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))) := by
  intro φ _; rw [map_zero]; exact integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))] with y hy
    rw [hy]; simp)

@[simp]
theorem isCurlFreeOnNormalHalfSpace_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    IsCurlFreeOnNormalHalfSpace b
      (0 : Option ι → Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))) := by
  intro j k φ _; simp only [Pi.zero_apply, map_zero]
  have h0 (v : WithLp 2 (ℝ × E)) :
      ∫ y : WithLp 2 (ℝ × E), ((∂_{v} φ : 𝓢(WithLp 2 (ℝ × E), ℝ)) y : ℂ) *
        ((0 : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))) : WithLp 2 (ℝ × E) → ℂ) y = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (WithLp 2 (ℝ × E)))] with y hy
      rw [hy]; simp); rw [h0, h0]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_postcompCLM_subset {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (φ : 𝓢(X, F)) :
    tsupport (SchwartzMap.postcompCLM L φ : X → G) ⊆ tsupport (φ : X → F) :=
  closure_minimal (fun _ hy ↦ subset_tsupport (φ : X → F) fun h0 ↦ hy (by
    simp [SchwartzMap.postcompCLM_apply, h0])) (isClosed_tsupport _)

private lemma lineDerivOp_postcompCLM {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (v : X) (φ : 𝓢(X, F)) :
    ∂_{v} (SchwartzMap.postcompCLM L φ) = SchwartzMap.postcompCLM L (∂_{v} φ) := by
  ext y; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (⇑L ∘ ⇑φ) y v = _
  rw [(L.hasFDerivAt.comp y φ.differentiableAt.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

private lemma laplacian_postcompCLM {X F G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (φ : 𝓢(X, F)) :
    Δ (SchwartzMap.postcompCLM L φ) = SchwartzMap.postcompCLM L (Δ φ) := by
  let b := stdOrthonormalBasis ℝ X
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lineDerivOp_postcompCLM, lineDerivOp_postcompCLM]

private lemma inner_schwartz_split_re_im_on (ψ : 𝓢(WithLp 2 (ℝ × E), ℂ))
    (u : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))) :
    ⟪ψ.toLp 2 volume, extZeroNormalHalfSpace E 2 u⟫_ℂ =
      (∫ y : WithLp 2 (ℝ × E), ((SchwartzMap.postcompCLM Complex.reCLM
          (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap ψ) :
            𝓢(WithLp 2 (ℝ × E), ℝ)) y : ℂ) *
        (extZeroNormalHalfSpace E 2 u : WithLp 2 (ℝ × E) → ℂ) y) + Complex.I *
      (∫ y : WithLp 2 (ℝ × E), ((SchwartzMap.postcompCLM Complex.imCLM
          (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap ψ) :
            𝓢(WithLp 2 (ℝ × E), ℝ)) y : ℂ) *
        (extZeroNormalHalfSpace E 2 u : WithLp 2 (ℝ × E) → ℂ) y) := by
  let ψc := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap ψ
  let ψ₁ := SchwartzMap.postcompCLM Complex.reCLM ψc
  let ψ₂ := SchwartzMap.postcompCLM Complex.imCLM ψc
  have hint (φ : 𝓢(WithLp 2 (ℝ × E), ℝ)) : Integrable (fun y : WithLp 2 (ℝ × E) ↦
      (φ y : ℂ) * (extZeroNormalHalfSpace E 2 u : WithLp 2 (ℝ × E) → ℂ) y) volume :=
    ((SchwartzMap.postcompCLM Complex.ofRealCLM φ).memLp 2 volume).integrable_mul (Lp.memLp _)
  rw [L2.inner_def, ← integral_const_mul, ← integral_add (hint ψ₁) ((hint ψ₂).const_mul Complex.I)]
  refine integral_congr_ae ?_; filter_upwards [ψ.coeFn_toLp 2 volume] with y hy
  rw [hy, RCLike.inner_apply']
  rw [show (starRingEnd ℂ) (ψ y) = (ψ₁ y : ℂ) + Complex.I * (ψ₂ y : ℂ) from by
    apply Complex.ext <;> simp [ψ₁, ψ₂, ψc, SchwartzMap.postcompCLM_apply]]; ring

private lemma isHarmonicOnNormalHalfSpace_complex
    {g : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))} (hg : IsHarmonicOnNormalHalfSpace g)
    (φ : 𝓢(WithLp 2 (ℝ × E), ℂ))
    (hφ : tsupport (φ : WithLp 2 (ℝ × E) → ℂ) ⊆ normalHalfSpaceSet E) :
    ⟪(Δ φ).toLp 2 volume, extZeroNormalHalfSpace E 2 g⟫_ℂ = 0 := by
  let φc := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ
  have hsupp (L : ℂ →L[ℝ] ℝ) :
      tsupport (SchwartzMap.postcompCLM L φc : WithLp 2 (ℝ × E) → ℝ) ⊆ normalHalfSpaceSet E :=
    (tsupport_postcompCLM_subset L φc).trans ((tsupport_postcompCLM_subset _ φ).trans hφ)
  rw [inner_schwartz_split_re_im_on,
    show SchwartzMap.postcompCLM Complex.reCLM
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (Δ φ)) =
      Δ (SchwartzMap.postcompCLM Complex.reCLM φc) by simp only [φc, laplacian_postcompCLM],
    show SchwartzMap.postcompCLM Complex.imCLM
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (Δ φ)) =
      Δ (SchwartzMap.postcompCLM Complex.imCLM φc) by simp only [φc, laplacian_postcompCLM],
    hg _ (hsupp _), hg _ (hsupp _)]; ring

private lemma isCurlFreeOnNormalHalfSpace_complex {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    {g : Option ι → Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))}
    (hg : IsCurlFreeOnNormalHalfSpace b g) (j k : Option ι) (φ : 𝓢(WithLp 2 (ℝ × E), ℂ))
    (hφ : tsupport (φ : WithLp 2 (ℝ × E) → ℂ) ⊆ normalHalfSpaceSet E) :
    ⟪(∂_{normalHalfSpaceBasis b j} φ).toLp 2 volume, extZeroNormalHalfSpace E 2 (g k)⟫_ℂ =
      ⟪(∂_{normalHalfSpaceBasis b k} φ).toLp 2 volume, extZeroNormalHalfSpace E 2 (g j)⟫_ℂ := by
  let φc := SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ
  have hsupp (L : ℂ →L[ℝ] ℝ) :
      tsupport (SchwartzMap.postcompCLM L φc : WithLp 2 (ℝ × E) → ℝ) ⊆ normalHalfSpaceSet E :=
    (tsupport_postcompCLM_subset L φc).trans ((tsupport_postcompCLM_subset _ φ).trans hφ)
  have hd (L : ℂ →L[ℝ] ℝ) (v : WithLp 2 (ℝ × E)) : SchwartzMap.postcompCLM L
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap (∂_{v} φ)) =
      ∂_{v} (SchwartzMap.postcompCLM L φc) := by
    dsimp only [φc]; rw [← lineDerivOp_postcompCLM, ← lineDerivOp_postcompCLM]
  rw [inner_schwartz_split_re_im_on, inner_schwartz_split_re_im_on, hd, hd, hd, hd,
    hg j k _ (hsupp _), hg j k _ (hsupp _)]

private lemma harmonic_normalHalfSpace_slice_ode
    {g : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))} (hg : IsHarmonicOnNormalHalfSpace g)
    (ψ : 𝓢(ℝ, ℝ)) (hψ : tsupport (ψ : ℝ → ℝ) ⊆ Ioi 0) (ηhat : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ z : ℝ × E, (ηhat z.2 : ℂ) *
      ((((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) z.1 : ℂ) -
        (((2 * π) ^ 2 * ‖z.2‖ ^ 2 : ℝ) : ℂ) * (ψ z.1 : ℂ)) *
        (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) :
          WithLp 2 (ℝ × E) → ℂ) (WithLp.toLp 2 z)) ∂(volume.prod volume) = 0 := by
  let U : WithLp 2 (ℝ × E) → ℂ :=
    (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) : WithLp 2 (ℝ × E) → ℂ)
  let ψC := SchwartzMap.postcompCLM Complex.ofRealCLM ψ
  let d2ψC := SchwartzMap.postcompCLM Complex.ofRealCLM (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ))
  let ηhatS : 𝓢(E, ℂ) := (ηhat.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ηhat.contDiff)
  let η : 𝓢(E, ℂ) := 𝓕⁻ ηhatS; have hFη : 𝓕 η = ηhatS := FourierTransform.fourier_fourierInv_eq _
  have h0 := isHarmonicOnNormalHalfSpace_complex hg (tensorSchwartzOn E ψ η)
    (tsupport_tensorSchwartzOn_subset E hψ η)
  have htoLp_add (f₁ f₂ : 𝓢(WithLp 2 (ℝ × E), ℂ)) :
      (f₁ + f₂).toLp 2 volume = f₁.toLp 2 volume + f₂.toLp 2 volume := Lp.ext (by
    filter_upwards [(f₁ + f₂).coeFn_toLp 2 volume, Lp.coeFn_add (f₁.toLp 2 volume)
      (f₂.toLp 2 volume), f₁.coeFn_toLp 2 volume, f₂.coeFn_toLp 2 volume] with y h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl)
  have hFLη : Lp.fourierTransformₗᵢ E ℂ ((Δ η).toLp 2 volume) = (𝓕 (Δ η) : 𝓢(E, ℂ)).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq (Δ η)
  rw [laplacian_tensorSchwartzOn, htoLp_add, toLp_tensorSchwartzOn, toLp_tensorSchwartzOn,
    ← (tangentialFourierL2On E).inner_map_map, map_add, tangentialFourierL2On_tensorLp2On,
    tangentialFourierL2On_tensorLp2On, inner_add_left, inner_tensorLp2On, inner_tensorLp2On,
    show Lp.fourierTransformₗᵢ E ℂ (η.toLp 2 volume) = ηhatS.toLp 2 volume from by
      change 𝓕 (η.toLp 2 volume) = _; rw [SchwartzMap.toLp_fourier_eq, hFη], hFLη] at h0
  have hint_t (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure E)) :
      Integrable (fun y : WithLp 2 (ℝ × E) ↦
        star ((f₁ : ℝ → ℂ) y.fst * (f₂ : E → ℂ) y.snd) * U y) volume :=
    ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' ((Lp.memLp (tensorLp2On E f₁ f₂)).ae_eq
      (coeFn_tensorLp2On E f₁ f₂))).integrable_mul
      (Lp.memLp (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g)))).congr
      (Eventually.of_forall fun _ ↦ by simp [RCLike.star_def, U])
  rw [← integral_add (hint_t _ _) (hint_t _ _)] at h0
  have hI : ∫ y : WithLp 2 (ℝ × E), (star ((d2ψC.toLp 2 volume : ℝ → ℂ) y.fst *
        (ηhatS.toLp 2 volume : E → ℂ) y.snd) * U y +
      star ((ψC.toLp 2 volume : ℝ → ℂ) y.fst *
        ((𝓕 (Δ η) : 𝓢(E, ℂ)).toLp 2 volume : E → ℂ) y.snd) * U y) =
      ∫ y : WithLp 2 (ℝ × E), (ηhat y.snd : ℂ) *
        ((((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) y.fst : ℂ) -
          (((2 * π) ^ 2 * ‖y.snd‖ ^ 2 : ℝ) : ℂ) * (ψ y.fst : ℂ)) * U y) := by
    refine integral_congr_ae ?_
    filter_upwards [(qmp_normal_fst E).ae_eq_comp (d2ψC.coeFn_toLp 2 volume),
      (qmp_normal_snd E).ae_eq_comp (ηhatS.coeFn_toLp 2 volume),
      (qmp_normal_fst E).ae_eq_comp (ψC.coeFn_toLp 2 volume),
      (qmp_normal_snd E).ae_eq_comp ((𝓕 (Δ η) : 𝓢(E, ℂ)).coeFn_toLp 2 volume)] with y h1 h2 h3 h4
    simp only [Function.comp_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, SchwartzMap.fourier_laplacian_apply, hFη]
    rw [show ηhatS y.snd = (ηhat y.snd : ℂ) from rfl]
    simp only [d2ψC, ψC, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.real_smul,
      star_mul', RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
  have hcomp := (volume_preserving_normal_toLp E).integral_comp (measurableEmbedding_normal_toLp E)
    (fun y : WithLp 2 (ℝ × E) ↦ (ηhat y.snd : ℂ) *
      ((((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) y.fst : ℂ) -
        (((2 * π) ^ 2 * ‖y.snd‖ ^ 2 : ℝ) : ℂ) * (ψ y.fst : ℂ)) * U y))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hcomp; rw [hcomp, ← hI]; exact h0

private lemma testFunction_mean_lt_and_gt {Opos : Opens ℝ} (η : 𝓓(Opos, ℝ)) (c : ℝ)
    (hnn : ∀ t, 0 ≤ η t) (hint1 : ∫ t : ℝ, η t = 1) :
    (tsupport (η : ℝ → ℝ) ⊆ Ioo (c - 1) c → ∫ t : ℝ, t * η t < c) ∧
    (tsupport (η : ℝ → ℝ) ⊆ Ioo c (c + 1) → c < ∫ t : ℝ, t * η t) := by
  have h1 : Integrable (fun t : ℝ ↦ t * η t) volume :=
    (continuous_id.mul η.contDiff.continuous).integrable_of_hasCompactSupport
      η.hasCompactSupport.mul_left
  have h2 : Integrable (fun t : ℝ ↦ c * η t) volume :=
    (η.contDiff.continuous.integrable_of_hasCompactSupport η.hasCompactSupport).const_mul c
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, η t₀ ≠ 0 := by
    by_contra hall; push Not at hall; have : (1 : ℝ) = 0 := by rw [← hint1]; simp [hall]
    norm_num at this
  have hpos_mul {f : ℝ → ℝ} (hf_c : Continuous f) (hf_int : Integrable (fun t ↦ f t * η t) volume)
      (hf_nn : ∀ t, η t ≠ 0 → 0 ≤ f t) (hf_t₀ : f t₀ ≠ 0) : 0 < ∫ t : ℝ, f t * η t :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := t₀)
      (hf_c.mul η.contDiff.continuous) hf_int (fun t ↦ by
        by_cases ht : η t = 0
        · calc (0 : ℝ) ≤ f t * 0 := by norm_num
              _ = f t * η t := by rw [ht]
        · exact mul_nonneg (hf_nn t ht) (hnn t)) (mul_ne_zero hf_t₀ ht₀)
  refine ⟨fun hsupp ↦ ?_, fun hsupp ↦ ?_⟩
  · have hpos := hpos_mul (by fun_prop : Continuous fun t : ℝ ↦ c - t)
      ((h2.sub h1).congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring))
      (fun t ht ↦ by linarith [(hsupp (subset_tsupport _ ht)).2])
      (by linarith [(hsupp (subset_tsupport _ ht₀)).2])
    rw [show (fun t : ℝ ↦ (c - t) * η t) = fun t ↦ c * η t - t * η t from funext fun _ ↦ by ring,
      integral_sub h2 h1, integral_const_mul, hint1, mul_one] at hpos; linarith
  · have hpos := hpos_mul (by fun_prop : Continuous fun t : ℝ ↦ t - c)
      ((h1.sub h2).congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring))
      (fun t ht ↦ by linarith [(hsupp (subset_tsupport _ ht)).1])
      (by linarith [(hsupp (subset_tsupport _ ht₀)).1])
    rw [show (fun t : ℝ ↦ (t - c) * η t) = fun t ↦ t * η t - c * η t from funext fun _ ↦ by ring,
      integral_sub h1 h2, integral_const_mul, hint1, mul_one] at hpos; linarith

private lemma locallyIntegrable_iteratedAntideriv {Up : ℝ × E → ℂ}
    (hUp2 : MemLp Up 2 (volume.prod volume))
    (hslice_L2 : ∀ᵐ ξ' ∂(volume : Measure E), MemLp (fun t : ℝ ↦ Up (t, ξ')) 2 volume) :
    LocallyIntegrable
      (fun z : ℝ × E ↦ ∫ s in (1 : ℝ)..z.1, ∫ r in (1 : ℝ)..s, Up (r, z.2))
      (volume.prod volume) := by
  let I₁ : ℝ × E → ℂ := fun z ↦ ∫ r in (1 : ℝ)..z.1, Up (r, z.2)
  let I₂ : ℝ × E → ℂ := fun z ↦ ∫ s in (1 : ℝ)..z.1, I₁ (s, z.2)
  have hUp_sq := (memLp_two_iff_integrable_sq_norm hUp2.aestronglyMeasurable).1 hUp2
  let S : E → ℝ := fun ξ' ↦ Real.sqrt (∫ t : ℝ, ‖Up (t, ξ')‖ ^ 2)
  have hS_loc : LocallyIntegrable S volume :=
    ((memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hUp_sq.aestronglyMeasurable.comp_measurePreserving
        Measure.measurePreserving_swap).integral_prod_right'))).2
      (hUp_sq.integral_prod_right.congr (Eventually.of_forall fun ξ' ↦ by
        simp [Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]))).locallyIntegrable one_le_two
  have hI₁_bound : ∀ᵐ ξ' ∂(volume : Measure E), ∀ t, ‖I₁ (t, ξ')‖ ≤ Real.sqrt |t - 1| * S ξ' := by
    filter_upwards [hslice_L2] with ξ' hξ' t
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (1 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hle := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (memLp_const (1 : ℝ)) (by simpa using hξ'.norm.restrict (s := Set.uIoc (1 : ℝ) t))
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _),
      Real.rpow_two, ← Real.sqrt_eq_rpow] at hle
    refine (?_ : ‖I₁ (t, ξ')‖ ≤ ∫ r in Set.uIoc (1 : ℝ) t, ‖Up (r, ξ')‖).trans
      (hle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (setIntegral_le_integral
        ((memLp_two_iff_integrable_sq_norm hξ'.aestronglyMeasurable).1 hξ')
        (Eventually.of_forall fun _ ↦ sq_nonneg _))) (Real.sqrt_nonneg _)))
    rcases le_total 1 t with h1t | ht1
    · simp only [I₁, intervalIntegral.integral_of_le h1t, Set.uIoc_of_le h1t]
      exact norm_integral_le_integral_norm _
    · simp only [I₁, intervalIntegral.integral_of_ge ht1, Set.uIoc_of_ge ht1, norm_neg]
      exact norm_integral_le_integral_norm _
  have hI₂_bound : ∀ᵐ ξ' ∂(volume : Measure E), ∀ t : ℝ,
      ‖I₂ (t, ξ')‖ ≤ |t - 1| * Real.sqrt |t - 1| * S ξ' := by
    filter_upwards [hI₁_bound] with ξ' hξ' t
    have hle : ∀ s ∈ Set.uIoc (1 : ℝ) t, ‖I₁ (s, ξ')‖ ≤ Real.sqrt |t - 1| * S ξ' := fun s hs ↦
      (hξ' s).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt <| by
        rcases le_total 1 t with h1t | ht1
        · rw [Set.uIoc_of_le h1t] at hs; rw [abs_of_nonneg (by linarith [hs.1]),
            abs_of_nonneg (by linarith)]; linarith [hs.2]
        · rw [Set.uIoc_of_ge ht1] at hs; rw [abs_of_nonpos (by linarith [hs.2]),
            abs_of_nonpos (by linarith)]; linarith [hs.1]) (Real.sqrt_nonneg _))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hle).trans_eq (by ring)
  have hI₂_meas : AEStronglyMeasurable I₂ (volume.prod volume) :=
    aestronglyMeasurable_intervalIntegral_oneOn E
      (aestronglyMeasurable_intervalIntegral_oneOn E hUp2.aestronglyMeasurable)
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨M, hM⟩ := (hK.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  have hbound_int : IntegrableOn (fun z : ℝ × E ↦ ((M + 1) * Real.sqrt (M + 1)) * S z.2)
      (Metric.closedBall (0 : ℝ) M ×ˢ (Prod.snd '' K)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact (integrableOn_const
      (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)).mul_prod
      (hS_loc.integrableOn_isCompact (hK.image continuous_snd))
  refine (hbound_int.mono_set fun _ hz ↦ ⟨hM (mem_image_of_mem _ hz), mem_image_of_mem _ hz⟩).mono'
    hI₂_meas.restrict ?_
  filter_upwards [ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae hI₂_bound),
    ae_restrict_mem hK.measurableSet] with z hz hzk
  have hzM : |z.1| ≤ M := by simpa [Real.dist_eq] using hM (mem_image_of_mem _ hzk)
  have hsub1 : |z.1 - 1| ≤ M + 1 := (abs_sub z.1 1).trans (by rw [abs_one]; linarith)
  have hM0 : 0 ≤ M + 1 := (abs_nonneg _).trans hsub1; refine (hz z.1).trans ?_; gcongr

private lemma integral_sub_sub {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : α → F}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x - g x - h x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) - (∫ x, h x ∂μ) := by
  have hs := integral_sub (hf.sub hg) hh; have hs1 := integral_sub hf hg
  simp only [Pi.sub_apply] at hs hs1; rw [hs, hs1]

/-- **Main harmonic characterization on the normal half-space**: if
$g \in L^2(H_E; \mathbb{C})$ is weakly harmonic on $H_E$, then its tangential Fourier transform
has the exponential form $\mathbf{1}_{t > 0} c(\xi') e^{-2\pi \|\xi'\| t}$ almost everywhere on
`WithLp 2 (ℝ × E)`, with $c : E \to \mathbb{C}$ strongly measurable. -/
theorem exists_tangentialFourier_of_harmonic_normalHalfSpace [Nontrivial E]
    {g : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))}
    (hg : IsHarmonicOnNormalHalfSpace g) :
    ∃ c : E → ℂ, AEStronglyMeasurable c volume ∧
      (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) : WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := by
  let U : WithLp 2 (ℝ × E) → ℂ :=
    (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) : WithLp 2 (ℝ × E) → ℂ)
  let Up : ℝ × E → ℂ := fun z ↦ U (WithLp.toLp 2 z); have hU2 : MemLp U 2 volume := Lp.memLp _
  have hUp2 : MemLp Up 2 (volume.prod volume) :=
    hU2.comp_measurePreserving (volume_preserving_normal_toLp E)
  have hUp_sq : Integrable (fun z : ℝ × E ↦ ‖Up z‖ ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hUp2.aestronglyMeasurable).1 hUp2
  have hslice_L2 : ∀ᵐ ξ' ∂(volume : Measure E), MemLp (fun t : ℝ ↦ Up (t, ξ')) 2 volume := by
    obtain ⟨g₀, hg₀_m, hg₀_ae⟩ := hUp2.aestronglyMeasurable
    filter_upwards [hUp_sq.prod_left_ae, Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg₀_ae)] with ξ' hsq hmeas_ae
    exact (memLp_two_iff_integrable_sq_norm
      ((hg₀_m.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr
        (by filter_upwards [hmeas_ae] with t ht; exact ht.symm))).2 hsq
  let I₁ : ℝ × E → ℂ := fun z ↦ ∫ r in (1 : ℝ)..z.1, Up (r, z.2)
  let I₂ : ℝ × E → ℂ := fun z ↦ ∫ s in (1 : ℝ)..z.1, I₁ (s, z.2)
  let w : ℝ × E → ℂ := fun z ↦ Up z - (((2 * π) ^ 2 * ‖z.2‖ ^ 2 : ℝ) : ℂ) * I₂ z
  let Opos : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
  obtain ⟨η₁, hη₁_supp, hη₁_nn, hη₁_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤)
    (Ω := Opos) (μ := volume) isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
    (fun t ht ↦ lt_trans (by norm_num) ht.1 : Ioo (1 : ℝ) 2 ⊆ Opos)
  obtain ⟨η₂, hη₂_supp, hη₂_nn, hη₂_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤)
    (Ω := Opos) (μ := volume) isOpen_Ioo ⟨5 / 2, by norm_num, by norm_num⟩
    (fun t ht ↦ lt_trans (by norm_num) ht.1 : Ioo (2 : ℝ) 3 ⊆ Opos)
  let μ₁ : ℝ := ∫ t : ℝ, t * η₁ t; let μ₂ : ℝ := ∫ t : ℝ, t * η₂ t
  have hμ_lt : μ₁ < μ₂ := by
    linarith [(testFunction_mean_lt_and_gt η₁ 2 hη₁_nn hη₁_int).1 (by norm_num; exact hη₁_supp),
      (testFunction_mean_lt_and_gt η₂ 2 hη₂_nn hη₂_int).2 (by norm_num; exact hη₂_supp)]
  have hμ_ne : ((μ₂ - μ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hμ_lt.ne')
  let W₁ : E → ℂ := fun ξ' ↦ ∫ t : ℝ, (η₁ t : ℂ) * w (t, ξ')
  let W₂ : E → ℂ := fun ξ' ↦ ∫ t : ℝ, (η₂ t : ℂ) * w (t, ξ')
  let A : E → ℂ := fun ξ' ↦ (W₂ ξ' - W₁ ξ') / ((μ₂ - μ₁ : ℝ) : ℂ)
  let B : E → ℂ := fun ξ' ↦ ((μ₂ : ℂ) * W₁ ξ' - (μ₁ : ℂ) * W₂ ξ') / ((μ₂ - μ₁ : ℝ) : ℂ)
  let V : Opens (ℝ × E) := ⟨(Ioi (0 : ℝ)) ×ˢ (univ : Set E), isOpen_Ioi.prod isOpen_univ⟩
  let F : ℝ × E → ℂ := fun z ↦ w z - A z.2 * (z.1 : ℂ) - B z.2
  have hw_loc : LocallyIntegrable w (volume.prod volume) :=
    (hUp2.locallyIntegrable one_le_two).sub ((locallyIntegrable_iteratedAntideriv hUp2
      hslice_L2).continuous_mul (Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))))
  have hprod_mul_w_int (φ : 𝓓(Opos, ℝ)) {K : Set E} (hK : IsCompact K) :
      Integrable (fun z : ℝ × E ↦ (φ z.1 : ℂ) * w z) (volume.prod (volume.restrict K)) := by
    have hwK := hw_loc.integrableOn_isCompact (φ.hasCompactSupport.prod hK)
    obtain ⟨C, hC⟩ :=
      φ.contDiff.continuous.norm.bddAbove_range_of_hasCompactSupport φ.hasCompactSupport.norm
    have hφK : IntegrableOn (fun z : ℝ × E ↦ (φ z.1 : ℂ) * w z)
        (tsupport (φ : ℝ → ℝ) ×ˢ K) (volume.prod volume) :=
      (hwK.norm.const_mul C).mono' ((Complex.continuous_ofReal.comp
          (φ.contDiff.continuous.comp continuous_fst)).aestronglyMeasurable.mul
          hwK.aestronglyMeasurable) (Eventually.of_forall fun z ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hC ⟨z.1, rfl⟩) (norm_nonneg _))
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict, ← IntegrableOn,
      ← integrable_indicator_iff (MeasurableSet.univ.prod hK.measurableSet),
      show (univ ×ˢ K).indicator (fun z : ℝ × E ↦ (φ z.1 : ℂ) * w z) =
          (tsupport (φ : ℝ → ℝ) ×ˢ K).indicator (fun z : ℝ × E ↦ (φ z.1 : ℂ) * w z) from by
        ext z; by_cases hz2 : z.2 ∈ K <;> by_cases hz1 : z.1 ∈ tsupport (φ : ℝ → ℝ) <;>
          simp [hz1, hz2, image_eq_zero_of_notMem_tsupport],
      integrable_indicator_iff (φ.hasCompactSupport.isClosed.measurableSet.prod hK.measurableSet)]
    exact hφK
  have hW_loc (φ : 𝓓(Opos, ℝ)) :
      LocallyIntegrable (fun ξ' : E ↦ ∫ t : ℝ, (φ t : ℂ) * w (t, ξ')) volume :=
    locallyIntegrable_iff.2 fun _ hK ↦ (hprod_mul_w_int φ hK).integral_prod_right
  have hloc_smul (c : ℂ) {f : E → ℂ} (hf : LocallyIntegrable f volume) :
      LocallyIntegrable (fun ξ' ↦ c * f ξ') volume :=
    locallyIntegrable_iff.2 fun _ hK ↦ (hf.integrableOn_isCompact hK).const_mul c
  have hA_loc : LocallyIntegrable A volume :=
    (hloc_smul (((μ₂ - μ₁ : ℝ) : ℂ)⁻¹) ((hW_loc η₂).sub (hW_loc η₁))).congr
      (Eventually.of_forall fun ξ' ↦ by simp only [A, Pi.sub_apply]; ring)
  have hB_loc : LocallyIntegrable B volume := (hloc_smul (((μ₂ - μ₁ : ℝ) : ℂ)⁻¹)
      ((hloc_smul (μ₂ : ℂ) (hW_loc η₁)).sub (hloc_smul (μ₁ : ℂ) (hW_loc η₂)))).congr
      (Eventually.of_forall fun ξ' ↦ by simp only [B, Pi.sub_apply]; ring)
  have hprod_loc (f₁ : ℝ → ℂ) (f₂ : E → ℂ) (hf₁ : Continuous f₁)
      (hf₂ : LocallyIntegrable f₂ volume) :
      LocallyIntegrable (fun z : ℝ × E ↦ f₁ z.1 * f₂ z.2) (volume.prod volume) :=
    locallyIntegrable_iff.2 fun K hK ↦
      ((by rw [IntegrableOn, ← Measure.prod_restrict]; exact (hf₁.continuousOn.integrableOn_compact
        (hK.image continuous_fst)).mul_prod (hf₂.integrableOn_isCompact (hK.image continuous_snd)) :
        IntegrableOn (fun z : ℝ × E ↦ f₁ z.1 * f₂ z.2)
          ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) (volume.prod volume))).mono_set
        (fun _ hz ↦ ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩)
  have hF_loc : LocallyIntegrable F (volume.prod volume) :=
    (hw_loc.sub ((hprod_loc (fun t ↦ (t : ℂ)) A Complex.continuous_ofReal hA_loc).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _))).sub
      ((hprod_loc (fun _ ↦ (1 : ℂ)) B continuous_const hB_loc).congr
        (Eventually.of_forall fun _ ↦ one_mul _))
  let T : 𝓓'(V, ℂ) := Distribution.ofFun V F (volume.prod volume) ⊤
  have hV_eq : (V : Set (ℝ × E)) = (Opos : Set ℝ) ×ˢ ((⊤ : Opens E) : Set E) := rfl
  have hT_zero : T = 0 := by
    refine TestFunction.ext_prodSMulCLM hV_eq fun ηhat φ ↦ ?_
    rw [zero_apply, Distribution.ofFun_apply (hF_loc.locallyIntegrableOn _)]
    have hval (z : ℝ × E) : (TestFunction.prodSMulCLM ηhat hV_eq.symm.subset φ z) • F z =
        (ηhat z.2 : ℂ) * ((φ z.1 : ℂ) * F z) := by
      simp only [TestFunction.prodSMulCLM_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
      ring
    simp_rw [hval]
    rw [MeasureTheory.integral_prod_symm _ (((TestFunction.prodSMulCLM ηhat hV_eq.symm.subset
      φ).integrable_smul (hF_loc.locallyIntegrableOn _)).congr (Eventually.of_forall hval))]
    let Iφ0 : ℝ := ∫ t : ℝ, φ t; let Iφ1 : ℝ := ∫ t : ℝ, t * φ t
    let c₁ : ℝ := (μ₂ * Iφ0 - Iφ1) / (μ₂ - μ₁); let c₂ : ℝ := (Iφ1 - μ₁ * Iφ0) / (μ₂ - μ₁)
    let hfun : 𝓓(Opos, ℝ) := φ - c₁ • η₁ - c₂ • η₂
    have h_int0 (f : 𝓓(Opos, ℝ)) : Integrable (fun t : ℝ ↦ f t) volume :=
      f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have h_int1 (f : 𝓓(Opos, ℝ)) : Integrable (fun t : ℝ ↦ t * f t) volume :=
      (continuous_id.mul f.contDiff.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_left
    have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hμ_lt.ne'
    have hh0 : ∫ t : ℝ, hfun t = 0 := by
      rw [show (fun t : ℝ ↦ hfun t) = fun t ↦ φ t - c₁ * η₁ t - c₂ * η₂ t from funext fun _ ↦ by
          simp [hfun], integral_sub_sub (h_int0 φ) ((h_int0 η₁).const_mul c₁)
          ((h_int0 η₂).const_mul c₂), integral_const_mul, integral_const_mul, hη₁_int, hη₂_int]
      simp only [c₁, c₂, Iφ0]; field_simp [hne]; ring
    have hh1 : ∫ t : ℝ, t * hfun t = 0 := by
      rw [show (fun t : ℝ ↦ t * hfun t) = fun t ↦ t * φ t - c₁ * (t * η₁ t) - c₂ * (t * η₂ t)
          from funext fun _ ↦ by simp [hfun]; ring, integral_sub_sub (h_int1 φ)
          ((h_int1 η₁).const_mul c₁) ((h_int1 η₂).const_mul c₂),
        integral_const_mul, integral_const_mul]
      change Iφ1 - c₁ * μ₁ - c₂ * μ₂ = 0; simp only [c₁, c₂]; field_simp [hne]; ring
    obtain ⟨ψ, hψ_supp, hψ_cs, hψ_eq⟩ := exists_doubleAntideriv_testFunction hh0 hh1
    have hinner_eq : ∀ᵐ ξ' ∂(volume.restrict (tsupport (ηhat : E → ℝ))),
        ∫ t : ℝ, (φ t : ℂ) * F (t, ξ') = ∫ t : ℝ, (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) -
          (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) * (ψ t : ℂ)) * Up (t, ξ') := by
      filter_upwards [(hprod_mul_w_int φ ηhat.hasCompactSupport).prod_left_ae,
        (hprod_mul_w_int η₁ ηhat.hasCompactSupport).prod_left_ae,
        (hprod_mul_w_int η₂ ηhat.hasCompactSupport).prod_left_ae,
        ae_restrict_of_ae hslice_L2] with ξ' hφw hη₁w hη₂w hξ'L2
      have hφ1_c : Integrable (fun t : ℝ ↦ (φ t : ℂ) * (A ξ' * (t : ℂ))) volume :=
        ((Complex.ofRealCLM.integrable_comp (h_int1 φ)).const_mul (A ξ')).congr
          (Eventually.of_forall fun t ↦ by
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring)
      have hφ0_c : Integrable (fun t : ℝ ↦ (φ t : ℂ) * B ξ') volume :=
        ((Complex.ofRealCLM.integrable_comp (h_int0 φ)).const_mul (B ξ')).congr
          (Eventually.of_forall fun t ↦ by simp only [Complex.ofRealCLM_apply]; ring)
      have hstepAB : ∫ t : ℝ, (φ t : ℂ) * F (t, ξ') = ∫ t : ℝ, (hfun t : ℂ) * w (t, ξ') := by
        rw [show (fun t : ℝ ↦ (φ t : ℂ) * F (t, ξ')) = fun t ↦
              (φ t : ℂ) * w (t, ξ') - (φ t : ℂ) * (A ξ' * (t : ℂ)) - (φ t : ℂ) * B ξ' from
            funext fun t ↦ by simp only [F]; ring, integral_sub_sub hφw hφ1_c hφ0_c,
          show (fun t : ℝ ↦ (hfun t : ℂ) * w (t, ξ')) = fun t ↦ (φ t : ℂ) * w (t, ξ') -
              (c₁ : ℂ) * ((η₁ t : ℂ) * w (t, ξ')) - (c₂ : ℂ) * ((η₂ t : ℂ) * w (t, ξ')) from
            funext fun t ↦ by simp [hfun]; ring,
          integral_sub_sub hφw (hη₁w.const_mul (c₁ : ℂ)) (hη₂w.const_mul (c₂ : ℂ)),
          integral_const_mul, integral_const_mul,
          show ∫ t : ℝ, (φ t : ℂ) * (A ξ' * (t : ℂ)) = A ξ' * (Iφ1 : ℂ) from by
            rw [show (fun t : ℝ ↦ (φ t : ℂ) * (A ξ' * (t : ℂ))) = fun t ↦ A ξ' * ((t * φ t : ℝ) : ℂ)
              from funext fun t ↦ by push_cast; ring, integral_const_mul, integral_complex_ofReal],
          show ∫ t : ℝ, (φ t : ℂ) * B ξ' = B ξ' * (Iφ0 : ℂ) from by
            rw [show (fun t : ℝ ↦ (φ t : ℂ) * B ξ') = fun t ↦ B ξ' * (φ t : ℂ) from
              funext fun t ↦ mul_comm _ _, integral_const_mul, integral_complex_ofReal]]
        change _ = (∫ t : ℝ, (φ t : ℂ) * w (t, ξ')) - (c₁ : ℂ) * W₁ ξ' - (c₂ : ℂ) * W₂ ξ'
        simp only [A, B, c₁, c₂]; push_cast; field_simp [hμ_ne]; ring
      have h1_int : Integrable (fun t : ℝ ↦
          ((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) * Up (t, ξ')) volume :=
        ((SchwartzMap.postcompCLM Complex.ofRealCLM
          (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ))).memLp 2 volume).integrable_mul hξ'L2
      have h2_int : Integrable (fun t : ℝ ↦
          (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) * ((ψ t : ℂ) * Up (t, ξ'))) volume :=
        (((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).memLp 2 volume).integrable_mul
          hξ'L2).const_mul _
      have hw_eq : (fun t : ℝ ↦ (hfun t : ℂ) * w (t, ξ')) = fun t ↦
          ((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) * Up (t, ξ') -
            (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) *
              (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) * I₂ (t, ξ')) :=
        funext fun t ↦ by rw [hψ_eq t]; simp only [w]; ring
      have h3_int : Integrable (fun t : ℝ ↦ (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) *
          (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) * I₂ (t, ξ'))) volume := by
        rw [show (fun t : ℝ ↦ (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) *
              (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) * I₂ (t, ξ'))) = fun t ↦
            ((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) * Up (t, ξ') -
              (hfun t : ℂ) * w (t, ξ') from funext fun t ↦ by rw [congrFun hw_eq t]; ring]
        exact h1_int.sub (((hφw.sub (hη₁w.const_mul (c₁ : ℂ))).sub
          (hη₂w.const_mul (c₂ : ℂ))).congr (Eventually.of_forall fun t ↦ by simp [hfun]; ring))
      rw [hstepAB, hw_eq, integral_sub h1_int h3_int, integral_const_mul,
        integral_secondDeriv_mul_doubleAntideriv
          ((hξ'L2.locallyIntegrable one_le_two).locallyIntegrableOn _) ψ hψ_supp hψ_cs,
        ← integral_const_mul, ← integral_sub h1_int h2_int]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    have hcongr_out : ∫ ξ' : E, ∫ t : ℝ, (ηhat ξ' : ℂ) * ((φ t : ℂ) * F (t, ξ')) =
        ∫ ξ' : E, ∫ t : ℝ, (ηhat ξ' : ℂ) *
          ((((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t : ℂ) -
            (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) * (ψ t : ℂ)) * Up (t, ξ')) := by
      have hsupp_eq : ∀ (Kfn : E → ℂ), (∀ ξ' ∉ tsupport (ηhat : E → ℝ), Kfn ξ' = 0) →
          ∫ ξ' : E, Kfn ξ' = ∫ ξ' in tsupport (ηhat : E → ℝ), Kfn ξ' := fun _ h ↦
        (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm
      rw [hsupp_eq _ fun ξ' h ↦ by simp [image_eq_zero_of_notMem_tsupport h],
        hsupp_eq _ fun ξ' h ↦ by simp [image_eq_zero_of_notMem_tsupport h]]
      refine setIntegral_congr_ae ηhat.hasCompactSupport.isClosed.measurableSet ?_
      filter_upwards [(ae_restrict_iff' ηhat.hasCompactSupport.isClosed.measurableSet).1 hinner_eq]
        with ξ' hξ' hmem
      rw [integral_const_mul, integral_const_mul, hξ' hmem]
    have hcs1 : HasCompactSupport (fun z : ℝ × E ↦ (ηhat z.2 : ℂ) *
        (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) z.1 : ℂ) -
          (((2 * π) ^ 2 * ‖z.2‖ ^ 2 : ℝ) : ℂ) * (ψ z.1 : ℂ))) :=
      (hψ_cs.prod ηhat.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun z hz ↦ ⟨by_contra fun hnot ↦ hz (by
          simp [image_eq_zero_of_notMem_tsupport hnot,
            image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ((SchwartzMap.tsupport_lineDerivOp_subset
              _ _).trans (SchwartzMap.tsupport_lineDerivOp_subset _ _) hm)]),
          subset_tsupport _ fun h0 ↦ hz (by simp [h0])⟩)
          (hψ_cs.isClosed.prod ηhat.hasCompactSupport.isClosed))
    have hint_rhs : Integrable (fun z : ℝ × E ↦ (ηhat z.2 : ℂ) *
        ((((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) z.1 : ℂ) -
          (((2 * π) ^ 2 * ‖z.2‖ ^ 2 : ℝ) : ℂ) * (ψ z.1 : ℂ)) * Up z))
        (volume.prod volume) :=
      (((by fun_prop : Continuous fun z : ℝ × E ↦ (ηhat z.2 : ℂ) *
        (((∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) z.1 : ℂ) -
          (((2 * π) ^ 2 * ‖z.2‖ ^ 2 : ℝ) : ℂ) * (ψ z.1 : ℂ))).memLp_of_hasCompactSupport
        (p := 2) hcs1).integrable_mul hUp2).congr (Eventually.of_forall fun z ↦ by
        dsimp only [Pi.mul_apply]; ring)
    rw [hcongr_out, ← MeasureTheory.integral_prod_symm _ hint_rhs]
    exact harmonic_normalHalfSpace_slice_ode hg ψ hψ_supp ηhat
  have hF_ae : ∀ᵐ z ∂(volume.prod volume), z ∈ (V : Set (ℝ × E)) → F z = 0 :=
    V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF_loc.locallyIntegrableOn _)
      fun φ hφ_sm hφ_cs hφ_supp ↦ by
        let φD : 𝓓(V, ℝ) := ⟨φ, hφ_sm, hφ_cs, hφ_supp⟩
        have h0 : T φD = 0 := by rw [hT_zero]; rfl
        simpa [T, Distribution.ofFun_apply (hF_loc.locallyIntegrableOn _), φD] using h0
  have hF_slice : ∀ᵐ ξ' ∂(volume : Measure E), ∀ᵐ t ∂(volume : Measure ℝ),
      0 < t → F (t, ξ') = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF_ae)] with ξ' hξ'
    filter_upwards [hξ'] with t ht hpos; exact ht ⟨hpos, mem_univ _⟩
  let c : E → ℂ := fun ξ' ↦ ((4 * π * ‖ξ'‖ : ℝ) : ℂ) *
    ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) * Up (t, ξ')
  have hc_meas : AEStronglyMeasurable c volume := by
    have hUp_r : AEStronglyMeasurable (fun z : E × ℝ ↦ Up (z.2, z.1))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
      exact (hUp2.aestronglyMeasurable.comp_measurePreserving
        Measure.measurePreserving_swap).restrict
    exact (by fun_prop : Continuous fun ξ' : E ↦
      ((4 * π * ‖ξ'‖ : ℝ) : ℂ)).aestronglyMeasurable.mul
        ((by fun_prop : Continuous fun z : E × ℝ ↦
          (Real.exp (-(2 * π * ‖z.1‖ * z.2)) : ℂ)).aestronglyMeasurable.mul
          hUp_r).integral_prod_right'
  have hslice_exp : ∀ᵐ ξ' ∂(volume : Measure E), ∀ᵐ t ∂(volume : Measure ℝ),
      0 < t → Up (t, ξ') = c ξ' * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) := by
    filter_upwards [hF_slice, hslice_L2, ae_ne_zero_volume E] with ξ' hFξ hL2ξ hξ0
    have hk : 0 < 2 * π * ‖ξ'‖ := by positivity
    obtain ⟨c₀, hc₀⟩ := ae_eq_exponential_of_doubleAntideriv hk (A ξ') (B ξ')
      (hL2ξ.restrict (s := Ioi 0)) (by
        rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards [hFξ] with t ht hpos
        have h0 := ht hpos; simp only [F, w, I₂, I₁] at h0
        rw [show (((2 * π * ‖ξ'‖ : ℝ) : ℂ) ^ 2) = (((2 * π) ^ 2 * ‖ξ'‖ ^ 2 : ℝ) : ℂ) by
          push_cast; ring]; linear_combination h0)
    have hc_eq : c ξ' = c₀ := by
      have hcongr : ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) * Up (t, ξ') =
          ∫ t in Ioi (0 : ℝ), c₀ * ((Real.exp (-(4 * π * ‖ξ'‖) * t) : ℝ) : ℂ) := by
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hc₀] with t ht hpos
        rw [ht hpos, ← mul_assoc, mul_comm (Real.exp _ : ℂ) c₀, mul_assoc,
          ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
      have hint_eq : ∫ t in Ioi (0 : ℝ), (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) * Up (t, ξ') =
          c₀ * ((∫ t in Ioi (0 : ℝ), Real.exp (-(4 * π * ‖ξ'‖) * t) : ℝ) : ℂ) := by
        rw [hcongr, integral_const_mul, integral_complex_ofReal]
      simp only [c]; rw [hint_eq, integral_exp_mul_Ioi (by linarith : -(4 * π * ‖ξ'‖) < 0) 0]
      simp only [mul_zero, Real.exp_zero]; push_cast
      field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ0),
        Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
    rw [hc_eq]; exact (ae_restrict_iff' measurableSet_Ioi).1 hc₀
  refine ⟨c, hc_meas, ?_⟩
  have hpos_prod : ∀ᵐ z ∂(volume.prod volume),
      0 < z.1 → Up z = c z.2 * (Real.exp (-(2 * π * ‖z.2‖ * z.1)) : ℂ) := by
    let target : ℝ × E → ℂ := fun z ↦
      if 0 < z.1 then c z.2 * (Real.exp (-(2 * π * ‖z.2‖ * z.1)) : ℂ) else 0
    have htarget_meas : AEStronglyMeasurable target (volume.prod volume) :=
      (((hc_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (by fun_prop : Continuous fun z : ℝ × E ↦
          (Real.exp (-(2 * π * ‖z.2‖ * z.1)) : ℂ)).aestronglyMeasurable).indicator
        ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_fst)).congr
        (Eventually.of_forall fun z ↦ by by_cases hz : 0 < z.1 <;> simp [target, hz])
    have hnonpos_slice : ∀ᵐ ξ' ∂(volume : Measure E), ∀ᵐ t ∂(volume : Measure ℝ),
        ¬0 < t → Up (t, ξ') = 0 :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((volume_preserving_normal_toLp E).quasiMeasurePreserving.ae
          (tangentialFourierL2On_extZero_of_nonpos E g)))
    obtain ⟨d, hd_meas, hd_ae⟩ := hUp2.aestronglyMeasurable.sub htarget_meas
    have hdiff_ae : ∀ᵐ ξ' ∂(volume : Measure E), ∀ᵐ t ∂(volume : Measure ℝ),
        Up (t, ξ') - target (t, ξ') = 0 := by
      filter_upwards [hslice_exp, hnonpos_slice] with ξ' h1 h2
      filter_upwards [h1, h2] with t ht1 ht2
      by_cases hpos : 0 < t <;> simp [target, hpos, ht1, ht2]
    have hlint : ∫⁻ z : ℝ × E, ‖d z‖ₑ ∂(volume.prod volume) = 0 := by
      rw [MeasureTheory.lintegral_prod_symm' _ hd_meas.eNorm]
      refine (lintegral_eq_zero_iff (hd_meas.eNorm.comp measurable_swap).lintegral_prod_right').2 ?_
      filter_upwards [hdiff_ae, Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd_ae)] with ξ' hξ' hdξ
      refine (lintegral_eq_zero_iff
        (hd_meas.eNorm.comp (measurable_id.prodMk measurable_const))).2 ?_
      filter_upwards [hξ', hdξ] with t ht hdt
      simp [show d (t, ξ') = 0 from by simpa only [Prod.swap_prod_mk] using hdt.symm.trans ht]
    filter_upwards [(lintegral_eq_zero_iff hd_meas.eNorm).1 hlint, hd_ae] with z hz hdz hpos
    have h0 : Up z - target z = 0 := hdz.trans (by simpa using hz)
    simpa only [target, hpos, ↓reduceIte, sub_eq_zero] using h0
  have hpos_half : ∀ᵐ y ∂(volume : Measure (WithLp 2 (ℝ × E))),
      0 < y.fst → U y = c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) := by
    filter_upwards [(volume_preserving_normal_ofLp E).quasiMeasurePreserving.ae hpos_prod]
      with y hy hpos; simpa [Up] using hy hpos
  filter_upwards [hpos_half, tangentialFourierL2On_extZero_of_nonpos E g] with y h1 h2
  by_cases hy : 0 < y.fst
  · simp only [hy, ↓reduceIte]; exact h1 hy
  · simp only [hy, ↓reduceIte]; exact h2 hy

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_deriv_mul_exp_of_tsupport_Ioo_on (ψ : 𝓢(ℝ, ℝ))
    (hK : tsupport (ψ : ℝ → ℝ) ⊆ Ioo (1 : ℝ) 2) (ξ' : E) :
    ∫ t in Ioi (0 : ℝ), ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ) *
        (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) =
      ((2 * π * ‖ξ'‖ : ℝ) : ℂ) *
        ((∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℝ) : ℂ) := by
  have hψ0 (t) (ht : t ∉ Ioo (1 : ℝ) 2) : ψ t = 0 := image_eq_zero_of_notMem_tsupport (ht <| hK ·)
  have hψ'0 (t) (ht : t ∉ Ioo (1 : ℝ) 2) : (∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      ht (hK (SchwartzMap.tsupport_lineDerivOp_subset _ _ hm))
  have hL : ∫ t in Ioi (0 : ℝ), ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ) *
      (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) =
      ∫ t in (1 : ℝ)..2, ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ) *
        (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [hψ'0 t fun hm ↦ ht (lt_trans (by norm_num) hm.1)],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (1 : ℝ) 2) fun t ht ↦ by
        simp [hψ'0 t fun hm ↦ ht ⟨hm.1, hm.2.le⟩]]
  have hR : ((∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℝ) : ℂ) =
      ∫ t in (1 : ℝ)..2, (ψ t : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) := by
    rw [← integral_complex_ofReal, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [hψ0 t fun hm ↦ ht (lt_trans (by norm_num) hm.1)],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (1 : ℝ) 2) fun t ht ↦ by
        simp [hψ0 t fun hm ↦ ht ⟨hm.1, hm.2.le⟩]]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by push_cast; rfl
  rw [hL, hR, ← intervalIntegral.integral_const_mul]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ (ψ t : ℂ)) (u' := fun t : ℝ ↦ ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ))
    (v := fun t : ℝ ↦ (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ))
    (v' := fun t : ℝ ↦ -((2 * π * ‖ξ'‖ : ℝ) : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ))
    (a := (1 : ℝ)) (b := (2 : ℝ))
    (fun t _ ↦ by
      have hd : HasDerivAt (ψ : ℝ → ℝ) ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t) t := by
        rw [show (∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t = deriv (ψ : ℝ → ℝ) t from by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
            ψ.differentiableAt.hasDerivAt.hasFDerivAt.fderiv,
            ContinuousLinearMap.toSpanSingleton_apply, one_smul]]
        exact ψ.differentiableAt.hasDerivAt
      simpa [Function.comp_def, Complex.real_smul] using
        (Complex.ofRealCLM.hasDerivAt (x := ψ t)).scomp t hd)
    (fun t _ ↦ by
      have hd0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * π * ‖ξ'‖ * s)))
          (Real.exp (-(2 * π * ‖ξ'‖ * t)) * (-(2 * π * ‖ξ'‖))) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * π * ‖ξ'‖)).neg.exp
      have hd1 := hd0.ofReal_comp
      rwa [show ((Real.exp (-(2 * π * ‖ξ'‖ * t)) * -(2 * π * ‖ξ'‖) : ℝ) : ℂ) =
          -((2 * π * ‖ξ'‖ : ℝ) : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) from by
        push_cast; ring] at hd1)
    ((by fun_prop : Continuous fun t ↦ ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ)).intervalIntegrable 1 2)
    ((by fun_prop : Continuous fun t : ℝ ↦
      -((2 * π * ‖ξ'‖ : ℝ) : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ)).intervalIntegrable 1 2)
  have hbd : (ψ 2 : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * 2)) : ℂ) -
      (ψ 1 : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * 1)) : ℂ) = 0 := by
    rw [hψ0 2 (by simp), hψ0 1 (by simp)]; simp
  have hneg : ∫ t in (1 : ℝ)..2, ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t : ℂ) *
      (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) = -(∫ t in (1 : ℝ)..2, (ψ t : ℂ) *
        (-((2 * π * ‖ξ'‖ : ℝ) : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ))) := by
    linear_combination hibp + hbd
  rw [hneg, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma integral_tensor_exponential_eq
    {g : Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))} {c : E → ℂ}
    (hc_eq : (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) :
        WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (ψ₁ : 𝓢(ℝ, ℝ)) (η₁ : 𝓢(E, ℂ)) (m : E → ℂ) (hm : ∀ ξ' : E, star (η₁ ξ') * c ξ' = m ξ') :
    ∫ y : WithLp 2 (ℝ × E), star (((SchwartzMap.postcompCLM Complex.ofRealCLM ψ₁).toLp 2
          volume : ℝ → ℂ) y.fst * (η₁.toLp 2 volume : E → ℂ) y.snd) *
        (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) : WithLp 2 (ℝ × E) → ℂ) y =
      ∫ ξ' : E, m ξ' *
        ∫ t in Ioi (0 : ℝ), (ψ₁ t : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) := by
  let ψC : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM ψ₁
  have hcongr_ae : ∀ᵐ y ∂(volume : Measure (WithLp 2 (ℝ × E))),
      star ((ψC.toLp 2 volume : ℝ → ℂ) y.fst * (η₁.toLp 2 volume : E → ℂ) y.snd) *
          (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g) : WithLp 2 (ℝ × E) → ℂ) y =
        m y.snd * (if 0 < y.fst then
          (ψ₁ y.fst : ℂ) * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) := by
    filter_upwards [(qmp_normal_fst E).ae_eq_comp (ψC.coeFn_toLp 2 volume),
      (qmp_normal_snd E).ae_eq_comp (η₁.coeFn_toLp 2 volume), hc_eq] with y h1 h2 h3
    simp only [Function.comp_apply] at h1 h2; rw [h1, h2, h3]
    simp only [ψC, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, star_mul',
      RCLike.star_def, Complex.conj_ofReal]
    by_cases hy : 0 < y.fst
    · simp only [hy, ite_true]; rw [← hm y.snd]; simp only [RCLike.star_def]; ring
    · simp [hy]
  have hint_h : Integrable (fun y : WithLp 2 (ℝ × E) ↦ m y.snd * (if 0 < y.fst then
      (ψ₁ y.fst : ℂ) * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)) volume := by
    have hmem := (Lp.memLp (tensorLp2On E (ψC.toLp 2 volume) (η₁.toLp 2 volume))).ae_eq
      (coeFn_tensorLp2On E _ _)
    refine ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' hmem).integrable_mul
      (Lp.memLp (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 g)))).congr ?_
    filter_upwards [hcongr_ae] with y hy; simpa [RCLike.star_def] using hy
  have hint_p : Integrable (fun x : ℝ × E ↦ m x.2 * (if 0 < x.1 then
      (ψ₁ x.1 : ℂ) * (Real.exp (-(2 * π * ‖x.2‖ * x.1)) : ℂ) else 0)) (volume.prod volume) :=
    ((volume_preserving_normal_toLp E).integrable_comp_emb
      (measurableEmbedding_normal_toLp E)).2 hint_h |>.congr
      (Eventually.of_forall fun x ↦ by by_cases hx : 0 < x.1 <;> simp [hx])
  have hcomp := (volume_preserving_normal_toLp E).integral_comp (measurableEmbedding_normal_toLp E)
    (fun y : WithLp 2 (ℝ × E) ↦ m y.snd * (if 0 < y.fst then
      (ψ₁ y.fst : ℂ) * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0))
  rw [integral_congr_ae hcongr_ae, ← hcomp,
    show ∫ x : ℝ × E, m (WithLp.toLp 2 x).snd * (if 0 < (WithLp.toLp 2 x).fst then
          (ψ₁ (WithLp.toLp 2 x).fst : ℂ) *
            (Real.exp (-(2 * π * ‖(WithLp.toLp 2 x).snd‖ * (WithLp.toLp 2 x).fst)) : ℂ)
        else 0) ∂(volume.prod volume) =
      ∫ x : ℝ × E, m x.2 * (if 0 < x.1 then
          (ψ₁ x.1 : ℂ) * (Real.exp (-(2 * π * ‖x.2‖ * x.1)) : ℂ) else 0)
        ∂(volume.prod volume) from
      integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : 0 < x.1 <;> simp [hx]),
    MeasureTheory.integral_prod_symm _ hint_p]
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_); dsimp only
  rw [integral_const_mul, ← integral_indicator measurableSet_Ioi,
    show (fun t : ℝ ↦ if 0 < t then (ψ₁ t : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) else 0) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (ψ₁ t : ℂ) * (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ)) from
      funext fun t ↦ by by_cases ht : 0 < t <;> simp [ht]]

private lemma curlFree_normalHalfSpace_test_integral_eq
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : Option ι → Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))} {c : Option ι → E → ℂ}
    (hc_eq : ∀ a, (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 (g a)) :
        WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then c a y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hcurl : IsCurlFreeOnNormalHalfSpace b g) (m : ι)
    (ψ : 𝓢(ℝ, ℝ)) (hK : tsupport (ψ : ℝ → ℝ) ⊆ Ioo (1 : ℝ) 2)
    (ηhat : E → ℝ) (hη_sm : ContDiff ℝ (⊤ : ℕ∞) ηhat) (hη_cs : HasCompactSupport ηhat) :
    ∫ ξ' : E, (ηhat ξ' : ℂ) *
        (((∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℝ) : ℂ) *
          ((-2 * π * Complex.I * (⟪ξ', b m⟫_ℝ : ℂ)) * c none ξ')) =
      ∫ ξ' : E, (ηhat ξ' : ℂ) *
        (((∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℝ) : ℂ) *
          (((2 * π * ‖ξ'‖ : ℝ) : ℂ) * c (some m) ξ')) := by
  let ψC := SchwartzMap.postcompCLM Complex.ofRealCLM ψ
  let dψC := SchwartzMap.postcompCLM Complex.ofRealCLM (∂_{(1 : ℝ)} ψ)
  let ηhatS : 𝓢(E, ℂ) :=
    (hη_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hη_sm)
  let η : 𝓢(E, ℂ) := 𝓕⁻ ηhatS; have hFη : 𝓕 η = ηhatS := FourierTransform.fourier_fourierInv_eq _
  have h0 := isCurlFreeOnNormalHalfSpace_complex b hcurl (some m) none (tensorSchwartzOn E ψ η)
    (tsupport_tensorSchwartzOn_subset E (hK.trans fun _ ht ↦ lt_trans (by norm_num) ht.1) η)
  simp only [normalHalfSpaceBasis_some, normalHalfSpaceBasis_none,
    lineDerivOp_tensorSchwartzOn_tang, lineDerivOp_tensorSchwartzOn_zero,
    toLp_tensorSchwartzOn] at h0
  have h0' :
      ⟪tangentialFourierL2On E (tensorLp2On E (ψC.toLp 2 volume) ((∂_{b m} η).toLp 2 volume)),
        tangentialFourierL2On E (extZeroNormalHalfSpace E 2 (g none))⟫_ℂ =
      ⟪tangentialFourierL2On E (tensorLp2On E (dψC.toLp 2 volume) (η.toLp 2 volume)),
        tangentialFourierL2On E (extZeroNormalHalfSpace E 2 (g (some m)))⟫_ℂ := by
    simpa only [(tangentialFourierL2On E).inner_map_map, ψC, dψC] using h0
  have hFη_toLp : Lp.fourierTransformₗᵢ E ℂ (η.toLp 2 volume) = ηhatS.toLp 2 volume := by
    change 𝓕 (η.toLp 2 volume) = _; rw [SchwartzMap.toLp_fourier_eq, hFη]
  have hFdη_toLp : Lp.fourierTransformₗᵢ E ℂ ((∂_{b m} η).toLp 2 volume) =
      (𝓕 (∂_{b m} η) : 𝓢(E, ℂ)).toLp 2 volume := SchwartzMap.toLp_fourier_eq (∂_{b m} η)
  rw [tangentialFourierL2On_tensorLp2On, tangentialFourierL2On_tensorLp2On,
    inner_tensorLp2On, inner_tensorLp2On, hFη_toLp, hFdη_toLp] at h0'
  have hL := integral_tensor_exponential_eq (hc_eq none) ψ (𝓕 (∂_{b m} η) : 𝓢(E, ℂ))
    (fun ξ' ↦ (ηhat ξ' : ℂ) * ((-2 * π * Complex.I * (⟪ξ', b m⟫_ℝ : ℂ)) * c none ξ'))
    fun ξ' ↦ by
      rw [SchwartzMap.fourier_lineDerivOp_apply, hFη]; change star (_ * (ηhat ξ' : ℂ)) * _ = _
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hR := integral_tensor_exponential_eq (hc_eq (some m)) (∂_{(1 : ℝ)} ψ) ηhatS
    (fun ξ' ↦ (ηhat ξ' : ℂ) * c (some m) ξ') fun ξ' ↦ by
      change star (ηhat ξ' : ℂ) * _ = _; simp only [RCLike.star_def, Complex.conj_ofReal]
  rw [show ∫ ξ' : E, (ηhat ξ' : ℂ) *
        (((∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℝ) : ℂ) *
          ((-2 * π * Complex.I * (⟪ξ', b m⟫_ℝ : ℂ)) * c none ξ')) = _ from
      (hL.trans (integral_congr_ae (Eventually.of_forall fun ξ' ↦ by
        dsimp only; rw [← integral_complex_ofReal]; simp only [Complex.ofReal_mul]; ring))).symm,
    show ∫ ξ' : E, (ηhat ξ' : ℂ) *
        (((∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℝ) : ℂ) *
          (((2 * π * ‖ξ'‖ : ℝ) : ℂ) * c (some m) ξ')) = _ from
      (hR.trans (integral_congr_ae (Eventually.of_forall fun ξ' ↦ by
        dsimp only; rw [integral_deriv_mul_exp_of_tsupport_Ioo_on ψ hK ξ']; ring))).symm, h0']

/-- **Curl-free amplitude relation on the normal half-space**: if
$g : \mathrm{Option}\,\iota \to L^2(H_E; \mathbb{C})$ has tangential Fourier profiles
$\mathbf{1}_{t > 0} c_a(\xi') e^{-2\pi \|\xi'\| t}$ and is weakly curl-free on $H_E$, then
$c_{\mathrm{some}\, m}(\xi') = -(i \langle \xi', b_m \rangle / \|\xi'\|) c_{\mathrm{none}}(\xi')$
for a.e. $\xi' \in E$. -/
theorem tangentialFourier_curlFree_normalHalfSpace [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : Option ι → Lp ℂ 2 (volume.restrict (normalHalfSpaceSet E))} {c : Option ι → E → ℂ}
    (hc_meas : ∀ a, AEStronglyMeasurable (c a) volume)
    (hc_eq : ∀ a, (tangentialFourierL2On E (extZeroNormalHalfSpace E 2 (g a)) :
        WithLp 2 (ℝ × E) → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then c a y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hcurl : IsCurlFreeOnNormalHalfSpace b g) (m : ι) :
    ∀ᵐ ξ' ∂(volume : Measure E),
      c (some m) ξ' = -(Complex.I * (⟪ξ', b m⟫_ℝ : ℂ) / (‖ξ'‖ : ℂ)) * c none ξ' := by
  let Opos : Opens ℝ := ⟨Ioi (0 : ℝ), isOpen_Ioi⟩
  obtain ⟨ψD, hψD_supp, hψD_nn, hψD_int⟩ := TestFunction.exists_nonneg_integral_eq_one (n := ⊤)
    (Ω := Opos) (μ := volume) isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
    (fun t ht ↦ lt_trans (by norm_num) ht.1 : Ioo (1 : ℝ) 2 ⊆ Opos)
  let ψ : 𝓢(ℝ, ℝ) := ψD.hasCompactSupport.toSchwartzMap ψD.contDiff
  have hψ_supp : tsupport (ψ : ℝ → ℝ) ⊆ Ioi 0 :=
    hψD_supp.trans fun t ht ↦ lt_trans (by norm_num) ht.1
  let w_exp : E → ℝ := fun ξ' ↦ ∫ t in Ioi (0 : ℝ), ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t))
  have hw_pos (ξ' : E) : 0 < w_exp ξ' := by
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, ψD t₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact one_ne_zero (by rw [← hψD_int]; simp [hall])
    have hc_prod : Continuous (fun t : ℝ ↦ ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t))) := by fun_prop
    rw [show w_exp ξ' = ∫ t : ℝ, ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)) from
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_supp hm)]]
    exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := t₀) hc_prod
      (hc_prod.integrable_of_hasCompactSupport ψD.hasCompactSupport.mul_right)
      (fun t ↦ mul_nonneg (hψD_nn t) (Real.exp_pos _).le) (mul_ne_zero ht₀ (Real.exp_pos _).ne')
  have hloc_norm_c (a : Option ι) : LocallyIntegrable (fun ξ' : E ↦ ‖ξ'‖ * ‖c a ξ'‖) volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    refine ((integrableOn_const (hK.measure_lt_top (μ := (volume : Measure E))).ne).add
        (integrable_norm_sq_div_of_exponentialOn E (Lp.memLp _) (hc_eq a)).integrableOn :
        IntegrableOn (fun ξ' : E ↦ (4 * π * R ^ 3) + ‖c a ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) K volume).mono'
      (continuous_norm.aestronglyMeasurable.mul (hc_meas a).norm).restrict ?_
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (ae_ne_zero_volume E)] with ξ' hξK hξ0
    simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hpos : 0 < 4 * π * ‖ξ'‖ := by positivity
    have hsq := sq_nonneg (Real.sqrt (4 * π * ‖ξ'‖) * ‖ξ'‖ - ‖c a ξ'‖ / Real.sqrt (4 * π * ‖ξ'‖))
    have h12 : (Real.sqrt (4 * π * ‖ξ'‖) * ‖ξ'‖) ^ 2 = 4 * π * ‖ξ'‖ ^ 3 ∧
        (‖c a ξ'‖ / Real.sqrt (4 * π * ‖ξ'‖)) ^ 2 = ‖c a ξ'‖ ^ 2 / (4 * π * ‖ξ'‖) ∧
        (Real.sqrt (4 * π * ‖ξ'‖) * ‖ξ'‖) * (‖c a ξ'‖ / Real.sqrt (4 * π * ‖ξ'‖)) =
          ‖ξ'‖ * ‖c a ξ'‖ :=
      ⟨by rw [mul_pow, Real.sq_sqrt hpos.le]; ring, by rw [div_pow, Real.sq_sqrt hpos.le],
        by field_simp [(Real.sqrt_pos.2 hpos).ne']⟩
    have hterm : 4 * π * ‖ξ'‖ ^ 3 ≤ 4 * π * R ^ 3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hR hξK) 3) (by positivity)
    nlinarith [mul_nonneg (norm_nonneg ξ') (norm_nonneg (c a ξ'))]
  have hw_le_one (ξ' : E) : w_exp ξ' ≤ 1 := by
    have hle : w_exp ξ' ≤ ∫ t in Ioi (0 : ℝ), ψ t := setIntegral_mono_on
      ((by fun_prop : Continuous fun t : ℝ ↦ ψ t * Real.exp (-(2 * π * ‖ξ'‖ * t)))
        |>.integrable_of_hasCompactSupport ψD.hasCompactSupport.mul_right).integrableOn
      (ψ.continuous.integrable_of_hasCompactSupport ψD.hasCompactSupport).integrableOn
      measurableSet_Ioi fun t ht ↦ mul_le_of_le_one_right (hψD_nn t)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have : 0 < t := ht; positivity)))
    have h1 : ∫ t in Ioi (0 : ℝ), ψ t = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_supp hm)]; exact hψD_int
    linarith
  have hw_meas : AEStronglyMeasurable w_exp volume :=
    ((by fun_prop : Continuous fun z : E × ℝ ↦ ψ z.2 * Real.exp (-(2 * π * ‖z.1‖ * z.2)))
      |>.aestronglyMeasurable : AEStronglyMeasurable (fun z : E × ℝ ↦
        ψ z.2 * Real.exp (-(2 * π * ‖z.1‖ * z.2)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ))))).integral_prod_right'
  let T₁ : E → ℂ := fun ξ' ↦ (w_exp ξ' : ℂ) * ((-2 * π * Complex.I * (⟪ξ', b m⟫_ℝ : ℂ)) * c none ξ')
  let T₂ : E → ℂ := fun ξ' ↦ (w_exp ξ' : ℂ) * (((2 * π * ‖ξ'‖ : ℝ) : ℂ) * c (some m) ξ')
  have hT₁_loc : LocallyIntegrable T₁ volume := by
    have hc1 : Continuous (fun ξ' : E ↦ -2 * π * Complex.I * (⟪ξ', b m⟫_ℝ : ℂ)) := by fun_prop
    refine locallyIntegrable_iff.2 fun K hK ↦
      (((hloc_norm_c none).integrableOn_isCompact hK).const_mul (2 * π)).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).mul
          (hc1.aestronglyMeasurable.mul (hc_meas none))).restrict (Eventually.of_forall fun ξ' ↦ ?_)
    have hxm : |⟪ξ', b m⟫_ℝ| ≤ ‖ξ'‖ :=
      (abs_real_inner_le_norm ξ' (b m)).trans_eq (by rw [b.orthonormal.1 m, mul_one])
    simp only [T₁, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (hw_pos ξ'), mul_one]
    exact ((mul_le_mul_of_nonneg_right (hw_le_one ξ') (by positivity)).trans_eq (one_mul _)).trans
      (by rw [mul_assoc]; gcongr)
  have hT₂_loc : LocallyIntegrable T₂ volume := by
    have hc2 : Continuous (fun ξ' : E ↦ ((2 * π * ‖ξ'‖ : ℝ) : ℂ)) := by fun_prop
    refine locallyIntegrable_iff.2 fun K hK ↦
      (((hloc_norm_c (some m)).integrableOn_isCompact hK).const_mul (2 * π)).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw_meas).mul
          (hc2.aestronglyMeasurable.mul (hc_meas (some m)))).restrict
        (Eventually.of_forall fun ξ' ↦ ?_)
    simp only [T₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos ξ').le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π * ‖ξ'‖)]
    exact (mul_le_mul_of_nonneg_right (hw_le_one ξ') (by positivity)).trans_eq (by ring)
  have hD_zero : ∀ᵐ ξ' ∂(volume : Measure E), T₁ ξ' - T₂ ξ' = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hT₁_loc.sub hT₂_loc)
      fun ηhat hη_sm hη_cs ↦ ?_
    let ηD : 𝓓((⊤ : Opens E), ℝ) := ⟨ηhat, hη_sm, hη_cs, subset_univ _⟩; have h0' :=
      curlFree_normalHalfSpace_test_integral_eq b hc_eq hcurl m ψ hψD_supp ηhat hη_sm hη_cs
    rw [show (fun ξ' : E ↦ ηhat ξ' • (T₁ ξ' - T₂ ξ')) = fun ξ' ↦
          (ηhat ξ' : ℂ) * T₁ ξ' - (ηhat ξ' : ℂ) * T₂ ξ' from
        funext fun _ ↦ by simp only [Complex.real_smul]; ring,
      integral_sub
        ((ηD.integrable_smul (hT₁_loc.locallyIntegrableOn _)).congr (Eventually.of_forall fun _ ↦
          by simp [ηD, Complex.real_smul]))
        ((ηD.integrable_smul (hT₂_loc.locallyIntegrableOn _)).congr (Eventually.of_forall fun _ ↦
          by simp [ηD, Complex.real_smul]))]
    change _ - _ = 0; rw [h0', sub_self]
  filter_upwards [hD_zero, ae_ne_zero_volume E] with ξ' hξ' hne0
  have h0 : (-2 * π * Complex.I * (⟪ξ', b m⟫_ℝ : ℂ)) * c none ξ' -
      ((2 * π * ‖ξ'‖ : ℝ) : ℂ) * c (some m) ξ' = 0 :=
    (mul_eq_zero.1 (by simpa [T₁, T₂, mul_sub] using hξ')).resolve_left
      (Complex.ofReal_ne_zero.2 (hw_pos ξ').ne')
  push_cast at h0
  have h0' : Complex.I * (⟪ξ', b m⟫_ℝ : ℂ) * c none ξ' + (‖ξ'‖ : ℂ) * c (some m) ξ' = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 (two_ne_zero : (2 : ℂ) ≠ 0))
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)); linear_combination h0
  field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne0)]; linear_combination h0'

end NormalHalfSpaceHarmonic

/-! ## Section 3: Specialization to the 3D Half-Space `Half3` -/

section HalfSpace3DSpecialization

/-- A function $g \in L^2(H; \mathbb{C})$ on the 3D half-space $H \subset \mathrm{Half3}$ is
weakly harmonic on $H$ if its zero extension pairs to $0$ against $\Delta \varphi$ for every real
Schwartz function $\varphi$ supported in $H$. -/
@[expose] def IsHarmonicOnHalfSpace (g : Lp ℂ 2 (volume.restrict halfSpaceSet)) : Prop :=
  ∀ φ : 𝓢(Half3, ℝ), tsupport (φ : Half3 → ℝ) ⊆ halfSpaceSet →
    ∫ y : Half3, ((Δ φ : 𝓢(Half3, ℝ)) y : ℂ) * (extZeroH 2 g : Half3 → ℂ) y = 0

/-- A vector field $g : \mathrm{Fin}\, 3 \to L^2(H; \mathbb{C})$ on the 3D half-space is weakly
curl-free on $H$ if $\partial_a g_b = \partial_b g_a$ distributionally on $H$ for all coordinate
indices $a, b : \mathrm{Fin}\, 3$. -/
@[expose] def IsCurlFreeOnHalfSpace (g : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)) : Prop :=
  ∀ (a b : Fin 3) (φ : 𝓢(Half3, ℝ)), tsupport (φ : Half3 → ℝ) ⊆ halfSpaceSet →
    ∫ y : Half3, ((∂_{half3Basis a} φ : 𝓢(Half3, ℝ)) y : ℂ) *
        (extZeroH 2 (g b) : Half3 → ℂ) y =
      ∫ y : Half3, ((∂_{half3Basis b} φ : 𝓢(Half3, ℝ)) y : ℂ) *
        (extZeroH 2 (g a) : Half3 → ℂ) y

@[simp]
theorem isHarmonicOnHalfSpace_zero :
    IsHarmonicOnHalfSpace (0 : Lp ℂ 2 (volume.restrict halfSpaceSet)) := by
  intro φ _; rw [map_zero]; exact integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Half3)] with y hy; rw [hy]; simp)

@[simp]
theorem isCurlFreeOnHalfSpace_zero :
    IsCurlFreeOnHalfSpace (0 : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)) := by
  intro a b φ _; simp only [Pi.zero_apply, map_zero]
  have h0 (v : Half3) : ∫ y : Half3, ((∂_{v} φ : 𝓢(Half3, ℝ)) y : ℂ) *
      ((0 : Lp ℂ 2 (volume : Measure Half3)) : Half3 → ℂ) y = 0 := integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Half3)] with y hy; rw [hy]; simp)
  rw [h0, h0]

private lemma halfSpaceSet_eq_normalHalfSpaceSet : halfSpaceSet = normalHalfSpaceSet Euclid2 :=
  Set.ext fun _ ↦ by simp [mem_halfSpaceSet, mem_normalHalfSpace]

private def toNormalHalfSpaceLp (p : ℝ≥0∞) (g : Lp ℂ p (volume.restrict halfSpaceSet)) :
    Lp ℂ p (volume.restrict (normalHalfSpaceSet Euclid2)) :=
  ((Lp.memLp g).mono_measure (by rw [halfSpaceSet_eq_normalHalfSpaceSet])).toLp g

private lemma extZeroNormalHalfSpace_toNormal (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume.restrict halfSpaceSet)) :
    extZeroNormalHalfSpace Euclid2 p (toNormalHalfSpaceLp p g) = extZeroH p g := by
  apply Lp.ext
  have hg := ((Lp.memLp g).mono_measure (by rw [halfSpaceSet_eq_normalHalfSpaceSet])).coeFn_toLp
  filter_upwards [coeFn_extZeroNormalHalfSpace Euclid2 (toNormalHalfSpaceLp p g), coeFn_extZeroH g,
    (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_normalHalfSpaceSet Euclid2)).1 hg]
    with y hy1 hy2 hy3
  exact hy1.trans (hy3.trans ((congrArg (fun S : Set Half3 ↦ S.indicator (g : Half3 → ℂ) y)
    halfSpaceSet_eq_normalHalfSpaceSet.symm).trans hy2.symm))

private lemma tensorLp2On_euclid2 (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) : tensorLp2On Euclid2 f₁ f₂ = tensorLp2 f₁ f₂ :=
  Lp.ext ((coeFn_tensorLp2On Euclid2 f₁ f₂).trans (coeFn_tensorLp2 f₁ f₂).symm)

theorem tangentialFourierL2On_euclid2_eq (u : Lp ℂ 2 (volume : Measure Half3)) :
    tangentialFourierL2On Euclid2 u = tangentialFourierL2 u := by
  rw [← sub_eq_zero]; refine eq_zero_of_forall_inner_tensorLp2 fun f₁ f₂ ↦ ?_
  rw [inner_sub_right, sub_eq_zero]; let g₂ := (Lp.fourierTransformₗᵢ Euclid2 ℂ).symm f₂
  rw [show f₂ = Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ by simp [g₂]]
  conv_lhs => rw [← tensorLp2On_euclid2, ← tangentialFourierL2On_tensorLp2On,
    (tangentialFourierL2On Euclid2).inner_map_map, tensorLp2On_euclid2]
  conv_rhs => rw [← tangentialFourierL2_tensorLp2, tangentialFourierL2.inner_map_map]

/-- **3D half-space harmonic characterization**: if $g \in L^2(H; \mathbb{C})$ is weakly harmonic
on $H \subset \mathrm{Half3}$, then its tangential 2D Fourier transform has the exponential form
$\mathbf{1}_{t > 0} c(\xi') e^{-2\pi \|\xi'\| t}$ a.e. on `Half3`, with $c$ strongly measurable. -/
theorem exists_tangentialFourier_of_harmonic_halfSpace
    {g : Lp ℂ 2 (volume.restrict halfSpaceSet)} (hg : IsHarmonicOnHalfSpace g) :
    ∃ c : Euclid2 → ℂ, AEStronglyMeasurable c volume ∧
      (tangentialFourierL2 (extZeroH 2 g) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := by
  have hg' : IsHarmonicOnNormalHalfSpace (toNormalHalfSpaceLp 2 g) := fun φ hφ ↦ by
    rw [extZeroNormalHalfSpace_toNormal]
    exact hg φ (hφ.trans_eq halfSpaceSet_eq_normalHalfSpaceSet.symm)
  obtain ⟨c, hc_meas, hc_eq⟩ := exists_tangentialFourier_of_harmonic_normalHalfSpace hg'
  exact ⟨c, hc_meas, by
    simpa only [extZeroNormalHalfSpace_toNormal, tangentialFourierL2On_euclid2_eq] using hc_eq⟩

/-- **3D half-space curl-free amplitude relation**: if
$g : \mathrm{Fin}\, 3 \to L^2(H; \mathbb{C})$ has tangential Fourier profiles
$\mathbf{1}_{t > 0} c_a(\xi') e^{-2\pi \|\xi'\| t}$ and is weakly curl-free on $H$, then
$c_{m+1}(\xi') = -(i \xi'_m / \|\xi'\|) c_0(\xi')$ for a.e. $\xi' \in \mathrm{Euclid2}$. -/
theorem tangentialFourier_curlFree_halfSpace
    {g : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)} {c : Fin 3 → Euclid2 → ℂ}
    (hc_meas : ∀ a, AEStronglyMeasurable (c a) volume)
    (hc_eq : ∀ a, (tangentialFourierL2 (extZeroH 2 (g a)) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then c a y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hcurl : IsCurlFreeOnHalfSpace g) (m : Fin 2) :
    ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      c m.succ ξ' = -(Complex.I * (ξ' m : ℂ) / (‖ξ'‖ : ℂ)) * c 0 ξ' := by
  let idx : Option (Fin 2) → Fin 3 | none => 0 | some j => j.succ
  have hbasis : ∀ k, normalHalfSpaceBasis euclid2Basis k = half3Basis (idx k) := fun k ↦ by
    cases k with
    | none => simp [idx, half3Basis_zero]
    | some j => fin_cases j <;> simp [idx, half3Basis_one, half3Basis_two]
  have hcurl' : IsCurlFreeOnNormalHalfSpace euclid2Basis
      (fun k ↦ toNormalHalfSpaceLp 2 (g (idx k))) := fun j k φ hφ ↦ by
    simp only [hbasis j, hbasis k, extZeroNormalHalfSpace_toNormal]
    exact hcurl (idx j) (idx k) φ (hφ.trans_eq halfSpaceSet_eq_normalHalfSpaceSet.symm)
  have hres := tangentialFourier_curlFree_normalHalfSpace euclid2Basis (fun k ↦ hc_meas (idx k))
    (fun k ↦ by
      simpa only [extZeroNormalHalfSpace_toNormal, tangentialFourierL2On_euclid2_eq] using
        hc_eq (idx k)) hcurl' m
  filter_upwards [hres] with ξ' hξ'
  have hinner : ⟪ξ', euclid2Basis m⟫_ℝ = ξ' m := by
    simp [euclid2Basis_apply, EuclideanSpace.inner_single_right]
  rw [hinner] at hξ'; simpa [idx, mul_div_assoc] using hξ'

end HalfSpace3DSpecialization

end PaperLib.Analysis.StokesOseenExterior
