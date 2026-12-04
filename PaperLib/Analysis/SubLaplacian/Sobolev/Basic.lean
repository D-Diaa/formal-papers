/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SubLaplacian.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Horizontal Sobolev Spaces $S_X^{1,p}(\Omega)$ and $\mathring{S}_X^{1,p}(\Omega)$

This file defines the horizontal jet bundle `SubLaplacian.HorizJet`, the ambient Bochner
space `SubLaplacian.HorizJetLp`, the weak horizontal derivative predicate
`SubLaplacian.HasWeakHorizDerivOn`, and the closed horizontal Sobolev spaces
`SubLaplacian.horizSobolev` ($S_X^{1,p}(\Omega)$) and
`SubLaplacian.horizSobolevZero` ($\mathring{S}_X^{1,p}(\Omega)$), together with:

* Identification of `TauCeti.riemannianVolume` on finite-dimensional real inner product spaces
  (and specifically `ℝ` and `EuclideanSpace ℝ (Fin d)`) with Lebesgue `volume`.
* Distributional integration by parts against `SubLaplacian.fieldAdjoint` and injectivity
  of $w \mapsto w_{\mathrm{val}}$ on $S_X^{1,p}(\Omega)$.

## Main declarations

* `MeasureTheory.riemannianVolume_innerProductSpace`, `MeasureTheory.riemannianVolume_real`,
  `MeasureTheory.riemannianVolume_euclideanSpace`.
* `SubLaplacian.HorizJet`, `SubLaplacian.HorizJetLp`,
  `SubLaplacian.HasWeakHorizDerivOn`,
  `SubLaplacian.horizSobolevSubmodule`, `SubLaplacian.horizSobolev`,
  `SubLaplacian.horizSobolevZeroSubmodule`, `SubLaplacian.horizSobolevZero`.
* `SubLaplacian.horizSobolev.integral_value_mul_fieldAdjoint_eq`,
  `SubLaplacian.horizSobolev.valueL_injective`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace MeasureTheory

open TauCeti

/-! ### Riemannian volume on finite-dimensional inner product spaces -/

section VectorSpaceVolume

private theorem trivializationAt_symmL_vectorSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : F) (v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x).symmL ℝ y v =
      (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, F)) (by simp)

private theorem chartVolumeDensity_vectorSpace_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (α y : F) :
    chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) α y =
      chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0 := by
  rw [chartVolumeDensity_def, chartVolumeDensity_def]
  have hgram : Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) (M := F) α y =
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, F)) (M := F) 0 0 := by
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL,
      trivializationAt_symmL_vectorSpace]
    rfl
  rw [hgram]

private theorem riemannianVolume_innerProductSpace_aux {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (mF : MeasurableSpace F)
    (hm : mF = borel F) :
    ∀ (hB : @BorelSpace F _ mF),
    let _ : MeasurableSpace F := mF
    let _ : BorelSpace F := hB
    let _ : IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ω)
    riemannianVolume 𝓘(ℝ, F) F = volume := by
  subst hm
  intro hB _ _ _
  symm
  rw [eq_riemannianVolume_iff]
  intro α
  have hmap := map_addHaar_eq_chartVolumeDensity_inv_smul_volume (I := 𝓘(ℝ, F)) (M := F)
    (F := F) (0 : F) (ContinuousLinearEquiv.refl ℝ F) fun v w ↦ by
      simp_rw [trivializationAt_symmL_vectorSpace]
      rfl
  have hc_pos : 0 < chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0 :=
    chartVolumeDensity_pos (I := 𝓘(ℝ, F)) (M := F) 0 (by simp)
  ext s hs
  rw [Measure.restrict_apply hs, show (chartAt F α).source = univ from rfl, inter_univ,
    chartRiemannianVolume_apply (I := 𝓘(ℝ, F)) α hs]
  have himg : (extChartAt 𝓘(ℝ, F) α) '' (s ∩ (extChartAt 𝓘(ℝ, F) α).source) = s := by simp
  rw [himg]
  have hcongr : (∫⁻ y in s, ENNReal.ofReal
        (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) α ((extChartAt 𝓘(ℝ, F) α).symm y))
        ∂(Module.finBasis ℝ F).addHaar) =
      ∫⁻ _y in s, ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0)
        ∂(Module.finBasis ℝ F).addHaar :=
    setLIntegral_congr_fun hs fun y _ ↦ by
      rw [chartVolumeDensity_vectorSpace_eq]
  have hhaar_s : (Module.finBasis ℝ F).addHaar s =
      (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0)⁻¹.toNNReal • volume s := by
    have hmap_id : (⇑(ContinuousLinearEquiv.refl ℝ F) : F → F) = id := rfl
    rw [hmap_id, Measure.map_id] at hmap
    exact congrArg (fun ν : Measure F ↦ ν s) hmap
  rw [hcongr, setLIntegral_const, hhaar_s, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le)]
  have hmul : ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0) *
      (ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0)⁻¹ * volume s) =
      (ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0) *
        ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) (M := F) 0 0)⁻¹) * volume s := by
    ring
  rw [hmul, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one,
    one_mul]

/-- On any finite-dimensional real inner product space, the canonical Riemannian volume measure
coincides with the canonical Lebesgue/Haar `volume` measure. -/
theorem riemannianVolume_innerProductSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    let _ : IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := ω)
    riemannianVolume 𝓘(ℝ, F) F = volume :=
  riemannianVolume_innerProductSpace_aux _ BorelSpace.measurable_eq ‹_›

/-- The canonical Riemannian volume on `ℝ` is Lebesgue `volume`. -/
theorem riemannianVolume_real :
    let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
    riemannianVolume 𝓘(ℝ, ℝ) ℝ = volume :=
  riemannianVolume_innerProductSpace

/-- The canonical Riemannian volume on `EuclideanSpace ℝ (Fin d)` is `volume`. -/
theorem riemannianVolume_euclideanSpace (d : ℕ) :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
        (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (n := ω)
    riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) = volume :=
  riemannianVolume_innerProductSpace

end VectorSpaceVolume

end MeasureTheory

namespace SubLaplacian

/-! ### Horizontal jet spaces -/

section HorizJet

/-- Pointwise horizontal Sobolev jet fibre `ℝ × EuclideanSpace ℝ (Fin N)` with the Euclidean
(`WithLp 2`) product norm. -/
abbrev HorizJet (N : ℕ) :=
  WithLp 2 (ℝ × EuclideanSpace ℝ (Fin N))

/-- Ambient Bochner `Lᵖ` space of horizontal jets `(u, ∇_X u)` on `Ω`. -/
abbrev HorizJetLp {M : Type*} [TopologicalSpace M] [MeasurableSpace M] (μ : Measure M)
    (Ω : Opens M) (N : ℕ) (p : ℝ≥0∞) :=
  Lp (HorizJet N) p (μ.restrict (Ω : Set M))

/-- First coordinate projection of a horizontal jet constructed from `(a, b)`. -/
theorem horizJet_fst {N : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
    (WithLp.toLp 2 (a, b) : HorizJet N).fst = a := by
  rw [WithLp.toLp_fst]

/-- Second coordinate projection of a horizontal jet constructed from `(a, b)`. -/
theorem horizJet_snd {N : ℕ} (a : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
    (WithLp.toLp 2 (a, b) : HorizJet N).snd = b := by
  rw [WithLp.toLp_snd]

/-- Squared Euclidean norm of a horizontal jet in terms of its value and gradient coordinates. -/
theorem horizJet_norm_sq {N : ℕ} (z : HorizJet N) :
    ‖z‖ ^ 2 = z.fst ^ 2 + ‖z.snd‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 z

/-- Euclidean norm of a horizontal jet in terms of its value and gradient coordinates. -/
theorem horizJet_norm_eq {N : ℕ} (z : HorizJet N) :
    ‖z‖ = Real.sqrt (z.fst ^ 2 + ‖z.snd‖ ^ 2) := by
  rw [← horizJet_norm_sq z, Real.sqrt_sq (norm_nonneg z)]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] {μ : Measure M}
  {Ω : Opens M} {N : ℕ} {p : ℝ≥0∞}

private theorem memLp_assembleHorizJet (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    MemLp (fun x ↦ (WithLp.toLp 2 (u x, g x) : HorizJet N)) p (μ.restrict (Ω : Set M)) := by
  apply MemLp.of_fst_of_snd_prodLp
  exact ⟨by simpa only [WithLp.toLp_fst] using Lp.memLp u,
    by simpa only [WithLp.toLp_snd] using Lp.memLp g⟩

private def assembleHorizJetLp (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    HorizJetLp μ Ω N p :=
  (memLp_assembleHorizJet u g).toLp fun x ↦ WithLp.toLp 2 (u x, g x)

private theorem assembleHorizJetLp_apply_ae (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      assembleHorizJetLp u g x = WithLp.toLp 2 (u x, g x) :=
  (memLp_assembleHorizJet u g).coeFn_toLp

section Projections

variable [Fact (1 ≤ p)]

/-- Continuous linear projection from an `Lᵖ` horizontal jet to its scalar value component. -/
def HorizJetLp.valueL : HorizJetLp μ Ω N p →L[ℝ] Lp ℝ p (μ.restrict (Ω : Set M)) :=
  (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).compLpL p (μ.restrict (Ω : Set M))

/-- The scalar value component of an `Lᵖ` horizontal jet. -/
def HorizJetLp.value (J : HorizJetLp μ Ω N p) : Lp ℝ p (μ.restrict (Ω : Set M)) :=
  HorizJetLp.valueL J

@[simp]
theorem HorizJetLp.valueL_apply (J : HorizJetLp μ Ω N p) :
    HorizJetLp.valueL J = HorizJetLp.value J := by
  rw [HorizJetLp.value]

/-- Unfolding `HorizJetLp.valueL` as postcomposition with the first coordinate projection. -/
theorem HorizJetLp.valueL_def :
    HorizJetLp.valueL (μ := μ) (Ω := Ω) (N := N) (p := p) =
      (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).compLpL p (μ.restrict (Ω : Set M)) := by
  rw [HorizJetLp.valueL]

/-- Continuous linear projection from an `Lᵖ` horizontal jet to its horizontal gradient. -/
def HorizJetLp.gradL :
    HorizJetLp μ Ω N p →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) :=
  (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).compLpL p (μ.restrict (Ω : Set M))

/-- The horizontal gradient component of an `Lᵖ` horizontal jet. -/
def HorizJetLp.grad (J : HorizJetLp μ Ω N p) :
    Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) :=
  HorizJetLp.gradL J

@[simp]
theorem HorizJetLp.gradL_apply (J : HorizJetLp μ Ω N p) :
    HorizJetLp.gradL J = HorizJetLp.grad J := by
  rw [HorizJetLp.grad]

/-- Unfolding `HorizJetLp.gradL` as postcomposition with the second coordinate projection. -/
theorem HorizJetLp.gradL_def :
    HorizJetLp.gradL (μ := μ) (Ω := Ω) (N := N) (p := p) =
      (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).compLpL p (μ.restrict (Ω : Set M)) := by
  rw [HorizJetLp.gradL]

/-- Almost everywhere on `Ω`, the value component equals the first coordinate of the jet. -/
@[simp]
theorem HorizJetLp.value_apply_ae (J : HorizJetLp μ Ω N p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M), HorizJetLp.value J x = WithLp.fst (J x) := by
  rw [← HorizJetLp.valueL_apply, HorizJetLp.valueL_def]
  filter_upwards [(WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).coeFn_compLpL J] with x hx
  simpa only [WithLp.fstL_apply] using hx

/-- Almost everywhere on `Ω`, the gradient component equals the second coordinate of the jet. -/
@[simp]
theorem HorizJetLp.grad_apply_ae (J : HorizJetLp μ Ω N p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M), HorizJetLp.grad J x = WithLp.snd (J x) := by
  rw [← HorizJetLp.gradL_apply, HorizJetLp.gradL_def]
  filter_upwards [(WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).coeFn_compLpL J] with x hx
  simpa only [WithLp.sndL_apply] using hx

/-- Two horizontal jets are equal when their value and gradient components coincide. -/
theorem HorizJetLp.ext {J K : HorizJetLp μ Ω N p}
    (hv : HorizJetLp.value J = HorizJetLp.value K)
    (hg : HorizJetLp.grad J = HorizJetLp.grad K) : J = K := by
  apply Lp.ext
  have hva : HorizJetLp.value J =ᵐ[μ.restrict (Ω : Set M)] HorizJetLp.value K := by
    rwa [← Lp.ext_iff]
  have hga : HorizJetLp.grad J =ᵐ[μ.restrict (Ω : Set M)] HorizJetLp.grad K := by
    rwa [← Lp.ext_iff]
  filter_upwards [HorizJetLp.value_apply_ae J, HorizJetLp.value_apply_ae K,
    HorizJetLp.grad_apply_ae J, HorizJetLp.grad_apply_ae K, hva, hga]
    with x hJv hKv hJg hKg hv' hg'
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).injective
  apply Prod.ext
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.fst, hJv, hKv] using hv'
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.snd, hJg, hKg] using hg'

scoped[SubLaplacian] attribute [ext] HorizJetLp.ext

/-- The `Lᵖ` norm of the value component is at most the norm of the jet. -/
theorem HorizJetLp.norm_value_le (J : HorizJetLp μ Ω N p) : ‖HorizJetLp.value J‖ ≤ ‖J‖ :=
  Lp.norm_le_norm_of_ae_le <| (HorizJetLp.value_apply_ae J).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_fst_le ℝ (J x)

/-- The `Lᵖ` norm of the gradient component is at most the norm of the jet. -/
theorem HorizJetLp.norm_grad_le (J : HorizJetLp μ Ω N p) : ‖HorizJetLp.grad J‖ ≤ ‖J‖ :=
  Lp.norm_le_norm_of_ae_le <| (HorizJetLp.grad_apply_ae J).mono fun x hx ↦ by
    rw [hx]
    exact WithLp.norm_snd_le ℝ (J x)

/-- The norm of a horizontal jet is bounded by the sum of the norms of its components. -/
theorem HorizJetLp.norm_le_norm_value_add_norm_grad (J : HorizJetLp μ Ω N p) :
    ‖J‖ ≤ ‖HorizJetLp.value J‖ + ‖HorizJetLp.grad J‖ := by
  have hle : ∀ᵐ x ∂μ.restrict (Ω : Set M),
      ‖J x‖ ≤ 1 * ‖HorizJetLp.value J x‖ + 1 * ‖HorizJetLp.grad J x‖ := by
    filter_upwards [HorizJetLp.value_apply_ae J, HorizJetLp.grad_apply_ae J] with x hv hg
    rw [one_mul, one_mul, hv, hg]
    exact WithLp.prod_norm_le_norm_fst_add_norm_snd (J x)
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hle

/-- At exponent `2`, the squared jet norm is the sum of squared component norms. -/
theorem HorizJetLp.norm_sq_eq (J : HorizJetLp μ Ω N 2) :
    ‖J‖ ^ 2 = ‖HorizJetLp.value J‖ ^ 2 + ‖HorizJetLp.grad J‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq J,
    ← Lp.integral_norm_sq_eq_norm_sq (HorizJetLp.value J),
    ← Lp.integral_norm_sq_eq_norm_sq (HorizJetLp.grad J),
    ← integral_add
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (HorizJetLp.value J))).mp
        (Lp.memLp (HorizJetLp.value J)))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (HorizJetLp.grad J))).mp
        (Lp.memLp (HorizJetLp.grad J)))]
  apply integral_congr_ae
  filter_upwards [HorizJetLp.value_apply_ae J, HorizJetLp.grad_apply_ae J] with x hv hg
  rw [hv, hg]
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- Assemble an element of `HorizJetLp` from an `Lᵖ` value and an `Lᵖ` horizontal gradient. -/
def HorizJetLp.ofPair (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    HorizJetLp μ Ω N p :=
  assembleHorizJetLp (Ω := Ω) u g

@[simp]
theorem HorizJetLp.value_ofPair (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    HorizJetLp.value (HorizJetLp.ofPair (Ω := Ω) u g) = u := by
  apply Lp.ext
  have hv := HorizJetLp.value_apply_ae (HorizJetLp.ofPair (Ω := Ω) u g)
  dsimp only [HorizJetLp.ofPair] at hv ⊢
  filter_upwards [hv, assembleHorizJetLp_apply_ae (Ω := Ω) u g] with x hvx ha
  simpa only [ha, WithLp.toLp_fst] using hvx

@[simp]
theorem HorizJetLp.grad_ofPair (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    HorizJetLp.grad (HorizJetLp.ofPair (Ω := Ω) u g) = g := by
  apply Lp.ext
  have hg := HorizJetLp.grad_apply_ae (HorizJetLp.ofPair (Ω := Ω) u g)
  dsimp only [HorizJetLp.ofPair] at hg ⊢
  filter_upwards [hg, assembleHorizJetLp_apply_ae (Ω := Ω) u g] with x hgx ha
  simpa only [ha, WithLp.toLp_snd] using hgx

@[simp]
private theorem value_assembleHorizJetLp (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    HorizJetLp.value (assembleHorizJetLp (Ω := Ω) u g) = u :=
  HorizJetLp.value_ofPair (Ω := Ω) u g

@[simp]
private theorem grad_assembleHorizJetLp (u : Lp ℝ p (μ.restrict (Ω : Set M)))
    (g : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))) :
    HorizJetLp.grad (assembleHorizJetLp (Ω := Ω) u g) = g :=
  HorizJetLp.grad_ofPair (Ω := Ω) u g

end Projections

end HorizJet

/-! ### Weak horizontal derivatives and the spaces $S_X^{1,p}(\Omega)$ and
$\mathring{S}_X^{1,p}(\Omega)$ -/

section SobolevSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Helper turning a function `ContMDiffOn I 𝓘(ℝ) 1 φ Ω` whose topological support lies in `Ω`
into a global `ContMDiff I 𝓘(ℝ) 1 φ`. -/
theorem contMDiff_of_contMDiffOn_of_tsupport_subset {Ω : Set M} (hΩ : IsOpen Ω)
    {φ : M → ℝ} (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hsub : tsupport φ ⊆ Ω) :
    ContMDiff I 𝓘(ℝ) 1 φ := by
  intro x
  by_cases hx : x ∈ Ω
  · exact (hφ x hx).contMDiffAt (hΩ.mem_nhds hx)
  · have hzero : φ =ᶠ[𝓝 x] (0 : M → ℝ) :=
      notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsub h)
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero

section WeakDeriv

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Weak horizontal derivative predicate on an open subset `Ω ⊆ M` with respect to the
Riemannian volume measure: `g` is the weak horizontal gradient of `u` along `X` on `Ω`. -/
def HasWeakHorizDerivOn {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (Ω : Set M)
    (u : M → ℝ) (g : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  LocallyIntegrableOn u Ω (TauCeti.riemannianVolume I M) ∧
  LocallyIntegrableOn g Ω (TauCeti.riemannianVolume I M) ∧
  ∀ (k : Fin N) (φ : M → ℝ),
    ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fieldAdjoint I (X k) φ x ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, g x k * φ x ∂TauCeti.riemannianVolume I M

omit [I.Boundaryless] [T2Space M] in
/-- Unfolding characterization of `HasWeakHorizDerivOn`. -/
theorem hasWeakHorizDerivOn_iff {N : ℕ} (X : Fin N → (x : M) → TangentSpace I x) (Ω : Set M)
    (u : M → ℝ) (g : M → EuclideanSpace ℝ (Fin N)) :
    HasWeakHorizDerivOn I X Ω u g ↔
      LocallyIntegrableOn u Ω (TauCeti.riemannianVolume I M) ∧
      LocallyIntegrableOn g Ω (TauCeti.riemannianVolume I M) ∧
      ∀ (k : Fin N) (φ : M → ℝ),
        ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, u x * fieldAdjoint I (X k) φ x ∂TauCeti.riemannianVolume I M =
          ∫ x in Ω, g x k * φ x ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

omit [I.Boundaryless] [T2Space M] in
/-- Almost-everywhere congruence preserves `HasWeakHorizDerivOn`. -/
theorem HasWeakHorizDerivOn.congr_ae {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
    {Ω : Set M} {u u' : M → ℝ} {g g' : M → EuclideanSpace ℝ (Fin N)}
    (h : HasWeakHorizDerivOn I X Ω u g)
    (hu : u =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] u')
    (hg : g =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] g') :
    HasWeakHorizDerivOn I X Ω u' g' := by
  refine ⟨h.1.congr hu, h.2.1.congr hg, fun k φ hφ hφc hsub ↦ ?_⟩
  have h1 : (fun x ↦ u x * fieldAdjoint I (X k) φ x) =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω]
      fun x ↦ u' x * fieldAdjoint I (X k) φ x :=
    hu.mono fun x hx ↦ by dsimp only; rw [hx]
  have h2 : (fun x ↦ g x k * φ x) =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω]
      fun x ↦ g' x k * φ x :=
    hg.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [← integral_congr_ae h1, ← integral_congr_ae h2]
  exact h.2.2 k φ hφ hφc hsub

/-- Every $C^1(\Omega)$ function satisfies `HasWeakHorizDerivOn` with its classical horizontal
gradient `horizGradAt I X u` when `X` is $C^1$. -/
theorem hasWeakHorizDerivOn_of_contMDiffOn {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x} (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k)))
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) :
    HasWeakHorizDerivOn I X Ω u (horizGradAt I X u) := by
  refine ⟨hu.continuousOn.locallyIntegrableOn hΩ.measurableSet,
    (continuousOn_horizGradAt hΩ (fun k ↦ (hX k).continuous.continuousOn) hu).locallyIntegrableOn
      hΩ.measurableSet, fun k φ hφ hφc hsub ↦ ?_⟩
  simpa only [horizGradAt_apply] using
    (setIntegral_horizDeriv_mul_eq_setIntegral_mul_fieldAdjoint (hX k) hΩ hu hφ hφc hsub).symm

omit [I.Boundaryless] in
/-- If `(u, g)` has a weak horizontal derivative on `Ω` and `u = 0` a.e. on `Ω`, then `g = 0` a.e.
on `Ω`. -/
theorem HasWeakHorizDerivOn.grad_ae_eq_zero_of_value_ae_eq_zero {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x} {Ω : Set M} (hΩ : IsOpen Ω)
    {u : M → ℝ} {g : M → EuclideanSpace ℝ (Fin N)} (h : HasWeakHorizDerivOn I X Ω u g)
    (hu0 : u =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] 0) :
    g =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] 0 := by
  have hk : ∀ k : Fin N, ∀ᵐ x ∂TauCeti.riemannianVolume I M, x ∈ Ω → g x k = 0 := by
    intro k
    have hloc : LocallyIntegrableOn (fun x ↦ g x k) Ω (TauCeti.riemannianVolume I M) := by
      intro x hx
      obtain ⟨s, hs, hgi⟩ := h.2.1 x hx
      exact ⟨s, hs, (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integrable_comp hgi⟩
    refine hΩ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hloc fun φ hφ hφc hsub ↦ ?_
    have hint : ∫ x, φ x • g x k ∂TauCeti.riemannianVolume I M =
        ∫ x in Ω, g x k * φ x ∂TauCeti.riemannianVolume I M := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ ?_]
      · refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
        rw [smul_eq_mul, mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsub hm)]
    rw [hint, ← h.2.2 k φ (hφ.of_le (by norm_num)) hφc hsub]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu0] with x hx
    simp [hx]
  rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [ae_all_iff.mpr hk] with x hx hxΩ
  ext k
  exact hx k hxΩ

end WeakDeriv

variable {I}

section Submodules

variable [MeasurableSpace M] [OpensMeasurableSpace M] {N : ℕ}

private theorem horizSobolevPre_mem_add {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} {J₁ J₂ : HorizJetLp μ Ω N p}
    (h₁ : ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
      (J₁ : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x))
    (h₂ : ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
      (J₂ : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x)) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
      ((J₁ + J₂ : HorizJetLp μ Ω N p) : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x) := by
  obtain ⟨u₁, hu₁, hJ₁⟩ := h₁
  obtain ⟨u₂, hu₂, hJ₂⟩ := h₂
  refine ⟨u₁ + u₂, hu₁.add hu₂, ?_⟩
  filter_upwards [Lp.coeFn_add J₁ J₂, hJ₁, hJ₂,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hadd hx₁ hx₂ hxΩ
  have hmd₁ : MDifferentiableAt I 𝓘(ℝ) u₁ x :=
    ((hu₁ x hxΩ).contMDiffAt (Ω.isOpen.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero
  have hmd₂ : MDifferentiableAt I 𝓘(ℝ) u₂ x :=
    ((hu₂ x hxΩ).contMDiffAt (Ω.isOpen.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero
  rw [hadd, Pi.add_apply, hx₁, hx₂, ← WithLp.toLp_add, Prod.mk_add_mk, Pi.add_apply,
    horizGradAt_add hmd₁ hmd₂]

omit [OpensMeasurableSpace M] in
private theorem horizSobolevPre_mem_smul {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} (c : ℝ) {J : HorizJetLp μ Ω N p}
    (hJ : ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
      (J : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x)) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
      ((c • J : HorizJetLp μ Ω N p) : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x) := by
  obtain ⟨u, hu, hJu⟩ := hJ
  refine ⟨c • u, (contMDiffOn_const (c := c)).mul hu, ?_⟩
  filter_upwards [Lp.coeFn_smul c J, hJu] with x hsmul hx
  rw [hsmul, Pi.smul_apply, hx, ← WithLp.toLp_smul, Prod.smul_mk, Pi.smul_apply,
    horizGradAt_smul]

/-- Pre-closure submodule of $C^1(\Omega)$ pairs $(u, \nabla_X u)$ inside `HorizJetLp`. -/
def horizSobolevPreSubmodule (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) :
    Submodule ℝ (HorizJetLp μ Ω N p) where
  carrier := {J | ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
    (J : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x)}
  zero_mem' := ⟨0, contMDiffOn_const, by
    filter_upwards [Lp.coeFn_zero (HorizJet N) p (μ.restrict (Ω : Set M))] with x hx
    rw [hx, Pi.zero_apply]
    have hg0 : horizGradAt I X (0 : M → ℝ) x = 0 := by
      ext k; simp
    rw [Pi.zero_apply, hg0]
    exact (WithLp.toLp_zero (p := 2) (V := ℝ × EuclideanSpace ℝ (Fin N))).symm⟩
  add_mem' h₁ h₂ := horizSobolevPre_mem_add h₁ h₂
  smul_mem' c _ hJ := horizSobolevPre_mem_smul c hJ

/-- Pre-closure submodule of compactly supported $C_c^1(\Omega)$ pairs inside `HorizJetLp`. -/
def horizSobolevZeroPreSubmodule (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) :
    Submodule ℝ (HorizJetLp μ Ω N p) where
  carrier := {J | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ (Ω : Set M) ∧
    (J : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
      fun x ↦ WithLp.toLp 2 (φ x, horizGradAt I X φ x)}
  zero_mem' := ⟨0, contMDiff_const, HasCompactSupport.zero, by simp, by
    filter_upwards [Lp.coeFn_zero (HorizJet N) p (μ.restrict (Ω : Set M))] with x hx
    rw [hx, Pi.zero_apply]
    have hg0 : horizGradAt I X (0 : M → ℝ) x = 0 := by
      ext k; simp
    rw [Pi.zero_apply, hg0]
    exact (WithLp.toLp_zero (p := 2) (V := ℝ × EuclideanSpace ℝ (Fin N))).symm⟩
  add_mem' := by
    rintro J₁ J₂ ⟨φ₁, hφ₁, hc₁, hs₁, hJ₁⟩ ⟨φ₂, hφ₂, hc₂, hs₂, hJ₂⟩
    refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hc₁.add hc₂,
      (tsupport_add φ₁ φ₂).trans (union_subset hs₁ hs₂), ?_⟩
    filter_upwards [Lp.coeFn_add J₁ J₂, hJ₁, hJ₂] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply, hx₁, hx₂, ← WithLp.toLp_add, Prod.mk_add_mk, Pi.add_apply,
      horizGradAt_add ((hφ₁ x).mdifferentiableAt one_ne_zero)
        ((hφ₂ x).mdifferentiableAt one_ne_zero)]
  smul_mem' := by
    rintro c J ⟨φ, hφ, hc, hs, hJ⟩
    refine ⟨c • φ, (contMDiff_const (c := c)).mul hφ, hc.smul_left,
      (tsupport_smul_subset_right (fun _ : M ↦ c) φ).trans hs, ?_⟩
    filter_upwards [Lp.coeFn_smul c J, hJ] with x hsmul hx
    rw [hsmul, Pi.smul_apply, hx, ← WithLp.toLp_smul, Prod.smul_mk, Pi.smul_apply,
      horizGradAt_smul]

private theorem horizSobolevZeroPreSubmodule_le (I : ModelWithCorners ℝ E H) (μ : Measure M)
    (Ω : Opens M) (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) :
    horizSobolevZeroPreSubmodule I μ Ω X p ≤ horizSobolevPreSubmodule I μ Ω X p := by
  rintro J ⟨φ, hφ, _, _, hJ⟩
  exact ⟨φ, hφ.contMDiffOn, hJ⟩

/-- Membership characterization for `horizSobolevPreSubmodule`. -/
theorem mem_horizSobolevPreSubmodule_iff {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} {J : HorizJetLp μ Ω N p} :
    J ∈ horizSobolevPreSubmodule I μ Ω X p ↔
      ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M) ∧
        (J : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
          fun x ↦ WithLp.toLp 2 (u x, horizGradAt I X u x) :=
  Iff.rfl

omit [OpensMeasurableSpace M] in
/-- Membership characterization for `horizSobolevZeroPreSubmodule`. -/
theorem mem_horizSobolevZeroPreSubmodule_iff {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} {J : HorizJetLp μ Ω N p} :
    J ∈ horizSobolevZeroPreSubmodule I μ Ω X p ↔
      ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ (Ω : Set M) ∧
        (J : M → HorizJet N) =ᵐ[μ.restrict (Ω : Set M)]
          fun x ↦ WithLp.toLp 2 (φ x, horizGradAt I X φ x) :=
  Iff.rfl

/-- Closed horizontal Sobolev submodule $S_X^{1,p}(\Omega) \subseteq L^p(\Omega, \mu;
\mathbb{R} \times \mathbb{R}^N)$. -/
def horizSobolevSubmodule (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ClosedSubmodule ℝ (HorizJetLp μ Ω N p) :=
  (horizSobolevPreSubmodule I μ Ω X p).closure

/-- Closed Dirichlet horizontal Sobolev submodule $\mathring{S}_X^{1,p}(\Omega) \subseteq
L^p(\Omega, \mu; \mathbb{R} \times \mathbb{R}^N)$. -/
def horizSobolevZeroSubmodule (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ClosedSubmodule ℝ (HorizJetLp μ Ω N p) :=
  (horizSobolevZeroPreSubmodule I μ Ω X p).closure

/-- The horizontal Sobolev space $S_X^{1,p}(\Omega)$ as a submodule of `HorizJetLp`. -/
abbrev horizSobolev (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  (horizSobolevSubmodule I μ Ω X p).toSubmodule

/-- The Dirichlet horizontal Sobolev space $\mathring{S}_X^{1,p}(\Omega)$ as a submodule of
`HorizJetLp`. -/
abbrev horizSobolevZero (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  (horizSobolevZeroSubmodule I μ Ω X p).toSubmodule

/-- `horizSobolev` equals the `Submodule.topologicalClosure` of the $C^1(\Omega)$ jet subspace. -/
theorem horizSobolev_eq_topologicalClosure (I : ModelWithCorners ℝ E H) (μ : Measure M)
    (Ω : Opens M) (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    horizSobolev I μ Ω X p = (horizSobolevPreSubmodule I μ Ω X p).topologicalClosure := by
  change (horizSobolevPreSubmodule I μ Ω X p).closure.toSubmodule = _
  rfl

omit [OpensMeasurableSpace M] in
/-- `horizSobolevZero` equals the `Submodule.topologicalClosure` of the $C_c^1(\Omega)$ jet
subspace. -/
theorem horizSobolevZero_eq_topologicalClosure (I : ModelWithCorners ℝ E H) (μ : Measure M)
    (Ω : Opens M) (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    horizSobolevZero I μ Ω X p =
      (horizSobolevZeroPreSubmodule I μ Ω X p).topologicalClosure := by
  change (horizSobolevZeroPreSubmodule I μ Ω X p).closure.toSubmodule = _
  rfl

omit [OpensMeasurableSpace M] in
/-- `horizSobolevZero` is closed in `HorizJetLp`. -/
theorem isClosed_horizSobolevZero (I : ModelWithCorners ℝ E H) (μ : Measure M) (Ω : Opens M)
    (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (horizSobolevZero I μ Ω X p : Set (HorizJetLp μ Ω N p)) :=
  (horizSobolevZeroSubmodule I μ Ω X p).isClosed

/-- `S_X^{1,p}(\Omega)` is complete in the `HorizJetLp` norm. -/
instance instCompleteSpaceHorizSobolev {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (horizSobolev I μ Ω X p) :=
  (horizSobolevSubmodule I μ Ω X p).isClosed.completeSpace_coe

/-- `\mathring{S}_X^{1,p}(\Omega)` is complete in the `HorizJetLp` norm. -/
instance instCompleteSpaceHorizSobolevZero {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (horizSobolevZero I μ Ω X p) :=
  (horizSobolevZeroSubmodule I μ Ω X p).isClosed.completeSpace_coe

/-- Inclusion $\mathring{S}_X^{1,p}(\Omega) \le S_X^{1,p}(\Omega)$. -/
theorem horizSobolevZero_le_horizSobolev (I : ModelWithCorners ℝ E H) (μ : Measure M)
    (Ω : Opens M) (X : Fin N → (x : M) → TangentSpace I x) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    horizSobolevZero I μ Ω X p ≤ horizSobolev I μ Ω X p :=
  Submodule.topologicalClosure_mono (horizSobolevZeroPreSubmodule_le I μ Ω X p)

omit [OpensMeasurableSpace M] in
/-- Any closed subset of `HorizJetLp` containing all $C_c^1(\Omega)$ jets contains
$\mathring{S}_X^{1,p}(\Omega)$. -/
theorem horizSobolevZero_toSubmodule_subset_of_isClosed {μ : Measure M} {Ω : Opens M}
    {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : Set (HorizJetLp μ Ω N p)} (hs : IsClosed s)
    (h : ∀ J ∈ horizSobolevZeroPreSubmodule I μ Ω X p, J ∈ s) :
    (horizSobolevZero I μ Ω X p : Set (HorizJetLp μ Ω N p)) ⊆ s := by
  rw [horizSobolevZero_eq_topologicalClosure, Submodule.topologicalClosure_coe]
  exact closure_minimal h hs

section API

variable {μ : Measure M} {Ω : Opens M} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Continuous linear projection from `horizSobolev` to its `Lᵖ` value component. -/
def horizSobolev.valueL :
    horizSobolev I μ Ω X p →L[ℝ] Lp ℝ p (μ.restrict (Ω : Set M)) :=
  HorizJetLp.valueL.comp (horizSobolev I μ Ω X p).subtypeL

/-- The `Lᵖ` value component of an element of $S_X^{1,p}(\Omega)$. -/
def horizSobolev.value (u : horizSobolev I μ Ω X p) : Lp ℝ p (μ.restrict (Ω : Set M)) :=
  horizSobolev.valueL u

@[simp]
theorem horizSobolev.valueL_apply (u : horizSobolev I μ Ω X p) :
    horizSobolev.valueL u = horizSobolev.value u := by
  rw [horizSobolev.value]

/-- Continuous linear projection from `horizSobolev` to its `Lᵖ` horizontal gradient. -/
def horizSobolev.gradL :
    horizSobolev I μ Ω X p →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) :=
  HorizJetLp.gradL.comp (horizSobolev I μ Ω X p).subtypeL

/-- The `Lᵖ` horizontal gradient component of an element of $S_X^{1,p}(\Omega)$. -/
def horizSobolev.grad (u : horizSobolev I μ Ω X p) :
    Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) :=
  horizSobolev.gradL u

@[simp]
theorem horizSobolev.gradL_apply (u : horizSobolev I μ Ω X p) :
    horizSobolev.gradL u = horizSobolev.grad u := by
  rw [horizSobolev.grad]

theorem horizSobolev.value_coe (u : horizSobolev I μ Ω X p) :
    horizSobolev.value u = HorizJetLp.value (u : HorizJetLp μ Ω N p) := by
  rw [horizSobolev.value, horizSobolev.valueL]
  rfl

theorem horizSobolev.grad_coe (u : horizSobolev I μ Ω X p) :
    horizSobolev.grad u = HorizJetLp.grad (u : HorizJetLp μ Ω N p) := by
  rw [horizSobolev.grad, horizSobolev.gradL]
  rfl

@[simp]
theorem horizSobolev.value_apply_ae (u : horizSobolev I μ Ω X p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      horizSobolev.value u x = WithLp.fst ((u : HorizJetLp μ Ω N p) x) :=
  HorizJetLp.value_apply_ae (u : HorizJetLp μ Ω N p)

@[simp]
theorem horizSobolev.grad_apply_ae (u : horizSobolev I μ Ω X p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      horizSobolev.grad u x = WithLp.snd ((u : HorizJetLp μ Ω N p) x) :=
  HorizJetLp.grad_apply_ae (u : HorizJetLp μ Ω N p)

/-- Extensionality for `horizSobolev`: determined by `value` and `grad`. -/
@[ext]
theorem horizSobolev.ext {u v : horizSobolev I μ Ω X p}
    (hv : horizSobolev.value u = horizSobolev.value v)
    (hg : horizSobolev.grad u = horizSobolev.grad v) : u = v :=
  Subtype.ext (HorizJetLp.ext hv hg)

theorem horizSobolev.memLp_value (u : horizSobolev I μ Ω X p) :
    MemLp (horizSobolev.value u) p (μ.restrict (Ω : Set M)) :=
  Lp.memLp _

theorem horizSobolev.memLp_grad (u : horizSobolev I μ Ω X p) :
    MemLp (horizSobolev.grad u) p (μ.restrict (Ω : Set M)) :=
  Lp.memLp _

theorem horizSobolev.norm_value_le (u : horizSobolev I μ Ω X p) :
    ‖horizSobolev.value u‖ ≤ ‖u‖ :=
  HorizJetLp.norm_value_le u.1

theorem horizSobolev.norm_grad_le (u : horizSobolev I μ Ω X p) :
    ‖horizSobolev.grad u‖ ≤ ‖u‖ :=
  HorizJetLp.norm_grad_le u.1

theorem horizSobolev.norm_le_norm_value_add_norm_grad (u : horizSobolev I μ Ω X p) :
    ‖u‖ ≤ ‖horizSobolev.value u‖ + ‖horizSobolev.grad u‖ :=
  HorizJetLp.norm_le_norm_value_add_norm_grad u.1

theorem horizSobolev.norm_sq_eq (u : horizSobolev I μ Ω X 2) :
    ‖u‖ ^ 2 = ‖horizSobolev.value u‖ ^ 2 + ‖horizSobolev.grad u‖ ^ 2 :=
  HorizJetLp.norm_sq_eq u.1

theorem horizSobolev.tendsto_iff_value_grad {ι : Type*} {l : Filter ι}
    {v : ι → horizSobolev I μ Ω X p} {u : horizSobolev I μ Ω X p} :
    Tendsto v l (𝓝 u) ↔
      Tendsto (fun i ↦ horizSobolev.value (v i)) l (𝓝 (horizSobolev.value u)) ∧
      Tendsto (fun i ↦ horizSobolev.grad (v i)) l (𝓝 (horizSobolev.grad u)) := by
  refine ⟨fun h ↦ ⟨(horizSobolev.valueL.continuous.tendsto u).comp h,
    (horizSobolev.gradL.continuous.tendsto u).comp h⟩, fun ⟨hv, hg⟩ ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hv.add hg)
  simpa only [← horizSobolev.valueL_apply, ← horizSobolev.gradL_apply, map_sub] using
    horizSobolev.norm_le_norm_value_add_norm_grad (v i - u)

/-- A jet whose `value` and `grad` match a $C^1(\Omega)$ function and its horizontal gradient
belongs to `horizSobolev`. -/
theorem mem_horizSobolev_of_contMDiffOn {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M))
    {J : HorizJetLp μ Ω N p}
    (hv : HorizJetLp.value J =ᵐ[μ.restrict (Ω : Set M)] u)
    (hg : HorizJetLp.grad J =ᵐ[μ.restrict (Ω : Set M)] horizGradAt I X u) :
    J ∈ horizSobolev I μ Ω X p := by
  apply Submodule.le_topologicalClosure
  refine ⟨u, hu, ?_⟩
  filter_upwards [HorizJetLp.value_apply_ae J, HorizJetLp.grad_apply_ae J, hv, hg]
    with x hJv hJg hvx hgx
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).injective
  apply Prod.ext
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.fst, WithLp.toLp_fst,
      hJv] using hvx
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.snd, WithLp.toLp_snd,
      hJg] using hgx

/-- Construct an element of `horizSobolev` from a $C^1(\Omega)$ function with $L^p(\Omega)$
value and horizontal gradient. -/
def horizSobolev.ofContMDiff {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M))
    (hu_mem : MemLp u p (μ.restrict (Ω : Set M)))
    (hg_mem : MemLp (horizGradAt I X u) p (μ.restrict (Ω : Set M))) :
    horizSobolev I μ Ω X p :=
  ⟨assembleHorizJetLp (Ω := Ω) (hu_mem.toLp u) (hg_mem.toLp (horizGradAt I X u)),
    mem_horizSobolev_of_contMDiffOn hu
      (by rw [value_assembleHorizJetLp]; exact hu_mem.coeFn_toLp)
      (by rw [grad_assembleHorizJetLp]; exact hg_mem.coeFn_toLp)⟩

theorem horizSobolev.value_ofContMDiff_ae {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M))
    (hu_mem : MemLp u p (μ.restrict (Ω : Set M)))
    (hg_mem : MemLp (horizGradAt I X u) p (μ.restrict (Ω : Set M))) :
    horizSobolev.value (horizSobolev.ofContMDiff (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p)
        hu hu_mem hg_mem) =ᵐ[μ.restrict (Ω : Set M)] u := by
  rw [horizSobolev.value_coe, horizSobolev.ofContMDiff, value_assembleHorizJetLp]
  exact hu_mem.coeFn_toLp

theorem horizSobolev.grad_ofContMDiff_ae {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M))
    (hu_mem : MemLp u p (μ.restrict (Ω : Set M)))
    (hg_mem : MemLp (horizGradAt I X u) p (μ.restrict (Ω : Set M))) :
    horizSobolev.grad (horizSobolev.ofContMDiff (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p)
        hu hu_mem hg_mem) =ᵐ[μ.restrict (Ω : Set M)] horizGradAt I X u := by
  rw [horizSobolev.grad_coe, horizSobolev.ofContMDiff, grad_assembleHorizJetLp]
  exact hg_mem.coeFn_toLp

/-! #### API for $\mathring{S}_X^{1,p}(\Omega)$ (`horizSobolevZero`) -/

/-- Continuous linear inclusion $\mathring{S}_X^{1,p}(\Omega) \hookrightarrow S_X^{1,p}(\Omega)$. -/
def horizSobolevZero.toHorizSobolevL :
    horizSobolevZero I μ Ω X p →L[ℝ] horizSobolev I μ Ω X p where
  toLinearMap := Submodule.inclusion (horizSobolevZero_le_horizSobolev I μ Ω X p)
  cont := continuous_subtype_val.subtype_mk _

/-- View an element of $\mathring{S}_X^{1,p}(\Omega)$ as an element of $S_X^{1,p}(\Omega)$. -/
def horizSobolevZero.toHorizSobolev (u : horizSobolevZero I μ Ω X p) :
    horizSobolev I μ Ω X p :=
  horizSobolevZero.toHorizSobolevL u

@[simp]
theorem horizSobolevZero.toHorizSobolevL_apply (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.toHorizSobolevL u = horizSobolevZero.toHorizSobolev u := by
  rw [horizSobolevZero.toHorizSobolev]

theorem horizSobolevZero.toHorizSobolev_injective :
    Function.Injective (horizSobolevZero.toHorizSobolev (I := I) (μ := μ) (Ω := Ω) (X := X)
      (p := p)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : horizSobolev I μ Ω X p ↦ (z : HorizJetLp μ Ω N p)) h)

theorem horizSobolevZero.norm_toHorizSobolev (u : horizSobolevZero I μ Ω X p) :
    ‖horizSobolevZero.toHorizSobolev u‖ = ‖u‖ := by
  rw [horizSobolevZero.toHorizSobolev, horizSobolevZero.toHorizSobolevL]
  rfl

/-- Continuous linear projection from `horizSobolevZero` to its `Lᵖ` value component. -/
def horizSobolevZero.valueL :
    horizSobolevZero I μ Ω X p →L[ℝ] Lp ℝ p (μ.restrict (Ω : Set M)) :=
  HorizJetLp.valueL.comp (horizSobolevZero I μ Ω X p).subtypeL

/-- The `Lᵖ` value component of an element of $\mathring{S}_X^{1,p}(\Omega)$. -/
def horizSobolevZero.value (u : horizSobolevZero I μ Ω X p) : Lp ℝ p (μ.restrict (Ω : Set M)) :=
  horizSobolevZero.valueL u

omit [OpensMeasurableSpace M] in
@[simp]
theorem horizSobolevZero.valueL_apply (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.valueL u = horizSobolevZero.value u := by
  rw [horizSobolevZero.value]

/-- Continuous linear projection from `horizSobolevZero` to its `Lᵖ` horizontal gradient. -/
def horizSobolevZero.gradL :
    horizSobolevZero I μ Ω X p →L[ℝ] Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) :=
  HorizJetLp.gradL.comp (horizSobolevZero I μ Ω X p).subtypeL

/-- The `Lᵖ` horizontal gradient component of an element of $\mathring{S}_X^{1,p}(\Omega)$. -/
def horizSobolevZero.grad (u : horizSobolevZero I μ Ω X p) :
    Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) :=
  horizSobolevZero.gradL u

omit [OpensMeasurableSpace M] in
@[simp]
theorem horizSobolevZero.gradL_apply (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.gradL u = horizSobolevZero.grad u := by
  rw [horizSobolevZero.grad]

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.value_coe (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.value u = HorizJetLp.value (u : HorizJetLp μ Ω N p) := by
  rw [horizSobolevZero.value, horizSobolevZero.valueL]
  rfl

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.grad_coe (u : horizSobolevZero I μ Ω X p) :
    horizSobolevZero.grad u = HorizJetLp.grad (u : HorizJetLp μ Ω N p) := by
  rw [horizSobolevZero.grad, horizSobolevZero.gradL]
  rfl

@[simp]
theorem horizSobolevZero.value_toHorizSobolev (u : horizSobolevZero I μ Ω X p) :
    horizSobolev.value (horizSobolevZero.toHorizSobolev u) = horizSobolevZero.value u := by
  rw [horizSobolev.value_coe, horizSobolevZero.value_coe, horizSobolevZero.toHorizSobolev,
    horizSobolevZero.toHorizSobolevL]
  rfl

@[simp]
theorem horizSobolevZero.grad_toHorizSobolev (u : horizSobolevZero I μ Ω X p) :
    horizSobolev.grad (horizSobolevZero.toHorizSobolev u) = horizSobolevZero.grad u := by
  rw [horizSobolev.grad_coe, horizSobolevZero.grad_coe, horizSobolevZero.toHorizSobolev,
    horizSobolevZero.toHorizSobolevL]
  rfl

omit [OpensMeasurableSpace M] in
@[simp]
theorem horizSobolevZero.value_apply_ae (u : horizSobolevZero I μ Ω X p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      horizSobolevZero.value u x = WithLp.fst ((u : HorizJetLp μ Ω N p) x) :=
  HorizJetLp.value_apply_ae (u : HorizJetLp μ Ω N p)

omit [OpensMeasurableSpace M] in
@[simp]
theorem horizSobolevZero.grad_apply_ae (u : horizSobolevZero I μ Ω X p) :
    ∀ᵐ x ∂μ.restrict (Ω : Set M),
      horizSobolevZero.grad u x = WithLp.snd ((u : HorizJetLp μ Ω N p) x) :=
  HorizJetLp.grad_apply_ae (u : HorizJetLp μ Ω N p)

omit [OpensMeasurableSpace M] in
@[ext]
theorem horizSobolevZero.ext {u v : horizSobolevZero I μ Ω X p}
    (hv : horizSobolevZero.value u = horizSobolevZero.value v)
    (hg : horizSobolevZero.grad u = horizSobolevZero.grad v) : u = v :=
  Subtype.ext (HorizJetLp.ext hv hg)

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.memLp_value (u : horizSobolevZero I μ Ω X p) :
    MemLp (horizSobolevZero.value u) p (μ.restrict (Ω : Set M)) :=
  Lp.memLp _

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.memLp_grad (u : horizSobolevZero I μ Ω X p) :
    MemLp (horizSobolevZero.grad u) p (μ.restrict (Ω : Set M)) :=
  Lp.memLp _

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.norm_value_le (u : horizSobolevZero I μ Ω X p) :
    ‖horizSobolevZero.value u‖ ≤ ‖u‖ :=
  HorizJetLp.norm_value_le u.1

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.norm_grad_le (u : horizSobolevZero I μ Ω X p) :
    ‖horizSobolevZero.grad u‖ ≤ ‖u‖ :=
  HorizJetLp.norm_grad_le u.1

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.norm_le_norm_value_add_norm_grad (u : horizSobolevZero I μ Ω X p) :
    ‖u‖ ≤ ‖horizSobolevZero.value u‖ + ‖horizSobolevZero.grad u‖ :=
  HorizJetLp.norm_le_norm_value_add_norm_grad u.1

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.norm_sq_eq (u : horizSobolevZero I μ Ω X 2) :
    ‖u‖ ^ 2 = ‖horizSobolevZero.value u‖ ^ 2 + ‖horizSobolevZero.grad u‖ ^ 2 :=
  HorizJetLp.norm_sq_eq u.1

omit [OpensMeasurableSpace M] in
theorem horizSobolevZero.tendsto_iff_value_grad {ι : Type*} {l : Filter ι}
    {v : ι → horizSobolevZero I μ Ω X p} {u : horizSobolevZero I μ Ω X p} :
    Tendsto v l (𝓝 u) ↔
      Tendsto (fun i ↦ horizSobolevZero.value (v i)) l (𝓝 (horizSobolevZero.value u)) ∧
      Tendsto (fun i ↦ horizSobolevZero.grad (v i)) l (𝓝 (horizSobolevZero.grad u)) := by
  refine ⟨fun h ↦ ⟨(horizSobolevZero.valueL.continuous.tendsto u).comp h,
    (horizSobolevZero.gradL.continuous.tendsto u).comp h⟩, fun ⟨hv, hg⟩ ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hv.add hg)
  simpa only [← horizSobolevZero.valueL_apply, ← horizSobolevZero.gradL_apply, map_sub] using
    horizSobolevZero.norm_le_norm_value_add_norm_grad (v i - u)

omit [OpensMeasurableSpace M] in
/-- A jet whose `value` and `grad` match a $C^1(\Omega)$ function with compact support inside `Ω`
belongs to `horizSobolevZero`. -/
theorem mem_horizSobolevZero_of_contMDiffOn_hasCompactSupport {φ : M → ℝ}
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ (Ω : Set M)) (hφc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (Ω : Set M)) {J : HorizJetLp μ Ω N p}
    (hv : HorizJetLp.value J =ᵐ[μ.restrict (Ω : Set M)] φ)
    (hg : HorizJetLp.grad J =ᵐ[μ.restrict (Ω : Set M)] horizGradAt I X φ) :
    J ∈ horizSobolevZero I μ Ω X p := by
  apply Submodule.le_topologicalClosure
  refine ⟨φ, contMDiff_of_contMDiffOn_of_tsupport_subset I Ω.isOpen hφ hsub, hφc, hsub, ?_⟩
  filter_upwards [HorizJetLp.value_apply_ae J, HorizJetLp.grad_apply_ae J, hv, hg]
    with x hJv hJg hvx hgx
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).injective
  apply Prod.ext
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.fst, WithLp.toLp_fst,
      hJv] using hvx
  · simpa only [WithLp.prodContinuousLinearEquiv_apply, WithLp.snd, WithLp.toLp_snd,
      hJg] using hgx

/-- Construct an element of `horizSobolevZero` from `φ ∈ C_c^1(Ω)` whenever `μ` is finite on
compacts and the fields `X k` are continuous. -/
def horizSobolevZero.ofCompactContMDiff [IsFiniteMeasureOnCompacts μ] [IsManifold I 1 M]
    (hX : ∀ k, Continuous (T% (X k))) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero I μ Ω X p :=
  let hφm : MemLp φ p (μ.restrict (Ω : Set M)) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  let hgm : MemLp (horizGradAt I X φ) p (μ.restrict (Ω : Set M)) :=
    (continuous_horizGradAt hX hφ).memLp_of_hasCompactSupport (hφc.horizGradAt I)
  ⟨assembleHorizJetLp (Ω := Ω) (hφm.toLp φ) (hgm.toLp (horizGradAt I X φ)),
    mem_horizSobolevZero_of_contMDiffOn_hasCompactSupport hφ.contMDiffOn hφc hsub
      (by rw [value_assembleHorizJetLp]; exact hφm.coeFn_toLp)
      (by rw [grad_assembleHorizJetLp]; exact hgm.coeFn_toLp)⟩

theorem horizSobolevZero.value_ofCompactContMDiff_ae [IsFiniteMeasureOnCompacts μ]
    [IsManifold I 1 M] (hX : ∀ k, Continuous (T% (X k))) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero.value (horizSobolevZero.ofCompactContMDiff (I := I) (μ := μ) (Ω := Ω)
        (X := X) (p := p) hX hφ hφc hsub) =ᵐ[μ.restrict (Ω : Set M)] φ := by
  rw [horizSobolevZero.value_coe, horizSobolevZero.ofCompactContMDiff, value_assembleHorizJetLp]
  exact MemLp.coeFn_toLp _

theorem horizSobolevZero.grad_ofCompactContMDiff_ae [IsFiniteMeasureOnCompacts μ]
    [IsManifold I 1 M] (hX : ∀ k, Continuous (T% (X k))) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ (Ω : Set M)) :
    horizSobolevZero.grad (horizSobolevZero.ofCompactContMDiff (I := I) (μ := μ) (Ω := Ω)
        (X := X) (p := p) hX hφ hφc hsub) =ᵐ[μ.restrict (Ω : Set M)] horizGradAt I X φ := by
  rw [horizSobolevZero.grad_coe, horizSobolevZero.ofCompactContMDiff, grad_assembleHorizJetLp]
  exact MemLp.coeFn_toLp _

omit [OpensMeasurableSpace M] in
/-- A pair `(val, grad)` belongs to `horizSobolevZero` whenever it is the componentwise `Lᵖ` limit
of a sequence in `horizSobolevZero`. -/
theorem mem_horizSobolevZero_ofPair_of_tendsto {val : M → ℝ}
    {grad : M → EuclideanSpace ℝ (Fin N)}
    (hval : MemLp val p (μ.restrict (Ω : Set M)))
    (hgrad : MemLp grad p (μ.restrict (Ω : Set M)))
    {w : ℕ → horizSobolevZero I μ Ω X p}
    (hv : Tendsto (fun n ↦ horizSobolevZero.value (w n)) atTop (𝓝 (hval.toLp val)))
    (hg : Tendsto (fun n ↦ horizSobolevZero.grad (w n)) atTop (𝓝 (hgrad.toLp grad))) :
    HorizJetLp.ofPair (Ω := Ω) (hval.toLp val) (hgrad.toLp grad) ∈
      horizSobolevZero I μ Ω X p := by
  let J : HorizJetLp μ Ω N p := HorizJetLp.ofPair (Ω := Ω) (hval.toLp val) (hgrad.toLp grad)
  have hlim : Tendsto (fun n ↦ (w n : HorizJetLp μ Ω N p)) atTop (𝓝 J) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hv hg
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hv.add hg)
    calc ‖(w n : HorizJetLp μ Ω N p) - J‖
        ≤ ‖HorizJetLp.value ((w n : HorizJetLp μ Ω N p) - J)‖ +
          ‖HorizJetLp.grad ((w n : HorizJetLp μ Ω N p) - J)‖ :=
          HorizJetLp.norm_le_norm_value_add_norm_grad _
      _ = ‖horizSobolevZero.value (w n) - hval.toLp val‖ +
          ‖horizSobolevZero.grad (w n) - hgrad.toLp grad‖ := by
          dsimp only [J]
          rw [← HorizJetLp.valueL_apply, ← HorizJetLp.gradL_apply, map_sub, map_sub,
            HorizJetLp.valueL_apply, HorizJetLp.valueL_apply,
            HorizJetLp.gradL_apply, HorizJetLp.gradL_apply,
            ← horizSobolevZero.value_coe, ← horizSobolevZero.grad_coe,
            HorizJetLp.value_ofPair, HorizJetLp.grad_ofPair]
  have hcl : IsClosed (horizSobolevZero I μ Ω X p : Set (HorizJetLp μ Ω N p)) :=
    (horizSobolevZeroSubmodule I μ Ω X p).isClosed
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (w n).2)

end API

end Submodules

end SobolevSpaces

/-! ### Weak integration by parts, uniqueness of gradient, and zero extension -/

section WeakIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Weak integration by parts in $S_X^{1,p}(\Omega)$** with respect to Riemannian volume `dV`:
every Sobolev jet satisfies the distributional adjoint identity against $C_c^1(\Omega)$. -/
theorem horizSobolev.integral_value_mul_fieldAdjoint_eq
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k)))
    (w : horizSobolev I (TauCeti.riemannianVolume I M) Ω X p)
    (k : Fin N) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ (Ω : Set M)) :
    ∫ x in Ω, horizSobolev.value w x * fieldAdjoint I (X k) φ x ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, horizSobolev.grad w x k * φ x ∂TauCeti.riemannianVolume I M := by
  let μ := TauCeti.riemannianVolume I M
  let q := ENNReal.conjExponent p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hmem_adj : MemLp (fieldAdjoint I (X k) φ) q (μ.restrict (Ω : Set M)) :=
    (continuous_fieldAdjoint (hX k) hφ).memLp_of_hasCompactSupport (hφc.fieldAdjoint I)
  have hmem_phi : MemLp φ q (μ.restrict (Ω : Set M)) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  let L1 : HorizJetLp μ Ω N p →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (μ.restrict (Ω : Set M)) q p
      (hmem_adj.toLp _)).comp HorizJetLp.valueL
  let L2 : HorizJetLp μ Ω N p →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (μ.restrict (Ω : Set M)) q p
      (hmem_phi.toLp _)).comp
      (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).compLpL p
        (μ.restrict (Ω : Set M))).comp HorizJetLp.gradL)
  let S : Set (HorizJetLp μ Ω N p) := {J | L1 J = L2 J}
  have hS_closed : IsClosed S := isClosed_eq L1.continuous L2.continuous
  have hL1 (J : HorizJetLp μ Ω N p) : L1 J =
      ∫ x in Ω, HorizJetLp.value J x * fieldAdjoint I (X k) φ x ∂μ := by
    simp only [L1, ContinuousLinearMap.comp_apply, HorizJetLp.valueL_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hmem_adj.coeFn_toLp] with x hx
    simp [hx, mul_comm]
  have hL2 (J : HorizJetLp μ Ω N p) : L2 J =
      ∫ x in Ω, HorizJetLp.grad J x k * φ x ∂μ := by
    simp only [L2, ContinuousLinearMap.comp_apply, HorizJetLp.gradL_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hmem_phi.coeFn_toLp,
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).coeFn_compLp
        (HorizJetLp.grad J)] with x hx hxk
    simp [hx, hxk, mul_comm]
  have hpre : (horizSobolevPreSubmodule I μ Ω X p : Set (HorizJetLp μ Ω N p)) ⊆ S := by
    rintro J ⟨u, hu, hJu⟩
    change L1 J = L2 J
    rw [hL1, hL2]
    have hval : (HorizJetLp.value J : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)] u := by
      filter_upwards [HorizJetLp.value_apply_ae J, hJu] with x hv hx
      rw [hv, hx, WithLp.toLp_fst]
    have hgrad : (fun x ↦ HorizJetLp.grad J x k) =ᵐ[μ.restrict (Ω : Set M)]
        horizDeriv I (X k) u := by
      filter_upwards [HorizJetLp.grad_apply_ae J, hJu] with x hg hx
      rw [hg, hx, WithLp.toLp_snd, horizGradAt_apply]
    have hi1 : (fun x ↦ HorizJetLp.value J x * fieldAdjoint I (X k) φ x) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ u x * fieldAdjoint I (X k) φ x :=
      hval.mono fun x hx ↦ by dsimp only; rw [hx]
    have hi2 : (fun x ↦ HorizJetLp.grad J x k * φ x) =ᵐ[μ.restrict (Ω : Set M)]
        fun x ↦ horizDeriv I (X k) u x * φ x :=
      hgrad.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
    rw [integral_congr_ae hi1, integral_congr_ae hi2]
    exact (setIntegral_horizDeriv_mul_eq_setIntegral_mul_fieldAdjoint (hX k) Ω.isOpen hu hφ hφc
      hsub).symm
  have hwS : (w : HorizJetLp μ Ω N p) ∈ S := by
    have hmem : (w : HorizJetLp μ Ω N p) ∈
        closure (horizSobolevPreSubmodule I μ Ω X p : Set (HorizJetLp μ Ω N p)) := by
      rw [← Submodule.topologicalClosure_coe]
      exact w.2
    exact closure_minimal hpre hS_closed hmem
  change L1 (w : HorizJetLp μ Ω N p) = L2 (w : HorizJetLp μ Ω N p) at hwS
  rw [hL1, hL2] at hwS
  exact hwS

/-- Every element of `horizSobolev` has `grad w` as its weak horizontal derivative of `value w`. -/
theorem horizSobolev.hasWeakHorizDerivOn (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k)))
    (w : horizSobolev I (TauCeti.riemannianVolume I M) Ω X p) :
    HasWeakHorizDerivOn I X (Ω : Set M) (horizSobolev.value w) (horizSobolev.grad w) := by
  refine ⟨Lp.locallyIntegrableOn _ Fact.out, Lp.locallyIntegrableOn _ Fact.out,
    fun k φ hφ hφc hsub ↦ horizSobolev.integral_value_mul_fieldAdjoint_eq hX w k hφ hφc hsub⟩

/-- If the value component of `w ∈ S_X^{1,p}(\Omega)` vanishes, then its weak horizontal gradient
also vanishes. -/
theorem horizSobolev.grad_eq_zero_of_value_eq_zero
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k)))
    {w : horizSobolev I (TauCeti.riemannianVolume I M) Ω X p}
    (hw : horizSobolev.value w = 0) :
    horizSobolev.grad w = 0 := by
  apply Lp.ext
  have hval0 : (horizSobolev.value w : M → ℝ)
      =ᵐ[(TauCeti.riemannianVolume I M).restrict (Ω : Set M)] 0 := by
    rw [hw]
    exact Lp.coeFn_zero ℝ p _
  exact ((horizSobolev.hasWeakHorizDerivOn hX w).grad_ae_eq_zero_of_value_ae_eq_zero (I := I)
    Ω.isOpen hval0).trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) p _).symm

/-- **Injectivity of the value map** $w \mapsto w_{\mathrm{val}}$ from $S_X^{1,p}(\Omega)$ into
$L^p(\Omega, dV)$. -/
theorem horizSobolev.valueL_injective (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) :
    Function.Injective (horizSobolev.valueL (I := I) (μ := TauCeti.riemannianVolume I M)
      (Ω := Ω) (X := X) (p := p)) := by
  intro u v huv
  have hsub0 : horizSobolev.value (u - v) = 0 := by
    rw [← horizSobolev.valueL_apply, map_sub, sub_eq_zero]
    exact huv
  have hg0 : horizSobolev.grad (u - v) = 0 :=
    horizSobolev.grad_eq_zero_of_value_eq_zero hX hsub0
  rw [← sub_eq_zero]
  exact horizSobolev.ext hsub0 hg0

end WeakIBP

section Injectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Injectivity of `horizSobolevZero.ofCompactContMDiff` into $\mathring{S}_X^{1,p}(\Omega)$
with respect to Riemannian volume, using `TauCeti.isOpenPosMeasure_riemannianVolume`. -/
theorem horizSobolevZero.ofCompactContMDiff_injective
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k)))
    {φ ψ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (Ω : Set M)) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ (Ω : Set M))
    (heq : horizSobolevZero.ofCompactContMDiff (μ := TauCeti.riemannianVolume I M) (Ω := Ω)
        (X := X) (p := p) (fun k ↦ (hX k).continuous) hφ hφc hφs =
      horizSobolevZero.ofCompactContMDiff (μ := TauCeti.riemannianVolume I M) (Ω := Ω)
        (X := X) (p := p) (fun k ↦ (hX k).continuous) hψ hψc hψs) :
    φ = ψ := by
  have hva := horizSobolevZero.value_ofCompactContMDiff_ae (μ := TauCeti.riemannianVolume I M)
    (Ω := Ω) (X := X) (p := p) (fun k ↦ (hX k).continuous) hφ hφc hφs
  have hvb := horizSobolevZero.value_ofCompactContMDiff_ae (μ := TauCeti.riemannianVolume I M)
    (Ω := Ω) (X := X) (p := p) (fun k ↦ (hX k).continuous) hψ hψc hψs
  have hveq : horizSobolevZero.value
      (horizSobolevZero.ofCompactContMDiff (μ := TauCeti.riemannianVolume I M) (Ω := Ω)
        (X := X) (p := p) (fun k ↦ (hX k).continuous) hφ hφc hφs) =
      horizSobolevZero.value
      (horizSobolevZero.ofCompactContMDiff (μ := TauCeti.riemannianVolume I M) (Ω := Ω)
        (X := X) (p := p) (fun k ↦ (hX k).continuous) hψ hψc hψs) :=
    congrArg horizSobolevZero.value heq
  have hae : φ =ᵐ[(TauCeti.riemannianVolume I M).restrict (Ω : Set M)] ψ :=
    hva.symm.trans ((Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℝ p ((TauCeti.riemannianVolume I M).restrict (Ω : Set M)) ↦
        (f : M → ℝ)) hveq)).trans hvb)
  have hΩeq : EqOn φ ψ (Ω : Set M) :=
    Measure.eqOn_open_of_ae_eq hae Ω.isOpen hφ.continuous.continuousOn hψ.continuous.continuousOn
  funext x
  by_cases hx : x ∈ (Ω : Set M)
  · exact hΩeq hx
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφs h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)]

end Injectivity

end SubLaplacian

end
