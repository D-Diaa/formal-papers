module

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Flattening and Even Reflection for the Neumann Laplacian

Reduces the homogeneous Neumann equation $-\Delta u + \lambda u = f$ near any boundary point
$x_0 \in \partial\Omega$ of a Lipschitz domain $\Omega \subset \mathbb{R}^d$ to a uniformly
elliptic divergence-form equation $-\mathrm{div}(a \nabla \tilde u) = \tilde f - \lambda \tilde u$
on an open ball $B(0, 2\rho) \subset \mathbb{R}^d$.

## Main declarations

* `TauCeti.PDE.BoundaryReflectionChart`: bundled geometric and PDE data at a boundary point
  `x₀ ∈ frontier Ω` (chart, ball `B(0, 2ρ)`, uniformly elliptic matrix `a`, and bounded linear
  flattening-reflection extension `extW : W^{1,2}(Ω) →L[ℝ] W^{1,2}(B)`).
* `TauCeti.PDE.exists_boundaryReflectionChart`: constructs a `BoundaryReflectionChart` at every
  frontier point `x₀ ∈ frontier Ω` of a Lipschitz domain `Ω`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Bornology Filter Matrix _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

section BoundaryReflection

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pullback of the ambient divergence-form operator under a Lipschitz graph flattening and even
reflection across `{t = 0}`. -/
private def reflectedShearCLM (Le : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let J : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
    ContinuousLinearMap.adjoint (graphFlatteningL (fderiv ℝ γ (Le z).snd)).toContinuousLinearMap
  let M : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
    if 0 < (Le z).fst then J else J.comp (normalLinearReflection E).toContinuousLinearMap
  (Le.symm.toContinuousLinearMap.comp M).comp Le.toContinuousLinearMap

/-- Matrix coefficient `a(z) = T(z)† T(z)` induced by `reflectedShearCLM`. -/
private def reflectedShearMatrix [DecidableEq ι]
    (Le : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ)
    (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (toEuclideanCLM (𝕜 := ℝ)).symm
    ((ContinuousLinearMap.adjoint (reflectedShearCLM Le γ z)).comp (reflectedShearCLM Le γ z))

omit [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
private theorem reflectedShearMatrix_bilinear [DecidableEq ι]
    (Le : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ)
    (z η ξ : EuclideanSpace ℝ ι) :
    matrixBilinearForm (reflectedShearMatrix Le γ z) η ξ =
      ⟪reflectedShearCLM Le γ z ξ, reflectedShearCLM Le γ z η⟫_ℝ := by
  rw [matrixBilinearForm_apply, reflectedShearMatrix]
  have hmul : toEuclideanCLM (𝕜 := ℝ) ((toEuclideanCLM (𝕜 := ℝ)).symm
      ((ContinuousLinearMap.adjoint (reflectedShearCLM Le γ z)).comp
        (reflectedShearCLM Le γ z))) ξ =
      (ContinuousLinearMap.adjoint (reflectedShearCLM Le γ z))
        (reflectedShearCLM Le γ z ξ) := by simp
  have h1 : η ⬝ᵥ ((toEuclideanCLM (𝕜 := ℝ)).symm
      ((ContinuousLinearMap.adjoint (reflectedShearCLM Le γ z)).comp
        (reflectedShearCLM Le γ z)) *ᵥ ξ) =
      ⟪(ContinuousLinearMap.adjoint (reflectedShearCLM Le γ z))
        (reflectedShearCLM Le γ z ξ), η⟫_ℝ := by
    rw [← hmul, toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [h1, ContinuousLinearMap.adjoint_inner_left]

omit [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_reflectedShearCLM_le (Le : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E))
    {γ : E → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ) (z w : EuclideanSpace ℝ ι) :
    ‖reflectedShearCLM Le γ z w‖ ≤ (1 + (K : ℝ)) * ‖w‖ := by
  set L := fderiv ℝ γ (Le z).snd
  have hL : ‖L‖ ≤ K := by simpa using norm_fderiv_le_of_lipschitz ℝ hγ
  have hJ : ‖ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap‖ ≤
      1 + (K : ℝ) := by
    rw [LinearIsometryEquiv.norm_map]; exact (norm_graphFlatteningL_le L).trans (by linarith)
  simp only [reflectedShearCLM, ContinuousLinearMap.comp_apply]
  change ‖Le.symm _‖ ≤ _; rw [Le.symm.norm_map]
  split_ifs
  · calc ‖ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap (Le w)‖
        ≤ ‖ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap‖ * ‖Le w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 + (K : ℝ)) * ‖w‖ := by rw [Le.norm_map]; gcongr
  · simp only [ContinuousLinearMap.comp_apply]
    change ‖ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap
        (normalLinearReflection E (Le w))‖ ≤ _
    calc ‖ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap
            (normalLinearReflection E (Le w))‖
        ≤ ‖ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap‖ *
            ‖normalLinearReflection E (Le w)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 + (K : ℝ)) * ‖w‖ := by
          rw [(normalLinearReflection E).norm_map, Le.norm_map]; gcongr

omit [Nonempty ι] [MeasurableSpace E] [BorelSpace E] in
private theorem uniformlyEllipticOn_reflectedShearMatrix [DecidableEq ι]
    (Le : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) {γ : E → ℝ} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (s : Set (EuclideanSpace ℝ ι)) :
    UniformlyEllipticOn s (reflectedShearMatrix Le γ) (((1 + (K : ℝ)) ^ 2)⁻¹)
      ((1 + (K : ℝ)) ^ 2) := by
  have h1K : (1 : ℝ) ≤ 1 + (K : ℝ) := by linarith [K.coe_nonneg]
  have h1Kpos : (0 : ℝ) < 1 + (K : ℝ) := by positivity
  rw [uniformlyEllipticOn_iff]
  refine ⟨by positivity, (inv_le_one_of_one_le₀ (one_le_pow₀ h1K)).trans (one_le_pow₀ h1K),
    fun z _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · set L := fderiv ℝ γ (Le z).snd
    have hL : ‖L‖ ≤ K := by simpa using norm_fderiv_le_of_lipschitz ℝ hγ
    have hJinv : ‖ContinuousLinearMap.adjoint (graphFlatteningL (-L)).toContinuousLinearMap‖ ≤
        1 + (K : ℝ) := by
      rw [LinearIsometryEquiv.norm_map]
      exact (norm_graphFlatteningL_le (-L)).trans (by simpa using add_le_add_left hL 1)
    have hinv : ∀ v : WithLp 2 (ℝ × E),
        ContinuousLinearMap.adjoint (graphFlatteningL (-L)).toContinuousLinearMap
          (ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap v) = v := by
      intro v
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
        ← graphFlatteningL_symm L]
      have hid : (graphFlatteningL L).toContinuousLinearMap.comp
          (graphFlatteningL L).symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
        ext x; apply (WithLp.ext_iff 2).mpr; apply Prod.ext <;> simp
      rw [hid, ContinuousLinearMap.adjoint_id]; rfl
    have hT : ContinuousLinearMap.adjoint (graphFlatteningL (-L)).toContinuousLinearMap
        (Le (reflectedShearCLM Le γ z ξ)) =
        if 0 < (Le z).fst then Le ξ else normalLinearReflection E (Le ξ) := by
      simp only [reflectedShearCLM, ContinuousLinearMap.comp_apply]
      change ContinuousLinearMap.adjoint (graphFlatteningL (-L)).toContinuousLinearMap
        (Le (Le.symm _)) = _
      rw [Le.apply_symm_apply]
      split_ifs
      · exact hinv (Le ξ)
      · exact hinv (normalLinearReflection E (Le ξ))
    have hnorm_ge : ‖ξ‖ ≤ (1 + (K : ℝ)) * ‖reflectedShearCLM Le γ z ξ‖ := by
      have hLHS : ‖if 0 < (Le z).fst then Le ξ else normalLinearReflection E (Le ξ)‖ = ‖ξ‖ := by
        split_ifs
        · exact Le.norm_map ξ
        · rw [(normalLinearReflection E).norm_map, Le.norm_map]
      calc ‖ξ‖ = ‖ContinuousLinearMap.adjoint (graphFlatteningL (-L)).toContinuousLinearMap
              (Le (reflectedShearCLM Le γ z ξ))‖ := by rw [hT, hLHS]
        _ ≤ (1 + (K : ℝ)) * ‖Le (reflectedShearCLM Le γ z ξ)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        _ = (1 + (K : ℝ)) * ‖reflectedShearCLM Le γ z ξ‖ := by rw [Le.norm_map]
    rw [← matrixBilinearForm_self, reflectedShearMatrix_bilinear, real_inner_self_eq_norm_sq,
      inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg ξ, norm_nonneg (reflectedShearCLM Le γ z ξ)]
  · rw [← matrixBilinearForm_apply, reflectedShearMatrix_bilinear]
    calc |⟪reflectedShearCLM Le γ z ξ, reflectedShearCLM Le γ z η⟫_ℝ|
        ≤ ‖reflectedShearCLM Le γ z ξ‖ * ‖reflectedShearCLM Le γ z η‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ((1 + (K : ℝ)) * ‖ξ‖) * ((1 + (K : ℝ)) * ‖η‖) :=
          mul_le_mul (norm_reflectedShearCLM_le Le hγ z ξ)
            (norm_reflectedShearCLM_le Le hγ z η) (norm_nonneg _) (by positivity)
      _ = (1 + (K : ℝ)) ^ 2 * ‖η‖ * ‖ξ‖ := by ring

omit [Nonempty ι] in
private theorem aestronglyMeasurable_reflectedShearMatrix [DecidableEq ι]
    (Le : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    AEStronglyMeasurable (reflectedShearMatrix Le γ) μ := by
  have hf : Measurable (fun z : EuclideanSpace ℝ ι ↦ fderiv ℝ γ (Le z).snd) :=
    (measurable_fderiv ℝ γ).comp ((WithLp.sndL 2 ℝ ℝ E).continuous.measurable.comp
      Le.continuous.measurable)
  have hlin : Continuous (fun L : E →L[ℝ] ℝ ↦ (graphFlatteningL L).toContinuousLinearMap) := by
    have h1 : ∀ L : E →L[ℝ] ℝ, (graphFlatteningL L).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) -
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ ℝ E).comp (L.comp (WithLp.sndL 2 ℝ ℝ E)))) := by
      intro L; ext x
      simp only [ContinuousLinearEquiv.coe_coe, graphFlatteningL_apply, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, WithLp.sndL_apply]
      apply (WithLp.ext_iff 2).mpr; apply Prod.ext <;> simp
    simp_rw [h1]
    exact continuous_const.sub (continuous_const.clm_comp
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)))
  have hcontJ : Continuous (fun L : E →L[ℝ] ℝ ↦
      ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := WithLp 2 (ℝ × E))
      (F := WithLp 2 (ℝ × E))).continuous.comp hlin
  have mkMat : ∀ (F : (E →L[ℝ] ℝ) → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), Continuous F →
      Continuous (fun L ↦ (toEuclideanCLM (𝕜 := ℝ)).symm
        ((ContinuousLinearMap.adjoint (F L)).comp (F L))) := fun F hF ↦
    (continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := ι)).comp
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)
        (F := EuclideanSpace ℝ ι)).continuous.comp hF).clm_comp hF)
  have hP := (mkMat (fun L ↦ (Le.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap)).comp
      Le.toContinuousLinearMap)
    ((continuous_const.clm_comp hcontJ).clm_comp continuous_const)).comp_aestronglyMeasurable
    (μ := μ) hf.aestronglyMeasurable
  have hM := (mkMat (fun L ↦ (Le.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap).comp
        (normalLinearReflection E).toContinuousLinearMap)).comp Le.toContinuousLinearMap)
    ((continuous_const.clm_comp (hcontJ.clm_comp continuous_const)).clm_comp
      continuous_const)).comp_aestronglyMeasurable (μ := μ) hf.aestronglyMeasurable
  have hs : MeasurableSet {z : EuclideanSpace ℝ ι | 0 < (Le z).fst} :=
    (isOpen_lt continuous_const ((WithLp.fstL 2 ℝ ℝ E).continuous.comp Le.continuous)).measurableSet
  have heq : reflectedShearMatrix Le γ = fun z ↦
      if 0 < (Le z).fst then
        let T := (Le.symm.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ γ (Le z).snd)).toContinuousLinearMap)).comp
          Le.toContinuousLinearMap
        (toEuclideanCLM (𝕜 := ℝ)).symm ((ContinuousLinearMap.adjoint T).comp T)
      else
        let T := (Le.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ γ (Le z).snd)).toContinuousLinearMap).comp
          (normalLinearReflection E).toContinuousLinearMap)).comp Le.toContinuousLinearMap
        (toEuclideanCLM (𝕜 := ℝ)).symm ((ContinuousLinearMap.adjoint T).comp T) := by
    ext z i j; simp only [reflectedShearMatrix, reflectedShearCLM]; split_ifs <;> rfl
  rw [heq]
  exact AEStronglyMeasurable.piecewise hs.nullMeasurableSet hP.restrict hM.restrict

end BoundaryReflection

section Charts

variable {ι : Type*} [Fintype ι]

/-- Bundled geometric and PDE data for flattening and even-reflecting a Neumann problem across a
Lipschitz boundary chart at `x₀ ∈ frontier Ω`. -/
structure BoundaryReflectionChart [DecidableEq ι] (Ω : Opens (EuclideanSpace ℝ ι)) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x₀ : EuclideanSpace ℝ ι) where
  /-- Affine isometry mapping `x₀` to the origin and aligning the chart normal axis. -/
  e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)
  /-- Lipschitz graph function describing the local boundary. -/
  γ : E → ℝ
  /-- Lipschitz constant of the boundary graph `γ`. -/
  K : ℝ≥0
  /-- Cylinder half-height of the Lipschitz chart. -/
  h : ℝ
  /-- Cylinder radius of the Lipschitz chart. -/
  r : ℝ
  /-- Half-radius of the flattened ball `B = ball 0 (2 * ρ)`. -/
  ρ : ℝ
  /-- Witness that `(e, γ, h, r)` is a `K`-Lipschitz chart for `Ω`. -/
  hc : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzChartWith K e γ h r
  /-- Centering condition `e x₀ = 0`. -/
  ex₀ : e x₀ = 0
  /-- Positivity of the ball half-radius `ρ`. -/
  ρ_pos : 0 < ρ
  /-- The inverse graph flattening maps `closedBall 0 (2 * ρ)` into the chart cylinder. -/
  closedBall_subset_cyl : ∀ z ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ),
    (graphFlattening γ hc.lipschitzWith.continuous).symm z ∈ normalCylinder h r
  /-- Open ball `ball 0 (2 * ρ)` on which the reflected divergence-form PDE holds. -/
  B : Opens (EuclideanSpace ℝ ι)
  /-- Identification of the underlying set of `B` as `ball 0 (2 * ρ)`. -/
  B_eq : (B : Set (EuclideanSpace ℝ ι)) = ball 0 (2 * ρ)
  /-- Uniformly elliptic measurable matrix coefficient on `B`. -/
  a : EuclideanSpace ℝ ι → Matrix ι ι ℝ
  /-- Lower ellipticity constant of `a`. -/
  ellipLower : ℝ
  /-- Upper ellipticity constant of `a`. -/
  ellipUpper : ℝ
  /-- Uniform ellipticity of `a` on `B`. -/
  elliptic : UniformlyEllipticOn (B : Set (EuclideanSpace ℝ ι)) a ellipLower ellipUpper
  /-- Strong a.e. measurability of the coefficient matrix `a` on `B`. -/
  a_meas : AEStronglyMeasurable a (volume.restrict (B : Set (EuclideanSpace ℝ ι)))
  /-- Continuous linear flattening-and-even-reflection extension `W^{1,2}(Ω) →L[ℝ] W^{1,2}(B)`. -/
  extW : W1p volume Ω 2 →L[ℝ] W1p volume B 2
  /-- Almost-everywhere formula for `extW u` as the flattened even reflection of `u`. -/
  value_extW_ae : ∀ u : W1p volume Ω 2,
    ∀ᵐ z ∂volume.restrict (B : Set (EuclideanSpace ℝ ι)),
      W1p.value (extW u) z =
        let w := e.linearIsometryEquiv z
        let w' := if 0 < w.fst then w else normalReflection E 0 w
        W1p.value u (e.symm ((graphFlattening γ hc.lipschitzWith.continuous).symm w'))
  /-- Weak interior divergence-form PDE and `L^q` forcing bound satisfied by `extW u` on `B`. -/
  weak_pde : ∀ (u : W1p volume Ω 2) (f : EuclideanSpace ℝ ι → ℝ) (lam : ℝ)
    (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))],
    1 < q → (Fintype.card ι : ℝ) < 2 * q →
    MemLp f q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) →
    MemLp (W1p.value u) q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) →
    (∀ v : W1p volume Ω 2,
      neumannForm Ω lam u v = ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), f x * W1p.value v x) →
    let f_tilde : EuclideanSpace ℝ ι → ℝ := fun z ↦
      let w := e.linearIsometryEquiv z
      let w' := if 0 < w.fst then w else normalReflection E 0 w
      f (e.symm ((graphFlattening γ hc.lipschitzWith.continuous).symm w')) -
        lam * W1p.value (extW u) z
    MemLp f_tilde q (volume.restrict (B : Set (EuclideanSpace ℝ ι))) ∧
    (eLpNorm f_tilde q (volume.restrict (B : Set (EuclideanSpace ℝ ι)))).toReal ≤
      2 * ((eLpNorm f q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))).toReal +
        |lam| * (eLpNorm (W1p.value u) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))).toReal) ∧
    ∀ v : W1p0 volume B 2,
      energyFormH1 a 0 0 (extW u) (v : W1p volume B 2) =
        ∫ z in (B : Set (EuclideanSpace ℝ ι)), f_tilde z * W1p.value (v : W1p volume B 2) z

/-- Centered Lipschitz boundary chart equipped with a smooth cutoff `χ`. -/
private structure LocalChart (Ω : Opens (EuclideanSpace ℝ ι)) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x₀ : EuclideanSpace ℝ ι) where
  e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)
  γ : E → ℝ
  K : ℝ≥0
  h : ℝ
  r : ℝ
  ρ : ℝ
  hc : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzChartWith K e γ h r
  ex₀ : e x₀ = 0
  ρ_pos : 0 < ρ
  cb_sub : ∀ z ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ),
    (graphFlattening γ hc.lipschitzWith.continuous).symm z ∈ normalCylinder h r
  χ : EuclideanSpace ℝ ι → ℝ
  M : ℝ
  hχ : ContDiff ℝ (⊤ : ℕ∞) χ
  hM0 : 0 ≤ M
  hχM : ∀ x, |χ x| ≤ M
  hgradχM : ∀ x, ‖∇ χ x‖ ≤ M
  hχts : tsupport χ ⊆ e ⁻¹' normalCylinder h r
  hχone : ∀ x ∈ e.symm '' ((graphFlattening γ hc.lipschitzWith.continuous).symm ''
      closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ)), χ x = 1
  hχgrad0 : ∀ x ∈ e.symm '' ((graphFlattening γ hc.lipschitzWith.continuous).symm ''
      closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ)), ∇ χ x = 0

end Charts

section LocalChartTheory

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace LocalChart

variable {Ω : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}

private def V (S : LocalChart Ω E x₀) : Opens (EuclideanSpace ℝ ι) :=
  chartEpigraph S.e S.hc.lipschitzWith.continuous

private def U (S : LocalChart Ω E x₀) : Opens (EuclideanSpace ℝ ι) := Ω ⊓ S.V

private def B (S : LocalChart Ω E x₀) : Opens (EuclideanSpace ℝ ι) :=
  ⟨ball 0 (2 * S.ρ), isOpen_ball⟩

private def Φ (S : LocalChart Ω E x₀) : WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) :=
  graphFlattening S.γ S.hc.lipschitzWith.continuous

private def Le (S : LocalChart Ω E x₀) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
  S.e.linearIsometryEquiv

private def Bp (S : LocalChart Ω E x₀) : Set (EuclideanSpace ℝ ι) :=
  (S.B : Set _) ∩ {z | 0 < (S.Le z).fst}

private def Bm (S : LocalChart Ω E x₀) : Set (EuclideanSpace ℝ ι) :=
  (S.B : Set _) ∩ {z | (S.Le z).fst < 0}

private def Ψp (S : LocalChart Ω E x₀) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  S.e.symm (S.Φ.symm (S.Le z))

private def Ψm (S : LocalChart Ω E x₀) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  S.e.symm (S.Φ.symm (normalReflection E 0 (S.Le z)))

omit [Nonempty ι] in
private theorem Bp_subset_B (S : LocalChart Ω E x₀) : S.Bp ⊆ (S.B : Set _) := inter_subset_left

omit [Nonempty ι] in
private theorem Bm_subset_B (S : LocalChart Ω E x₀) : S.Bm ⊆ (S.B : Set _) := inter_subset_left

omit [Nonempty ι] in
private theorem measurableSet_Bp (S : LocalChart Ω E x₀) : MeasurableSet S.Bp :=
  S.B.isOpen.measurableSet.inter
    (isOpen_lt continuous_const
      ((WithLp.fstL 2 ℝ ℝ E).continuous.comp S.Le.continuous)).measurableSet

omit [Nonempty ι] in
private theorem measurableSet_Bm (S : LocalChart Ω E x₀) : MeasurableSet S.Bm :=
  S.B.isOpen.measurableSet.inter
    (isOpen_lt ((WithLp.fstL 2 ℝ ℝ E).continuous.comp S.Le.continuous)
      continuous_const).measurableSet

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_normalReflection_zero (w : WithLp 2 (ℝ × E)) :
    ‖normalReflection E 0 w‖ = ‖w‖ := by
  rw [normalReflection_apply]
  simpa [normalLinearReflection_apply] using (normalLinearReflection E).norm_map w

private def locV (S : LocalChart Ω E x₀) : W1p volume Ω 2 →L[ℝ] W1p volume S.V 2 :=
  (W1p.localizeL (inf_le_right : S.U ≤ S.V) S.χ S.hχ S.hM0 (fun x _ ↦ S.hχM x)
    (fun x _ ↦ S.hgradχM x)
    (fun _ hx ↦ ⟨chartEpigraph_inter_tsupport_subset S.hc S.hχts hx, hx.1⟩)).comp
    (W1p.restrictL (inf_le_left : S.U ≤ Ω))

private def toEpi (S : LocalChart Ω E x₀) :
    W1p volume S.V 2 →L[ℝ] W1p volume (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩) 2 :=
  W1p.compAffineIsometryEquivL S.e.symm
    (coe_normalEpigraph_eq_preimage S.e S.hc.lipschitzWith.continuous)

private def toWhole (S : LocalChart Ω E x₀) :
    W1p volume Ω 2 →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ ι)) 2 :=
  (W1p.compAffineIsometryEquivL S.Le.toAffineIsometryEquiv (U := ⊤) (V := ⊤) rfl).comp
    ((W1p.extendByReflectionL 0).comp
      ((W1p.normalEpigraphEquivL (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
        S.hc.lipschitzWith).toContinuousLinearMap.comp (S.toEpi.comp S.locV)))

private def extW (S : LocalChart Ω E x₀) : W1p volume Ω 2 →L[ℝ] W1p volume S.B 2 :=
  (W1p.restrictL (le_top : S.B ≤ ⊤)).comp S.toWhole

omit [Nonempty ι] in
private theorem ae_fst_ne_zero (S : LocalChart Ω E x₀) : ∀ᵐ z ∂volume, (S.Le z).fst ≠ 0 :=
  S.Le.toAffineIsometryEquiv.measurePreserving.quasiMeasurePreserving.ae (by
    change volume {x : WithLp 2 (ℝ × E) | ¬ x.fst ≠ 0} = 0
    simpa only [not_not] using Measure.addHaar_setOf_fst_eq (E := E) volume 0)

omit [Nonempty ι] in
private theorem mp_Φs_res {Ω : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
    (S : LocalChart Ω E x₀) :
    MeasurePreserving S.Φ.symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × E)))) := by
  have hpre : S.Φ.symm ⁻¹' (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set _) =
      (normalHalfSpace (E := E) 0 : Set _) := by
    ext w; simp [LocalChart.Φ, mem_normalEpigraph, mem_normalHalfSpace,
      graphFlattening_symm_apply]
  have hmp := (measurePreserving_graphFlattening_symm S.γ
    S.hc.lipschitzWith.continuous).restrict_preimage
    (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩).isOpen.measurableSet
  change MeasurePreserving S.Φ.symm (volume.restrict (S.Φ.symm ⁻¹' _)) _ at hmp
  rwa [hpre] at hmp

omit [Nonempty ι] in
private theorem mp_e_symm_res (S : LocalChart Ω E x₀) :
    MeasurePreserving S.e.symm
      (volume.restrict (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × E))))
      (volume.restrict (S.V : Set (EuclideanSpace ℝ ι))) := by
  have hpre : S.e.symm ⁻¹' (S.V : Set _) =
      (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set _) :=
    (coe_normalEpigraph_eq_preimage S.e S.hc.lipschitzWith.continuous).symm
  have hmp := S.e.symm.measurePreserving.restrict_preimage S.V.isOpen.measurableSet
  rwa [hpre] at hmp

omit [Nonempty ι] in
private theorem mem_chart_of_pos (S : LocalChart Ω E x₀) {w : WithLp 2 (ℝ × E)}
    (hcb : w ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ)) (hpos : 0 < w.fst) :
    S.e.symm (S.Φ.symm w) ∈ S.e.symm '' (S.Φ.symm '' closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ)) ∧
    S.e.symm (S.Φ.symm w) ∈ (S.U : Set (EuclideanSpace ℝ ι)) := by
  have hxV : S.e.symm (S.Φ.symm w) ∈ (S.V : Set (EuclideanSpace ℝ ι)) := by
    rw [SetLike.mem_coe, LocalChart.V, mem_chartEpigraph, S.e.apply_symm_apply]
    simpa [LocalChart.Φ, graphFlattening_symm_apply] using hpos
  have hcyl : S.e (S.e.symm (S.Φ.symm w)) ∈ normalCylinder S.h S.r := by
    rw [S.e.apply_symm_apply]; exact S.cb_sub w hcb
  exact ⟨⟨S.Φ.symm w, ⟨w, hcb, rfl⟩, rfl⟩, (S.hc.mem_iff hcyl).mpr (mem_chartEpigraph.mp hxV), hxV⟩

omit [Nonempty ι] in
private theorem B_in_pos (S : LocalChart Ω E x₀) {z : EuclideanSpace ℝ ι} (hz : z ∈ (S.B : Set _)) :
    S.Le z ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ) ∧
    normalReflection E 0 (S.Le z) ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ) := by
  have hz' : ‖S.Le z‖ < 2 * S.ρ := by rw [S.Le.norm_map]; exact mem_ball_zero_iff.mp hz
  exact ⟨mem_closedBall_zero_iff.mpr hz'.le,
    mem_closedBall_zero_iff.mpr (by rw [norm_normalReflection_zero]; exact hz'.le)⟩

omit [Nonempty ι] in
private theorem value_extW_ae (S : LocalChart Ω E x₀) (u : W1p volume Ω 2) :
    W1p.value (S.extW u) =ᵐ[volume.restrict (S.B : Set (EuclideanSpace ℝ ι))]
      fun z ↦ let w := S.Le z
        let w' := if 0 < w.fst then w else normalReflection E 0 w
        W1p.value u (S.e.symm (S.Φ.symm w')) := by
  have hHmeas : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace 0).isOpen.measurableSet
  have hmpLe := S.Le.toAffineIsometryEquiv.measurePreserving
  have hmpρ : MeasurePreserving (normalReflection E 0) := measurePreserving_normalReflection 0
  let vFlat := W1p.normalEpigraphEquivL (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
    S.hc.lipschitzWith (S.toEpi (S.locV u))
  have h_val_whole : W1p.value (S.toWhole u) =ᵐ[volume] fun z ↦
      let w := S.Le z
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.value vFlat) w +
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.value vFlat)
        (normalReflection E 0 w) := by
    have h1' := W1p.value_compAffineIsometryEquivL_ae S.Le.toAffineIsometryEquiv
      (U := ⊤) (V := ⊤) rfl (W1p.extendByReflectionL 0 vFlat)
    have htop :
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    exact (h1'.filter_mono (by rw [htop])).trans
      (hmpLe.quasiMeasurePreserving.ae_eq_comp (W1p.value_extendByReflectionL_ae 0 vFlat))
  have h_flat : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.value vFlat)
      =ᵐ[volume] (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
        (fun w ↦ (S.U : Set (EuclideanSpace ℝ ι)).indicator
          (fun x ↦ S.χ x • W1p.value u x) (S.e.symm (S.Φ.symm w))) := by
    rw [← ae_eq_restrict_iff_indicator_ae_eq hHmeas]
    have h1 := W1p.value_normalEpigraphEquivL_ae (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
      S.hc.lipschitzWith (S.toEpi (S.locV u))
    have h2 := W1p.value_compAffineIsometryEquivL_ae S.e.symm
      (coe_normalEpigraph_eq_preimage S.e S.hc.lipschitzWith.continuous) (S.locV u)
    have h3 := W1p.value_localizeL_ae (inf_le_right : S.U ≤ S.V) S.hχ S.hM0
      (fun x _ ↦ S.hχM x) (fun x _ ↦ S.hgradχM x)
      (fun _ hx ↦ ⟨chartEpigraph_inter_tsupport_subset S.hc S.hχts hx, hx.1⟩)
      (W1p.restrictL (inf_le_left : S.U ≤ Ω) u)
    have h34 : W1p.value (S.locV u) =ᵐ[volume.restrict (S.V : Set (EuclideanSpace ℝ ι))]
        (S.U : Set (EuclideanSpace ℝ ι)).indicator (fun x ↦ S.χ x • W1p.value u x) := by
      filter_upwards [h3, ae_restrict_of_ae
        ((ae_eq_restrict_iff_indicator_ae_eq S.U.isOpen.measurableSet).mp
          ((W1p.value_restrictL_ae (inf_le_left : S.U ≤ Ω) u).mono fun x hx ↦
            congrArg (S.χ x • ·) hx))] with x hx3 hx4
      exact hx3.trans hx4
    exact h1.trans ((S.mp_Φs_res.quasiMeasurePreserving.ae_eq_comp h2).trans
      ((S.mp_e_symm_res.comp S.mp_Φs_res).quasiMeasurePreserving.ae_eq_comp h34))
  filter_upwards [W1p.value_restrictL_ae (le_top : S.B ≤ ⊤) (S.toWhole u),
    ae_restrict_of_ae h_val_whole,
    ae_restrict_of_ae (hmpLe.quasiMeasurePreserving.ae_eq_comp h_flat),
    ae_restrict_of_ae ((hmpρ.comp hmpLe).quasiMeasurePreserving.ae_eq_comp h_flat),
    ae_restrict_of_ae S.ae_fst_ne_zero, ae_restrict_mem S.B.isOpen.measurableSet]
    with z hres hwhole hf1 hf2 hne0 hzB
  change W1p.value (W1p.restrictL (le_top : S.B ≤ ⊤) (S.toWhole u)) z = _
  rw [hres, hwhole]
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toAffineIsometryEquiv] at hf1 hf2
  dsimp only; rw [hf1, hf2]
  obtain ⟨hcbP, hcbM⟩ := S.B_in_pos hzB
  by_cases hw : 0 < (S.Le z).fst
  · have hwmem : S.Le z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      simpa [SetLike.mem_coe, mem_normalHalfSpace] using hw
    have hρnot : normalReflection E 0 (S.Le z) ∉
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]; linarith
    obtain ⟨hxK, hxU⟩ := S.mem_chart_of_pos hcbP hw
    rw [Set.indicator_of_mem hwmem, Set.indicator_of_notMem hρnot, add_zero,
      Set.indicator_of_mem hxU, S.hχone _ hxK, one_smul]
    simp only [hw, ↓reduceIte]
  · have hlt : (S.Le z).fst < 0 := lt_of_le_of_ne (not_lt.mp hw) hne0
    have hwnot : S.Le z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      simpa [SetLike.mem_coe, mem_normalHalfSpace] using hw
    have hρmem : normalReflection E 0 (S.Le z) ∈
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]; exact hlt
    have hρpos : 0 < (normalReflection E 0 (S.Le z)).fst := by
      simp only [normalReflection_apply, mul_zero, zero_sub, WithLp.toLp_fst, Left.neg_pos_iff]
      exact hlt
    obtain ⟨hxK, hxU⟩ := S.mem_chart_of_pos hcbM hρpos
    rw [Set.indicator_of_notMem hwnot, Set.indicator_of_mem hρmem, zero_add,
      Set.indicator_of_mem hxU, S.hχone _ hxK, one_smul]
    simp only [hw, ↓reduceIte]

omit [Nonempty ι] in
private theorem grad_extW_ae (S : LocalChart Ω E x₀) (u : W1p volume Ω 2) :
    ∀ᵐ z ∂volume.restrict (S.B : Set (EuclideanSpace ℝ ι)),
      reflectedShearCLM S.Le S.γ z (W1p.gradient (S.extW u) z) =
        let w := S.Le z
        let w' := if 0 < w.fst then w else normalReflection E 0 w
        W1p.gradient u (S.e.symm (S.Φ.symm w')) := by
  have hHmeas : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace 0).isOpen.measurableSet
  have hmpLe := S.Le.toAffineIsometryEquiv.measurePreserving
  have hmpρ : MeasurePreserving (normalReflection E 0) := measurePreserving_normalReflection 0
  let vFlat := W1p.normalEpigraphEquivL (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
    S.hc.lipschitzWith (S.toEpi (S.locV u))
  have h_grad_whole : W1p.gradient (S.toWhole u) =ᵐ[volume] fun z ↦
      let w := S.Le z
      S.Le.symm ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient vFlat) w +
        normalLinearReflection E ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
          (W1p.gradient vFlat) (normalReflection E 0 w))) := by
    have h1' := W1p.gradient_compAffineIsometryEquivL_ae S.Le.toAffineIsometryEquiv
      (U := ⊤) (V := ⊤) rfl (W1p.extendByReflectionL 0 vFlat)
    have htop :
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [h1'.filter_mono (by rw [htop]),
      hmpLe.quasiMeasurePreserving.ae_eq_comp (W1p.gradient_extendByReflectionL_ae 0 vFlat)]
      with z hz1 hz2
    change W1p.gradient (S.toWhole u) z = _ at hz1
    simpa only [Function.comp_apply, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
      hz1.trans (congrArg S.Le.symm hz2)
  have h_flat_g : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
        (W1p.gradient vFlat) =ᵐ[volume]
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
        (fun w ↦ ContinuousLinearMap.adjoint (fderiv ℝ S.Φ.symm w)
          (S.Le ((S.U : Set (EuclideanSpace ℝ ι)).indicator
            (fun x ↦ S.χ x • W1p.gradient u x + W1p.value u x • ∇ S.χ x)
              (S.e.symm (S.Φ.symm w))))) := by
    rw [← ae_eq_restrict_iff_indicator_ae_eq hHmeas]
    have h1 := W1p.gradient_normalEpigraphEquivL_ae (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
      S.hc.lipschitzWith (S.toEpi (S.locV u))
    have hsym : S.e.symm.linearIsometryEquiv.symm = S.Le := by
      ext v
      apply S.e.symm.linearIsometryEquiv.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      have h1' := S.e.map_vsub v 0
      have h2' := S.e.symm.map_vsub (S.e v) (S.e 0)
      rw [← h1', S.e.symm_apply_apply, S.e.symm_apply_apply] at h2'
      simpa [LocalChart.Le] using h2'.symm
    have h2 : W1p.gradient (S.toEpi (S.locV u)) =ᵐ[
          volume.restrict (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ :
            Set (WithLp 2 (ℝ × E)))]
        fun w ↦ S.Le (W1p.gradient (S.locV u) (S.e.symm w)) := by
      have h2' := W1p.gradient_compAffineIsometryEquivL_ae S.e.symm
        (coe_normalEpigraph_eq_preimage S.e S.hc.lipschitzWith.continuous) (S.locV u)
      exact h2'.mono fun w hw ↦ by
        change W1p.gradient (S.toEpi (S.locV u)) w = _ at hw
        rw [hw, hsym]; rfl
    have h3 := W1p.gradient_localizeL_ae (inf_le_right : S.U ≤ S.V) S.hχ S.hM0
      (fun x _ ↦ S.hχM x) (fun x _ ↦ S.hgradχM x)
      (fun _ hx ↦ ⟨chartEpigraph_inter_tsupport_subset S.hc S.hχts hx, hx.1⟩)
      (W1p.restrictL (inf_le_left : S.U ≤ Ω) u)
    have h34 : W1p.gradient (S.locV u) =ᵐ[volume.restrict (S.V : Set (EuclideanSpace ℝ ι))]
        (S.U : Set (EuclideanSpace ℝ ι)).indicator
          (fun x ↦ S.χ x • W1p.gradient u x + W1p.value u x • ∇ S.χ x) := by
      have hind : (S.U : Set _).indicator
            (fun x ↦ S.χ x • W1p.gradient (W1p.restrictL (inf_le_left : S.U ≤ Ω) u) x +
              W1p.value (W1p.restrictL (inf_le_left : S.U ≤ Ω) u) x • ∇ S.χ x) =ᵐ[volume]
          (S.U : Set _).indicator
            (fun x ↦ S.χ x • W1p.gradient u x + W1p.value u x • ∇ S.χ x) := by
        rw [← ae_eq_restrict_iff_indicator_ae_eq S.U.isOpen.measurableSet]
        filter_upwards [W1p.value_restrictL_ae (inf_le_left : S.U ≤ Ω) u,
          W1p.gradient_restrictL_ae (inf_le_left : S.U ≤ Ω) u] with x hv hg
        rw [hv, hg]
      exact h3.trans (ae_restrict_of_ae hind)
    filter_upwards [h1, S.mp_Φs_res.quasiMeasurePreserving.ae_eq_comp h2,
      (S.mp_e_symm_res.comp S.mp_Φs_res).quasiMeasurePreserving.ae_eq_comp h34]
      with w hw1 hw2 hw3
    simp only [Function.comp_apply] at hw2 hw3
    change W1p.gradient vFlat w = _ at hw1 ⊢; rw [hw1]
    change ContinuousLinearMap.adjoint (fderiv ℝ S.Φ.symm w)
      (W1p.gradient (S.toEpi (S.locV u)) (S.Φ.symm w)) = _
    rw [hw2, hw3]
  have hdiff_z : ∀ᵐ z : EuclideanSpace ℝ ι ∂volume, DifferentiableAt ℝ S.γ (S.Le z).snd :=
    hmpLe.quasiMeasurePreserving.ae ((WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae S.hc.lipschitzWith.ae_differentiableAt))
  have hfderiv_symm : ∀ w : WithLp 2 (ℝ × E), DifferentiableAt ℝ S.γ w.snd →
      fderiv ℝ S.Φ.symm w = (graphFlatteningL (fderiv ℝ S.γ w.snd)).symm.toContinuousLinearMap := by
    intro w hw
    rw [show S.Φ.symm = graphFlattening (-S.γ) S.hc.lipschitzWith.continuous.neg from
      graphFlattening_symm S.γ S.hc.lipschitzWith.continuous,
      fderiv_graphFlattening S.hc.lipschitzWith.continuous.neg hw.neg, fderiv_neg,
      graphFlatteningL_symm]
  filter_upwards [W1p.gradient_restrictL_ae (le_top : S.B ≤ ⊤) (S.toWhole u),
    ae_restrict_of_ae h_grad_whole,
    ae_restrict_of_ae (hmpLe.quasiMeasurePreserving.ae_eq_comp h_flat_g),
    ae_restrict_of_ae ((hmpρ.comp hmpLe).quasiMeasurePreserving.ae_eq_comp h_flat_g),
    ae_restrict_of_ae S.ae_fst_ne_zero, ae_restrict_of_ae hdiff_z,
    ae_restrict_mem S.B.isOpen.measurableSet]
    with z hres hwhole hf1 hf2 hne0 hdz hzB
  change reflectedShearCLM S.Le S.γ z
    (W1p.gradient (W1p.restrictL (le_top : S.B ≤ ⊤) (S.toWhole u)) z) = _
  rw [hres, hwhole]
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toAffineIsometryEquiv] at hf1 hf2
  dsimp only; rw [hf1, hf2]
  set L := fderiv ℝ S.γ (S.Le z).snd
  obtain ⟨hcbP, hcbM⟩ := S.B_in_pos hzB
  have hadj_cancel : ∀ v : WithLp 2 (ℝ × E),
      ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap
        (ContinuousLinearMap.adjoint (graphFlatteningL L).symm.toContinuousLinearMap v) = v := by
    intro v
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
    have hid : (graphFlatteningL L).symm.toContinuousLinearMap.comp
        (graphFlatteningL L).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
      ext x; apply (WithLp.ext_iff 2).mpr; apply Prod.ext <;> simp
    rw [hid, ContinuousLinearMap.adjoint_id]; rfl
  by_cases hw : 0 < (S.Le z).fst
  · have hwmem : S.Le z ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      simpa [SetLike.mem_coe, mem_normalHalfSpace] using hw
    have hρnot : normalReflection E 0 (S.Le z) ∉
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]; linarith
    obtain ⟨hxK, hxU⟩ := S.mem_chart_of_pos hcbP hw
    rw [Set.indicator_of_mem hwmem, Set.indicator_of_notMem hρnot, map_zero, add_zero,
      Set.indicator_of_mem hxU, S.hχone _ hxK, S.hχgrad0 _ hxK, one_smul, smul_zero, add_zero,
      hfderiv_symm (S.Le z) hdz]
    simp only [reflectedShearCLM, hw, ↓reduceIte, ContinuousLinearMap.comp_apply]
    change S.Le.symm (ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap
      (S.Le (S.Le.symm _))) = _
    rw [S.Le.apply_symm_apply, hadj_cancel, S.Le.symm_apply_apply]
  · have hlt : (S.Le z).fst < 0 := lt_of_le_of_ne (not_lt.mp hw) hne0
    have hwnot : S.Le z ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      simpa [SetLike.mem_coe, mem_normalHalfSpace] using hw
    have hρmem : normalReflection E 0 (S.Le z) ∈
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]; exact hlt
    have hρpos : 0 < (normalReflection E 0 (S.Le z)).fst := by
      simp only [normalReflection_apply, mul_zero, zero_sub, WithLp.toLp_fst, Left.neg_pos_iff]
      exact hlt
    obtain ⟨hxK, hxU⟩ := S.mem_chart_of_pos hcbM hρpos
    have hρsnd : (normalReflection E 0 (S.Le z)).snd = (S.Le z).snd := by
      simp [normalReflection_apply]
    have hdρ : DifferentiableAt ℝ S.γ (normalReflection E 0 (S.Le z)).snd := by rwa [hρsnd]
    rw [Set.indicator_of_notMem hwnot, Set.indicator_of_mem hρmem, zero_add,
      Set.indicator_of_mem hxU, S.hχone _ hxK, S.hχgrad0 _ hxK, one_smul, smul_zero, add_zero,
      hfderiv_symm _ hdρ, hρsnd]
    simp only [reflectedShearCLM, hw, ↓reduceIte, ContinuousLinearMap.comp_apply]
    change S.Le.symm (ContinuousLinearMap.adjoint (graphFlatteningL L).toContinuousLinearMap
      (normalLinearReflection E (S.Le (S.Le.symm (normalLinearReflection E _))))) = _
    rw [S.Le.apply_symm_apply, normalLinearReflection_normalLinearReflection, hadj_cancel,
      S.Le.symm_apply_apply]

omit [Nonempty ι] in
private theorem pull_eLpNorm
    (S : LocalChart Ω E x₀) {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (g : EuclideanSpace ℝ ι → ℝ)
    (hg : MemLp g q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    let g_tilde : EuclideanSpace ℝ ι → ℝ := fun z ↦
      let w := S.Le z
      let w' := if 0 < w.fst then w else normalReflection E 0 w
      g (S.e.symm (S.Φ.symm w'))
    MemLp g_tilde q (volume.restrict (S.B : Set (EuclideanSpace ℝ ι))) ∧
    eLpNorm g_tilde q (volume.restrict (S.B : Set (EuclideanSpace ℝ ι))) ≤
      2 * eLpNorm g q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
  intro g_tilde
  have hmpΨp : MeasurePreserving S.Ψp :=
    S.e.symm.measurePreserving.comp ((measurePreserving_graphFlattening_symm S.γ _).comp
      S.Le.toAffineIsometryEquiv.measurePreserving)
  have hmpΨm : MeasurePreserving S.Ψm :=
    S.e.symm.measurePreserving.comp ((measurePreserving_graphFlattening_symm S.γ _).comp
      ((measurePreserving_normalReflection 0).comp S.Le.toAffineIsometryEquiv.measurePreserving))
  have hBp_le : Measure.map S.Ψp (volume.restrict S.Bp) ≤ volume.restrict (Ω : Set _) :=
    (Measure.map_mono (Measure.restrict_mono (s := S.Bp) (fun z ⟨hzB, hzpos⟩ ↦
      (S.mem_chart_of_pos (S.B_in_pos hzB).1 hzpos).2.1) le_rfl) hmpΨp.measurable).trans
      (hmpΨp.restrict_preimage Ω.isOpen.measurableSet).map_eq.le
  have hBm_le : Measure.map S.Ψm (volume.restrict S.Bm) ≤ volume.restrict (Ω : Set _) :=
    (Measure.map_mono (Measure.restrict_mono (s := S.Bm) (fun z ⟨hzB, hzneg⟩ ↦
      (S.mem_chart_of_pos (S.B_in_pos hzB).2 (by
        simp only [normalReflection_apply, mul_zero, zero_sub, WithLp.toLp_fst, Left.neg_pos_iff]
        exact hzneg)).2.1) le_rfl) hmpΨm.measurable).trans
      (hmpΨm.restrict_preimage Ω.isOpen.measurableSet).map_eq.le
  have hgp_eLp :
      eLpNorm (g ∘ S.Ψp) q (volume.restrict S.Bp) ≤ eLpNorm g q (volume.restrict (Ω : Set _)) := by
    rw [← eLpNorm_map_measure
      (hg.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le hBp_le))
      hmpΨp.measurable.aemeasurable]
    exact eLpNorm_mono_measure _ hBp_le
  have hgm_eLp :
      eLpNorm (g ∘ S.Ψm) q (volume.restrict S.Bm) ≤ eLpNorm g q (volume.restrict (Ω : Set _)) := by
    rw [← eLpNorm_map_measure
      (hg.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le hBm_le))
      hmpΨm.measurable.aemeasurable]
    exact eLpNorm_mono_measure _ hBm_le
  have hgp_mem : MemLp (S.Bp.indicator (g ∘ S.Ψp)) q (volume.restrict (S.B : Set _)) := by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict S.measurableSet_Bp.nullMeasurableSet,
      Measure.restrict_restrict S.measurableSet_Bp, inter_eq_left.mpr S.Bp_subset_B]
    exact hgp_eLp.trans_lt hg.eLpNorm_lt_top
  have hgm_mem : MemLp (S.Bm.indicator (g ∘ S.Ψm)) q (volume.restrict (S.B : Set _)) := by
    rw [memLp_iff, eLpNorm_indicator_eq_eLpNorm_restrict S.measurableSet_Bm.nullMeasurableSet,
      Measure.restrict_restrict S.measurableSet_Bm, inter_eq_left.mpr S.Bm_subset_B]
    exact hgm_eLp.trans_lt hg.eLpNorm_lt_top
  have hae : g_tilde =ᵐ[volume.restrict (S.B : Set _)]
      S.Bp.indicator (g ∘ S.Ψp) + S.Bm.indicator (g ∘ S.Ψm) := by
    filter_upwards [ae_restrict_of_ae S.ae_fst_ne_zero, ae_restrict_mem S.B.isOpen.measurableSet]
      with z hne0 hzB
    simp only [Pi.add_apply, g_tilde]
    by_cases hpos : 0 < (S.Le z).fst
    · have hp : z ∈ S.Bp := ⟨hzB, hpos⟩
      have hm : z ∉ S.Bm := fun h ↦ not_lt.mpr hpos.le h.2
      simp [hpos, Set.indicator_of_mem hp, Set.indicator_of_notMem hm, LocalChart.Ψp]
    · have hneg : (S.Le z).fst < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne0
      have hm : z ∈ S.Bm := ⟨hzB, hneg⟩
      have hp : z ∉ S.Bp := fun h ↦ hpos h.2
      simp [hpos, Set.indicator_of_notMem hp, Set.indicator_of_mem hm, LocalChart.Ψm]
  refine ⟨(hgp_mem.add hgm_mem).ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (S.Bp.indicator (g ∘ S.Ψp) + S.Bm.indicator (g ∘ S.Ψm)) q
        (volume.restrict (S.B : Set _))
      ≤ eLpNorm (S.Bp.indicator (g ∘ S.Ψp)) q (volume.restrict (S.B : Set _)) +
        eLpNorm (S.Bm.indicator (g ∘ S.Ψm)) q (volume.restrict (S.B : Set _)) :=
        eLpNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ q)
    _ = eLpNorm (g ∘ S.Ψp) q (volume.restrict S.Bp) +
        eLpNorm (g ∘ S.Ψm) q (volume.restrict S.Bm) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict S.measurableSet_Bp.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict S.measurableSet_Bm.nullMeasurableSet,
          Measure.restrict_restrict S.measurableSet_Bp,
          Measure.restrict_restrict S.measurableSet_Bm,
          inter_eq_left.mpr S.Bp_subset_B, inter_eq_left.mpr S.Bm_subset_B]
    _ ≤ eLpNorm g q (volume.restrict (Ω : Set _)) + eLpNorm g q (volume.restrict (Ω : Set _)) :=
        add_le_add hgp_eLp hgm_eLp
    _ = 2 * eLpNorm g q (volume.restrict (Ω : Set _)) := (two_mul _).symm

private def testV (S : LocalChart Ω E x₀) (v : W1p0 volume S.B 2) : W1p volume S.V 2 :=
  have hV_pre : (S.V : Set (EuclideanSpace ℝ ι)) =
      S.e ⁻¹' (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))) := by
    ext x; simp [LocalChart.V, mem_chartEpigraph, mem_normalEpigraph]
  let vTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL S.Le.symm.toAffineIsometryEquiv (U := ⊤) (V := ⊤) rfl
      (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v : W1p volume ⊤ 2)
  let vRefl : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL (normalReflection E 0) (U := ⊤) (V := ⊤) rfl vTop
  let vH : W1p volume (normalHalfSpace (E := E) 0) 2 :=
    W1p.restrictL (le_top : normalHalfSpace 0 ≤ ⊤) (vTop + vRefl)
  W1p.compAffineIsometryEquivL S.e hV_pre
    ((W1p.normalEpigraphEquivL (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
      S.hc.lipschitzWith).symm vH)

private def testPullback (S : LocalChart Ω E x₀) (v : W1p0 volume S.B 2) : W1p volume Ω 2 :=
  W1p.localizeL (inf_le_left : S.U ≤ Ω) S.χ S.hχ S.hM0 (fun x _ ↦ S.hχM x)
    (fun x _ ↦ S.hgradχM x)
    (fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph S.hc S.hχts hx⟩)
    (W1p.restrictL (inf_le_right : S.U ≤ S.V) (S.testV v))

omit [Nonempty ι] in
private theorem notB_of_notK (S : LocalChart Ω E x₀) (x : EuclideanSpace ℝ ι)
    (hxK : x ∉ S.e.symm '' (S.Φ.symm '' closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ))) :
    S.Le.symm (S.Φ (S.e x)) ∉ (S.B : Set (EuclideanSpace ℝ ι)) ∧
    S.Le.symm (normalReflection E 0 (S.Φ (S.e x))) ∉ (S.B : Set (EuclideanSpace ℝ ι)) := by
  refine ⟨fun hmem ↦ hxK ⟨S.Φ.symm (S.Φ (S.e x)), ⟨S.Φ (S.e x), ?_, rfl⟩, by simp⟩,
    fun hmem ↦ hxK ⟨S.Φ.symm (S.Φ (S.e x)), ⟨S.Φ (S.e x), ?_, rfl⟩, by simp⟩⟩
  · exact mem_closedBall_zero_iff.mpr
      (by simpa [S.Le.symm.norm_map] using (mem_ball_zero_iff.mp hmem).le)
  · have hlt := mem_ball_zero_iff.mp hmem
    rw [S.Le.symm.norm_map, norm_normalReflection_zero] at hlt
    exact mem_closedBall_zero_iff.mpr hlt.le

omit [Nonempty ι] in
private theorem mp_Φ_res {Ω : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
    (S : LocalChart Ω E x₀) :
    MeasurePreserving S.Φ
      (volume.restrict (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set _))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set _)) := by
  have hpre : S.Φ ⁻¹' (normalHalfSpace (E := E) 0 : Set _) =
      (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set _) := by
    ext w; simp [LocalChart.Φ, mem_normalEpigraph, mem_normalHalfSpace, sub_pos]
  have hmp := (measurePreserving_graphFlattening S.γ
    S.hc.lipschitzWith.continuous).restrict_preimage (normalHalfSpace 0).isOpen.measurableSet
  change MeasurePreserving S.Φ (volume.restrict (S.Φ ⁻¹' _)) _ at hmp
  rwa [hpre] at hmp

omit [Nonempty ι] in
private theorem mp_e_fwd_res (S : LocalChart Ω E x₀) :
    MeasurePreserving S.e (volume.restrict (S.V : Set _))
      (volume.restrict (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set _)) := by
  have hV_pre : (S.V : Set (EuclideanSpace ℝ ι)) =
      S.e ⁻¹' (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))) := by
    ext x; simp [LocalChart.V, mem_chartEpigraph, mem_normalEpigraph]
  have hmp := S.e.measurePreserving.restrict_preimage
    (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩).isOpen.measurableSet
  rwa [← hV_pre] at hmp

omit [Nonempty ι] in
private theorem testV_value_ae (S : LocalChart Ω E x₀) (v : W1p0 volume S.B 2) :
    let v0 : EuclideanSpace ℝ ι → ℝ := (S.B : Set _).indicator (W1p.value (v : W1p volume S.B 2))
    W1p.value (S.testV v) =ᵐ[volume.restrict (S.V : Set (EuclideanSpace ℝ ι))]
      (fun x ↦ v0 (S.Le.symm (S.Φ (S.e x))) +
        v0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))) := by
  intro v0
  have hV_pre : (S.V : Set (EuclideanSpace ℝ ι)) =
      S.e ⁻¹' (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))) := by
    ext x; simp [LocalChart.V, mem_chartEpigraph, mem_normalEpigraph]
  let vTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL S.Le.symm.toAffineIsometryEquiv (U := ⊤) (V := ⊤) rfl
      (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v : W1p volume ⊤ 2)
  let vRefl : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL (normalReflection E 0) (U := ⊤) (V := ⊤) rfl vTop
  let vH : W1p volume (normalHalfSpace (E := E) 0) 2 :=
    W1p.restrictL (le_top : normalHalfSpace 0 ≤ ⊤) (vTop + vRefl)
  have htopVol' :
      volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hv0_ae : W1p.value (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v : W1p volume ⊤ 2) =ᵐ[volume]
      v0 := by
    rw [W1p0.value_extendByZeroL]; simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ S.B.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (W1p.value (v : W1p volume S.B 2))
  have hvTop_ae : W1p.value vTop =ᵐ[volume] fun w ↦ v0 (S.Le.symm w) := by
    have h1 := (W1p.value_compAffineIsometryEquivL_ae S.Le.symm.toAffineIsometryEquiv
      (U := ⊤) (V := ⊤) rfl (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v :
        W1p volume ⊤ 2)).filter_mono (by rw [htopVol'])
    have hqmp := S.Le.symm.toAffineIsometryEquiv.measurePreserving.quasiMeasurePreserving
    filter_upwards [h1, hqmp.ae_eq_comp hv0_ae] with w hw1 hw2
    exact hw1.trans hw2
  have hvRefl_ae : W1p.value vRefl =ᵐ[volume] fun w ↦ v0 (S.Le.symm (normalReflection E 0 w)) :=
    ((W1p.value_compAffineIsometryEquivL_ae (normalReflection E 0) (U := ⊤) (V := ⊤) rfl
      vTop).filter_mono (by rw [htopVol'])).trans
      ((measurePreserving_normalReflection 0).quasiMeasurePreserving.ae_eq_comp hvTop_ae)
  have hvH_ae : W1p.value vH =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set _)]
      fun w ↦ v0 (S.Le.symm w) + v0 (S.Le.symm (normalReflection E 0 w)) := by
    filter_upwards [W1p.value_restrictL_ae (le_top : normalHalfSpace 0 ≤ ⊤) (vTop + vRefl),
      ae_restrict_of_ae ((W1p.value_add_ae vTop vRefl).filter_mono (by rw [htopVol'])),
      ae_restrict_of_ae hvTop_ae, ae_restrict_of_ae hvRefl_ae] with w h1' ha ht hr
    rw [h1', ha, Pi.add_apply, ht, hr]
  exact (W1p.value_compAffineIsometryEquivL_ae S.e hV_pre _).trans
    ((S.mp_e_fwd_res.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_normalEpigraphEquivL_symm_ae (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
        S.hc.lipschitzWith vH)).trans
      ((S.mp_Φ_res.comp S.mp_e_fwd_res).quasiMeasurePreserving.ae_eq_comp hvH_ae))

omit [Nonempty ι] in
private theorem testV_gradient_ae (S : LocalChart Ω E x₀) (v : W1p0 volume S.B 2) :
    let g0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      (S.B : Set _).indicator (W1p.gradient (v : W1p volume S.B 2))
    W1p.gradient (S.testV v) =ᵐ[volume.restrict (S.V : Set (EuclideanSpace ℝ ι))]
      (fun x ↦ S.Le.symm (ContinuousLinearMap.adjoint
        (graphFlatteningL (fderiv ℝ S.γ (S.Φ (S.e x)).snd)).toContinuousLinearMap
        (S.Le (g0 (S.Le.symm (S.Φ (S.e x)))) +
          normalLinearReflection E
            (S.Le (g0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))))))) := by
  intro g0
  have hV_pre : (S.V : Set (EuclideanSpace ℝ ι)) =
      S.e ⁻¹' (normalEpigraph ⟨S.γ, S.hc.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))) := by
    ext x; simp [LocalChart.V, mem_chartEpigraph, mem_normalEpigraph]
  let vTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL S.Le.symm.toAffineIsometryEquiv (U := ⊤) (V := ⊤) rfl
      (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v : W1p volume ⊤ 2)
  let vRefl : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    W1p.compAffineIsometryEquivL (normalReflection E 0) (U := ⊤) (V := ⊤) rfl vTop
  let vH : W1p volume (normalHalfSpace (E := E) 0) 2 :=
    W1p.restrictL (le_top : normalHalfSpace 0 ≤ ⊤) (vTop + vRefl)
  have htopVol' :
      volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hg0_ae : W1p.gradient (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v : W1p volume ⊤ 2) =ᵐ[volume]
      g0 := by
    rw [W1p0.gradient_extendByZeroL]; simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ S.B.isOpen.measurableSet.nullMeasurableSet (subset_univ _)
        (W1p.gradient (v : W1p volume S.B 2))
  have hgTop_ae : W1p.gradient vTop =ᵐ[volume] fun w ↦ S.Le (g0 (S.Le.symm w)) := by
    have h1 := (W1p.gradient_compAffineIsometryEquivL_ae S.Le.symm.toAffineIsometryEquiv
      (U := ⊤) (V := ⊤) rfl (W1p0.extendByZeroL (le_top : S.B ≤ ⊤) v :
        W1p volume ⊤ 2)).filter_mono (by rw [htopVol'])
    have hqmp := S.Le.symm.toAffineIsometryEquiv.measurePreserving.quasiMeasurePreserving
    filter_upwards [h1, hqmp.ae_eq_comp hg0_ae] with w hw1 hw2
    change W1p.gradient vTop w = _ at hw1; rw [hw1]
    have hsym : S.Le.symm.toAffineIsometryEquiv.linearIsometryEquiv.symm = S.Le := by ext x; simp
    rw [hsym]; exact congrArg S.Le hw2
  have hgRefl_ae : W1p.gradient vRefl =ᵐ[volume]
      fun w ↦ normalLinearReflection E (S.Le (g0 (S.Le.symm (normalReflection E 0 w)))) := by
    have hlin : (normalReflection E 0).linearIsometryEquiv.symm = normalLinearReflection E := by
      have h1' : (normalReflection E 0).linearIsometryEquiv = normalLinearReflection E := by
        ext y
        have hv := (normalReflection E 0).map_vsub y 0
        have hz : normalReflection E 0 (0 : WithLp 2 (ℝ × E)) = 0 := by
          apply (WithLp.ext_iff 2).mpr; simp [normalReflection_apply]
        rw [hz, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero] at hv
        rw [hv, normalReflection_apply, normalLinearReflection_apply]; simp
      ext x; apply (normalLinearReflection E).injective
      rw [← h1', LinearIsometryEquiv.apply_symm_apply, h1',
        normalLinearReflection_normalLinearReflection]
    have h1 := (W1p.gradient_compAffineIsometryEquivL_ae (normalReflection E 0)
      (U := ⊤) (V := ⊤) rfl vTop).filter_mono (by rw [htopVol'])
    filter_upwards [h1, (measurePreserving_normalReflection 0).quasiMeasurePreserving.ae_eq_comp
      hgTop_ae] with w hw1 hw2
    change W1p.gradient vRefl w = _ at hw1; rw [hw1, hlin]
    exact congrArg (normalLinearReflection E) hw2
  have hgH_ae : W1p.gradient vH =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set _)]
      fun w ↦ S.Le (g0 (S.Le.symm w)) +
        normalLinearReflection E (S.Le (g0 (S.Le.symm (normalReflection E 0 w)))) := by
    have hadd : (W1p.gradient (vTop + vRefl) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[volume]
        W1p.gradient vTop + W1p.gradient vRefl := by
      rw [W1p.gradient_add]
      exact (Lp.coeFn_add (W1p.gradient vTop) (W1p.gradient vRefl)).filter_mono (by rw [htopVol'])
    filter_upwards [W1p.gradient_restrictL_ae (le_top : normalHalfSpace 0 ≤ ⊤) (vTop + vRefl),
      ae_restrict_of_ae hadd, ae_restrict_of_ae hgTop_ae, ae_restrict_of_ae hgRefl_ae]
      with w h1' ha ht hr
    rw [h1', ha, Pi.add_apply, ht, hr]
  have hdiff_x : ∀ᵐ x : EuclideanSpace ℝ ι ∂volume, DifferentiableAt ℝ S.γ (S.e x).snd :=
    S.e.measurePreserving.quasiMeasurePreserving.ae
      ((WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd.ae S.hc.lipschitzWith.ae_differentiableAt))
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae S.e hV_pre
      ((W1p.normalEpigraphEquivL (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
        S.hc.lipschitzWith).symm vH),
    S.mp_e_fwd_res.quasiMeasurePreserving.ae_eq_comp
      (W1p.gradient_normalEpigraphEquivL_symm_ae (φ := ⟨S.γ, S.hc.lipschitzWith.continuous⟩)
        S.hc.lipschitzWith vH),
    (S.mp_Φ_res.comp S.mp_e_fwd_res).quasiMeasurePreserving.ae_eq_comp hgH_ae,
    ae_restrict_of_ae hdiff_x] with x hx1 hx2 hx3 hdx
  simp only [Function.comp_apply] at hx2 hx3
  change W1p.gradient (S.testV v) x = _ at hx1 ⊢; rw [hx1, hx2]
  change S.Le.symm (ContinuousLinearMap.adjoint
    (fderiv ℝ (graphFlattening S.γ S.hc.lipschitzWith.continuous) (S.e x))
    (W1p.gradient vH (S.Φ (S.e x)))) = _
  rw [hx3, fderiv_graphFlattening S.hc.lipschitzWith.continuous hdx]
  simp only [LocalChart.Φ, graphFlattening_apply, WithLp.toLp_snd]

omit [Nonempty ι] in
private theorem testPullback_value_ae (S : LocalChart Ω E x₀) (v : W1p0 volume S.B 2) :
    let v0 : EuclideanSpace ℝ ι → ℝ := (S.B : Set _).indicator (W1p.value (v : W1p volume S.B 2))
    W1p.value (S.testPullback v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))]
      (S.U : Set (EuclideanSpace ℝ ι)).indicator (fun x ↦
        v0 (S.Le.symm (S.Φ (S.e x))) + v0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))) := by
  intro v0
  have hUV : volume.restrict (S.U : Set (EuclideanSpace ℝ ι)) ≤
      volume.restrict (S.V : Set (EuclideanSpace ℝ ι)) :=
    Measure.restrict_mono (inf_le_right : S.U ≤ S.V) le_rfl
  have h4v := (W1p.value_restrictL_ae (inf_le_right : S.U ≤ S.V) (S.testV v)).trans
    ((S.testV_value_ae v).filter_mono (ae_mono hUV))
  have h3 := W1p.value_localizeL_ae (inf_le_left : S.U ≤ Ω) S.hχ S.hM0 (fun x _ ↦ S.hχM x)
    (fun x _ ↦ S.hgradχM x) (fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph S.hc S.hχts hx⟩)
    (W1p.restrictL (inf_le_right : S.U ≤ S.V) (S.testV v))
  filter_upwards [h3, ae_restrict_of_ae
    ((ae_eq_restrict_iff_indicator_ae_eq S.U.isOpen.measurableSet).mp h4v)] with x hx3 hx4
  change W1p.value (S.testPullback v) x = _ at hx3 ⊢; rw [hx3]
  by_cases hxU : x ∈ (S.U : Set (EuclideanSpace ℝ ι))
  · have hxU' : x ∈ ((Ω ⊓ S.V : Opens _) : Set _) := hxU
    rw [Set.indicator_of_mem hxU', Set.indicator_of_mem hxU]
    rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU] at hx4
    rw [hx4, smul_eq_mul]
    by_cases hxK : x ∈ S.e.symm '' (S.Φ.symm '' closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ))
    · rw [S.hχone x hxK, one_mul]
    · obtain ⟨h1, h2⟩ := S.notB_of_notK x hxK
      simp only [v0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, mul_zero]
  · have hxU' : x ∉ ((Ω ⊓ S.V : Opens _) : Set _) := hxU
    rw [Set.indicator_of_notMem hxU', Set.indicator_of_notMem hxU]

omit [Nonempty ι] in
private theorem testPullback_gradient_ae (S : LocalChart Ω E x₀) (v : W1p0 volume S.B 2) :
    let g0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      (S.B : Set _).indicator (W1p.gradient (v : W1p volume S.B 2))
    W1p.gradient (S.testPullback v) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))]
      (S.U : Set (EuclideanSpace ℝ ι)).indicator (fun x ↦
        S.Le.symm (ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ S.γ (S.Φ (S.e x)).snd)).toContinuousLinearMap
          (S.Le (g0 (S.Le.symm (S.Φ (S.e x)))) +
            normalLinearReflection E
              (S.Le (g0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))))))) := by
  intro g0
  have hUV : volume.restrict (S.U : Set (EuclideanSpace ℝ ι)) ≤
      volume.restrict (S.V : Set (EuclideanSpace ℝ ι)) :=
    Measure.restrict_mono (inf_le_right : S.U ≤ S.V) le_rfl
  have h4v := (W1p.value_restrictL_ae (inf_le_right : S.U ≤ S.V) (S.testV v)).trans
    ((S.testV_value_ae v).filter_mono (ae_mono hUV))
  have h4g := (W1p.gradient_restrictL_ae (inf_le_right : S.U ≤ S.V) (S.testV v)).trans
    ((S.testV_gradient_ae v).filter_mono (ae_mono hUV))
  have h3 := W1p.gradient_localizeL_ae (inf_le_left : S.U ≤ Ω) S.hχ S.hM0 (fun x _ ↦ S.hχM x)
    (fun x _ ↦ S.hgradχM x) (fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph S.hc S.hχts hx⟩)
    (W1p.restrictL (inf_le_right : S.U ≤ S.V) (S.testV v))
  filter_upwards [h3,
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq S.U.isOpen.measurableSet).mp h4v),
    ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq S.U.isOpen.measurableSet).mp h4g)]
    with x hx3 hxv hxg
  change W1p.gradient (S.testPullback v) x = _ at hx3 ⊢; rw [hx3]
  by_cases hxU : x ∈ (S.U : Set (EuclideanSpace ℝ ι))
  · have hxU' : x ∈ ((Ω ⊓ S.V : Opens _) : Set _) := hxU
    rw [Set.indicator_of_mem hxU', Set.indicator_of_mem hxU]
    rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU] at hxv hxg
    rw [hxv, hxg]
    by_cases hxK : x ∈ S.e.symm '' (S.Φ.symm '' closedBall (0 : WithLp 2 (ℝ × E)) (2 * S.ρ))
    · rw [S.hχone x hxK, S.hχgrad0 x hxK, one_smul, smul_zero, add_zero]
    · obtain ⟨h1, h2⟩ := S.notB_of_notK x hxK
      simp only [g0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, map_zero,
        add_zero, zero_smul, smul_zero]
  · have hxU' : x ∉ ((Ω ⊓ S.V : Opens _) : Set _) := hxU
    rw [Set.indicator_of_notMem hxU', Set.indicator_of_notMem hxU]

omit [Nonempty ι] in
/-- Change of variables for the even-reflected integral over `S.B` into `Ω`. -/
private theorem integral_B_eq_integral_Ω {Ω : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
    (S : LocalChart Ω E x₀) (G Fp Fm : EuclideanSpace ℝ ι → ℝ)
    (hG : Integrable G (volume.restrict (S.B : Set _)))
    (hEp : G =ᵐ[volume.restrict S.Bp] Fp ∘ S.Ψp)
    (hEm : G =ᵐ[volume.restrict S.Bm] Fm ∘ S.Ψm)
    (H : EuclideanSpace ℝ ι → ℝ)
    (hH : (S.Ψp '' S.Bp).indicator (fun x ↦ Fp x + Fm x) =ᵐ[volume.restrict (Ω : Set _)] H) :
    Integrable H (volume.restrict (Ω : Set _)) ∧
    ∫ z in (S.B : Set _), G z = ∫ x in (Ω : Set _), H x := by
  have hmpLe := S.Le.toAffineIsometryEquiv.measurePreserving
  have hmpΨp : MeasurePreserving S.Ψp :=
    S.e.symm.measurePreserving.comp ((measurePreserving_graphFlattening_symm S.γ _).comp hmpLe)
  have hmpΨm : MeasurePreserving S.Ψm :=
    S.e.symm.measurePreserving.comp ((measurePreserving_graphFlattening_symm S.γ _).comp
      ((measurePreserving_normalReflection 0).comp hmpLe))
  have hΨp_emb : MeasurableEmbedding S.Ψp :=
    S.e.symm.toHomeomorph.measurableEmbedding.comp
      (S.Φ.symm.measurableEmbedding.comp S.Le.toHomeomorph.measurableEmbedding)
  have hΨm_emb : MeasurableEmbedding S.Ψm :=
    S.e.symm.toHomeomorph.measurableEmbedding.comp (S.Φ.symm.measurableEmbedding.comp
      ((normalReflection E 0).toHomeomorph.measurableEmbedding.comp
        S.Le.toHomeomorph.measurableEmbedding))
  have hdisj : Disjoint S.Bp S.Bm := Set.disjoint_left.mpr fun z h1 h2 ↦
    lt_asymm (show 0 < (S.Le z).fst from h1.2) (show (S.Le z).fst < 0 from h2.2)
  have hae_union : (S.B : Set _) =ᵐ[volume] (S.Bp ∪ S.Bm : Set _) := by
    filter_upwards [compl_mem_ae_iff.2 (hmpLe.quasiMeasurePreserving.preimage_null
      (Measure.addHaar_setOf_fst_eq (E := E) volume 0))] with z hne0
    exact ⟨fun hzB ↦ (lt_or_gt_of_ne hne0).elim (fun h ↦ Or.inr ⟨hzB, h⟩)
      (fun h ↦ Or.inl ⟨hzB, h⟩), fun h ↦ h.elim And.left And.left⟩
  have himg_eq : S.Ψp '' S.Bp = S.Ψm '' S.Bm := by
    have hnorm : ∀ z : EuclideanSpace ℝ ι, ‖S.Le.symm (normalReflection E 0 (S.Le z))‖ = ‖z‖ :=
      fun z ↦ by rw [S.Le.symm.norm_map, norm_normalReflection_zero, S.Le.norm_map]
    ext x; constructor
    · rintro ⟨z, ⟨hzB, hzpos⟩, rfl⟩
      refine ⟨S.Le.symm (normalReflection E 0 (S.Le z)),
        ⟨by change _ ∈ ball 0 (2 * S.ρ); rw [mem_ball_zero_iff, hnorm]
            exact mem_ball_zero_iff.mp hzB,
         by change (S.Le _).fst < 0; simpa [normalReflection_apply] using hzpos⟩, ?_⟩
      change S.e.symm (S.Φ.symm (normalReflection E 0 (S.Le (S.Le.symm
        (normalReflection E 0 (S.Le z)))))) = S.e.symm (S.Φ.symm (S.Le z))
      rw [S.Le.apply_symm_apply, normalReflection_normalReflection]
    · rintro ⟨z, ⟨hzB, hzneg⟩, rfl⟩
      refine ⟨S.Le.symm (normalReflection E 0 (S.Le z)),
        ⟨by change _ ∈ ball 0 (2 * S.ρ); rw [mem_ball_zero_iff, hnorm]
            exact mem_ball_zero_iff.mp hzB,
         by change 0 < (S.Le _).fst; simpa [normalReflection_apply] using hzneg⟩, ?_⟩
      change S.e.symm (S.Φ.symm (S.Le (S.Le.symm (normalReflection E 0 (S.Le z))))) =
        S.e.symm (S.Φ.symm (normalReflection E 0 (S.Le z)))
      rw [S.Le.apply_symm_apply]
  have himg_sub_Ω : S.Ψp '' S.Bp ⊆ (Ω : Set _) := fun _ ⟨z, ⟨hzB, hzpos⟩, hzx⟩ ↦
    hzx ▸ (S.mem_chart_of_pos (S.B_in_pos hzB).1 hzpos).2.1
  have himg_meas : MeasurableSet (S.Ψp '' S.Bp) :=
    hΨp_emb.measurableSet_image.mpr S.measurableSet_Bp
  have hint_p : Integrable Fp (volume.restrict (S.Ψp '' S.Bp)) := by
    refine (hmpΨp.integrableOn_comp_preimage hΨp_emb).mp ?_
    exact ((hG.mono_measure (Measure.restrict_mono S.Bp_subset_B le_rfl)).congr
      hEp).mono_measure (by rw [hΨp_emb.injective.preimage_image])
  have hint_m : Integrable Fm (volume.restrict (S.Ψp '' S.Bp)) := by
    rw [himg_eq]
    refine (hmpΨm.integrableOn_comp_preimage hΨm_emb).mp ?_
    exact ((hG.mono_measure (Measure.restrict_mono S.Bm_subset_B le_rfl)).congr
      hEm).mono_measure (by rw [hΨm_emb.injective.preimage_image])
  have hint_ind : Integrable ((S.Ψp '' S.Bp).indicator (fun x ↦ Fp x + Fm x))
      (volume.restrict (Ω : Set _)) := by
    rw [integrable_indicator_iff himg_meas, IntegrableOn, Measure.restrict_restrict himg_meas,
      inter_eq_left.mpr himg_sub_Ω]
    exact hint_p.add hint_m
  refine ⟨hint_ind.congr hH, ?_⟩
  rw [Measure.restrict_congr_set hae_union,
    setIntegral_union hdisj S.measurableSet_Bm
      (hG.mono_measure (Measure.restrict_mono S.Bp_subset_B le_rfl))
      (hG.mono_measure (Measure.restrict_mono S.Bm_subset_B le_rfl)),
    (integral_congr_ae hEp).trans (hmpΨp.setIntegral_image_emb hΨp_emb Fp S.Bp).symm,
    (integral_congr_ae hEm).trans (hmpΨm.setIntegral_image_emb hΨm_emb Fm S.Bm).symm,
    ← himg_eq, ← integral_add hint_p hint_m, ← integral_indicator himg_meas,
    ← integral_congr_ae hH, setIntegral_indicator himg_meas, inter_eq_right.mpr himg_sub_Ω,
    integral_indicator himg_meas]

omit [Nonempty ι] in
private theorem vanish_out_of_not_mem_img
    (S : LocalChart Ω E x₀) (x : EuclideanSpace ℝ ι) (hxU : x ∈ (S.U : Set _))
    (hnot : x ∉ S.Ψp '' S.Bp) :
    S.Le.symm (S.Φ (S.e x)) ∉ (S.B : Set _) ∧
    S.Le.symm (normalReflection E 0 (S.Φ (S.e x))) ∉ (S.B : Set _) := by
  have hpos : 0 < (S.Φ (S.e x)).fst := by
    simpa [LocalChart.Φ, sub_pos] using mem_chartEpigraph.mp hxU.2
  refine ⟨fun hB1 ↦ hnot ⟨S.Le.symm (S.Φ (S.e x)), ⟨hB1, by simpa using hpos⟩,
      by simp [LocalChart.Ψp]⟩,
    fun hB2 ↦ hnot ⟨S.Le.symm (S.Φ (S.e x)), ⟨?_, by simpa using hpos⟩,
      by simp [LocalChart.Ψp]⟩⟩
  change _ ∈ ball 0 (2 * S.ρ); rw [mem_ball_zero_iff, S.Le.symm.norm_map]
  have hlt := mem_ball_zero_iff.mp hB2
  rwa [S.Le.symm.norm_map, norm_normalReflection_zero] at hlt

omit [Nonempty ι] in
private theorem energyFormH1_extW_eq [DecidableEq ι]
    (S : LocalChart Ω E x₀) (u : W1p volume Ω 2) (v : W1p0 volume S.B 2) :
    energyFormH1 (reflectedShearMatrix S.Le S.γ) 0 0 (S.extW u) (v : W1p volume S.B 2) =
      ∫ x in (Ω : Set _), ⟪W1p.gradient u x, W1p.gradient (S.testPullback v) x⟫_ℝ := by
  have hex_grad := S.grad_extW_ae u
  have hgΩ_ae := S.testPullback_gradient_ae v
  let g0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    (S.B : Set _).indicator (W1p.gradient (v : W1p volume S.B 2))
  have himg_sub_U : S.Ψp '' S.Bp ⊆ (S.U : Set _) := fun _ ⟨z, ⟨hzB, hzpos⟩, hzx⟩ ↦
    hzx ▸ (S.mem_chart_of_pos (S.B_in_pos hzB).1 hzpos).2
  have hE_int : Integrable (fun z ↦
        matrixBilinearForm (reflectedShearMatrix S.Le S.γ z)
          (W1p.gradient (v : W1p volume S.B 2) z) (W1p.gradient (S.extW u) z))
      (volume.restrict (S.B : Set _)) := by
    have hell := uniformlyEllipticOn_reflectedShearMatrix S.Le S.hc.lipschitzWith (S.B : Set _)
    simpa [energyIntegrand_apply, jetField_apply] using
      hell.integrable_energyIntegrand_jetField (b := 0) (c := 0) (beta := 0) (gamma := 0)
        (aestronglyMeasurable_reflectedShearMatrix S.Le S.γ _) aestronglyMeasurable_const
        aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (S.extW u)
        (v : W1p volume S.B 2)
  have hBp_le : volume.restrict S.Bp ≤ volume.restrict (S.B : Set _) :=
    Measure.restrict_mono (inter_subset_left : S.Bp ⊆ _) le_rfl
  have hBm_le : volume.restrict S.Bm ≤ volume.restrict (S.B : Set _) :=
    Measure.restrict_mono (inter_subset_left : S.Bm ⊆ _) le_rfl
  have hEp : (fun z ↦ matrixBilinearForm (reflectedShearMatrix S.Le S.γ z)
        (W1p.gradient (v : W1p volume S.B 2) z) (W1p.gradient (S.extW u) z))
      =ᵐ[volume.restrict S.Bp]
      (fun x ↦ ⟪W1p.gradient u x,
        S.Le.symm (ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ S.γ (S.Φ (S.e x)).snd)).toContinuousLinearMap
          (S.Le (g0 (S.Le.symm (S.Φ (S.e x))))))⟫_ℝ) ∘ S.Ψp := by
    filter_upwards [hex_grad.filter_mono (ae_mono hBp_le),
      ae_restrict_mem S.measurableSet_Bp] with z hzg ⟨hzB, hzpos⟩
    have hpos : 0 < (S.Le z).fst := hzpos
    rw [reflectedShearMatrix_bilinear, hzg]
    simp only [Function.comp_apply, hpos, ↓reduceIte, reflectedShearCLM,
      ContinuousLinearMap.comp_apply, LocalChart.Ψp, S.e.apply_symm_apply, S.Φ.apply_symm_apply,
      S.Le.symm_apply_apply, g0, Set.indicator_of_mem hzB]
    rfl
  have hEm : (fun z ↦ matrixBilinearForm (reflectedShearMatrix S.Le S.γ z)
        (W1p.gradient (v : W1p volume S.B 2) z) (W1p.gradient (S.extW u) z))
      =ᵐ[volume.restrict S.Bm]
      (fun x ↦ ⟪W1p.gradient u x,
        S.Le.symm (ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ S.γ (S.Φ (S.e x)).snd)).toContinuousLinearMap
          (normalLinearReflection E
            (S.Le (g0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))))))⟫_ℝ) ∘ S.Ψm := by
    filter_upwards [hex_grad.filter_mono (ae_mono hBm_le),
      ae_restrict_mem S.measurableSet_Bm] with z hzg ⟨hzB, hzneg⟩
    have hnotpos : ¬ (0 < (S.Le z).fst) := not_lt.mpr (show (S.Le z).fst < 0 from hzneg).le
    have hρsnd : (normalReflection E 0 (S.Le z)).snd = (S.Le z).snd := by
      simp [normalReflection_apply]
    rw [reflectedShearMatrix_bilinear, hzg]
    simp only [Function.comp_apply, hnotpos, ↓reduceIte, reflectedShearCLM,
      ContinuousLinearMap.comp_apply, LocalChart.Ψm, S.e.apply_symm_apply, S.Φ.apply_symm_apply,
      normalReflection_normalReflection, S.Le.symm_apply_apply, g0, Set.indicator_of_mem hzB,
      hρsnd]
    rfl
  have hE_ae : (S.Ψp '' S.Bp).indicator (fun x ↦
        ⟪W1p.gradient u x, S.Le.symm (ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ S.γ (S.Φ (S.e x)).snd)).toContinuousLinearMap
          (S.Le (g0 (S.Le.symm (S.Φ (S.e x))))))⟫_ℝ +
        ⟪W1p.gradient u x, S.Le.symm (ContinuousLinearMap.adjoint
          (graphFlatteningL (fderiv ℝ S.γ (S.Φ (S.e x)).snd)).toContinuousLinearMap
          (normalLinearReflection E
            (S.Le (g0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))))))⟫_ℝ)
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ⟪W1p.gradient u x, W1p.gradient (S.testPullback v) x⟫_ℝ := by
    filter_upwards [hgΩ_ae] with x hxg
    rw [hxg]
    by_cases hximg : x ∈ S.Ψp '' S.Bp
    · rw [Set.indicator_of_mem hximg, Set.indicator_of_mem (himg_sub_U hximg),
        map_add, map_add, inner_add_right]
    · rw [Set.indicator_of_notMem hximg]
      by_cases hxU : x ∈ (S.U : Set _)
      · obtain ⟨h1, h2⟩ := S.vanish_out_of_not_mem_img x hxU hximg
        simp only [Set.indicator_of_mem hxU, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2, map_zero, add_zero, inner_zero_right]
      · simp only [Set.indicator_of_notMem hxU, inner_zero_right]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  exact (S.integral_B_eq_integral_Ω _ _ _ hE_int hEp hEm _ hE_ae).2

private theorem integrable_mul_w1p0_of_memLp
    (S : LocalChart Ω E x₀) {q : ℝ≥0} (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : MemLp g q (volume.restrict (S.B : Set _)))
    (v : W1p0 volume S.B 2) :
    Integrable (fun z ↦ g z * W1p.value (v : W1p volume S.B 2) z)
      (volume.restrict (S.B : Set _)) := by
  have hBfin : volume (S.B : Set (EuclideanSpace ℝ ι)) ≠ ∞ :=
    (isBounded_ball (x := (0 : EuclideanSpace ℝ ι)) (r := 2 * S.ρ)).measure_lt_top.ne
  let q' : ℝ≥0∞ := (1 - ((q : ℝ≥0∞)⁻¹))⁻¹
  have hqgt : (1 : ℝ≥0∞) < q := by exact_mod_cast hq1
  have : (q : ℝ≥0∞).HolderConjugate q' := ⟨by
    rw [show q'⁻¹ = 1 - (q : ℝ≥0∞)⁻¹ from inv_inv _,
      add_tsub_cancel_of_le (ENNReal.inv_lt_one.mpr hqgt).le, inv_one]⟩
  have hq'_ne_top : q' ≠ ∞ := by
    simp only [q', ne_eq, ENNReal.inv_eq_top]
    exact (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hqgt)).ne'
  have hv_q' : MemLp (W1p.value (v : W1p volume S.B 2)) q' (volume.restrict (S.B : Set _)) := by
    by_cases h2q' : (2 : ℝ≥0∞) ≤ q'
    · let q'nn : ℝ≥0 := q'.toNNReal
      have hq'coe : (q'nn : ℝ≥0∞) = q' := ENNReal.coe_toNNReal hq'_ne_top
      have hq'real : (q'nn : ℝ) = q'.toReal := rfl
      have hgap : (2 : ℝ)⁻¹ - (q'nn : ℝ)⁻¹ < (finrank ℝ (EuclideanSpace ℝ ι) : ℝ)⁻¹ := by
        rw [finrank_euclideanSpace, hq'real]
        have hq'_toReal : q'.toReal⁻¹ = 1 - (q : ℝ)⁻¹ := by
          rw [← ENNReal.toReal_inv, show q'⁻¹ = 1 - (q : ℝ≥0∞)⁻¹ from inv_inv _,
            ENNReal.toReal_sub_of_le (ENNReal.inv_lt_one.mpr hqgt).le ENNReal.one_ne_top]
          simp [ENNReal.toReal_inv]
        rw [hq'_toReal]
        have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq1
        have hd0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
        have hinv : (q : ℝ)⁻¹ < 2 / (Fintype.card ι : ℝ) := by
          rw [inv_lt_comm₀ hq0 (by positivity), inv_div]; linarith
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := ι))) with hd1 | hd2
        · rw [← hd1]; simp only [Nat.cast_one, inv_one]
          have : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq1); linarith
        · have hd2' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd2
          have hle : (Fintype.card ι : ℝ)⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ hd0 two_pos).mpr hd2'
          have : 2 / (Fintype.card ι : ℝ) =
              (Fintype.card ι : ℝ)⁻¹ + (Fintype.card ι : ℝ)⁻¹ := by ring
          linarith
      have he := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
        (mu := volume) (Omega := S.B) (p := 2) (q := q'nn) ENNReal.ofNat_ne_top hBfin
        (hq'coe.symm ▸ h2q') (δ := 2⁻¹ - (q'nn : ℝ)⁻¹) (by rw [ENNReal.toReal_ofNat]) hgap v.2
      rw [← hq'coe, memLp_iff]
      refine he.trans_lt (ENNReal.mul_lt_top ?_ eNorm_lt_top)
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by
        have hq'_ge2 : (2 : ℝ) ≤ (q'nn : ℝ) := by
          rw [hq'real]; simpa using ENNReal.toReal_mono hq'_ne_top h2q'
        have : (q'nn : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ (by positivity) two_pos).mpr hq'_ge2
        linarith) hBfin)
    · have : IsFiniteMeasure (volume.restrict (S.B : Set (EuclideanSpace ℝ ι))) :=
        isFiniteMeasure_restrict.mpr hBfin
      exact (Lp.memLp (W1p.value (v : W1p volume S.B 2))).mono_exponent (not_le.mp h2q').le
  exact hg.integrable_mul hv_q'

private theorem forcing_extW_eq
    (S : LocalChart Ω E x₀) (u : W1p volume Ω 2) (f : EuclideanSpace ℝ ι → ℝ)
    (lam : ℝ) (q : ℝ≥0) (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q)
    (v : W1p0 volume S.B 2)
    (hf_mem_all : MemLp (fun z ↦
      f (S.e.symm (S.Φ.symm (if 0 < (S.Le z).fst then S.Le z else normalReflection E 0 (S.Le z))))
        - lam * W1p.value (S.extW u) z) q (volume.restrict (S.B : Set _))) :
    Integrable (fun x ↦ (f x - lam * W1p.value u x) * W1p.value (S.testPullback v) x)
      (volume.restrict (Ω : Set _)) ∧
    ∫ z in (S.B : Set _),
      (f (S.e.symm (S.Φ.symm (if 0 < (S.Le z).fst then S.Le z else normalReflection E 0 (S.Le z))))
        - lam * W1p.value (S.extW u) z) * W1p.value (v : W1p volume S.B 2) z =
      ∫ x in (Ω : Set _), (f x - lam * W1p.value u x) * W1p.value (S.testPullback v) x := by
  let f_tilde : EuclideanSpace ℝ ι → ℝ := fun z ↦
    f (S.e.symm (S.Φ.symm (if 0 < (S.Le z).fst then S.Le z else normalReflection E 0 (S.Le z)))) -
      lam * W1p.value (S.extW u) z
  let v0 : EuclideanSpace ℝ ι → ℝ := (S.B : Set _).indicator (W1p.value (v : W1p volume S.B 2))
  have himg_sub_U : S.Ψp '' S.Bp ⊆ (S.U : Set _) := fun _ ⟨z, ⟨hzB, hzpos⟩, hzx⟩ ↦
    hzx ▸ (S.mem_chart_of_pos (S.B_in_pos hzB).1 hzpos).2
  have hF_int := S.integrable_mul_w1p0_of_memLp hq1 hdq hf_mem_all v
  have hFp : (fun z ↦ f_tilde z * W1p.value (v : W1p volume S.B 2) z) =ᵐ[volume.restrict S.Bp]
      (fun x ↦ (f x - lam * W1p.value u x) * v0 (S.Le.symm (S.Φ (S.e x)))) ∘ S.Ψp := by
    filter_upwards [(S.value_extW_ae u).filter_mono
        (ae_mono (Measure.restrict_mono S.Bp_subset_B le_rfl)),
      ae_restrict_mem S.measurableSet_Bp] with z hzv ⟨hzB, hzpos⟩
    have hpos : 0 < (S.Le z).fst := hzpos
    simp only [Function.comp_apply, f_tilde, hzv, hpos, ↓reduceIte, LocalChart.Ψp,
      S.e.apply_symm_apply, S.Φ.apply_symm_apply, S.Le.symm_apply_apply, v0,
      Set.indicator_of_mem hzB]
  have hFm : (fun z ↦ f_tilde z * W1p.value (v : W1p volume S.B 2) z) =ᵐ[volume.restrict S.Bm]
      (fun x ↦ (f x - lam * W1p.value u x) *
        v0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x))))) ∘ S.Ψm := by
    filter_upwards [(S.value_extW_ae u).filter_mono
        (ae_mono (Measure.restrict_mono S.Bm_subset_B le_rfl)),
      ae_restrict_mem S.measurableSet_Bm] with z hzv ⟨hzB, hzneg⟩
    have hnotpos : ¬ (0 < (S.Le z).fst) := not_lt.mpr (show (S.Le z).fst < 0 from hzneg).le
    simp only [Function.comp_apply, f_tilde, hzv, hnotpos, ↓reduceIte, LocalChart.Ψm,
      S.e.apply_symm_apply, S.Φ.apply_symm_apply, normalReflection_normalReflection,
      S.Le.symm_apply_apply, v0, Set.indicator_of_mem hzB]
  have hF_ae : (S.Ψp '' S.Bp).indicator (fun x ↦
        (f x - lam * W1p.value u x) * v0 (S.Le.symm (S.Φ (S.e x))) +
        (f x - lam * W1p.value u x) * v0 (S.Le.symm (normalReflection E 0 (S.Φ (S.e x)))))
      =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ (f x - lam * W1p.value u x) * W1p.value (S.testPullback v) x := by
    filter_upwards [S.testPullback_value_ae v] with x hxv
    rw [hxv]
    by_cases hximg : x ∈ S.Ψp '' S.Bp
    · rw [Set.indicator_of_mem hximg, Set.indicator_of_mem (himg_sub_U hximg)]; ring
    · rw [Set.indicator_of_notMem hximg]
      by_cases hxU : x ∈ (S.U : Set _)
      · obtain ⟨h1, h2⟩ := S.vanish_out_of_not_mem_img x hxU hximg
        simp only [Set.indicator_of_mem hxU, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2, add_zero, mul_zero]
      · simp only [Set.indicator_of_notMem hxU, mul_zero]
  exact S.integral_B_eq_integral_Ω _ _ _ hF_int hFp hFm _ hF_ae

/-- Weak PDE verification for `S.extW u` on `S.B`. -/
private theorem weak_pde [DecidableEq ι]
    (S : LocalChart Ω E x₀) (u : W1p volume Ω 2) (f : EuclideanSpace ℝ ι → ℝ)
    (lam : ℝ) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq1 : 1 < q) (hdq : (Fintype.card ι : ℝ) < 2 * q)
    (hf : MemLp f q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (huq : MemLp (W1p.value u) q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (hweak : ∀ v : W1p volume Ω 2,
      neumannForm Ω lam u v = ∫ x in (Ω : Set (EuclideanSpace ℝ ι)), f x * W1p.value v x) :
    let f_tilde : EuclideanSpace ℝ ι → ℝ := fun z ↦
      let w := S.Le z
      let w' := if 0 < w.fst then w else normalReflection E 0 w
      f (S.e.symm (S.Φ.symm w')) - lam * W1p.value (S.extW u) z
    MemLp f_tilde q (volume.restrict (S.B : Set (EuclideanSpace ℝ ι))) ∧
    (eLpNorm f_tilde q (volume.restrict (S.B : Set (EuclideanSpace ℝ ι)))).toReal ≤
      2 * ((eLpNorm f q (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))).toReal +
        |lam| * (eLpNorm (W1p.value u) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))).toReal) ∧
    ∀ v : W1p0 volume S.B 2,
      energyFormH1 (reflectedShearMatrix S.Le S.γ) 0 0 (S.extW u) (v : W1p volume S.B 2) =
        ∫ z in (S.B : Set (EuclideanSpace ℝ ι)),
          f_tilde z * W1p.value (v : W1p volume S.B 2) z := by
  intro f_tilde
  obtain ⟨hf_mem, hf_norm⟩ := S.pull_eLpNorm f hf
  obtain ⟨hu_mem, hu_norm⟩ := S.pull_eLpNorm (W1p.value u) huq
  have hex_val := S.value_extW_ae u
  have hf_mem_all : MemLp f_tilde q (volume.restrict (S.B : Set _)) :=
    hf_mem.sub ((hu_mem.ae_eq hex_val.symm).const_mul lam)
  refine ⟨hf_mem_all, ?_, fun v ↦ ?_⟩
  · have h1 : eLpNorm f_tilde q (volume.restrict (S.B : Set _)) ≤
        2 * eLpNorm f q (volume.restrict (Ω : Set _)) +
        ENNReal.ofReal |lam| * (2 * eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _))) := by
      have hsmul :
          eLpNorm (fun z ↦ lam * W1p.value (S.extW u) z) q (volume.restrict (S.B : Set _)) =
          ENNReal.ofReal |lam| *
            eLpNorm (W1p.value (S.extW u)) q (volume.restrict (S.B : Set _)) := by
        simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs] using
          eLpNorm_const_smul lam (W1p.value (S.extW u)) (q : ℝ≥0∞) (volume.restrict (S.B : Set _))
      calc eLpNorm f_tilde q (volume.restrict (S.B : Set _))
          ≤ eLpNorm (fun z ↦
              let w := S.Le z; let w' := if 0 < w.fst then w else normalReflection E 0 w
              f (S.e.symm (S.Φ.symm w'))) q (volume.restrict (S.B : Set _)) +
            eLpNorm (fun z ↦ lam * W1p.value (S.extW u) z) q (volume.restrict (S.B : Set _)) :=
            eLpNorm_sub_le (Fact.out : (1 : ℝ≥0∞) ≤ q)
        _ ≤ 2 * eLpNorm f q (volume.restrict (Ω : Set _)) +
            ENNReal.ofReal |lam| * (2 * eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _))) := by
            rw [hsmul, eLpNorm_congr_ae hex_val]; gcongr
    have hfin1 : 2 * eLpNorm f q (volume.restrict (Ω : Set _)) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) hf.eLpNorm_lt_top.ne
    have hfin2 : ENNReal.ofReal |lam| * (2 * eLpNorm (W1p.value u) q
        (volume.restrict (Ω : Set _))) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) huq.eLpNorm_lt_top.ne)
    calc (eLpNorm f_tilde q (volume.restrict (S.B : Set _))).toReal
        ≤ (2 * eLpNorm f q (volume.restrict (Ω : Set _)) +
            ENNReal.ofReal |lam| *
              (2 * eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _)))).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
      _ = 2 * ((eLpNorm f q (volume.restrict (Ω : Set _))).toReal +
          |lam| * (eLpNorm (W1p.value u) q (volume.restrict (Ω : Set _))).toReal) := by
          rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (abs_nonneg lam)]
          ring
  · set vΩ : W1p volume Ω 2 := S.testPullback v
    have hE_eq := S.energyFormH1_extW_eq u v
    obtain ⟨hint_sub, hF_eq⟩ := S.forcing_extW_eq u f lam q hq1 hdq v hf_mem_all
    rw [hE_eq, hF_eq]
    have htest := hweak vΩ
    rw [neumannForm_eq_setIntegral] at htest
    have hint_uv : Integrable (fun x ↦ lam * (W1p.value u x * W1p.value vΩ x))
        (volume.restrict (Ω : Set _)) :=
      ((Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value vΩ))).const_mul lam
    have hint_fv : Integrable (fun x ↦ f x * W1p.value vΩ x) (volume.restrict (Ω : Set _)) :=
      (hint_sub.add hint_uv).congr (.of_forall fun x ↦ by dsimp [vΩ]; ring)
    have hint_g : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient vΩ x⟫_ℝ)
        (volume.restrict (Ω : Set _)) :=
      L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient vΩ)
    have hsplit_lhs := integral_add hint_g hint_uv
    have hsplit_rhs : ∫ x in (Ω : Set _), (f x - lam * W1p.value u x) * W1p.value vΩ x =
        (∫ x in (Ω : Set _), f x * W1p.value vΩ x) -
        ∫ x in (Ω : Set _), lam * (W1p.value u x * W1p.value vΩ x) := by
      rw [← integral_sub hint_fv hint_uv]; exact integral_congr_ae (.of_forall fun x ↦ by ring)
    linarith [hsplit_lhs, hsplit_rhs, htest]

end LocalChart

/-- **Boundary flattening and even reflection for the Neumann Laplacian**: at every boundary point
`x₀ ∈ frontier Ω` of a Lipschitz domain `Ω`, there exists a `BoundaryReflectionChart` flattening
the boundary and turning weak Neumann solutions into interior weak solutions on a ball. -/
theorem exists_boundaryReflectionChart [DecidableEq ι]
    {Ω : Opens (EuclideanSpace ℝ ι)}
    (hlip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ ι))) :
    Nonempty (BoundaryReflectionChart Ω E x₀) := by
  obtain ⟨e₀, γ₀, K, h₀, r₀, hch₀, hxC₀⟩ :=
    Set.isLipschitzDomain_iff_exists_mem_normalCylinder.mp hlip x₀ hx₀
  obtain ⟨e, γ, h, r, hch, hex₀⟩ := hch₀.exists_isLipschitzChart_eq_zero hxC₀
  have hγ0 : γ 0 = 0 := by
    have hxC : e x₀ ∈ normalCylinder h r :=
      hex₀ ▸ zero_mem_normalCylinder hch.height_pos hch.radius_pos
    simpa [hex₀] using (hch.fst_apply_eq_of_mem_frontier hx₀ hxC).symm
  have hc : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzChartWith K e γ h r :=
    hch.isLipschitzChartWith hγ0
  set Φ := graphFlattening γ hc.lipschitzWith.continuous
  have h0_mem : Φ.symm 0 ∈ normalCylinder h r := by
    have h0 : Φ.symm 0 = 0 := (WithLp.ext_iff 2).mpr (by simp [Φ, hγ0])
    rw [h0]; exact zero_mem_normalCylinder hch.height_pos hch.radius_pos
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp
    ((isOpen_normalCylinder h r).preimage Φ.symm.continuous) 0 h0_mem
  set ρ := δ / 4
  have hcb_sub : ∀ z ∈ closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ),
      Φ.symm z ∈ normalCylinder h r := fun z hz ↦
    hδsub (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans_lt (by dsimp [ρ]; linarith)))
  set Kset : Set (EuclideanSpace ℝ ι) :=
    e.symm '' (Φ.symm '' closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ))
  have hKcomp : IsCompact Kset :=
    ((isCompact_closedBall (0 : WithLp 2 (ℝ × E)) (2 * ρ)).image Φ.symm.continuous).image
      e.symm.continuous
  obtain ⟨χ, M, hχ, -, hχone_nhds, -, hχts, hM0, hχM, hgradχM⟩ :=
    hKcomp.exists_contDiff_cutoff_with_bounds ((isOpen_normalCylinder h r).preimage e.continuous)
      (fun _ ⟨_, ⟨z, hz, hzy⟩, hyx⟩ ↦ by simpa [mem_preimage, ← hyx, ← hzy] using hcb_sub z hz)
  let S : LocalChart Ω E x₀ :=
    { e, γ, K, h, r, ρ, hc, ex₀ := hex₀, ρ_pos := by positivity, cb_sub := hcb_sub, χ, M, hχ, hM0,
      hχM, hgradχM, hχts, hχone := fun x hx ↦ interior_subset (hχone_nhds hx),
      hχgrad0 := fun x hx ↦ by
        have hev : χ =ᶠ[𝓝 x] Function.const _ (1 : ℝ) :=
          eventually_of_mem (isOpen_interior.mem_nhds (hχone_nhds hx)) fun _ h ↦ interior_subset h
        rw [_root_.gradient, hev.fderiv_eq, fderiv_const]; simp }
  exact ⟨{
    e := S.e, γ := S.γ, K := S.K, h := S.h, r := S.r, ρ := S.ρ, hc := S.hc, ex₀ := S.ex₀,
    ρ_pos := S.ρ_pos, closedBall_subset_cyl := S.cb_sub, B := S.B, B_eq := rfl,
    a := reflectedShearMatrix S.Le S.γ, ellipLower := ((1 + (S.K : ℝ)) ^ 2)⁻¹,
    ellipUpper := (1 + (S.K : ℝ)) ^ 2,
    elliptic := uniformlyEllipticOn_reflectedShearMatrix S.Le S.hc.lipschitzWith _,
    a_meas := aestronglyMeasurable_reflectedShearMatrix S.Le S.γ _,
    extW := S.extW, value_extW_ae := S.value_extW_ae, weak_pde := S.weak_pde }⟩

end LocalChartTheory

end TauCeti.PDE
end
