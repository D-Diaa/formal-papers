/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The Euclidean Ball Divergence Theorem and Spherical Surface Flux

On a finite-dimensional real inner product space `E`, we define the coordinate-independent vector
field divergence `Geometry.Sphere.vecDivergence F x = tr(DF(x))` and establish the Gauss–Green
divergence theorem on Euclidean metric balls `Metric.ball x₀ r` (`0 < r`), its Hausdorff surface
flux representation on `Metric.sphere x₀ r` (including the three-dimensional `μHE[2]`
specialization), and the improper spherical-flux limit as `r → ∞` for divergence-integrable
`C¹` vector fields, under standard Lean axioms.

## Main declarations

* `Geometry.Sphere.vecDivergence`, `Geometry.Sphere.vecDivergence_def`: coordinate-independent
  divergence `LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)`, with algebraic linearity rules,
  translation invariance `Geometry.Sphere.vecDivergence_comp_add_left`, orthonormal-basis trace
  expansion `Geometry.Sphere.vecDivergence_eq_sum_orthonormalBasis`, and scalar-vector Leibniz
  rule `Geometry.Sphere.vecDivergence_smul_field`.
* `Geometry.Sphere.setIntegral_ball_vecDivergence`: for `[Nontrivial E]`, `F ∈ C¹(E, E)`,
  `x₀ : E`, and `0 < r`,
  `∫ y in ball x₀ r, vecDivergence F y =
    r ^ (finrank ℝ E - 1) * ∫ θ : sphere 0 1, ⟪F (x₀ + r • θ), θ⟫ ∂volume.toSphere`.
* `Geometry.Sphere.setIntegral_ball_vecDivergence_eq_surfaceIntegral`,
  `Geometry.Sphere.setIntegral_ball_vecDivergence_eq_surfaceIntegral_three`: Hausdorff surface
  integral form on `Metric.sphere x₀ r` against `μHE[finrank ℝ E - 1]` and its three-dimensional
  specialization against `μHE[2]`.
* `Geometry.Sphere.tendsto_surfaceIntegral_of_integrable_vecDivergence`,
  `Geometry.Sphere.tendsto_surfaceIntegral_of_integrable_vecDivergence_three`: improper-flux
  limit `lim_{r → ∞} ∫_{S(x₀, r)} ⟪F(y), r⁻¹ • (y - x₀)⟫ dμHE = ∫_E div F` when `div F` is
  Lebesgue integrable.
* `Geometry.Sphere.witness_ball_and_surfaceIntegral_id_fin3`,
  `Geometry.Sphere.sharpness_neg_radius_fin3`,
  `Geometry.Sphere.sharpness_nonintegrable_vecDivergence_id_fin3`: explicit identity-field flux
  evaluation `4π r³` on `ℝ³` and sharpness of `0 < r` and global divergence integrability.
-/

public section

noncomputable section

namespace Geometry.Sphere

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Coordinate-independent vector divergence and calculus rules -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate-independent divergence `div F(x) = tr(DF(x))` of a vector field `F : E → E` at
`x : E`. -/
def vecDivergence (F : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E)

/-- Definitional unfolding of `Geometry.Sphere.vecDivergence`. -/
theorem vecDivergence_def (F : E → E) (x : E) :
    vecDivergence F x = LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
  rw [vecDivergence]

/-- The divergence of the zero vector field vanishes everywhere. -/
@[simp, grind =]
theorem vecDivergence_zero (x : E) : vecDivergence (0 : E → E) x = 0 := by
  simp [vecDivergence]

/-- The divergence of any constant vector field vanishes everywhere. -/
theorem vecDivergence_const (c : E) (x : E) : vecDivergence (fun _ : E ↦ c) x = 0 := by
  simp [vecDivergence]

/-- Divergence commutes with negation of vector fields. -/
@[simp, grind =]
theorem vecDivergence_neg (F : E → E) (x : E) :
    vecDivergence (-F) x = -vecDivergence F x := by
  simp [vecDivergence, fderiv_neg]

/-- Function-form negation rule for `vecDivergence`. -/
theorem vecDivergence_fun_neg (F : E → E) (x : E) :
    vecDivergence (fun y ↦ -F y) x = -vecDivergence F x :=
  vecDivergence_neg F x

/-- Divergence commutes with constant real scalar multiplication. -/
theorem vecDivergence_smul (c : ℝ) (F : E → E) (x : E) :
    vecDivergence (c • F) x = c * vecDivergence F x := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [vecDivergence, fderiv_const_smul_field]
    exact LinearMap.map_smul (LinearMap.trace ℝ E) c (fderiv ℝ F x : E →ₗ[ℝ] E)

/-- Function-form constant scalar multiplication rule for `vecDivergence`. -/
theorem vecDivergence_const_smul (c : ℝ) (F : E → E) (x : E) :
    vecDivergence (fun y ↦ c • F y) x = c * vecDivergence F x :=
  vecDivergence_smul c F x

/-- Divergence is additive on vector fields differentiable at `x`. -/
theorem vecDivergence_add {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vecDivergence (F + G) x = vecDivergence F x + vecDivergence G x := by
  rw [vecDivergence, fderiv_add hF hG, ContinuousLinearMap.toLinearMap_add, map_add]
  rfl

/-- Function-form additivity of `vecDivergence` at a point of differentiability. -/
theorem vecDivergence_fun_add {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vecDivergence (fun y ↦ F y + G y) x = vecDivergence F x + vecDivergence G x :=
  vecDivergence_add hF hG

/-- Divergence is subtractive on vector fields differentiable at `x`. -/
theorem vecDivergence_sub {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vecDivergence (F - G) x = vecDivergence F x - vecDivergence G x := by
  rw [vecDivergence, fderiv_sub hF hG, ContinuousLinearMap.toLinearMap_sub, map_sub]
  rfl

/-- Function-form subtraction rule for `vecDivergence` at a point of differentiability. -/
theorem vecDivergence_fun_sub {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vecDivergence (fun y ↦ F y - G y) x = vecDivergence F x - vecDivergence G x :=
  vecDivergence_sub hF hG

/-- Left-translation invariance of `vecDivergence`. -/
theorem vecDivergence_comp_add_left (F : E → E) (x₀ x : E) :
    vecDivergence (fun y ↦ F (x₀ + y)) x = vecDivergence F (x₀ + x) := by
  rw [vecDivergence, fderiv_comp_add_left, vecDivergence]

/-- Right-translation invariance of `vecDivergence`. -/
theorem vecDivergence_comp_add_right (F : E → E) (x₀ x : E) :
    vecDivergence (fun y ↦ F (y + x₀)) x = vecDivergence F (x + x₀) := by
  rw [vecDivergence, fderiv_comp_add_right, vecDivergence]

end NormedSpace

section OrthonormalTrace

/-- The divergence of the identity field on a finite-dimensional real normed space equals
`Module.finrank ℝ E`. -/
@[simp, grind =]
theorem vecDivergence_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module.Finite ℝ E] (x : E) :
    vecDivergence (id : E → E) x = (Module.finrank ℝ E : ℝ) := by
  rw [vecDivergence, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id]

/-- Orthonormal-basis expansion `div F(x) = ∑ i, ⟪DF(x)(b_i), b_i⟫_ℝ` on a real inner product
space with finite orthonormal basis `b`. -/
theorem vecDivergence_eq_sum_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (F : E → E) (x : E) :
    vecDivergence F x = ∑ i, inner ℝ (fderiv ℝ F x (b i)) (b i) := by
  classical
  rw [vecDivergence, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, real_inner_comm]
  simpa [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply] using
    b.repr_apply_apply (fderiv ℝ F x (b i)) i

/-- Scalar-vector Leibniz rule `div(φ • F)(x) = ⟪∇φ(x), F(x)⟫_ℝ + φ(x) * div F(x)` on a
finite-dimensional real inner product space. -/
theorem vecDivergence_smul_field {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} {F : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    vecDivergence (fun y ↦ φ y • F y) x =
      inner ℝ (gradient φ x) (F x) + φ x * vecDivergence F x := by
  let b := stdOrthonormalBasis ℝ E
  rw [vecDivergence_eq_sum_orthonormalBasis b, vecDivergence_eq_sum_orthonormalBasis b,
    fderiv_fun_smul hφ hF]
  simp_rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  simp_rw [real_inner_comm (F x), ← inner_gradient_left]
  have hsum : (∑ i, ⟪gradient φ x, b i⟫ * ⟪F x, b i⟫) =
      ∑ i, ⟪gradient φ x, b i⟫ * ⟪b i, F x⟫ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (F x) (b i)]
  rw [hsum, b.sum_inner_mul_inner (gradient φ x) (F x), real_inner_comm]

private lemma continuous_sum {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    change Continuous (fun x ↦ ∑ i ∈ insert a s, f i x)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-- If `F : E → E` is `C¹` on a finite-dimensional real inner product space, its divergence is
continuous. -/
theorem continuous_vecDivergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F) :
    Continuous (vecDivergence F) := by
  let b := stdOrthonormalBasis ℝ E
  have heq : vecDivergence F = fun x ↦ ∑ i, inner ℝ (fderiv ℝ F x (b i)) (b i) :=
    funext (vecDivergence_eq_sum_orthonormalBasis b F)
  rw [heq]
  exact continuous_sum Finset.univ fun i _ ↦
    (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner continuous_const)

end OrthonormalTrace

/-! ### 2. Compactly supported integration by parts and radial Du Bois-Reymond proof -/

section BallDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_sum_real {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun y ↦ ∑ i ∈ s, f i y) volume :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ha_int.add hs_int

private lemma integral_sum_real {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ y : E, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : E, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hf_sub : ∀ i ∈ s, Integrable (f i) volume :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_int : Integrable (fun y ↦ ∑ i ∈ s, f i y) volume := integrable_sum_real s hf_sub
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hs_int, ih hf_sub]

/-- The integral of the divergence of a `C¹` compactly supported vector field vanishes. -/
private lemma integral_vecDivergence_eq_zero {g : E → E} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ y : E, vecDivergence g y = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hsupp_fderiv : ∀ i, HasCompactSupport (fun y ↦ fderiv ℝ g y (b i)) := fun i ↦
    HasCompactSupport.intro hgc fun y hy ↦ by simp [fderiv_of_notMem_tsupport ℝ hy]
  have hint_vec : ∀ i, Integrable (fun y ↦ fderiv ℝ g y (b i)) volume := fun i ↦
    (hg'.clm_apply continuous_const).integrable_of_hasCompactSupport (hsupp_fderiv i)
  have hint_sc : ∀ i, Integrable (fun y ↦ inner ℝ (fderiv ℝ g y (b i)) (b i)) volume := fun i ↦
    ((hg'.clm_apply continuous_const).inner continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hsupp_fderiv i) fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_left])
  simp_rw [vecDivergence_eq_sum_orthonormalBasis b g]
  rw [integral_sum_real Finset.univ fun i _ ↦ hint_sc i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hcomm : ∫ y : E, inner ℝ (fderiv ℝ g y (b i)) (b i) =
      innerSL ℝ (b i) (∫ y : E, fderiv ℝ g y (b i)) := by
    rw [← (innerSL ℝ (b i)).integral_comp_comm (hint_vec i)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
  rw [hcomm, TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable Set.countable_empty
    hg.continuous hgc (fun y _ ↦ (hg.differentiable one_ne_zero y).hasFDerivAt) (b i), map_zero]

/-- Integration by parts on `E` for a compactly supported `C¹` scalar cutoff `χ` against a `C¹`
vector field `F`. -/
private lemma integral_mul_vecDivergence_eq_neg_integral_inner_gradient {χ : E → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {F : E → E} (hF : ContDiff ℝ 1 F) :
    ∫ y : E, χ y * vecDivergence F y = -∫ y : E, inner ℝ (gradient χ y) (F y) := by
  have hzero := integral_vecDivergence_eq_zero (hχ.smul hF) hχc.smul_right
  have hpt : (fun y ↦ vecDivergence (χ • F) y) =
      fun y ↦ inner ℝ (gradient χ y) (F y) + χ y * vecDivergence F y :=
    funext fun y ↦
      vecDivergence_smul_field (hχ.differentiable one_ne_zero y) (hF.differentiable one_ne_zero y)
  have hint1 : Integrable (fun y ↦ inner ℝ (gradient χ y) (F y)) volume := by
    have heq : (fun y ↦ inner ℝ (gradient χ y) (F y)) = fun y ↦ fderiv ℝ χ y (F y) :=
      funext fun y ↦ inner_gradient_left
    rw [heq]
    refine ((hχ.continuous_fderiv one_ne_zero).clm_apply hF.continuous
      ).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hχc fun y hy ↦ by simp [fderiv_of_notMem_tsupport ℝ hy]
  have hint2 : Integrable (fun y ↦ χ y * vecDivergence F y) volume :=
    (hχ.continuous.mul (continuous_vecDivergence hF)).integrable_of_hasCompactSupport
      hχc.mul_right
  rw [hpt, integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- Antipodal symmetry kills the integral of a linear functional over the unit sphere. -/
private lemma integral_toSphere_inner_const (v : E) :
    ∫ θ : sphere (0 : E) 1, inner ℝ v (θ : E) ∂(volume : Measure E).toSphere = 0 := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  set negS : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map e fun x hx ↦ by simpa using hx
  have hinvol : ∀ θ : sphere (0 : E) 1, negS (negS θ) = θ := fun θ ↦ by
    apply Subtype.ext; change e (e (θ : E)) = (θ : E); simp [e]
  have hmp_vol : (volume : Measure E).map e = volume := e.measurePreserving.map_eq
  have hmap : (volume : Measure E).toSphere.map negS = (volume : Measure E).toSphere := by
    simpa [negS, hmp_vol] using e.map_toSphere (volume : Measure E)
  have hemb : MeasurableEmbedding negS := by
    refine ⟨fun a b hab ↦ ?_, (e.continuous.measurable.subtype_map _), ?_⟩
    · apply Subtype.ext
      exact e.injective (congrArg Subtype.val hab)
    · intro s hs
      have hinv : negS '' s = negS ⁻¹' s := by
        ext u; constructor
        · rintro ⟨w, hw, rfl⟩
          change negS (negS w) ∈ s
          rwa [hinvol w]
        · intro hu
          exact ⟨negS u, hu, hinvol u⟩
      rw [hinv]
      exact (e.continuous.measurable.subtype_map _) hs
  set I := ∫ θ : sphere (0 : E) 1, inner ℝ v (θ : E) ∂(volume : Measure E).toSphere
  have hI : I = -I := by
    calc I = ∫ θ : sphere (0 : E) 1, inner ℝ v (θ : E)
            ∂((volume : Measure E).toSphere.map negS) := by rw [hmap]
      _ = ∫ θ : sphere (0 : E) 1, inner ℝ v ((negS θ : sphere (0 : E) 1) : E)
            ∂(volume : Measure E).toSphere :=
          hemb.integral_map (fun θ : sphere (0 : E) 1 ↦ inner ℝ v (θ : E))
      _ = ∫ θ : sphere (0 : E) 1, -inner ℝ v (θ : E) ∂(volume : Measure E).toSphere := by
            refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
            dsimp only
            have hcoe : (negS θ : E) = -(θ : E) := rfl
            rw [hcoe, inner_neg_right]
      _ = -I := integral_neg _
  linarith

/-- Integration by parts on `ℝ` for `η ∈ C_c^∞((0, R))` against a `C¹` scalar function `u`. -/
private lemma integral_deriv_mul_eq_neg_integral_mul_deriv {R : ℝ} (hR : 0 < R)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ioo 0 R)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ s : ℝ, deriv η s * u s = -∫ s : ℝ, η s * deriv u s := by
  have hη0 : ∀ s, s ∉ Ioo 0 R → η s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hηs h)
  have hη'0 : ∀ s, s ∉ Ioo 0 R → deriv η s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hηs (tsupport_deriv_subset h))
  have h1 : ∫ s : ℝ, deriv η s * u s = ∫ s in (0 : ℝ)..R, deriv η s * u s := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hη'0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have h2 : ∫ s : ℝ, η s * deriv u s = ∫ s in (0 : ℝ)..R, η s * deriv u s := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hη0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have hc1 : Continuous fun s ↦ η s * deriv u s := hη.continuous.mul (hu.continuous_deriv le_rfl)
  have hc2 : Continuous fun s ↦ deriv η s * u s :=
    (hη.continuous_deriv (by simp)).mul hu.continuous
  have hsum : Continuous fun s ↦ deriv η s * u s + η s * deriv u s := hc2.add hc1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ η t * u t)
    (fun s _ ↦ ((hη.differentiable (by simp) s).hasDerivAt).mul
      ((hu.differentiable one_ne_zero s).hasDerivAt))
    (hsum.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_add (hc2.intervalIntegrable 0 R) (hc1.intervalIntegrable 0 R),
    hη0 R (by simp), hη0 0 (by simp), zero_mul, zero_mul, sub_zero] at hftc
  rw [h1, h2, add_comm] at *
  exact eq_neg_of_add_eq_zero_right (by linarith)

/-- Radial variational identity at the origin: for `F ∈ C¹(E, E)` and `φ ∈ C_c^∞((0, R))`,
pairing `φ'` against the weighted spherical flux of `F` equals `-∫ φ * (weighted spherical
integral of div F)`. -/
private lemma integral_deriv_mul_sphericalFlux_zero [Nontrivial E] {F : E → E}
    (hF : ContDiff ℝ 1 F) {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφs : tsupport φ ⊆ Ioo 0 R) :
    ∫ s : ℝ, deriv φ s * (s ^ (Module.finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, inner ℝ (F (s • (θ : E))) (θ : E)
          ∂(volume : Measure E).toSphere) =
      -∫ s : ℝ, φ s * (s ^ (Module.finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, vecDivergence F (s • (θ : E))
          ∂(volume : Measure E).toSphere) := by
  set d := Module.finrank ℝ E
  set ψ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ (d - 1) * deriv φ s with hψ_def
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (contDiff_id.pow (d - 1))).mul (contDiff_infty_iff_deriv.mp hφ).2
  have hψs : tsupport ψ ⊆ Ioo 0 R :=
    tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hφs)
  obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, -, hψρ⟩ :=
    TauCeti.exists_contDiff_eq_pow_mul_deriv d hR hψ hψs
  have hρ_deriv : ∀ s, 0 < s → deriv ρ (s ^ 2) * (2 * s) = deriv φ s := fun s hs ↦ by
    have hpow_d : s ^ d = s ^ (d - 1) * s := by
      rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
    have hψs_eq : (1 / 2 : ℝ) * s ^ (d - 1) * deriv φ s = s ^ (d - 1) * s * deriv ρ (s ^ 2) := by
      simpa [hψ_def, hpow_d] using hψρ s hs
    have hmul : s ^ (d - 1) * (deriv ρ (s ^ 2) * (2 * s) - deriv φ s) = 0 := by
      linear_combination -2 * hψs_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (ne_of_gt hs)))
  have hρφ : ∀ s, 0 < s → ρ (s ^ 2) = φ s := by
    have hdiff : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ ρ (t ^ 2) - φ t) 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun t ↦ ρ (t ^ 2)) (deriv ρ (s ^ 2) * (2 * s)) s := by
        simpa [Function.comp_def, pow_one] using
          ((hρ.differentiable (by simp) (s ^ 2)).hasDerivAt).comp s (hasDerivAt_pow 2 s)
      exact (h1.sub (hφ.differentiable (by simp) s).hasDerivAt).congr_deriv
        (sub_eq_zero.mpr (hρ_deriv s hs))
    intro s hs
    have hval := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (f := fun t ↦ ρ (t ^ 2) - φ t)
      (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hdiff t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioi.uniqueDiffOn t ht)]; ext; simp) hs hR
    have hρR : ρ (R ^ 2) = 0 := hρ0 (R ^ 2) (pow_le_pow_left₀ hR'0.le hR'R.le 2)
    have hφR : φ R = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hφs h).2.ne rfl
    rw [hρR, hφR, sub_zero] at hval; exact sub_eq_zero.mp hval
  set χ : E → ℝ := fun y ↦ ρ (‖y‖ ^ 2)
  have hχ : ContDiff ℝ ∞ χ := hρ.comp (contDiff_norm_sq ℝ)
  have hχ_supp : tsupport χ ⊆ closedBall (0 : E) R' :=
    (closure_mono fun y hy ↦ by
      rw [mem_ball_zero_iff]; by_contra h
      exact hy (hρ0 _ (pow_le_pow_left₀ hR'0.le (not_lt.mp h) 2))).trans
        closure_ball_subset_closedBall
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ_supp
  have hibp := integral_mul_vecDivergence_eq_neg_integral_inner_gradient
    (hχ.of_le (by simp)) hχc hF
  have hχ_grad : ∀ y : E, inner ℝ (gradient χ y) (F y) =
      2 * deriv ρ (‖y‖ ^ 2) * inner ℝ (F y) y := fun y ↦ by
    rw [inner_gradient_left]
    have hnsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ y) y :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hcomp : HasFDerivAt χ (deriv ρ (‖y‖ ^ 2) • ((2 : ℕ) • innerSL ℝ y)) y :=
      ((hρ.differentiable (by simp) (‖y‖ ^ 2)).hasDerivAt).comp_hasFDerivAt y hnsq
    rw [hcomp.fderiv]
    change deriv ρ (‖y‖ ^ 2) * ((2 : ℕ) • innerSL ℝ y (F y)) =
      2 * deriv ρ (‖y‖ ^ 2) * inner ℝ (F y) y
    change deriv ρ (‖y‖ ^ 2) * ((2 : ℕ) • inner ℝ y (F y)) =
      2 * deriv ρ (‖y‖ ^ 2) * inner ℝ (F y) y
    rw [nsmul_eq_mul, Nat.cast_ofNat, real_inner_comm y]
    ring
  have hnorm : ∀ {s : ℝ}, 0 < s → ∀ θ : sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun hs θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
  have hint_div : Integrable (fun y ↦ χ y * vecDivergence F y) volume :=
    (hχ.continuous.mul (continuous_vecDivergence hF)).integrable_of_hasCompactSupport
      hχc.mul_right
  have hint_grad : Integrable (fun y ↦ inner ℝ (gradient χ y) (F y)) volume := by
    have heq : (fun y ↦ inner ℝ (gradient χ y) (F y)) = fun y ↦ fderiv ℝ χ y (F y) :=
      funext fun y ↦ inner_gradient_left
    rw [heq]
    refine (((hχ.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
      hF.continuous).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hχc fun y hy ↦ by simp [fderiv_of_notMem_tsupport ℝ hy]
  have hLpolar : ∫ y : E, χ y * vecDivergence F y =
      ∫ s : ℝ, φ s * (s ^ (d - 1) *
        ∫ θ : sphere (0 : E) 1, vecDivergence F (s • (θ : E))
          ∂(volume : Measure E).toSphere) := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_div,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun s ↦ φ s * (s ^ (d - 1) *
          ∫ θ : sphere (0 : E) 1, vecDivergence F (s • (θ : E))
            ∂(volume : Measure E).toSphere))
        fun s hs ↦ by
          simp_rw [χ, hnorm hs, hρφ s hs, integral_const_mul, smul_eq_mul]
          ring,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hφs h).1]]
  have hRpolar : ∫ y : E, inner ℝ (gradient χ y) (F y) =
      ∫ s : ℝ, deriv φ s * (s ^ (d - 1) *
        ∫ θ : sphere (0 : E) 1, inner ℝ (F (s • (θ : E))) (θ : E)
          ∂(volume : Measure E).toSphere) := by
    rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_grad,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun s ↦ deriv φ s * (s ^ (d - 1) *
          ∫ θ : sphere (0 : E) 1, inner ℝ (F (s • (θ : E))) (θ : E)
            ∂(volume : Measure E).toSphere))
        fun s (hs : 0 < s) ↦ by
          have hslice : (fun θ : sphere (0 : E) 1 ↦
              inner ℝ (gradient χ (s • (θ : E))) (F (s • (θ : E)))) =
              fun θ : sphere (0 : E) 1 ↦
                deriv φ s * inner ℝ (F (s • (θ : E))) (θ : E) := by
            ext θ
            rw [hχ_grad, hnorm hs, real_inner_smul_right,
              show 2 * deriv ρ (s ^ 2) * (s * inner ℝ (F (s • (θ : E))) (θ : E)) =
                (deriv ρ (s ^ 2) * (2 * s)) * inner ℝ (F (s • (θ : E))) (θ : E) by ring,
              hρ_deriv s hs]
          rw [hslice, integral_const_mul, smul_eq_mul]
          ring,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hs (hφs (tsupport_deriv_subset h)).1]]
  rw [hLpolar, hRpolar] at hibp
  linarith

/-- Continuity of the sphere integral `r ↦ ∫ θ : sphere 0 1, g (r • θ) ∂volume.toSphere` across
all real radii `r : ℝ` whenever `g : E → ℝ` is globally continuous. -/
private lemma continuous_integral_toSphere_smul {g : E → ℝ} (hg : Continuous g) :
    Continuous (fun r : ℝ ↦ ∫ θ : sphere (0 : E) 1, g (r • (θ : E))
      ∂(volume : Measure E).toSphere) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  set B : ℝ := |r₀| + 1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn hg.continuousOn
  have hmem : ∀ r ∈ Ioo (r₀ - 1) (r₀ + 1), ∀ θ : sphere (0 : E) 1,
      r • (θ : E) ∈ closedBall (0 : E) B := by
    intro r hr θ
    rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> cases abs_cases r₀ <;> linarith [hr.1, hr.2]
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · exact Filter.Eventually.of_forall fun r ↦
      (hg.comp (continuous_const.smul continuous_subtype_val)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds (by linarith : r₀ - 1 < r₀) (by linarith : r₀ < r₀ + 1)]
      with r hr
    exact ae_of_all _ fun θ ↦ hC _ (hmem r hr θ)
  · exact ae_of_all _ fun θ ↦
      (hg.comp (continuous_id.smul continuous_const)).continuousAt

/-- Ball divergence theorem centered at the origin. -/
private lemma setIntegral_ball_zero_vecDivergence [Nontrivial E] {F : E → E}
    (hF : ContDiff ℝ 1 F) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball (0 : E) r, vecDivergence F y =
      r ^ (Module.finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, inner ℝ (F (r • (θ : E))) (θ : E)
          ∂(volume : Measure E).toSphere := by
  set d := Module.finrank ℝ E
  set G : ℝ → ℝ := fun s ↦ s ^ (d - 1) *
    ∫ θ : sphere (0 : E) 1, inner ℝ (F (s • (θ : E))) (θ : E) ∂(volume : Measure E).toSphere
  set h : ℝ → ℝ := fun t ↦ t ^ (d - 1) *
    ∫ θ : sphere (0 : E) 1, vecDivergence F (t • (θ : E)) ∂(volume : Measure E).toSphere
  set H : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  have hGc : Continuous G := by
    refine (continuous_pow (d - 1)).mul ?_
    rw [continuous_iff_continuousAt]
    intro r₀
    set B : ℝ := |r₀| + 1
    have hcont2 : Continuous (fun p : ℝ × sphere (0 : E) 1 ↦
        inner ℝ (F (p.1 • (p.2 : E))) (p.2 : E)) :=
      (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).inner
        (continuous_subtype_val.comp continuous_snd)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := r₀ - 1) (b := r₀ + 1) |>.prod
      (isCompact_univ (X := sphere (0 : E) 1))).exists_bound_of_continuousOn hcont2.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · exact Filter.Eventually.of_forall fun s ↦
        ((hF.continuous.comp (continuous_const.smul continuous_subtype_val)).inner
          continuous_subtype_val).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : r₀ - 1 < r₀) (by linarith : r₀ < r₀ + 1)]
        with s hs
      exact ae_of_all _ fun θ ↦ hC (s, θ) ⟨⟨hs.1.le, hs.2.le⟩, mem_univ θ⟩
    · exact ae_of_all _ fun θ ↦
        ((hF.continuous.comp (continuous_id.smul continuous_const)).inner
          continuous_const).continuousAt
  have hhc : Continuous h :=
    (continuous_pow (d - 1)).mul (continuous_integral_toSphere_smul (continuous_vecDivergence hF))
  have hHderiv : ∀ s, HasDerivAt H (h s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable 0 s)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt
  have hderivH : deriv H = h := funext fun s ↦ (hHderiv s).deriv
  have hH1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hHderiv s).differentiableAt, hderivH ▸ hhc⟩
  set R : ℝ := r + 1
  have hR : 0 < R := by linarith
  obtain ⟨c, hc⟩ :=
    (hGc.sub hH1.continuous).continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
      (a := 0) (b := R) fun φ hφ hφs ↦ by
      have hφ'c : HasCompactSupport (deriv φ) :=
        HasCompactSupport.intro
          ((isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset (isClosed_tsupport _)
            (hφs.trans Ioo_subset_Icc_self))
          fun s hs ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hs (tsupport_deriv_subset h')
      have hiG : Integrable (fun s ↦ deriv φ s * G s) :=
        ((hφ.continuous_deriv (by simp)).mul hGc).integrable_of_hasCompactSupport hφ'c.mul_right
      have hiH : Integrable (fun s ↦ deriv φ s * H s) :=
        ((hφ.continuous_deriv (by simp)).mul hH1.continuous).integrable_of_hasCompactSupport
          hφ'c.mul_right
      simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
      rw [integral_sub hiG hiH, integral_deriv_mul_sphericalFlux_zero hF hR hφ hφs,
        integral_deriv_mul_eq_neg_integral_mul_deriv hR hφ hφs hH1, hderivH, sub_self]
  have hIcc : EqOn (G - H) (fun _ ↦ c) (Icc 0 R) :=
    hc.of_subset_closure (hGc.sub hH1.continuous).continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hR.ne])
  have hG0 : G 0 = 0 := by
    simp only [G, zero_smul, integral_toSphere_inner_const, mul_zero]
  have hc0 : c = 0 := by
    simpa [hG0, H] using (hIcc ⟨le_rfl, hR.le⟩).symm
  have hGH : G r = H r := sub_eq_zero.mp (hc0 ▸ hIcc ⟨hr.le, by linarith⟩)
  have hint_ball : IntegrableOn (vecDivergence F) (ball (0 : E) r) volume :=
    ((continuous_vecDivergence hF).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball]
  simp_rw [smul_eq_mul]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
  exact hGH.symm

/-- **The Euclidean Ball Divergence (Gauss–Green) Theorem (unit-sphere measure form).**
On any nontrivial finite-dimensional real inner product space `E`, for every `C¹` vector field
`F : E → E`, center `x₀ : E`, and radius `r > 0`, the Lebesgue integral of `vecDivergence F` over
`Metric.ball x₀ r` equals `r ^ (finrank ℝ E - 1)` times the outward radial flux over the unit
sphere with respect to `(volume : Measure E).toSphere`. -/
theorem setIntegral_ball_vecDivergence [Nontrivial E] {F : E → E} (hF : ContDiff ℝ 1 F)
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫ y in Metric.ball x₀ r, vecDivergence F y =
      r ^ (Module.finrank ℝ E - 1) *
        ∫ θ : Metric.sphere (0 : E) 1,
          inner ℝ (F (x₀ + r • (θ : E))) (θ : E) ∂(volume : Measure E).toSphere := by
  let F₀ : E → E := fun y ↦ F (x₀ + y)
  have hF₀ : ContDiff ℝ 1 F₀ := hF.comp (contDiff_const.add contDiff_id)
  have h0 := setIntegral_ball_zero_vecDivergence hF₀ hr
  have htrans : ∫ y in Metric.ball x₀ r, vecDivergence F y =
      ∫ y in Metric.ball (0 : E) r, vecDivergence F₀ y := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun y ↦ (Metric.ball x₀ r).indicator (vecDivergence F) y) x₀,
      ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Metric.ball (0 : E) r
    · have hy' : x₀ + y ∈ Metric.ball x₀ r := by
        simpa [mem_ball, dist_eq_norm] using hy
      simp [hy, hy', F₀, vecDivergence_comp_add_left]
    · have hy' : x₀ + y ∉ Metric.ball x₀ r := by
        simpa [mem_ball, dist_eq_norm] using hy
      simp [hy, hy']
  rw [htrans, h0]

/-- **The Euclidean Ball Divergence Theorem (Hausdorff surface measure form).**
On any nontrivial finite-dimensional real inner product space `E` of dimension `d`, for every
`C¹` vector field `F : E → E`, center `x₀ : E`, and radius `r > 0`, the ball integral of
`vecDivergence F` equals the outward unit-normal surface integral over `Metric.sphere x₀ r` with
respect to the `(d - 1)`-dimensional Euclidean Hausdorff measure `μHE[finrank ℝ E - 1]`. -/
theorem setIntegral_ball_vecDivergence_eq_surfaceIntegral [Nontrivial E] {F : E → E}
    (hF : ContDiff ℝ 1 F) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫ y in Metric.ball x₀ r, vecDivergence F y =
      ∫ y in Metric.sphere x₀ r, inner ℝ (F y) (r⁻¹ • (y - x₀))
        ∂μHE[Module.finrank ℝ E - 1] := by
  rw [setIntegral_ball_vecDivergence hF x₀ hr,
    TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one
      (Module.finrank ℝ E - 1) x₀ hr,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']

/-- **Three-dimensional Euclidean Ball Divergence Theorem (`μHE[2]` surface flux form).**
When `Module.finrank ℝ E = 3`, for every `C¹` vector field `F : E → E`, center `x₀ : E`, and
radius `r > 0`, the integral of `vecDivergence F` over `Metric.ball x₀ r` equals the outward
unit-normal surface flux over `Metric.sphere x₀ r` with respect to `μHE[2]`. -/
theorem setIntegral_ball_vecDivergence_eq_surfaceIntegral_three
    (hdim : Module.finrank ℝ E = 3) {F : E → E} (hF : ContDiff ℝ 1 F)
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∫ y in Metric.ball x₀ r, vecDivergence F y =
      ∫ y in Metric.sphere x₀ r, inner ℝ (F y) (r⁻¹ • (y - x₀)) ∂μHE[2] := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simpa [hdim] using setIntegral_ball_vecDivergence_eq_surfaceIntegral hF x₀ hr

/-- **Improper spherical-flux limit for divergence-integrable `C¹` vector fields.**
On any nontrivial finite-dimensional real inner product space `E`, if `F ∈ C¹(E, E)` has
Lebesgue-integrable divergence, then as `r → ∞` the outward surface flux of `F` over
`Metric.sphere x₀ r` converges to `∫ y : E, vecDivergence F y`. -/
theorem tendsto_surfaceIntegral_of_integrable_vecDivergence [Nontrivial E]
    {F : E → E} (hF : ContDiff ℝ 1 F) (hint : Integrable (vecDivergence F) volume) (x₀ : E) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∫ y in Metric.sphere x₀ r, inner ℝ (F y) (r⁻¹ • (y - x₀))
        ∂μHE[Module.finrank ℝ E - 1])
      Filter.atTop (nhds (∫ y : E, vecDivergence F y)) := by
  have hball : Filter.Tendsto (fun r : ℝ ↦ ∫ y in Metric.ball x₀ r, vecDivergence F y)
      Filter.atTop (nhds (∫ y : E, vecDivergence F y)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ ‖vecDivergence F y‖) ?_ ?_ hint.norm ?_
    · exact Filter.Eventually.of_forall fun r ↦
        hint.aestronglyMeasurable.indicator measurableSet_ball
    · exact Filter.Eventually.of_forall fun r ↦
        Filter.Eventually.of_forall fun y ↦ norm_indicator_le_norm_self (vecDivergence F) y
    · exact Filter.Eventually.of_forall fun y ↦
        tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (dist y x₀)] with r hr
          rw [indicator_of_mem (mem_ball.mpr hr)])
  refine hball.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  exact setIntegral_ball_vecDivergence_eq_surfaceIntegral hF x₀ hr

/-- **Three-dimensional improper spherical-flux limit (`μHE[2]`).**
When `Module.finrank ℝ E = 3` and `F ∈ C¹(E, E)` has Lebesgue-integrable divergence, the outward
`μHE[2]` surface flux over `Metric.sphere x₀ r` converges to `∫ y : E, vecDivergence F y` as
`r → ∞`. -/
theorem tendsto_surfaceIntegral_of_integrable_vecDivergence_three
    (hdim : Module.finrank ℝ E = 3) {F : E → E} (hF : ContDiff ℝ 1 F)
    (hint : Integrable (vecDivergence F) volume) (x₀ : E) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∫ y in Metric.sphere x₀ r, inner ℝ (F y) (r⁻¹ • (y - x₀)) ∂μHE[2])
      Filter.atTop (nhds (∫ y : E, vecDivergence F y)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  simpa [hdim] using tendsto_surfaceIntegral_of_integrable_vecDivergence hF hint x₀

end BallDivergence

/-! ### 3. Explicit three-dimensional witnesses and hypothesis sharpness -/

section Witnesses

/-- Unit-sphere surface area `4π` on `EuclideanSpace ℝ (Fin 3)`. -/
private lemma toSphere_real_univ_fin3 :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * Real.pi := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere univ =
      ENNReal.ofReal (4 * Real.pi) := by
    rw [Measure.toSphere_apply_univ,
      InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by omega)
        (0 : EuclideanSpace ℝ (Fin 3)) 1, hdim]
    norm_num [Nat.doubleFactorial]
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [measureReal_def, huniv, ENNReal.toReal_ofReal (by positivity)]

/-- **Explicit three-dimensional witness (`F(y) = y` on `ℝ³`).**
For the radial identity field `id` on `EuclideanSpace ℝ (Fin 3)` and every `r > 0`, the pointwise
divergence is `3`, and both the ball divergence integral and the `μHE[2]` spherical surface flux
evaluate to `4π r³`. -/
theorem witness_ball_and_surfaceIntegral_id_fin3 {r : ℝ} (hr : 0 < r) :
    (∀ y : EuclideanSpace ℝ (Fin 3), vecDivergence id y = 3) ∧
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, vecDivergence id y =
        4 * Real.pi * r ^ 3) ∧
      (∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
          inner ℝ y (r⁻¹ • y) ∂μHE[2] = 4 * Real.pi * r ^ 3) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hdiv : ∀ y : EuclideanSpace ℝ (Fin 3), vecDivergence id y = 3 := fun y ↦ by simp
  have hball : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, vecDivergence id y =
      4 * Real.pi * r ^ 3 := by
    rw [setIntegral_ball_vecDivergence contDiff_id 0 hr, hdim]
    have hpt : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ (id ((0 : EuclideanSpace ℝ (Fin 3)) + r • (θ : EuclideanSpace ℝ (Fin 3))))
          (θ : EuclideanSpace ℝ (Fin 3))) = fun _ ↦ r := by
      ext θ
      rw [id_eq, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere θ, one_pow, mul_one]
    rw [hpt, integral_const, smul_eq_mul, toSphere_real_univ_fin3]
    ring
  have hsurf : ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
      inner ℝ y (r⁻¹ • y) ∂μHE[2] = 4 * Real.pi * r ^ 3 := by
    have h := setIntegral_ball_vecDivergence_eq_surfaceIntegral_three hdim contDiff_id 0 hr
    rw [← hball, h]
    simp [id_eq, sub_zero]
  exact ⟨hdiv, hball, hsurf⟩

/-- **Sharpness of `0 < r` in `setIntegral_ball_vecDivergence`.**
At `r = -1 < 0` for the identity field on `EuclideanSpace ℝ (Fin 3)`, the ball integral is `0`
(over the empty ball) whereas the unit-sphere expression evaluates to `-4π ≠ 0`. -/
theorem sharpness_neg_radius_fin3 :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (-1), vecDivergence id y = 0 ∧
      (-1 : ℝ) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) +
            (-1 : ℝ) • (θ : EuclideanSpace ℝ (Fin 3)))
            (θ : EuclideanSpace ℝ (Fin 3))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = -4 * Real.pi ∧
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (-1), vecDivergence id y ≠
        (-1 : ℝ) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) *
          (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) +
              (-1 : ℝ) • (θ : EuclideanSpace ℝ (Fin 3)))
              (θ : EuclideanSpace ℝ (Fin 3))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) := by
  have hL : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (-1), vecDivergence id y = 0 := by
    rw [ball_eq_empty.mpr (by norm_num), setIntegral_empty]
  have hR : (-1 : ℝ) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) *
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) +
          (-1 : ℝ) • (θ : EuclideanSpace ℝ (Fin 3)))
          (θ : EuclideanSpace ℝ (Fin 3))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = -4 * Real.pi := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
    have hpt : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        inner ℝ ((0 : EuclideanSpace ℝ (Fin 3)) +
          (-1 : ℝ) • (θ : EuclideanSpace ℝ (Fin 3)))
          (θ : EuclideanSpace ℝ (Fin 3))) = fun _ ↦ (-1 : ℝ) := by
      ext θ
      rw [zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere θ, one_pow, mul_one]
    rw [hdim, hpt, integral_const, smul_eq_mul, toSphere_real_univ_fin3]
    ring
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR]
  linarith [Real.pi_pos]

/-- **Sharpness of global divergence integrability in
`tendsto_surfaceIntegral_of_integrable_vecDivergence_three`.**
The smooth identity field `id` on `EuclideanSpace ℝ (Fin 3)` is not divergence-integrable, and its
spherical surface flux diverges to `+∞` as `r → ∞` rather than converging to any real limit. -/
theorem sharpness_nonintegrable_vecDivergence_id_fin3 :
    ¬ Integrable (vecDivergence (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
        volume ∧
      Filter.Tendsto
        (fun r : ℝ ↦ ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
          inner ℝ y (r⁻¹ • y) ∂μHE[2])
        Filter.atTop Filter.atTop ∧
      ¬ ∃ L : ℝ, Filter.Tendsto
        (fun r : ℝ ↦ ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
          inner ℝ y (r⁻¹ • y) ∂μHE[2])
        Filter.atTop (nhds L) := by
  have hnot_int :
      ¬ Integrable (vecDivergence (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
        volume := by
    have heq : vecDivergence (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
        fun _ ↦ (3 : ℝ) := funext fun y ↦ by simp
    rw [heq, integrable_const_iff]
    push Not
    refine ⟨by norm_num, fun hfin ↦ ?_⟩
    have hlt : (volume : Measure (EuclideanSpace ℝ (Fin 3))) univ < ⊤ := hfin.measure_univ_lt_top
    have hle : ∀ r : ℝ, 0 < r →
        ENNReal.ofReal ((r ^ 3) * (4 / 3 * Real.pi)) ≤
          (volume : Measure (EuclideanSpace ℝ (Fin 3))) univ := fun r hr ↦ by
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) =
          ENNReal.ofReal ((r ^ 3) * (4 / 3 * Real.pi)) := by
        rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by omega)
          (0 : EuclideanSpace ℝ (Fin 3)) r, hdim]
        norm_num [Nat.doubleFactorial]
        have hr0 : 0 ≤ r ^ 3 := by positivity
        rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hr0]
        congr 1; ring
      exact hvol ▸ measure_mono (subset_univ _)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    have hR : 0 < (n : ℝ) + 1 := by positivity
    have hbig : (n : ENNReal) ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 3 * (4 / 3 * Real.pi)) := by
      have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 * (4 / 3 * Real.pi) := by
        have hpi : 1 ≤ 4 / 3 * Real.pi := by linarith [Real.two_le_pi]
        have hn0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hcub : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := by
          simpa using pow_le_pow_right₀ hn0 (by norm_num : 1 ≤ 3)
        nlinarith
      exact le_trans (by simp) (ENNReal.ofReal_le_ofReal h1)
    have : (n : ENNReal) < (n : ENNReal) := lt_of_le_of_lt hbig (lt_of_le_of_lt (hle _ hR) hn)
    exact lt_irrefl _ this
  have htend : Filter.Tendsto
      (fun r : ℝ ↦ ∫ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
        inner ℝ y (r⁻¹ • y) ∂μHE[2])
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun r : ℝ ↦ 4 * Real.pi * r ^ 3) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    exact (witness_ball_and_surfaceIntegral_id_fin3 hr).2.2.symm
  refine ⟨hnot_int, htend, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop htend L hL

end Witnesses

end Geometry.Sphere
