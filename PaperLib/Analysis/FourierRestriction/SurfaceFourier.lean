module

public import PaperLib.Analysis.FourierRestriction.LevelHypersurface
public import PaperLib.Analysis.FourierRestriction.StationaryPhase
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Surface Fourier Transform and Littman Decay on Regular Level Hypersurfaces

Defines the Euclidean surface Fourier transform on regular level hypersurfaces
$M_\tau = F^{-1}(\{\tau\}) \subset \mathbb{R}^N$ with respect to $\mu_{HE}^{N-1}$, establishes the
local graph area formula via `TauCeti.integral_image_eq_integral_normDet_fderiv_smul`, constructs
finite smooth partitions of unity and cutoffs on compact sets, and proves Littman's
$O((1 + \|x\|)^{-k/2})$ decay theorem on $M_0$ and uniformly across nearby levels $M_\tau$.

## Main declarations

* `EuclideanSpace.surfaceFourierTransform`, `EuclideanSpace.integrableOn_exp_inner_mul_iff`,
  `EuclideanSpace.norm_surfaceFourierTransform_le_integral_norm`.
* `EuclideanSpace.appendCoordL2`, `EuclideanSpace.integrableOn_localGraph_image_iff`,
  `EuclideanSpace.integral_localGraph_image_eq`,
  `EuclideanSpace.euclideanHausdorffMeasure_localGraph_image_eq`,
  `EuclideanSpace.surfaceFourierTransform_eq_exp_mul_graphOscillatoryIntegral`.
* `EuclideanSpace.exists_smooth_partition_of_unity_of_isCompact`,
  `EuclideanSpace.exists_smooth_cutoff_of_isCompact_subset_isOpen`.
* `EuclideanSpace.exists_tubular_norm_surfaceFourierTransform_le`,
  `EuclideanSpace.exists_norm_surfaceFourierTransform_le`,
  `EuclideanSpace.exists_norm_surfaceFourierTransform_uniform_le_of_isCompact_slab`.
* `EuclideanSpace.unitSphere_surfaceFourierTransform_decay`,
  `EuclideanSpace.hyperplane_surfaceFourierTransform_no_decay`.
-/

@[expose] public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

namespace EuclideanSpace

/-! ### Section 1: Surface Fourier Transform API -/

section SurfaceFourierAPI

variable {N : ℕ}

/-- Surface Fourier transform of `a` over `F ⁻¹' {τ}` with respect to `μHE[N - 1]`. -/
noncomputable def surfaceFourierTransform (F : EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (a : EuclideanSpace ℝ (Fin N) → ℂ) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ ξ in F ⁻¹' {τ}, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * a ξ ∂μHE[N - 1]

/-- Definitional expansion of `surfaceFourierTransform`. -/
theorem surfaceFourierTransform_def (F : EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (a : EuclideanSpace ℝ (Fin N) → ℂ) (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ a x =
      ∫ ξ in F ⁻¹' {τ}, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * a ξ ∂μHE[N - 1] := rfl

private lemma norm_exp_I_inner (x ξ : EuclideanSpace ℝ (Fin N)) :
    ‖Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Multiplying by `ξ ↦ exp (i ⟪x, ξ⟫)` preserves `IntegrableOn` for any measure. -/
theorem integrableOn_exp_inner_mul_iff {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {s : Set (EuclideanSpace ℝ (Fin N))} {a : EuclideanSpace ℝ (Fin N) → ℂ}
    (x : EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * a ξ) s μ ↔
      IntegrableOn a s μ := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).cexp
  have hc' : Continuous fun ξ : EuclideanSpace ℝ (Fin N) ↦
      Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).neg.cexp
  refine ⟨fun h ↦ h.norm.mono' ((hc'.aestronglyMeasurable.mul h.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ by simp [← mul_assoc, ← Complex.exp_add]))
      (.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_I_inner, one_mul]),
    fun h ↦ h.norm.mono' (hc.aestronglyMeasurable.mul h.aestronglyMeasurable)
      (.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_I_inner, one_mul])⟩

variable (F : EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)

@[simp, grind =]
theorem surfaceFourierTransform_zero_amp (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ (0 : EuclideanSpace ℝ (Fin N) → ℂ) x = 0 := by
  simp [surfaceFourierTransform_def]

@[simp]
theorem surfaceFourierTransform_const_mul (c : ℂ) (a : EuclideanSpace ℝ (Fin N) → ℂ)
    (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ (fun ξ ↦ c * a ξ) x = c * surfaceFourierTransform F τ a x := by
  rw [surfaceFourierTransform_def, surfaceFourierTransform_def, ← integral_const_mul]
  congr 1; ext ξ; ring

@[simp, grind =]
theorem surfaceFourierTransform_smul (c : ℂ) (a : EuclideanSpace ℝ (Fin N) → ℂ)
    (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ (c • a) x = c • surfaceFourierTransform F τ a x :=
  surfaceFourierTransform_const_mul F τ c a x

@[simp, grind =]
theorem surfaceFourierTransform_neg (a : EuclideanSpace ℝ (Fin N) → ℂ)
    (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ (-a) x = -surfaceFourierTransform F τ a x := by
  rw [surfaceFourierTransform_def, surfaceFourierTransform_def, ← integral_neg]
  congr 1; ext ξ; simp

/-- Triangle inequality bound for `surfaceFourierTransform` by the surface $L^1$ norm. -/
theorem norm_surfaceFourierTransform_le_integral_norm (a : EuclideanSpace ℝ (Fin N) → ℂ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖surfaceFourierTransform F τ a x‖ ≤ ∫ ξ in F ⁻¹' {τ}, ‖a ξ‖ ∂μHE[N - 1] :=
  (norm_integral_le_integral_norm _).trans_eq <| by
    congr 1; ext ξ; rw [norm_mul, norm_exp_I_inner, one_mul]

/-- Additivity of `surfaceFourierTransform` for surface-integrable amplitudes. -/
theorem surfaceFourierTransform_add {F : EuclideanSpace ℝ (Fin N) → ℝ} {τ : ℝ}
    {a b : EuclideanSpace ℝ (Fin N) → ℂ} (ha : IntegrableOn a (F ⁻¹' {τ}) μHE[N - 1])
    (hb : IntegrableOn b (F ⁻¹' {τ}) μHE[N - 1]) (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ (a + b) x =
      surfaceFourierTransform F τ a x + surfaceFourierTransform F τ b x := by
  rw [surfaceFourierTransform_def, surfaceFourierTransform_def, surfaceFourierTransform_def,
    ← integral_add ((integrableOn_exp_inner_mul_iff x).mpr ha)
      ((integrableOn_exp_inner_mul_iff x).mpr hb)]
  congr 1; ext ξ; simp [mul_add]

/-- Finite-sum linearity of `surfaceFourierTransform` for surface-integrable amplitudes. -/
theorem surfaceFourierTransform_finset_sum {ι : Type*} (s : Finset ι)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {τ : ℝ} {a : ι → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : ∀ i ∈ s, IntegrableOn (a i) (F ⁻¹' {τ}) μHE[N - 1]) (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ (fun ξ ↦ ∑ i ∈ s, a i ξ) x =
      ∑ i ∈ s, surfaceFourierTransform F τ (a i) x := by
  rw [surfaceFourierTransform_def]; simp_rw [surfaceFourierTransform_def]
  rw [← integral_finsetSum s fun i hi ↦ (integrableOn_exp_inner_mul_iff x).mpr (ha i hi)]
  congr 1; ext ξ; rw [Finset.mul_sum]

/-- Congruence of `surfaceFourierTransform` under pointwise agreement on `F ⁻¹' {τ}`. -/
theorem surfaceFourierTransform_congr_eqOn {F : EuclideanSpace ℝ (Fin N) → ℝ} {τ : ℝ}
    {a b : EuclideanSpace ℝ (Fin N) → ℂ} (hF : MeasurableSet (F ⁻¹' {τ}))
    (hab : EqOn a b (F ⁻¹' {τ})) (x : EuclideanSpace ℝ (Fin N)) :
    surfaceFourierTransform F τ a x = surfaceFourierTransform F τ b x :=
  setIntegral_congr_fun hF fun ξ hξ ↦ by rw [hab hξ]

end SurfaceFourierAPI

/-! ### Section 2: Local Graph Area Formula -/

section LocalGraphArea

/-- Linear isometry `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)`
sending `(s, y)` to `appendCoord y s` (`1 ≤ N`). -/
noncomputable def appendCoordL2 {N : ℕ} (hN : 1 ≤ N) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun z := appendCoord (N := N) z.snd z.fst
  invFun x := WithLp.toLp 2 (x ⟨N - 1, by omega⟩, dropLastCoord x)
  left_inv z := (WithLp.ext_iff 2).mpr <| Prod.ext
    (by simp [appendCoord_apply_last hN]) (by simp [dropLastCoord_appendCoord])
  right_inv x := by simpa using appendCoord_dropLastCoord hN x
  map_add' _ _ := by ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord_def, hi]
  map_smul' _ _ := by ext i; by_cases hi : i.val < N - 1 <;> simp [appendCoord_def, hi]
  norm_map' z := by
    change ‖appendCoord (N := N) z.snd z.fst‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_castSucc,
      show ‖appendCoord (N := m + 1) z.snd z.fst (Fin.last m)‖ ^ 2 = ‖z.fst‖ ^ 2 by
        simp [appendCoord_def],
      show ∑ i : Fin m, ‖appendCoord (N := m + 1) z.snd z.fst i.castSucc‖ ^ 2 = ‖z.snd‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp [appendCoord_def],
      add_comm]

@[simp, grind =]
theorem appendCoordL2_apply {N : ℕ} (hN : 1 ≤ N)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :
    appendCoordL2 hN z = appendCoord (N := N) z.snd z.fst := rfl

@[simp, grind =]
theorem appendCoordL2_toLp {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (y : EuclideanSpace ℝ (Fin (N - 1))) :
    appendCoordL2 hN (WithLp.toLp 2 (t, y)) = appendCoord (N := N) y t := by
  simp [appendCoordL2_apply]

@[simp, grind =]
theorem appendCoordL2_symm_apply {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    (appendCoordL2 hN).symm x = WithLp.toLp 2 (x ⟨N - 1, by omega⟩, dropLastCoord x) := rfl

/-- Decomposing `⟪x, ξ₀ + Q (appendCoord y t)⟫` in rotated chart coordinates. -/
theorem inner_add_linearIsometryEquiv_appendCoord {N : ℕ} (hN : 1 ≤ N)
    (x ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    ⟪x, ξ₀ + Q (appendCoord (N := N) y t)⟫_ℝ =
      ⟪x, ξ₀⟫_ℝ + ⟪dropLastCoord (Q.symm x), y⟫_ℝ + (Q.symm x) ⟨N - 1, by omega⟩ * t := by
  rw [inner_add_right, ← Q.symm.inner_map_map x (Q (appendCoord (N := N) y t)), Q.symm_apply_apply]
  have h1 := (appendCoordL2 hN).symm.inner_map_map (Q.symm x) (appendCoord (N := N) y t)
  have h2 : (appendCoordL2 hN).symm (appendCoord (N := N) y t) = WithLp.toLp 2 (t, y) := by
    apply (appendCoordL2 hN).injective; rw [(appendCoordL2 hN).apply_symm_apply, appendCoordL2_toLp]
  rw [appendCoordL2_symm_apply, h2] at h1
  rw [show ⟪Q.symm x, appendCoord (N := N) y t⟫_ℝ =
      ⟪dropLastCoord (Q.symm x), y⟫_ℝ + (Q.symm x) ⟨N - 1, by omega⟩ * t by
    rw [← h1, WithLp.prod_inner_apply]; simp only [real_inner_eq_re_inner, mul_comm, add_comm]; rfl,
    add_assoc]

private lemma localGraph_chart_deriv_properties {N : ℕ} (hN : 1 ≤ N)
    (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {y : EuclideanSpace ℝ (Fin (N - 1))}
    (hϕ : DifferentiableAt ℝ ϕ y) :
    let chart : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
      fun z ↦ ξ₀ + Q (appendCoord (N := N) z (ϕ z))
    DifferentiableAt ℝ chart y ∧ Injective (fderiv ℝ chart y) ∧
    (fderiv ℝ chart y).normDet = Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2) := by
  intro chart
  let T : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (appendCoordL2 hN).trans Q
  have hchart_eq : chart = fun z ↦ ξ₀ + T (TauCeti.normalGraphEmbedding ϕ z) := funext fun z ↦ by
    simp only [chart, T, LinearIsometryEquiv.trans_apply, appendCoordL2_apply,
      TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]
  have hfd : HasFDerivAt chart (T.toContinuousLinearMap.comp (fderiv ℝ ϕ y).normalGraphL) y := by
    rw [hchart_eq]
    have h1 := (T.toContinuousLinearMap.hasFDerivAt (x := TauCeti.normalGraphEmbedding ϕ y)).comp
      y hϕ.hasFDerivAt.normalGraphEmbedding
    have h2 := (hasFDerivAt_const ξ₀ y).add h1
    rwa [zero_add] at h2
  refine ⟨hfd.differentiableAt, hfd.fderiv ▸ T.injective.comp (fderiv ℝ ϕ y).injective_normalGraphL,
    ?_⟩
  rw [hfd.fderiv]
  change (T.toLinearIsometry.toLinearMap ∘ₗ (fderiv ℝ ϕ y).normalGraphL.toLinearMap).normDet = _
  rw [LinearMap.normDet_comp, show (T.toLinearIsometry.toLinearMap.domRestrict
      (LinearMap.range (fderiv ℝ ϕ y).normalGraphL.toLinearMap)).normDet = 1 from
      (T.toLinearIsometry.comp (Submodule.subtypeₗᵢ _)).normDet_eq_one, one_mul]
  exact (fderiv ℝ ϕ y).normDet_normalGraphL

private lemma localGraph_chart_injective {N : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ) :
    Injective (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) :=
  fun _ _ h ↦ by simpa using congrArg dropLastCoord (Q.injective (add_left_cancel h))

section LocalGraphLemmas

variable {N : ℕ} (hN : 1 ≤ N) (ξ₀ : EuclideanSpace ℝ (Fin N))
  (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
  {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {s : Set (EuclideanSpace ℝ (Fin (N - 1)))}
include hN

/-- Surface integrability on a rotated local graph equals weighted Lebesgue integrability. -/
theorem integrableOn_localGraph_image_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hs : MeasurableSet s) (hϕ : ∀ y ∈ s, DifferentiableAt ℝ ϕ y)
    (g : EuclideanSpace ℝ (Fin N) → F) :
    IntegrableOn g ((fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) '' s) μHE[N - 1] ↔
      IntegrableOn (fun y ↦ Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2) •
        g (ξ₀ + Q (appendCoord (N := N) y (ϕ y)))) s := by
  have h := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    (f := fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) hs
    (fun y hy ↦ (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).1)
    (fun y hy ↦ (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).2.1)
    (localGraph_chart_injective ξ₀ Q ϕ).injOn g
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans (integrableOn_congr_fun
    (fun y hy ↦ by rw [(localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).2.2]) hs)

/-- **Local Graph Area Formula**: Bochner surface integration over a rotated differentiable graph
equals the parameter integral weighted by `√(1 + ‖Dϕ(y)‖²)`. -/
theorem integral_localGraph_image_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hs : MeasurableSet s) (hϕ : ∀ y ∈ s, DifferentiableAt ℝ ϕ y)
    (g : EuclideanSpace ℝ (Fin N) → F) :
    ∫ ξ in (fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) '' s, g ξ ∂μHE[N - 1] =
      ∫ y in s, Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2) • g (ξ₀ + Q (appendCoord (N := N) y (ϕ y))) := by
  have h := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (f := fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) hs
    (fun y hy ↦ (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).1)
    (fun y hy ↦ (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).2.1)
    (localGraph_chart_injective ξ₀ Q ϕ).injOn g
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans (setIntegral_congr_fun hs fun y hy ↦ by
    rw [(localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).2.2])

/-- Surface measure of a rotated differentiable local graph `ξ₀ + Q (appendCoord y (ϕ y))`. -/
theorem euclideanHausdorffMeasure_localGraph_image_eq
    (hs : MeasurableSet s) (hϕ : ∀ y ∈ s, DifferentiableAt ℝ ϕ y) :
    μHE[N - 1] ((fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) '' s) =
      ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2)) := by
  have h := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    (f := fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) hs
    (fun y hy ↦ (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).1)
    (fun y hy ↦ (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).2.1)
    (localGraph_chart_injective ξ₀ Q ϕ).injOn (fun _ ↦ 1)
  rw [finrank_euclideanSpace_fin] at h
  simpa only [Pi.one_apply, mul_one, setLIntegral_one, Measure.restrict_apply_univ] using
    h.trans (setLIntegral_congr_fun hs fun y hy ↦ by
      rw [(localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).2.2, mul_one])

private lemma measurableSet_localGraph_image
    (hs : MeasurableSet s) (hϕ : ∀ y ∈ s, DifferentiableAt ℝ ϕ y) :
    MeasurableSet ((fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) '' s) := by
  let chart : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))
  have hc : ContinuousOn chart s := fun y hy ↦
    (localGraph_chart_deriv_properties hN ξ₀ Q (hϕ y hy)).1.continuousAt.continuousWithinAt
  have hm := (hc.measurableEmbedding hs
    (localGraph_chart_injective ξ₀ Q ϕ).injOn).measurableSet_image.mpr .univ
  rwa [show s.domRestrict chart '' (univ : Set s) = chart '' s by
    ext ξ; simp [Set.domRestrict]] at hm

end LocalGraphLemmas

/-- Local graph representation of `surfaceFourierTransform` as `Microlocal.graphOscillatoryIntegral`
up to the unit-modulus factor `exp (i ⟪x, ξ₀⟫)`. -/
theorem surfaceFourierTransform_eq_exp_mul_graphOscillatoryIntegral {N : ℕ} (hN : 1 ≤ N)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {τ : ℝ} {ξ₀ : EuclideanSpace ℝ (Fin N)}
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ} {s : Set (EuclideanSpace ℝ (Fin (N - 1)))}
    (hs : MeasurableSet s) (hϕ : ∀ y ∈ s, DifferentiableAt ℝ ϕ y)
    (himg : (fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) '' s ⊆ F ⁻¹' {τ})
    {a : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsupp : ∀ ξ ∈ F ⁻¹' {τ}, a ξ ≠ 0 →
      ξ ∈ (fun y ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))) '' s)
    (hF_meas : MeasurableSet (F ⁻¹' {τ})) (x : EuclideanSpace ℝ (Fin N)) :
    let chart := fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y))
    let b : EuclideanSpace ℝ (Fin (N - 1)) → ℂ := s.indicator fun y ↦
      (Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2) : ℂ) * a (chart y)
    surfaceFourierTransform F τ a x =
      Complex.exp (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)) *
        Microlocal.graphOscillatoryIntegral ϕ b
          (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩) := by
  intro chart b
  have himg_meas : MeasurableSet (chart '' s) := measurableSet_localGraph_image hN ξ₀ Q hs hϕ
  have hset_eq : surfaceFourierTransform F τ a x =
      ∫ ξ in chart '' s, Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * a ξ ∂μHE[N - 1] := by
    rw [surfaceFourierTransform_def, ← integral_indicator hF_meas, ← integral_indicator himg_meas]
    congr 1; ext ξ; by_cases h1 : ξ ∈ chart '' s
    · rw [indicator_of_mem h1, indicator_of_mem (himg h1)]
    · rw [indicator_of_notMem h1]; by_cases h2 : ξ ∈ F ⁻¹' {τ}
      · rw [indicator_of_mem h2, show a ξ = 0 from by_contra fun hne ↦ h1 (hsupp ξ h2 hne),
          mul_zero]
      · rw [indicator_of_notMem h2]
  rw [hset_eq, integral_localGraph_image_eq hN ξ₀ Q hs hϕ,
    Microlocal.graphOscillatoryIntegral_def, ← integral_const_mul, ← integral_indicator hs]
  congr 1; ext y; by_cases hy : y ∈ s
  · simp only [b, indicator_of_mem hy, Complex.real_smul, smul_eq_mul, chart]
    rw [inner_add_linearIsometryEquiv_appendCoord hN x ξ₀ Q y (ϕ y)]; push_cast
    rw [show Complex.I * ((⟪x, ξ₀⟫_ℝ : ℂ) + (⟪dropLastCoord (Q.symm x), y⟫_ℝ : ℂ) +
        ((Q.symm x) ⟨N - 1, by omega⟩ : ℂ) * (ϕ y : ℂ)) =
      Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ) + Complex.I * ((⟪dropLastCoord (Q.symm x), y⟫_ℝ : ℂ) +
        ((Q.symm x) ⟨N - 1, by omega⟩ : ℂ) * (ϕ y : ℂ)) by ring, Complex.exp_add]; ring
  · simp [b, indicator_of_notMem hy]

end LocalGraphArea

/-! ### Section 3: Smooth Finite Partition of Unity and Cutoffs on Compact Sets -/

section SmoothPartitionOfUnity

private lemma sum_telescopic_prod {n : ℕ} (b : Fin n → ℝ) :
    ∑ j : Fin n, b j * ∏ m ∈ Finset.Iio j, (1 - b m) = 1 - ∏ j : Fin n, (1 - b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 : ∀ j : Fin n, ∏ m ∈ Finset.Iio j.castSucc, (1 - b m) =
        ∏ m ∈ Finset.Iio j, (1 - b m.castSucc) := fun j ↦ by
      rw [show Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb by
        ext m; simp [Fin.lt_def], Finset.prod_map]; rfl
    have h2 : ∏ m ∈ Finset.Iio (Fin.last n), (1 - b m) = ∏ m : Fin n, (1 - b m.castSucc) := by
      rw [show Finset.Iio (Fin.last n) = Finset.univ.map Fin.castSuccEmb by
        ext m; simp [Fin.exists_castSucc_eq], Finset.prod_map]; rfl
    simp_rw [h1]; rw [ih (fun j ↦ b j.castSucc), h2]; ring

/-- **Smooth finite partition of unity on a compact set**: given a compact subset `K` of a
finite-dimensional real inner product space `E` covered by open sets `U i`, there exist finitely
many globally smooth compactly supported functions `ψ j : E → ℝ` (`0 ≤ ψ j ≤ 1`), each supported
inside some `U (idx j)`, with `∑ j, ψ j x ≤ 1` everywhere and `∑ j, ψ j x = 1` on an open
neighborhood `W ⊇ K`. -/
theorem exists_smooth_partition_of_unity_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {ι : Type*} {U : ι → Set E} (hU_open : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (idx : Fin n → ι) (ψ : Fin n → E → ℝ) (W : Set E),
      IsOpen W ∧ K ⊆ W ∧ (∀ j, ContDiff ℝ ∞ (ψ j)) ∧ (∀ j, HasCompactSupport (ψ j)) ∧
      (∀ j, tsupport (ψ j) ⊆ U (idx j)) ∧ (∀ j x, 0 ≤ ψ j x ∧ ψ j x ≤ 1) ∧
      (∀ x, ∑ j : Fin n, ψ j x ≤ 1) ∧ (∀ x ∈ W, ∑ j : Fin n, ψ j x = 1) := by
  classical
  have hloc : ∀ x ∈ K, ∃ i : ι, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U i := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp (hU_open i) x hi
    exact ⟨i, R / 2, half_pos hR, (closedBall_subset_ball (half_lt_self hR)).trans hRsub⟩
  let pickI : K → ι := fun x ↦ (hloc x.1 x.2).choose
  let pickR : K → ℝ := fun x ↦ (hloc x.1 x.2).choose_spec.choose
  have hpickR : ∀ x : K, 0 < pickR x := fun x ↦ (hloc x.1 x.2).choose_spec.choose_spec.1
  obtain ⟨t, ht_cover⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (pickR x / 2))
    (fun _ ↦ isOpen_ball) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hpickR ⟨x, hx⟩))⟩
  let e := t.equivFin; let n : ℕ := t.card; let pts : Fin n → K := fun j ↦ (e.symm j).1
  let bump : ∀ j : Fin n, ContDiffBump (pts j).1 := fun j ↦
    ⟨pickR (pts j) / 2, pickR (pts j), half_pos (hpickR (pts j)), half_lt_self (hpickR (pts j))⟩
  let ψ : Fin n → E → ℝ := fun j x ↦
    (bump j : E → ℝ) x * ∏ m ∈ Finset.Iio j, (1 - (bump m : E → ℝ) x)
  refine ⟨n, fun j ↦ pickI (pts j), ψ, ⋃ j : Fin n, ball (pts j).1 (pickR (pts j) / 2),
    isOpen_iUnion fun _ ↦ isOpen_ball,
    fun x hx ↦ by obtain ⟨y, hy_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cover hx)
                  exact mem_iUnion.mpr ⟨e ⟨y, hy_t⟩, by simpa [pts] using hy_ball⟩,
    fun j ↦ (bump j).contDiff.mul (contDiff_prod fun m _ ↦ contDiff_const.sub (bump m).contDiff),
    fun j ↦ (bump j).hasCompactSupport.mul_right,
    fun j ↦ (tsupport_mul_subset_left (f := (bump j : E → ℝ))
      (g := fun x ↦ ∏ m ∈ Finset.Iio j, (1 - (bump m : E → ℝ) x))).trans
      (by rw [(bump j).tsupport_eq]; exact (hloc (pts j).1 (pts j).2).choose_spec.choose_spec.2),
    fun j x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hnn : 0 ≤ ∏ m ∈ Finset.Iio j, (1 - (bump m : E → ℝ) x) :=
      Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr ((bump m).le_one (x := x))
    have hle : ∏ m ∈ Finset.Iio j, (1 - (bump m : E → ℝ) x) ≤ 1 :=
      Finset.prod_le_one₀ (fun m _ ↦ sub_nonneg.mpr ((bump m).le_one (x := x)))
        (fun m _ ↦ sub_le_self _ ((bump m).nonneg' x))
    exact ⟨mul_nonneg ((bump j).nonneg' x) hnn,
      (mul_le_mul ((bump j).le_one (x := x)) hle hnn zero_le_one).trans_eq (mul_one 1)⟩
  · rw [show (∑ j : Fin n, ψ j x) = 1 - ∏ j : Fin n, (1 - (bump j : E → ℝ) x) from
      sum_telescopic_prod (fun j ↦ (bump j : E → ℝ) x)]
    linarith [Finset.prod_nonneg (s := Finset.univ)
      fun j _ ↦ sub_nonneg.mpr ((bump j).le_one (x := x))]
  · rw [show (∑ j : Fin n, ψ j x) = 1 - ∏ j : Fin n, (1 - (bump j : E → ℝ) x) from
      sum_telescopic_prod (fun j ↦ (bump j : E → ℝ) x)]
    obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
      (by rw [(bump j₀).one_of_mem_closedBall (ball_subset_closedBall hj₀), sub_self]), sub_zero]

/-- Smooth compactly supported cutoff equal to `1` on compact `K`, supported in open `U ⊇ K`. -/
theorem exists_smooth_cutoff_of_isCompact_subset_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨n, _, ψ, W, _, hKW, hψ_cd, hψ_cpt, hψ_supp, hψ_bd, hψ_le, hψ_sum⟩ :=
    exists_smooth_partition_of_unity_of_isCompact hK (fun _ : Unit ↦ hU)
      (fun x hx ↦ mem_iUnion.mpr ⟨(), hKU hx⟩)
  let χ : E → ℝ := ∑ j : Fin n, ψ j
  have hχ_apply : ∀ x, χ x = ∑ j : Fin n, ψ j x := fun x ↦ Finset.sum_apply x Finset.univ ψ
  refine ⟨χ, (show χ = fun x ↦ ∑ j : Fin n, ψ j x from funext hχ_apply) ▸
      ContDiff.sum fun j _ ↦ hψ_cd j, HasCompactSupport.finset_sum fun j _ ↦ hψ_cpt j, ?_,
    fun x ↦ ⟨hχ_apply x ▸ Finset.sum_nonneg fun j _ ↦ (hψ_bd j x).1, hχ_apply x ▸ hψ_le x⟩,
    fun x hx ↦ hχ_apply x ▸ hψ_sum x (hKW hx)⟩
  refine (closure_minimal (fun x hx ↦ by_contra fun hnot ↦ ?_)
    (isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport (ψ j))).trans (iUnion_subset hψ_supp)
  simp only [mem_iUnion, not_exists] at hnot
  exact hx (hχ_apply x ▸ Finset.sum_eq_zero fun j _ ↦ image_eq_zero_of_notMem_tsupport (hnot j))

end SmoothPartitionOfUnity

/-! ### Section 4: Uniform-in-Phase Partial-Rank Graph Oscillatory Bound -/

section UniformGraphOscillatory

private lemma norm_iteratedFDeriv_slice_le_aux {E W F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (j : W →L[ℝ] E) (hnorm : ‖j‖ ≤ 1)
    {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f U) {q : E} {w : W} (hqw : q + j w ∈ U)
    {i : ℕ} (hi : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun z : W ↦ f (q + j z)) w‖ ≤ ‖iteratedFDeriv ℝ i f (q + j w)‖ := by
  obtain ⟨g, hg, hgev⟩ := Microlocal.exists_contDiff_eq_nhds_of_contDiffOn hU hf hqw
  have hev : (fun z : W ↦ g (q + j z)) =ᶠ[𝓝 w] fun z : W ↦ f (q + j z) :=
    ((continuous_const.add j.continuous).continuousAt (x := w)).tendsto.eventually hgev
  let gq : E → F := fun y ↦ g (q + y)
  have hgq : ContDiff ℝ n gq := hg.comp (contDiff_const.add contDiff_id)
  rw [← (hev.iteratedFDeriv ℝ i).eq_of_nhds, ← (hgev.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (j.norm_iteratedFDeriv_comp_right_le hgq w (by exact_mod_cast hi)).trans ?_
  rw [show iteratedFDeriv ℝ i gq (j w) = iteratedFDeriv ℝ i g (q + j w) from
    iteratedFDeriv_comp_add_left i q (j w)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)

private lemma gradient_slice_eq_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) {f : E → ℝ} {q : E} {w : W}
    (hf : DifferentiableAt ℝ f (q + w.1)) :
    ∇ (fun z : W ↦ f (q + z.1)) w = W.orthogonalProjectionOnto (∇ f (q + w.1)) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  have hcomp : HasFDerivAt (fun z : W ↦ f (q + z.1)) (fderiv ℝ f (q + w.1) ∘L W.subtypeL) w :=
    hf.hasFDerivAt.comp w ((W.subtypeL.hasFDerivAt (x := w)).const_add q)
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  exact (W.inner_orthogonalProjectionOnto_eq_of_mem_right u (∇ f (q + w.1))).symm

private lemma rpow_neg_le_of_le_mul_aux {s A B c : ℝ} (hs : 0 ≤ s) (hA : 0 < A) (hc : 0 < c)
    (hle : A ≤ c * B) : B ^ (-s) ≤ c ^ s * A ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hA hc) ((div_le_iff₀ hc).mpr (by linarith))
    (neg_nonpos.mpr hs)
  rwa [Real.div_rpow hA.le hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le, neg_neg, mul_comm] at h1

private lemma norm_fderiv_gradient_sub_zero_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : E → ℝ} {z : E} {r r₀ M₃ : ℝ}
    (hr : 0 < r) (hr_lt : r < r₀) (hM₃ : 0 ≤ M₃) (hϕ : ContDiffOn ℝ (3 : ℕ) ϕ (ball 0 r₀))
    (hϕ₃ : ∀ y ∈ ball (0 : E) r₀, ‖iteratedFDeriv ℝ 3 ϕ y‖ ≤ M₃) (hz : z ∈ closedBall 0 r) :
    ‖fderiv ℝ (∇ ϕ) z - fderiv ℝ (∇ ϕ) 0‖ ≤ M₃ * r := by
  have hsub : closedBall (0 : E) r ⊆ ball 0 r₀ := closedBall_subset_ball hr_lt
  have hgc2 : ContDiffOn ℝ (2 : ℕ) (∇ ϕ) (ball 0 r₀) := fun y hy ↦
    ((hϕ.contDiffAt (isOpen_ball.mem_nhds hy)).gradient_right (by norm_cast)).contDiffWithinAt
  have hmvt := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ ((hgc2.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).fderiv_right
      (m := 1) (by norm_cast)).differentiableAt one_ne_zero)
    (fun w hw ↦ by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv,
        Microlocal.norm_iteratedFDeriv_gradient_eq]
      exact hϕ₃ w (hsub hw)) (mem_closedBall_self hr.le) hz
  exact hmvt.trans
    (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall_zero_iff] using hz) hM₃)

private lemma exists_graphOscillatoryIntegral_nonstationary_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {r₀ r Bϕ A : ℝ} (hr : 0 < r) (hBϕ0 : 0 ≤ Bϕ) (hA : 0 < A)
    (hcb_ball : closedBall (0 : E) r ⊆ ball 0 r₀) :
    ∃ C > 0, ∀ {ϕ : E → ℝ} {a : E → ℂ},
      ContDiffOn ℝ (k + 2 : ℕ) ϕ (ball 0 r₀) →
      (∀ j ≤ k + 2, ∀ y ∈ ball (0 : E) r₀, ‖iteratedFDeriv ℝ j ϕ y‖ ≤ Bϕ) →
      ContDiff ℝ k a → tsupport a ⊆ closedBall 0 r →
      (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
      ∀ {x' : E} {xN : ℝ}, 2 * (Bϕ + 1) < ‖x'‖ + |xN| → 2 * (Bϕ + 1) * |xN| < ‖x'‖ →
        ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤
          C * (1 + ‖x'‖ + |xN|) ^ (-((k : ℝ) / 2)) := by
  obtain ⟨C_ns, hCns0, hCns⟩ :=
    Microlocal.exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound
      (E := E) k (B := Bϕ + 1) (c₀ := 1 / 2) (R := r) (A := A) (by positivity) (by positivity) hr hA
  refine ⟨(3 : ℝ) ^ ((k : ℝ) / 2) * C_ns, by positivity,
    fun {ϕ a} hϕ hϕB ha ha_supp ha_jet {x' xN} hlow hns ↦ ?_⟩
  let M₁ : ℝ := Bϕ + 1
  have hw1 : 1 < ‖x'‖ := by_contra fun hc ↦ by
    push Not at hc
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * M₁ by dsimp [M₁]; linarith)
      (abs_nonneg xN)
    linarith [show 1 ≤ M₁ by dsimp [M₁]; linarith]
  have hw_ne : ‖x'‖ ≠ 0 := (zero_lt_one.trans hw1).ne'
  let u : E := ‖x'‖⁻¹ • x'; let t : ℝ := ‖x'‖⁻¹ * xN
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hw_ne]
  have ht_abs : |t| ≤ 1 / (2 * M₁) := by
    rw [abs_mul, abs_inv, abs_norm, ← div_eq_inv_mul,
      div_le_div_iff₀ (zero_lt_one.trans hw1) (by positivity)]; linarith
  have ht_le_one : |t| ≤ 1 :=
    ht_abs.trans (by rw [div_le_one (by positivity)]; dsimp [M₁]; linarith)
  let Φ : E → ℝ := fun z ↦ ⟪u, z⟫_ℝ + t * ϕ z
  have hΦ_B : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ z ∈ ball (0 : E) r₀,
      ‖iteratedFDeriv ℝ j Φ z‖ ≤ Bϕ + 1 := fun j hj1 hj2 z hz ↦ by
    have hϕz_at : ContDiffAt ℝ (j : ℕ) ϕ z :=
      (hϕ.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast (by omega : j ≤ k + 2))
    change ‖iteratedFDeriv ℝ j (⇑(innerSL ℝ u) + fun w ↦ t * ϕ w) z‖ ≤ _
    rw [iteratedFDeriv_add_apply (i := j) ((innerSL ℝ u).contDiff.contDiffAt (x := z))
      (contDiffAt_const.mul hϕz_at)]
    have h1 := ((innerSL ℝ u).norm_iteratedFDeriv_le_norm hj1 z).trans
      (((innerSL ℝ).le_opNorm u).trans ((mul_le_of_le_one_left (norm_nonneg u)
        (norm_innerSL_le ℝ)).trans hu_norm.le))
    have h2 : ‖iteratedFDeriv ℝ j (fun w ↦ t * ϕ w) z‖ ≤ Bϕ := by
      change ‖iteratedFDeriv ℝ j (t • ϕ) z‖ ≤ Bϕ
      rw [iteratedFDeriv_const_smul_apply hϕz_at, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le_one).trans (hϕB j (by omega) z hz)
    exact (norm_add_le _ _).trans (by linarith)
  have hΦ_grad : ∀ z ∈ closedBall (0 : E) r, 1 / 2 ≤ ‖∇ Φ z‖ := fun z hz ↦ by
    have hϕd := (hϕ.contDiffAt (isOpen_ball.mem_nhds (hcb_ball hz))).differentiableAt
      (by norm_cast : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0)
    have hgz : ∇ Φ z = u + t • ∇ ϕ z := (hasGradientAt_iff_hasFDerivAt.mpr <|
      ((innerSL ℝ u).hasFDerivAt.add (hϕd.hasGradientAt.hasFDerivAt.const_mul t))
        |>.congr_fderiv (by ext w; simp)).gradient
    have hgB : ‖∇ ϕ z‖ ≤ Bϕ := by
      have h0 := Microlocal.norm_iteratedFDeriv_gradient_eq ϕ 0 z
      rw [norm_iteratedFDeriv_zero] at h0; exact h0 ▸ hϕB 1 (by omega) z (hcb_ball hz)
    have hgnorm : ‖t • ∇ ϕ z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul ht_abs hgB (norm_nonneg _) (by positivity)).trans ?_
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) zero_lt_two]; dsimp [M₁]; linarith
    have htri : ‖u‖ - ‖t • ∇ ϕ z‖ ≤ ‖u + t • ∇ ϕ z‖ := by
      simpa using norm_sub_norm_le u (-t • ∇ ϕ z)
    rw [hgz]; linarith [hu_norm]
  have hbd := hCns isOpen_ball hcb_ball
    ((innerSL ℝ u).contDiff.contDiffOn.add
      (contDiffOn_const.mul (hϕ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))))
    hΦ_B hΦ_grad ha ha_supp ha_jet ‖x'‖
  rw [abs_norm] at hbd
  have hrpow1 : (1 + ‖x'‖) ^ (-(k : ℝ)) ≤ (1 + ‖x'‖) ^ (-((k : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hrpow2 := rpow_neg_le_of_le_mul_aux (by positivity : 0 ≤ (k : ℝ) / 2)
    (by positivity : 0 < 1 + ‖x'‖ + |xN|) (by norm_num : (0 : ℝ) < 3)
    (by have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * M₁ by dsimp [M₁]; linarith)
          (abs_nonneg xN); linarith : 1 + ‖x'‖ + |xN| ≤ 3 * (1 + ‖x'‖))
  rw [Microlocal.graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral ϕ a x' xN hw_ne]
  exact (hbd.trans (mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) hCns0.le)).trans_eq (by ring)

private lemma norm_proj_ge_of_opNorm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    {A B : E →L[ℝ] E} {c₀ : ℝ} {w : W} (hA : c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (A w)‖)
    (hdiff : ‖B - A‖ ≤ c₀ / 2) :
    (c₀ / 2) * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (B w)‖ := by
  have herr : ‖W.orthogonalProjectionOnto ((B - A) w)‖ ≤ (c₀ / 2) * ‖w‖ :=
    (W.norm_orthogonalProjectionOnto_apply_le _).trans (((B - A).le_opNorm w.1).trans
      ((mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans_eq (by simp)))
  have htri : ‖W.orthogonalProjectionOnto (A w)‖ ≤
      ‖W.orthogonalProjectionOnto ((B - A) w)‖ + ‖W.orthogonalProjectionOnto (B w)‖ :=
    (congrArg norm (show W.orthogonalProjectionOnto (A w) =
      -W.orthogonalProjectionOnto ((B - A) w) + W.orthogonalProjectionOnto (B w) by
        simp [map_sub])).le.trans ((norm_add_le _ _).trans_eq (by rw [norm_neg]))
  linarith

private lemma slice_hessian_lower_bound_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E) {k : ℕ} (hk : 1 ≤ k)
    {r₀ r Bϕ c₀ : ℝ} (hr_pos : 0 < r) (hr_lt_r₀ : 3 * r < r₀) (hBϕ0 : 0 ≤ Bϕ) (hc₀ : 0 < c₀)
    (hr_le : r ≤ c₀ / (8 * Bϕ + 2)) {ϕ : E → ℝ} (hϕ : ContDiffOn ℝ (k + 2 : ℕ) ϕ (ball 0 r₀))
    (hϕB : ∀ j ≤ k + 2, ∀ y ∈ ball (0 : E) r₀, ‖iteratedFDeriv ℝ j ϕ y‖ ≤ Bϕ)
    (hHess : ∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w)‖)
    {q : E} (hq : ‖q‖ ≤ r) :
    ∀ w : W, (c₀ / 2) * ‖w‖ ≤ ‖fderiv ℝ (∇ fun z₁ : W ↦ ϕ (q + z₁.1)) 0 w‖ := fun w ↦ by
  have hq_ball : ∀ z₁ ∈ ball (0 : W) (2 * r), q + z₁.1 ∈ ball (0 : E) r₀ := fun z₁ hz₁ ↦ by
    have h1 : ‖z₁‖ < 2 * r := mem_ball_zero_iff.mp hz₁
    have h2 : ‖q + z₁.1‖ ≤ ‖q‖ + ‖z₁‖ := norm_add_le q z₁.1
    rw [mem_ball_zero_iff]; linarith
  have hgrad_ev : ∇ (fun z₁ : W ↦ ϕ (q + z₁.1)) =ᶠ[𝓝 (0 : W)]
      fun z₁ ↦ W.orthogonalProjectionOnto (∇ ϕ (q + z₁.1)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * r))] with z₁ hz₁
    exact gradient_slice_eq_aux W ((hϕ.contDiffAt (isOpen_ball.mem_nhds
      (hq_ball z₁ hz₁))).differentiableAt (by norm_cast : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0))
  have hq_gdiff : DifferentiableAt ℝ (∇ ϕ) q :=
    ((hϕ.contDiffAt (isOpen_ball.mem_nhds (by
      simpa [add_zero] using hq_ball 0 (mem_ball_self (by positivity))))).gradient_right
      (m := 1) (by exact_mod_cast (by omega : 2 ≤ k + 2))).differentiableAt one_ne_zero
  have hfd_eq : fderiv ℝ (∇ fun z₁ : W ↦ ϕ (q + z₁.1)) 0 =
      W.orthogonalProjectionOnto ∘L fderiv ℝ (∇ ϕ) q ∘L W.subtypeL := by
    rw [hgrad_ev.fderiv.eq_of_nhds]
    exact (W.orthogonalProjectionOnto.hasFDerivAt.comp (0 : W)
      ((by simpa using hq_gdiff.hasFDerivAt : HasFDerivAt (∇ ϕ) (fderiv ℝ (∇ ϕ) q)
        (q + W.subtypeL 0)).comp (0 : W) ((W.subtypeL.hasFDerivAt (x := 0)).const_add q))).fderiv
  rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine norm_proj_ge_of_opNorm_sub_le W (hHess w) <|
    (norm_fderiv_gradient_sub_zero_le hr_pos (by linarith) hBϕ0
      (hϕ.of_le (by exact_mod_cast (by omega : 3 ≤ k + 2))) (fun y hy ↦ hϕB 3 (by omega) y hy)
      (mem_closedBall_zero_iff.mpr hq)).trans <|
      (mul_le_mul_of_nonneg_left hr_le hBϕ0).trans <|
        (show Bϕ * (c₀ / (8 * Bϕ + 2)) ≤ (1 / 2) * c₀ by
          rw [show Bϕ * (c₀ / (8 * Bϕ + 2)) = (Bϕ / (8 * Bϕ + 2)) * c₀ by ring]
          exact mul_le_mul_of_nonneg_right
            ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)) hc₀.le).trans_eq
            (by ring)

private lemma exists_graphOscillatoryIntegral_stationary_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) {k : ℕ} (hk : 1 ≤ k) (hW_dim : Module.finrank ℝ W = k)
    {r₀ Bϕ c₀ A : ℝ} (hr₀ : 0 < r₀) (hBϕ0 : 0 ≤ Bϕ) (hc₀ : 0 < c₀) (hA : 0 < A) :
    let r : ℝ := min (r₀ / 4) (c₀ / (8 * Bϕ + 2))
    ∃ C > 0, ∀ {ϕ : E → ℝ} {a : E → ℂ},
      ContDiffOn ℝ (k + 2 : ℕ) ϕ (ball 0 r₀) →
      (∀ j ≤ k + 2, ∀ y ∈ ball (0 : E) r₀, ‖iteratedFDeriv ℝ j ϕ y‖ ≤ Bϕ) →
      (∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w)‖) →
      ContDiff ℝ k a → tsupport a ⊆ closedBall 0 r →
      (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
      ∀ {x' : E} {xN : ℝ}, 2 * (Bϕ + 1) < ‖x'‖ + |xN| → ‖x'‖ ≤ 2 * (Bϕ + 1) * |xN| →
        ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤
          C * (1 + ‖x'‖ + |xN|) ^ (-((k : ℝ) / 2)) := by
  dsimp only; set r : ℝ := min (r₀ / 4) (c₀ / (8 * Bϕ + 2)); let M₁ : ℝ := Bϕ + 1
  have hr_pos : 0 < r := lt_min (by positivity) (div_pos hc₀ (by positivity))
  have hr_lt_r₀ : 3 * r < r₀ := by have := min_le_left (r₀ / 4) (c₀ / (8 * Bϕ + 2)); linarith
  have hcb_ball : closedBall (0 : E) r ⊆ ball 0 r₀ := closedBall_subset_ball (by linarith)
  obtain ⟨C_sp, hCsp0, hCsp⟩ :=
    Microlocal.exists_norm_oscillatoryPhaseIntegral_le_of_linear_gradient_lower_bound (E := W)
      (hW_dim ▸ hk) (B := 2 * M₁ + Bϕ) (c₁ := c₀ / 8) (R := r) (A := A) (by positivity)
      (by positivity) hr_pos hA
  refine ⟨(2 * M₁ + 2) ^ ((k : ℝ) / 2) * (C_sp * volume.real (closedBall (0 : Wᗮ) r) + 1),
    by positivity, fun {ϕ a} hϕ hϕB hHess ha ha_supp ha_jet {x' xN} hlow hns ↦ ?_⟩
  have hxN_pos : 0 < |xN| := by_contra fun hc ↦ by
    push Not at hc; rw [le_antisymm hc (abs_nonneg _), mul_zero] at hns; linarith
  have hxN_ne : xN ≠ 0 := abs_pos.mp hxN_pos; let v : E := xN⁻¹ • x'
  have hv_norm : ‖v‖ ≤ 2 * M₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]; exact (inv_mul_le_iff₀ hxN_pos).mpr (by linarith)
  let T : WithLp 2 (W × Wᗮ) ≃ₗᵢ[ℝ] E := W.orthogonalDecomposition.symm
  let sliceMap : W × Wᗮ → E := fun q ↦ T (WithLp.toLp 2 q)
  have hmp : MeasurePreserving sliceMap (volume.prod volume) volume :=
    T.measurePreserving.comp (WithLp.volume_preserving_toLp W Wᗮ)
  have hslice_eq : ∀ q : W × Wᗮ, sliceMap q = q.2.1 + q.1.1 := fun q ↦ by
    simp [sliceMap, T, add_comm]
  have hslice_mem : ∀ {z₁ : W} {z₂ : Wᗮ}, z₂.1 + z₁.1 ∈ closedBall (0 : E) r →
      ‖z₁‖ ≤ r ∧ ‖z₂‖ ≤ r := fun {z₁ z₂} hmem ↦ by
    rw [← hslice_eq (z₁, z₂), mem_closedBall_zero_iff] at hmem
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmem 2
    simp only [sliceMap, T.norm_map, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd] at hsq
    exact ⟨(sq_le_sq₀ (norm_nonneg z₁) hr_pos.le).mp (by nlinarith [sq_nonneg ‖z₂‖]),
      (sq_le_sq₀ (norm_nonneg z₂) hr_pos.le).mp (by nlinarith [sq_nonneg ‖z₁‖])⟩
  let ψE : E → ℂ := fun y ↦ Complex.exp (Complex.I * (xN : ℂ) * ((⟪v, y⟫_ℝ + ϕ y : ℝ) : ℂ))
  let Ψ : E → ℂ := fun y ↦ ψE y • a y
  have hΨ_int : Integrable Ψ volume :=
    ((((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (((innerSL ℝ v).continuous.continuousOn).add hϕ.continuousOn))).cexp).smul
      ha.continuous.continuousOn).continuous_of_tsupport_subset isOpen_ball
      ((tsupport_smul_subset_right ψE a).trans (ha_supp.trans hcb_ball)))
      |>.integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
          ((subset_tsupport a).trans ha_supp)).mono (support_smul_subset_right ψE a))
  let I_slice : Wᗮ → ℂ := fun z₂ ↦ Microlocal.oscillatoryPhaseIntegral
    (fun z₁ : W ↦ ⟪v, z₂.1 + z₁.1⟫_ℝ + ϕ (z₂.1 + z₁.1)) (fun z₁ : W ↦ a (z₂.1 + z₁.1)) xN
  have hfubini : Microlocal.graphOscillatoryIntegral ϕ a x' xN = ∫ z₂ : Wᗮ, I_slice z₂ := by
    rw [Microlocal.graphOscillatoryIntegral_eq_oscillatoryPhaseIntegral ϕ a x' xN hxN_ne,
      Microlocal.oscillatoryPhaseIntegral_def, show (fun y ↦ Complex.exp
        (Complex.I * (xN : ℂ) * ((⟪v, y⟫_ℝ + (xN⁻¹ * xN) * ϕ y : ℝ) : ℂ)) • a y) = Ψ by
        ext y; simp [Ψ, ψE, inv_mul_cancel₀ hxN_ne],
      ← hmp.integral_comp ((WithLp.prodContinuousLinearEquiv 2 ℝ W Wᗮ).symm.toHomeomorph.trans
        T.toHomeomorph).measurableEmbedding Ψ,
      integral_prod_symm (fun q ↦ Ψ (sliceMap q)) (hmp.integrable_comp_of_integrable hΨ_int)]
    congr 1; ext z₂; dsimp only [I_slice]; rw [Microlocal.oscillatoryPhaseIntegral_def]
    congr 1; ext z₁; simp [Ψ, ψE, hslice_eq (z₁, z₂)]
  have hslice_int : Integrable (fun z₂ : Wᗮ ↦ ‖I_slice z₂‖) :=
    (hmp.integrable_comp_of_integrable hΨ_int).swap.integral_prod_left.norm.congr (.of_forall
      fun z₂ ↦ by dsimp only [Function.comp_apply, Prod.swap_prod_mk, I_slice]
                  rw [Microlocal.oscillatoryPhaseIntegral_def]; congr 1; congr 1; ext z₁
                  simp [Ψ, ψE, hslice_eq (z₁, z₂)])
  have hsub_norm : ‖W.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hslice_bound : ∀ z₂ : Wᗮ, ‖I_slice z₂‖ ≤
      (closedBall (0 : Wᗮ) r).indicator (fun _ ↦ C_sp * (1 + |xN|) ^ (-((k : ℝ) / 2))) z₂ := by
    intro z₂; by_cases hz₂ : z₂ ∈ closedBall (0 : Wᗮ) r
    · rw [indicator_of_mem hz₂]
      let q : E := z₂.1; let Φ₀ : W → ℝ := fun z₁ ↦ ϕ (q + z₁.1)
      let vw : W := W.orthogonalProjectionOnto v; let cv : ℝ := ⟪v, q⟫_ℝ
      let Φw : W → ℝ := fun z₁ ↦ Φ₀ z₁ + ⟪vw, z₁⟫_ℝ; let aw : W → ℂ := fun z₁ ↦ a (q + z₁.1)
      have hphase_eq : (fun z₁ : W ↦ ⟪v, q + z₁.1⟫_ℝ + ϕ (q + z₁.1)) = fun z₁ : W ↦ Φw z₁ + cv :=
        funext fun z₁ ↦ by
          have h0 := W.inner_orthogonalProjectionOnto_eq_of_mem_right z₁ v
          simp only [Φw, Φ₀, q, cv, inner_add_right]; linarith
      rw [show ‖I_slice z₂‖ = ‖Microlocal.oscillatoryPhaseIntegral Φw aw xN‖ by
        dsimp only [I_slice]; rw [hphase_eq, Microlocal.oscillatoryPhaseIntegral_def,
          Microlocal.oscillatoryPhaseIntegral_def, show (fun z₁ : W ↦ Complex.exp
            (Complex.I * (xN : ℂ) * ((Φw z₁ + cv : ℝ) : ℂ)) • aw z₁) = fun z₁ ↦ Complex.exp
              (Complex.I * (xN : ℂ) * (cv : ℂ)) • (Complex.exp
                (Complex.I * (xN : ℂ) * ((Φw z₁ : ℝ) : ℂ)) • aw z₁) by
              ext z₁; rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring,
          integral_smul, norm_smul, show Complex.I * (xN : ℂ) * (cv : ℂ) =
            ((xN * cv : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]]
      have hz₂_norm : ‖z₂‖ ≤ r := mem_closedBall_zero_iff.mp hz₂; let rW : ℝ := 2 * r
      have hq_ball : ∀ z₁ ∈ ball (0 : W) rW, q + z₁.1 ∈ ball (0 : E) r₀ := fun z₁ hz₁ ↦ by
        have h1 : ‖z₁‖ < 2 * r := mem_ball_zero_iff.mp hz₁
        have h2 : ‖q + z₁.1‖ ≤ ‖z₂‖ + ‖z₁‖ := norm_add_le z₂.1 z₁.1
        rw [mem_ball_zero_iff]; linarith
      have ⟨_, _, hlin_all⟩ :=
        Microlocal.exists_linear_gradient_lower_bound_of_hessian_lower_bound (E := W) (Φ := Φ₀)
          (p := 0) (r₀ := rW) (M₃ := Bϕ) (c₀ := c₀ / 2) (by positivity) hBϕ0 (half_pos hc₀)
          ((hϕ.of_le (by exact_mod_cast (by omega : 3 ≤ k + 2))).comp
            (contDiff_const.add W.subtypeL.contDiff).contDiffOn fun z₁ hz₁ ↦ hq_ball z₁ hz₁)
          (fun z₁ hz₁ ↦ (norm_iteratedFDeriv_slice_le_aux isOpen_ball W.subtypeL hsub_norm hϕ
            (hq_ball z₁ hz₁) (by omega)).trans (hϕB 3 (by omega) _ (hq_ball z₁ hz₁)))
          (slice_hessian_lower_bound_aux W hk hr_pos hr_lt_r₀ hBϕ0 hc₀ (min_le_right _ _)
            hϕ hϕB hHess (by simpa [q] using hz₂_norm))
      obtain ⟨z₁_0, _, hgrad_lb_W⟩ := hlin_all vw
      rw [show min (rW / 2) ((c₀ / 2) / (4 * Bϕ + 1)) = r by
        dsimp [r, rW]; rw [mul_div_cancel_left₀ _ two_ne_zero,
          show (c₀ / 2) / (4 * Bϕ + 1) = c₀ / (8 * Bϕ + 2) by field_simp; ring,
          min_assoc, min_self]] at hgrad_lb_W
      have hΦw_B : ∀ j, 1 ≤ j → j ≤ Module.finrank ℝ W + 1 → ∀ z₁ ∈ ball (0 : W) rW,
          ‖iteratedFDeriv ℝ j Φw z₁‖ ≤ 2 * M₁ + Bϕ := fun j hj1 hj2 z₁ hz₁ ↦ by
        rw [hW_dim] at hj2
        have hΦ₀_at : ContDiffAt ℝ (j : ℕ) Φ₀ z₁ :=
          (((hϕ.of_le (by exact_mod_cast (by omega : j ≤ k + 2))).comp
            (contDiff_const.add W.subtypeL.contDiff).contDiffOn
            fun y hy ↦ hq_ball y hy).contDiffAt (isOpen_ball.mem_nhds hz₁))
        change ‖iteratedFDeriv ℝ j (Φ₀ + ⇑(innerSL ℝ vw)) z₁‖ ≤ _
        rw [iteratedFDeriv_add_apply (i := j) hΦ₀_at ((innerSL ℝ vw).contDiff.contDiffAt (x := z₁))]
        have h1 : ‖iteratedFDeriv ℝ j Φ₀ z₁‖ ≤ Bϕ :=
          (norm_iteratedFDeriv_slice_le_aux isOpen_ball W.subtypeL hsub_norm hϕ
            (hq_ball z₁ hz₁) (by omega)).trans (hϕB j (by omega) _ (hq_ball z₁ hz₁))
        have h2 := ((innerSL ℝ vw).norm_iteratedFDeriv_le_norm hj1 z₁).trans
          (((innerSL ℝ).le_opNorm vw).trans ((mul_le_of_le_one_left (norm_nonneg vw)
            (norm_innerSL_le ℝ)).trans ((W.norm_orthogonalProjectionOnto_apply_le _).trans
              hv_norm)))
        exact (norm_add_le _ _).trans (by linarith)
      have hres := hCsp isOpen_ball (closedBall_subset_ball (by dsimp [rW]; linarith)) z₁_0
        (hW_dim ▸ (((hϕ.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2))).comp
          (contDiff_const.add W.subtypeL.contDiff).contDiffOn
          (fun z₁ hz₁ ↦ hq_ball z₁ hz₁)).add (innerSL ℝ vw).contDiff.contDiffOn))
        hΦw_B (fun z₁ hz₁ ↦ by
          have h := hgrad_lb_W z₁ hz₁; rwa [show (c₀ / 2) / 4 = c₀ / 8 by ring] at h)
        (hW_dim ▸ ha.comp (contDiff_const.add W.subtypeL.contDiff))
        ((tsupport_comp_subset_preimage a (continuous_const.add W.subtypeL.continuous)).trans
          fun z₁ hz₁ ↦ mem_closedBall_zero_iff.mpr (hslice_mem (ha_supp hz₁)).1)
        (fun j hj z₁ ↦ (norm_iteratedFDeriv_slice_le_aux isOpen_univ W.subtypeL hsub_norm
          ha.contDiffOn (mem_univ _) (hW_dim ▸ hj)).trans (ha_jet j (hW_dim ▸ hj) (q + z₁.1))) xN
      rwa [hW_dim, show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring] at hres
    · rw [indicator_of_notMem hz₂]
      have haw_zero : (fun z₁ : W ↦ a (z₂.1 + z₁.1)) = 0 := funext fun z₁ ↦ by_contra fun hne ↦
        (not_le_of_gt (by simpa [mem_closedBall_zero_iff] using hz₂))
          (hslice_mem (ha_supp (subset_tsupport a hne))).2
      dsimp [I_slice]; rw [haw_zero, Microlocal.oscillatoryPhaseIntegral_zero_amp, norm_zero]
  have hint_Wperp : ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤
      (C_sp * volume.real (closedBall (0 : Wᗮ) r)) * (1 + |xN|) ^ (-((k : ℝ) / 2)) := by
    rw [hfubini]
    refine ((norm_integral_le_integral_norm I_slice).trans
      (integral_mono hslice_int ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (isCompact_closedBall (0 : Wᗮ) r).measure_lt_top.ne))
        hslice_bound)).trans_eq ?_
    rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]; ring
  have hrpow_xN := rpow_neg_le_of_le_mul_aux (by positivity : 0 ≤ (k : ℝ) / 2)
    (by positivity : 0 < 1 + ‖x'‖ + |xN|) (by positivity : 0 < 2 * M₁ + 2)
    (by nlinarith [show 0 < M₁ by positivity, abs_nonneg xN] :
      1 + ‖x'‖ + |xN| ≤ (2 * M₁ + 2) * (1 + |xN|))
  exact (hint_Wperp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity))).trans <|
      (mul_le_mul_of_nonneg_left hrpow_xN (by positivity)).trans_eq (by ring)

/-- Uniform-in-phase partial-rank graph oscillatory integral bound centered at `0`. -/
private theorem exists_norm_graphOscillatoryIntegral_le_uniform {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (W : Submodule ℝ E) {k : ℕ} (hk : 1 ≤ k)
    (hW_dim : Module.finrank ℝ W = k) {r₀ Bϕ c₀ A : ℝ}
    (hr₀ : 0 < r₀) (hBϕ0 : 0 ≤ Bϕ) (hc₀ : 0 < c₀) (hA : 0 < A) :
    let r : ℝ := min (r₀ / 4) (c₀ / (8 * Bϕ + 2))
    0 < r ∧ closedBall (0 : E) r ⊆ ball 0 r₀ ∧
      ∃ C > 0, ∀ {ϕ : E → ℝ} {a : E → ℂ},
        ContDiffOn ℝ (k + 2 : ℕ) ϕ (ball 0 r₀) →
        (∀ j ≤ k + 2, ∀ y ∈ ball (0 : E) r₀, ‖iteratedFDeriv ℝ j ϕ y‖ ≤ Bϕ) →
        (∀ w : W, c₀ * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ ϕ) 0 w)‖) →
        ContDiff ℝ k a → tsupport a ⊆ closedBall 0 r →
        (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ A) →
        ∀ (x' : E) (xN : ℝ),
          ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤
            C * (1 + ‖x'‖ + |xN|) ^ (-(k : ℝ) / 2) := by
  dsimp only; set r : ℝ := min (r₀ / 4) (c₀ / (8 * Bϕ + 2))
  have hr_pos : 0 < r := lt_min (by positivity) (div_pos hc₀ (by positivity))
  have hcb_ball : closedBall (0 : E) r ⊆ ball 0 r₀ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_graphOscillatoryIntegral_nonstationary_bound (k := k) hr_pos hBϕ0 hA hcb_ball
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    exists_graphOscillatoryIntegral_stationary_bound W hk hW_dim hr₀ hBϕ0 hc₀ hA
  let s : ℝ := (k : ℝ) / 2
  let C₁ : ℝ := (2 * (Bϕ + 1) + 1) ^ s * (A * volume.real (closedBall (0 : E) r) + 1)
  refine ⟨hr_pos, hcb_ball, C₁ + C₂ + C₃, by positivity,
    fun {ϕ a} hϕ hϕB hHess ha ha_supp ha_jet x' xN ↦ ?_⟩
  rw [show -(k : ℝ) / 2 = -s by dsimp [s]; ring]
  by_cases hlow : ‖x'‖ + |xN| ≤ 2 * (Bϕ + 1)
  · have hK : IsCompact (closedBall (0 : E) r) := isCompact_closedBall 0 r
    have hI : ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤
        A * volume.real (closedBall (0 : E) r) :=
      (Microlocal.norm_graphOscillatoryIntegral_le_integral_norm ϕ a x' xN).trans <|
        (integral_mono (ha.continuous.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK
            ((subset_tsupport a).trans ha_supp)).norm)
          ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
            (integrableOn_const (C := A) hK.measure_lt_top.ne)) fun y ↦ by
            by_cases hy : y ∈ tsupport a
            · simpa [indicator_of_mem (ha_supp hy)] using ha_jet 0 (Nat.zero_le k) y
            · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
              exact indicator_apply_nonneg fun _ ↦ hA.le).trans_eq <| by
          rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const,
            smul_eq_mul, mul_comm]
    have hrpow := rpow_neg_le_of_le_mul_aux (by positivity : 0 ≤ s)
      (by positivity : 0 < 1 + ‖x'‖ + |xN|) (by positivity : 0 < 2 * (Bϕ + 1) + 1)
      (by linarith : 1 + ‖x'‖ + |xN| ≤ (2 * (Bϕ + 1) + 1) * 1)
    rw [Real.one_rpow] at hrpow
    have h1 : ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤ C₁ * (1 + ‖x'‖ + |xN|) ^ (-s) :=
      ((by linarith : ‖Microlocal.graphOscillatoryIntegral ϕ a x' xN‖ ≤
        (A * volume.real (closedBall (0 : E) r) + 1) * 1).trans
          (mul_le_mul_of_nonneg_left hrpow (by positivity))).trans_eq (by dsimp [C₁]; ring)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · push Not at hlow
    by_cases hns : 2 * (Bϕ + 1) * |xN| < ‖x'‖
    · exact (hC₂ hϕ hϕB ha ha_supp ha_jet hlow hns).trans
        (mul_le_mul_of_nonneg_right (by linarith [show 0 < C₁ by positivity]) (by positivity))
    · exact (hC₃ hϕ hϕB hHess ha ha_supp ha_jet hlow (not_lt.mp hns)).trans
        (mul_le_mul_of_nonneg_right (by linarith [show 0 < C₁ by positivity]) (by positivity))

end UniformGraphOscillatory

/-! ### Section 5: Littman Decay Theorems (Fixed Level and Uniform-in-Level) -/

section LittmanDecay

private lemma norm_le_dropLastCoord_add_abs_last {N : ℕ} (hN : 1 ≤ N)
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ≤ ‖dropLastCoord (Q.symm x)‖ + |(Q.symm x) ⟨N - 1, by omega⟩| := by
  rw [← Q.symm.norm_map x, ← (appendCoordL2 hN).symm.norm_map, appendCoordL2_symm_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, add_sq]
  nlinarith [norm_nonneg (dropLastCoord (Q.symm x)), abs_nonneg ((Q.symm x) ⟨N - 1, by omega⟩)]

private lemma norm_dropLastCoord_le {N : ℕ} (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖dropLastCoord x‖ ≤ ‖x‖ := by
  rw [← (appendCoordL2 hN).symm.norm_map x, appendCoordL2_symm_apply]
  exact WithLp.norm_snd_le (x := WithLp.toLp 2 (x ⟨N - 1, by omega⟩, dropLastCoord x))

/-- Polymorphic helper: for `ϕ : E' → ℝ → ℝ` smooth on `ball 0 r × Ioo (-δ) δ`, the horizontal
derivative `D₁ (y, τ) = fderiv ℝ (ϕ · τ) y` is smooth and the slice Hessian at `0` is continuous
in `τ` at `0`. Kept polymorphic over `E'` to avoid unfolding `WithLp`. -/
private lemma smooth_slice_fderiv_and_hessian_continuousAt {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {ϕ : E' → ℝ → ℝ}
    (hϕ : ContDiffOn ℝ ∞ ϕ.uncurry (ball 0 r ×ˢ Ioo (-δ) δ)) :
    let D1 : E' × ℝ → E' →L[ℝ] ℝ :=
      fun q ↦ (fderiv ℝ ϕ.uncurry q).comp (ContinuousLinearMap.inl ℝ E' ℝ)
    ContDiffOn ℝ ∞ D1 (ball 0 r ×ˢ Ioo (-δ) δ) ∧
    (∀ τ ∈ Ioo (-δ) δ, ∀ y ∈ ball (0 : E') r, fderiv ℝ (fun z : E' ↦ ϕ z τ) y = D1 (y, τ)) ∧
    ContinuousAt (fun τ : ℝ ↦ fderiv ℝ (∇ (fun z : E' ↦ ϕ z τ)) 0) 0 := by
  intro D1; have hbox : IsOpen (ball (0 : E') r ×ˢ Ioo (-δ) δ) := isOpen_ball.prod isOpen_Ioo
  have hD1_cd : ContDiffOn ℝ ∞ D1 (ball 0 r ×ˢ Ioo (-δ) δ) :=
    (hbox.contDiffOn_iff.mpr fun q hq ↦
      (hϕ.contDiffAt (hbox.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).clm_comp contDiffOn_const
  have hD1_fd : ∀ τ ∈ Ioo (-δ) δ, ∀ y ∈ ball (0 : E') r,
      HasFDerivAt (fun z : E' ↦ ϕ z τ) (D1 (y, τ)) y := fun τ hτ y hy ↦ by
    have hdiff := (hϕ.contDiffAt (hbox.mem_nhds
      (show (y, τ) ∈ ball (0 : E') r ×ˢ Ioo (-δ) δ from ⟨hy, hτ⟩))).differentiableAt (by simp)
    have hp : HasFDerivAt (fun z : E' ↦ (z, τ)) (ContinuousLinearMap.inl ℝ E' ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const τ y)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hdiff.hasFDerivAt.comp y hp
  let H_op : E' × ℝ → E' →L[ℝ] E' := fun q ↦
    (InnerProductSpace.toDual ℝ E').symm.toContinuousLinearMap.comp
      ((fderiv ℝ D1 q).comp (ContinuousLinearMap.inl ℝ E' ℝ))
  have hH_ev : (fun τ : ℝ ↦ fderiv ℝ (∇ (fun z : E' ↦ ϕ z τ)) 0) =ᶠ[𝓝 0]
      fun τ : ℝ ↦ H_op (0, τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with τ hτ
    have hev : ∇ (fun z : E' ↦ ϕ z τ) =ᶠ[𝓝 (0 : E')]
        fun z ↦ (InnerProductSpace.toDual ℝ E').symm (D1 (z, τ)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hD1_fd τ hτ z hz)).gradient
    rw [hev.fderiv.eq_of_nhds]
    have hD1_at := hD1_cd.contDiffAt (hbox.mem_nhds
      (show ((0 : E'), τ) ∈ ball (0 : E') r ×ˢ Ioo (-δ) δ from ⟨mem_ball_self hr, hτ⟩))
    have hp : HasFDerivAt (fun z : E' ↦ (z, τ)) (ContinuousLinearMap.inl ℝ E' ℝ) (0 : E') :=
      (hasFDerivAt_id (0 : E')).prodMk (hasFDerivAt_const τ (0 : E'))
    exact ((InnerProductSpace.toDual ℝ E').symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E')
      ((hD1_at.differentiableAt (by simp)).hasFDerivAt.comp (0 : E') hp)).fderiv
  have hH_cont : ContinuousOn H_op (ball 0 r ×ˢ Ioo (-δ) δ) :=
    (contDiffOn_const.clm_comp ((hbox.contDiffOn_iff.mpr fun q hq ↦
      (hD1_cd.contDiffAt (hbox.mem_nhds hq)).fderiv_right (m := ∞)
        (by simp)).clm_comp contDiffOn_const)).continuousOn
  exact ⟨hD1_cd, fun τ hτ y hy ↦ (hD1_fd τ hτ y hy).fderiv,
    ((hH_cont.continuousAt (hbox.mem_nhds
      (show ((0 : E'), (0 : ℝ)) ∈ ball 0 r ×ˢ Ioo (-δ) δ from
        ⟨mem_ball_self hr, neg_lt_zero.mpr hδ, hδ⟩))).comp
        (continuousAt_const.prodMk continuousAt_id)).congr hH_ev.symm⟩

private lemma prod_left_slice_jet_aux {E' F : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r δ r₀ : ℝ} {k : ℕ} {f : E' × ℝ → F} {M : ℝ} (hr₀_lt : r₀ < r)
    (hf : ContDiffOn ℝ (k : ℕ) f (ball 0 r ×ˢ Ioo (-δ) δ)) {τ : ℝ} (hτ : τ ∈ Ioo (-δ) δ)
    (hM : ∀ j ≤ k, ∀ y ∈ closedBall (0 : E') r₀, ‖iteratedFDeriv ℝ j f (y, τ)‖ ≤ M) :
    ∀ j ≤ k, ∀ y ∈ ball (0 : E') r₀, ‖iteratedFDeriv ℝ j (fun z : E' ↦ f (z, τ)) y‖ ≤ M := by
  intro j hj y hy
  let e : WithLp 2 (E' × ℝ) ≃L[ℝ] E' × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E' ℝ
  obtain ⟨g0, hg0, hg0_ev⟩ := Microlocal.exists_contDiff_eq_nhds_of_contDiffOn
    ((isOpen_ball.prod isOpen_Ioo).preimage e.continuous)
    (hf.comp e.contDiff.contDiffOn fun _ h ↦ h)
    (show e.symm (y, τ) ∈ e ⁻¹' (ball (0 : E') r ×ˢ Ioo (-δ) δ) by
      simpa using ⟨mem_ball_zero_iff.mp (ball_subset_ball hr₀_lt.le hy), hτ⟩)
  let g : E' × ℝ → F := fun q ↦ g0 (e.symm q)
  have hgev : g =ᶠ[𝓝 (y, τ)] f := by
    filter_upwards [e.symm.continuous.continuousAt.tendsto.eventually hg0_ev] with q hq
    simpa [g] using hq
  have hev : (fun z : E' ↦ g (z, τ)) =ᶠ[𝓝 y] fun z : E' ↦ f (z, τ) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := y)).tendsto.eventually hgev
  rw [← (hev.iteratedFDeriv ℝ j).eq_of_nhds]
  have hinl : ‖ContinuousLinearMap.inl ℝ E' ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  let gq : E' × ℝ → F := fun q ↦ g (((0 : E'), τ) + q)
  have hgq : ContDiff ℝ (k : ℕ) gq :=
    (hg0.comp e.symm.contDiff).comp (contDiff_const.add contDiff_id)
  have h1 := (ContinuousLinearMap.inl ℝ E' ℝ).norm_iteratedFDeriv_comp_right_le hgq y
    (by exact_mod_cast hj)
  rw [show gq ∘ ⇑(ContinuousLinearMap.inl ℝ E' ℝ) = fun z ↦ g (z, τ) by ext z; simp [gq],
      show iteratedFDeriv ℝ j gq (ContinuousLinearMap.inl ℝ E' ℝ y) = iteratedFDeriv ℝ j g (y, τ) by
        rw [iteratedFDeriv_comp_add_left j ((0 : E'), τ)]; congr 1; ext <;> simp,
      (hgev.iteratedFDeriv ℝ j).eq_of_nhds] at h1
  exact (h1.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hinl))).trans (hM j hj y (ball_subset_closedBall hy))

private lemma contDiff_and_jet_of_ext_ball_zero {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] {r δ r₀ ε M : ℝ} [DecidablePred (· ∈ ball (0 : E') r₀)]
    {k : ℕ} {f : E' × ℝ → ℂ} (hε : ε < r₀) (hr₀_lt : r₀ < r) (hM0 : 0 ≤ M)
    (hf : ContDiffOn ℝ (k : ℕ) f (ball 0 r ×ˢ Ioo (-δ) δ)) {τ : ℝ} (hτ : τ ∈ Ioo (-δ) δ)
    (hzero : ∀ y : E', ε ≤ ‖y‖ → y ∈ ball (0 : E') r₀ → f (y, τ) = 0)
    (hM : ∀ j ≤ k, ∀ y ∈ closedBall (0 : E') r₀, ‖iteratedFDeriv ℝ j f (y, τ)‖ ≤ M) :
    let g : E' → ℂ := fun y ↦ if y ∈ ball (0 : E') r₀ then f (y, τ) else 0
    ContDiff ℝ k g ∧ ∀ j ≤ k, ∀ y : E', ‖iteratedFDeriv ℝ j g y‖ ≤ M + 1 := by
  intro g
  have hev_in : ∀ {y : E'}, ‖y‖ < r₀ → g =ᶠ[𝓝 y] fun z ↦ f (z, τ) := fun {y} hy ↦ by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hev_out : ∀ {y : E'}, r₀ ≤ ‖y‖ → g =ᶠ[𝓝 y] fun _ ↦ (0 : ℂ) := fun {y} hy ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hε.trans_le hy)] with z h
    dsimp only [g]; split_ifs with hzr; exacts [hzero z h.le hzr, rfl]
  refine ⟨contDiff_iff_contDiffAt.mpr fun y ↦ ?_, fun j hj y ↦ ?_⟩
  · by_cases hy : ‖y‖ < r₀
    · exact ((hf.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
        (show (y, τ) ∈ ball (0 : E') r ×ˢ Ioo (-δ) δ from
          ⟨mem_ball_zero_iff.mpr (hy.trans hr₀_lt), hτ⟩))).comp y
        (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq (hev_in hy)
    · exact contDiffAt_const.congr_of_eventuallyEq (hev_out (not_lt.mp hy))
  · by_cases hy : ‖y‖ < r₀
    · rw [((hev_in hy).iteratedFDeriv ℝ j).eq_of_nhds]
      exact (prod_left_slice_jet_aux hr₀_lt hf hτ hM j hj y (mem_ball_zero_iff.mpr hy)).trans
        (by linarith)
    · rw [((hev_out (not_lt.mp hy)).iteratedFDeriv ℝ j).eq_of_nhds]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp; linarith
      · rw [iteratedFDeriv_const_of_ne hj0]; simp; linarith

/-- Local uniform-in-level Littman decay around a single regular curved point `ξ₀ ∈ F ⁻¹' {0}`. -/
private theorem exists_local_uniform_surfaceFourierTransform_decay {N k : ℕ}
    (hN : 2 ≤ N) (hk : 1 ≤ k) {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {ξ₀ : EuclideanSpace ℝ (Fin N)} (hF0 : F ξ₀ = 0) (hgrad : gradient F ξ₀ ≠ 0)
    (hcurv : k ≤ principalCurvatureCount F ξ₀) :
    ∃ (ε δ₀ : ℝ), 0 < ε ∧ 0 < δ₀ ∧ (∀ ξ ∈ ball ξ₀ ε, gradient F ξ ≠ 0) ∧
      ∀ a : EuclideanSpace ℝ (Fin N) → ℂ, ContDiff ℝ ∞ a → tsupport a ⊆ ball ξ₀ ε →
        (∀ τ ∈ Icc (-δ₀) δ₀, IntegrableOn a (F ⁻¹' {τ}) μHE[N - 1]) ∧
        ∃ C > 0, ∀ τ ∈ Icc (-δ₀) δ₀, ∀ x : EuclideanSpace ℝ (Fin N),
          ‖surfaceFourierTransform F τ a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := by
  classical
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Q, r, δ, _, _, ϕ, hr_pos, hδ_pos, _, _, _, hϕ_cd, _, _, hsol,
    ⟨ε_u, hε_u_pos, huniq⟩, _, _, hrank_eq⟩ := exists_local_parametric_graph hN hF hF0 hgrad
  obtain ⟨ε_g, hε_g_pos, hε_g⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (hF.fderiv_right (m := 1) (by simp)).continuous)) ξ₀ hgrad
  have hbox_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r ×ˢ Ioo (-δ) δ) :=
    isOpen_ball.prod isOpen_Ioo
  have hϕ_slice_cd : ∀ τ ∈ Ioo (-δ) δ,
      ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ϕ y τ) (ball 0 r) :=
    fun τ hτ ↦ hϕ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun y hy ↦ ⟨hy, hτ⟩
  obtain ⟨W, c_H, hW_dim, hcH_pos, hHess0⟩ :=
    Microlocal.exists_subspace_hessian_lower_bound_of_finrank_range hk
      (((hϕ_slice_cd 0 ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).of_le (by simp)) (hrank_eq.symm ▸ hcurv)
  obtain ⟨hD1_cd, hD1_eq, hH_at0⟩ :=
    smooth_slice_fderiv_and_hessian_continuousAt hr_pos hδ_pos hϕ_cd
  obtain ⟨δ_H, hδH_pos, hδH_ball⟩ := Metric.continuousAt_iff.mp hH_at0 (c_H / 2) (half_pos hcH_pos)
  let δ₀ : ℝ := min (δ / 2) (δ_H / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (half_pos hδH_pos)
  have hδ₀_lt : ∀ τ ∈ Icc (-δ₀) δ₀, τ ∈ Ioo (-δ) δ := fun τ hτ ↦
    ⟨by linarith [hτ.1, min_le_left (δ / 2) (δ_H / 2)],
     by linarith [hτ.2, min_le_left (δ / 2) (δ_H / 2)]⟩
  have hHess_unif : ∀ τ ∈ Icc (-δ₀) δ₀, ∀ w : W,
      (c_H / 2) * ‖w‖ ≤ ‖W.orthogonalProjectionOnto (fderiv ℝ (∇ (fun y ↦ ϕ y τ)) 0 w)‖ :=
    fun τ hτ w ↦ norm_proj_ge_of_opNorm_sub_le W (hHess0 w) (le_of_lt <| by
      rw [← dist_eq_norm]; refine hδH_ball ?_; rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hτ).trans_lt (by linarith [min_le_right (δ / 2) (δ_H / 2)]))
  let r₀ : ℝ := r / 2; have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hK_box_sub : closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r₀ ×ˢ Icc (-δ₀) δ₀ ⊆
      ball 0 r ×ˢ Ioo (-δ) δ :=
    prod_mono (closedBall_subset_ball (half_lt_self hr_pos)) fun τ hτ ↦ hδ₀_lt τ hτ
  have hϕ_k2 : ContDiffOn ℝ (k + 2 : ℕ) ϕ.uncurry (ball 0 r ×ˢ Ioo (-δ) δ) :=
    hϕ_cd.of_le (by simp : ((k + 2 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  obtain ⟨Bϕ, hBϕ0, hϕB_box⟩ := hϕ_k2.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    hbox_open ((isCompact_closedBall 0 r₀).prod isCompact_Icc) hK_box_sub
  let r_unif : ℝ := min (r₀ / 4) ((c_H / 2) / (8 * Bϕ + 2))
  have hr_unif_pos : 0 < r_unif := by positivity
  have hr_unif_lt : r_unif < r₀ := (min_le_left _ _).trans_lt (by linarith)
  let ε : ℝ := min (min ε_u ε_g) (r_unif / 2)
  have hε_le_r : ε ≤ r_unif / 2 := min_le_right _ _
  have hε_lt_r₀ : ε < r₀ := hε_le_r.trans_lt (by linarith [hr_unif_lt, hr_unif_pos])
  refine ⟨ε, δ₀, lt_min (lt_min hε_u_pos hε_g_pos) (half_pos hr_unif_pos), hδ₀_pos,
    fun ξ hξ ↦ hε_g (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hξ),
    fun a ha ha_supp ↦ ?_⟩
  let D1 : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → EuclideanSpace ℝ (Fin (N - 1)) →L[ℝ] ℝ :=
    fun q ↦ (fderiv ℝ ϕ.uncurry q).comp (ContinuousLinearMap.inl ℝ _ ℝ)
  let b_raw : EuclideanSpace ℝ (Fin (N - 1)) × ℝ → ℂ := fun q ↦
    (Real.sqrt (1 + ‖D1 q‖ ^ 2) : ℂ) * a (ξ₀ + Q (appendCoord (N := N) q.1 (ϕ.uncurry q)))
  have hb_raw_cd : ContDiffOn ℝ ∞ b_raw (ball 0 r ×ˢ Ioo (-δ) δ) := by
    have hnorm_sq : ContDiffOn ℝ ∞ (fun q ↦ 1 + ‖D1 q‖ ^ 2) (ball 0 r ×ˢ Ioo (-δ) δ) :=
      ((contDiffOn_const (c := (1 : ℝ))).add ((contDiff_id.norm_sq ℝ).comp_contDiffOn
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N - 1)))).symm.toContinuousLinearMap
          |>.contDiff.comp_contDiffOn hD1_cd))).congr fun _ _ ↦ by simp [D1]
    have hsqrt : ContDiffOn ℝ ∞ (fun q ↦ Real.sqrt (1 + ‖D1 q‖ ^ 2)) (ball 0 r ×ˢ Ioo (-δ) δ) :=
      fun q hq ↦
        ((hnorm_sq.contDiffAt (hbox_open.mem_nhds hq)).sqrt (by positivity)).contDiffWithinAt
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hsqrt).mul (ha.comp_contDiffOn
      (contDiffOn_const.add (Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((appendCoordEquiv hN1).contDiff.comp_contDiffOn (contDiffOn_fst.prodMk hϕ_cd)))))
  let b_ext : ℝ → EuclideanSpace ℝ (Fin (N - 1)) → ℂ :=
    fun τ y ↦ if y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₀ then b_raw (y, τ) else 0
  have hb_raw_zero : ∀ τ ∈ Icc (-δ₀) δ₀, ∀ y : EuclideanSpace ℝ (Fin (N - 1)),
      ε ≤ ‖y‖ → y ∈ ball 0 r₀ → b_raw (y, τ) = 0 := fun τ _ y hy _ ↦ by
    have hdist : ε ≤ ‖(ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))) - ξ₀‖ := by
      rw [add_sub_cancel_left, Q.norm_map, ← appendCoordL2_toLp hN1, (appendCoordL2 hN1).norm_map]
      exact hy.trans (WithLp.norm_snd_le (x := WithLp.toLp 2 (ϕ y τ, y)))
    have hnotmem : ξ₀ + Q (appendCoord (N := N) y (ϕ y τ)) ∉ tsupport a := fun hm ↦
      not_lt_of_ge hdist (by simpa [mem_ball, dist_eq_norm] using ha_supp hm)
    simp [b_raw, image_eq_zero_of_notMem_tsupport hnotmem]
  have hb_supp : ∀ τ ∈ Icc (-δ₀) δ₀,
      tsupport (b_ext τ) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (N - 1))) r_unif := fun τ hτ ↦
    closure_minimal (fun y hy ↦ by_contra fun hnot ↦ by
      rw [mem_closedBall_zero_iff, not_le] at hnot
      refine hy ?_; dsimp only [b_ext]; split_ifs with hyr
      exacts [hb_raw_zero τ hτ y (by linarith) hyr, rfl]) isClosed_closedBall
  have hb_k : ContDiffOn ℝ (k : ℕ) b_raw (ball 0 r ×ˢ Ioo (-δ) δ) :=
    hb_raw_cd.of_le (by simp : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  obtain ⟨Mb, hMb0, hb_box⟩ := hb_k.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    hbox_open ((isCompact_closedBall 0 r₀).prod isCompact_Icc) hK_box_sub
  have hb_prop : ∀ τ ∈ Icc (-δ₀) δ₀,
      ContDiff ℝ k (b_ext τ) ∧ ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j (b_ext τ) y‖ ≤ Mb + 1 :=
    fun τ hτ ↦ contDiff_and_jet_of_ext_ball_zero hε_lt_r₀ (half_lt_self hr_pos) hMb0 hb_k
      (hδ₀_lt τ hτ) (hb_raw_zero τ hτ) fun j hj y hy ↦ hb_box j hj (y, τ) ⟨hy, hτ⟩
  have hchart_sub : ∀ τ ∈ Icc (-δ₀) δ₀,
      (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))) ''
        ball 0 r₀ ⊆ F ⁻¹' {τ} := by
    rintro τ hτ _ ⟨y, hy, rfl⟩
    exact hsol y (ball_subset_ball (half_lt_self hr_pos).le hy) τ (hδ₀_lt τ hτ)
  have hchart_cover : ∀ τ ∈ Icc (-δ₀) δ₀, ∀ ξ ∈ F ⁻¹' {τ}, a ξ ≠ 0 →
      ξ ∈ (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))) ''
        ball 0 r₀ := fun τ hτ ξ hFξ haξ ↦ by
    have hξ_ball : ξ ∈ ball ξ₀ ε := ha_supp (subset_tsupport a haξ)
    have ⟨_, hξ_eq⟩ := huniq ξ
      (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hξ_ball) τ (hδ₀_lt τ hτ) hFξ
    refine ⟨dropLastCoord (Q.symm (ξ - ξ₀)), mem_ball_zero_iff.mpr ?_, hξ_eq.symm⟩
    have h1 := (norm_dropLastCoord_le hN1 (Q.symm (ξ - ξ₀))).trans_eq (Q.symm.norm_map _)
    linarith [show ‖ξ - ξ₀‖ < ε by simpa [mem_ball, dist_eq_norm] using hξ_ball]
  have hF_meas : ∀ τ : ℝ, MeasurableSet (F ⁻¹' {τ}) := fun τ ↦
    (isClosed_singleton.preimage hF.continuous).measurableSet
  have hϕ_diff : ∀ τ ∈ Icc (-δ₀) δ₀, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₀,
      DifferentiableAt ℝ (fun z ↦ ϕ z τ) y := fun τ hτ y hy ↦
    ((hϕ_slice_cd τ (hδ₀_lt τ hτ)).contDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hr_pos).le hy))).differentiableAt
        (by simp)
  have hint : ∀ τ ∈ Icc (-δ₀) δ₀, IntegrableOn a (F ⁻¹' {τ}) μHE[N - 1] := fun τ hτ ↦ by
    let chart := fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ₀ + Q (appendCoord (N := N) y (ϕ y τ))
    have himg_meas : MeasurableSet (chart '' ball 0 r₀) :=
      measurableSet_localGraph_image hN1 ξ₀ Q isOpen_ball.measurableSet (hϕ_diff τ hτ)
    have hint_img : IntegrableOn a (chart '' ball 0 r₀) μHE[N - 1] := by
      rw [integrableOn_localGraph_image_iff hN1 ξ₀ Q isOpen_ball.measurableSet (hϕ_diff τ hτ)]
      refine (((hb_prop τ hτ).1.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_unif)
          ((subset_tsupport _).trans (hb_supp τ hτ)))).integrableOn).congr_fun
        (fun y hy ↦ by
          simp only [b_ext, hy, ↓reduceIte, b_raw, Complex.real_smul, D1,
            hD1_eq τ (hδ₀_lt τ hτ) y (ball_subset_ball (half_lt_self hr_pos).le hy)]; rfl)
        isOpen_ball.measurableSet
    rw [← integrable_indicator_iff (hF_meas τ)]
    rw [← integrable_indicator_iff himg_meas] at hint_img
    refine hint_img.congr (.of_forall fun ξ ↦ ?_)
    by_cases h1 : ξ ∈ chart '' ball 0 r₀
    · rw [indicator_of_mem h1, indicator_of_mem (hchart_sub τ hτ h1)]
    · rw [indicator_of_notMem h1]; by_cases h2 : ξ ∈ F ⁻¹' {τ}
      · rw [indicator_of_mem h2]; by_contra hne; exact h1 (hchart_cover τ hτ ξ h2 (Ne.symm hne))
      · rw [indicator_of_notMem h2]
  obtain ⟨_, _, C, hC_pos, hC⟩ := exists_norm_graphOscillatoryIntegral_le_uniform W hk hW_dim
    hr₀_pos hBϕ0 (half_pos hcH_pos) (by linarith : 0 < Mb + 1)
  refine ⟨hint, C, hC_pos, fun τ hτ x ↦ ?_⟩
  have hsf := surfaceFourierTransform_eq_exp_mul_graphOscillatoryIntegral hN1 Q
    isOpen_ball.measurableSet (hϕ_diff τ hτ) (hchart_sub τ hτ) (hchart_cover τ hτ) (hF_meas τ) x
  have hb_eq : (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₀).indicator (fun y ↦
      (Real.sqrt (1 + ‖fderiv ℝ (fun z ↦ ϕ z τ) y‖ ^ 2) : ℂ) *
        a (ξ₀ + Q (appendCoord (N := N) y (ϕ y τ)))) = b_ext τ := by
    ext y; by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) r₀
    · simp only [indicator_of_mem hy, b_ext, hy, ↓reduceIte, b_raw, D1,
        hD1_eq τ (hδ₀_lt τ hτ) y (ball_subset_ball (half_lt_self hr_pos).le hy)]; rfl
    · rw [indicator_of_notMem hy]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hy).symm
  dsimp only at hsf; rw [hb_eq] at hsf
  have hbd := hC ((hϕ_slice_cd τ (hδ₀_lt τ hτ)).mono (ball_subset_ball (half_lt_self hr_pos).le)
      |>.of_le (by simp))
    (prod_left_slice_jet_aux (half_lt_self hr_pos) hϕ_k2 (hδ₀_lt τ hτ)
      fun j hj y hy ↦ hϕB_box j hj (y, τ) ⟨hy, hτ⟩)
    (hHess_unif τ hτ) (hb_prop τ hτ).1 (hb_supp τ hτ) (hb_prop τ hτ).2
    (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩)
  rw [show ‖surfaceFourierTransform F τ a x‖ =
      ‖Microlocal.graphOscillatoryIntegral (fun z ↦ ϕ z τ) (b_ext τ)
        (dropLastCoord (Q.symm x)) ((Q.symm x) ⟨N - 1, by omega⟩)‖ by
    rw [hsf, norm_mul, norm_exp_I_inner, one_mul]]
  exact hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [norm_le_dropLastCoord_add_abs_last hN1 Q x])
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith)) hC_pos.le)

private lemma tsupport_ofReal_mul_subset {E : Type*} [TopologicalSpace E] {χ : E → ℝ}
    {a : E → ℂ} {U : Set E} (hχ : tsupport χ ⊆ U) :
    tsupport (fun ξ ↦ (χ ξ : ℂ) * a ξ) ⊆ U :=
  (tsupport_mul_subset_left (f := fun ξ ↦ (χ ξ : ℂ)) (g := a)).trans <|
    (closure_minimal (fun _ hξ ↦ subset_tsupport χ (by simpa using hξ))
      (isClosed_tsupport χ)).trans hχ

/-- **Uniform-in-level Littman decay in a tubular neighborhood**: if `M = F ⁻¹' {0}` is a compact
regular level hypersurface of a smooth `F : EuclideanSpace ℝ (Fin N) → ℝ` (`2 ≤ N`) with at least
`k ≥ 1` nonzero principal curvatures on `M`, then there exist an open tubular neighborhood `U ⊇ M`
(with `gradient F ≠ 0` on `U`) and `τ₀ > 0` such that every smooth amplitude `a` with compact
support in `U` is surface-integrable on `F ⁻¹' {τ}` and satisfies
`‖surfaceFourierTransform F τ a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)` for all `τ ∈ [-τ₀, τ₀]`. -/
theorem exists_tubular_norm_surfaceFourierTransform_le {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hM_cpt : IsCompact (F ⁻¹' {0})) (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (τ₀ : ℝ),
      IsOpen U ∧ F ⁻¹' {0} ⊆ U ∧ 0 < τ₀ ∧ (∀ ξ ∈ U, gradient F ξ ≠ 0) ∧
      ∀ a : EuclideanSpace ℝ (Fin N) → ℂ,
        ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ U →
        (∀ τ ∈ Icc (-τ₀) τ₀, IntegrableOn a (F ⁻¹' {τ}) μHE[N - 1]) ∧
        ∃ C > 0, ∀ τ ∈ Icc (-τ₀) τ₀, ∀ x : EuclideanSpace ℝ (Fin N),
          ‖surfaceFourierTransform F τ a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := by
  classical
  let E := EuclideanSpace ℝ (Fin N); let M : Set E := F ⁻¹' {0}
  by_cases hM_empty : M = ∅
  · refine ⟨∅, 1, isOpen_empty, by simp [M, hM_empty], zero_lt_one, fun _ h ↦ h.elim,
      fun a _ _ ha_supp ↦ ?_⟩
    have ha0 : a = 0 := funext fun ξ ↦ by_contra fun hne ↦ ha_supp (subset_tsupport a hne)
    subst ha0
    exact ⟨fun _ _ ↦ integrableOn_zero, 1, zero_lt_one, fun _ _ _ ↦ by
      simp only [surfaceFourierTransform_zero_amp, norm_zero, one_mul]; positivity⟩
  have hloc := fun ξ : M ↦
    exists_local_uniform_surfaceFourierTransform_decay hN hk hF ξ.2 (hreg ξ.1 ξ.2) (hcurv ξ.1 ξ.2)
  let pickε : M → ℝ := fun ξ ↦ (hloc ξ).choose
  let pickδ : M → ℝ := fun ξ ↦ (hloc ξ).choose_spec.choose
  have hpickε : ∀ ξ : M, 0 < pickε ξ := fun ξ ↦ (hloc ξ).choose_spec.choose_spec.1
  have hpickδ : ∀ ξ : M, 0 < pickδ ξ := fun ξ ↦ (hloc ξ).choose_spec.choose_spec.2.1
  have hpick_reg := fun ξ : M ↦ (hloc ξ).choose_spec.choose_spec.2.2.1
  have hpick_dec := fun ξ : M ↦ (hloc ξ).choose_spec.choose_spec.2.2.2
  obtain ⟨t, ht_cover⟩ := hM_cpt.elim_finite_subcover (fun ξ : M ↦ ball ξ.1 (pickε ξ))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hpickε ⟨x, hx⟩)⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hM_empty
    obtain ⟨ξ, hξt, _⟩ := mem_iUnion₂.mp (ht_cover hx₀); exact ⟨ξ, hξt⟩
  let U : Set E := ⋃ ξ ∈ t, ball ξ.1 (pickε ξ); let τ₀ : ℝ := t.inf' ht_ne pickδ
  refine ⟨U, τ₀, isOpen_biUnion fun _ _ ↦ isOpen_ball, ht_cover,
    (Finset.lt_inf'_iff ht_ne).mpr fun ξ _ ↦ hpickδ ξ,
    fun z hz ↦ by obtain ⟨ξ, _, hzb⟩ := mem_iUnion₂.mp hz; exact hpick_reg ξ z hzb,
    fun a ha ha_cpt ha_supp ↦ ?_⟩
  have hcover_a : tsupport a ⊆ ⋃ ξ : t, ball ξ.1.1 (pickε ξ.1) := fun z hz ↦ by
    obtain ⟨ξ, hξt, hzb⟩ := mem_iUnion₂.mp (ha_supp hz); exact mem_iUnion.mpr ⟨⟨ξ, hξt⟩, hzb⟩
  obtain ⟨n, idx, ψ, W, _, hsupp_W, hψ_cd, _, hψ_supp, _, _, hψ_sum⟩ :=
    exists_smooth_partition_of_unity_of_isCompact ha_cpt.isCompact
      (fun _ : t ↦ isOpen_ball) hcover_a
  let aj : Fin n → E → ℂ := fun j z ↦ (ψ j z : ℂ) * a z
  have haj_sum : a = fun z ↦ ∑ j : Fin n, aj j z := funext fun z ↦ by
    by_cases hz : z ∈ tsupport a
    · simp only [aj, ← Finset.sum_mul, ← Complex.ofReal_sum, hψ_sum z (hsupp_W hz),
        Complex.ofReal_one, one_mul]
    · simp [aj, image_eq_zero_of_notMem_tsupport hz]
  have hpiece : ∀ j : Fin n,
      (∀ τ ∈ Icc (-τ₀) τ₀, IntegrableOn (aj j) (F ⁻¹' {τ}) μHE[N - 1]) ∧
      ∃ Cj > 0, ∀ τ ∈ Icc (-τ₀) τ₀, ∀ x : E,
        ‖surfaceFourierTransform F τ (aj j) x‖ ≤ Cj * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := fun j ↦ by
    obtain ⟨hintj, Cj, hCj_pos, hCj⟩ := hpick_dec (idx j).1 (aj j)
      ((Complex.ofRealCLM.contDiff.comp (hψ_cd j)).mul ha) (tsupport_ofReal_mul_subset (hψ_supp j))
    have hsub : Icc (-τ₀) τ₀ ⊆ Icc (-pickδ (idx j).1) (pickδ (idx j).1) :=
      Icc_subset_Icc (neg_le_neg (Finset.inf'_le pickδ (idx j).2)) (Finset.inf'_le pickδ (idx j).2)
    exact ⟨fun τ hτ ↦ hintj τ (hsub hτ), Cj, hCj_pos, fun τ hτ x ↦ hCj τ (hsub hτ) x⟩
  let Cj : Fin n → ℝ := fun j ↦ (hpiece j).2.choose
  refine ⟨fun τ hτ ↦ haj_sum ▸ integrable_finsetSum Finset.univ fun j _ ↦ (hpiece j).1 τ hτ,
    (∑ j : Fin n, Cj j) + 1, add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ (hpiece j).2.choose_spec.1.le) zero_lt_one, fun τ hτ x ↦ ?_⟩
  rw [haj_sum, surfaceFourierTransform_finset_sum Finset.univ fun j _ ↦ (hpiece j).1 τ hτ]
  calc ‖∑ j : Fin n, surfaceFourierTransform F τ (aj j) x‖
      ≤ ∑ j : Fin n, ‖surfaceFourierTransform F τ (aj j) x‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, Cj j * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
        Finset.sum_le_sum fun j _ ↦ (hpiece j).2.choose_spec.2 τ hτ x
    _ = (∑ j : Fin n, Cj j) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ j : Fin n, Cj j) + 1) * (1 + ‖x‖) ^ (-(k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Littman's Theorem on Compact Regular Level Hypersurfaces**: if `M = F ⁻¹' {0}` is compact,
regular, and has at least `k ≥ 1` nonzero principal curvatures everywhere, then for any smooth
amplitude `a` there exists `C > 0` with
`‖surfaceFourierTransform F 0 a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)`. -/
theorem exists_norm_surfaceFourierTransform_le {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F) (hM_cpt : IsCompact (F ⁻¹' {0}))
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {a : EuclideanSpace ℝ (Fin N) → ℂ} (ha : ContDiff ℝ ∞ a) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      ‖surfaceFourierTransform F 0 a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := by
  obtain ⟨U, τ₀, hU_open, hM_sub, hτ₀_pos, _, hmain⟩ :=
    exists_tubular_norm_surfaceFourierTransform_le hN hk hF hM_cpt hreg hcurv
  obtain ⟨χ, hχ_cd, hχ_cpt, hχ_supp, _, hχ_one⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hM_cpt hU_open hM_sub
  obtain ⟨_, C, hC_pos, hC⟩ := hmain (fun ξ ↦ (χ ξ : ℂ) * a ξ)
    ((Complex.ofRealCLM.contDiff.comp hχ_cd).mul ha)
    ((hχ_cpt.comp_left Complex.ofReal_zero).mul_right) (tsupport_ofReal_mul_subset hχ_supp)
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  rw [surfaceFourierTransform_congr_eqOn (b := fun ξ ↦ (χ ξ : ℂ) * a ξ)
    (isClosed_singleton.preimage hF.continuous).measurableSet
    (fun ξ hξ ↦ by simp [hχ_one ξ hξ]) x]
  exact hC 0 ⟨neg_nonpos.mpr hτ₀_pos.le, hτ₀_pos.le⟩ x

/-- **Uniform-in-level Littman decay for arbitrary smooth amplitudes under slab compactness**: if
`F ⁻¹' Icc (-τ₁) τ₁` is compact for some `τ₁ > 0` (with regularity and `≥ k` nonzero principal
curvatures on `F ⁻¹' {0}`), then for any smooth amplitude `a` there exist `τ₀, C > 0` with
`‖surfaceFourierTransform F τ a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2)` for all `τ ∈ [-τ₀, τ₀]`. -/
theorem exists_norm_surfaceFourierTransform_uniform_le_of_isCompact_slab {N k : ℕ}
    (hN : 2 ≤ N) (hk : 1 ≤ k) {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ ∞ F)
    {τ₁ : ℝ} (hτ₁ : 0 < τ₁) (hslab_cpt : IsCompact (F ⁻¹' Icc (-τ₁) τ₁))
    (hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0)
    (hcurv : HasNonzeroPrincipalCurvatures F (F ⁻¹' {0}) k)
    {a : EuclideanSpace ℝ (Fin N) → ℂ} (ha : ContDiff ℝ ∞ a) :
    ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 < C ∧ ∀ τ ∈ Icc (-τ₀) τ₀, ∀ x : EuclideanSpace ℝ (Fin N),
      ‖surfaceFourierTransform F τ a x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ) / 2) := by
  have hM_cpt : IsCompact (F ⁻¹' {0}) :=
    hslab_cpt.of_isClosed_subset (isClosed_singleton.preimage hF.continuous) fun ξ hξ ↦ by
      have : F ξ = 0 := hξ; simp [this, hτ₁.le]
  obtain ⟨U, τ_tub, hU_open, hM_sub, hτ_tub_pos, _, hmain⟩ :=
    exists_tubular_norm_surfaceFourierTransform_le hN hk hF hM_cpt hreg hcurv
  have hslab_sub : ∃ τ₀ > 0, τ₀ ≤ min τ₁ τ_tub ∧ F ⁻¹' Icc (-τ₀) τ₀ ⊆ U := by
    let K_out : Set (EuclideanSpace ℝ (Fin N)) := F ⁻¹' Icc (-τ₁) τ₁ \ U
    by_cases hK_empty : K_out = ∅
    · refine ⟨min τ₁ τ_tub, lt_min hτ₁ hτ_tub_pos, le_rfl, fun ξ hξ ↦ by_contra fun hnot ↦ ?_⟩
      have hmem : ξ ∈ K_out := ⟨⟨by linarith [hξ.1, min_le_left τ₁ τ_tub],
        by linarith [hξ.2, min_le_left τ₁ τ_tub]⟩, hnot⟩
      rwa [hK_empty] at hmem
    · obtain ⟨ξ_min, hξ_min, hmin_le⟩ := (hslab_cpt.diff hU_open).exists_isMinOn
        (Set.nonempty_iff_ne_empty.mpr hK_empty) hF.continuous.abs.continuousOn
      have hpos : 0 < |F ξ_min| := abs_pos.mpr fun h0 ↦ hξ_min.2 (hM_sub h0)
      let τ₀ : ℝ := min (min τ₁ τ_tub) (|F ξ_min| / 2)
      have hτ₀_le₁ : τ₀ ≤ τ₁ := (min_le_left _ _).trans (min_le_left _ _)
      refine ⟨τ₀, lt_min (lt_min hτ₁ hτ_tub_pos) (half_pos hpos), min_le_left _ _,
        fun ξ hξ ↦ by_contra fun hnot ↦ ?_⟩
      have hle : |F ξ_min| ≤ |F ξ| := hmin_le ⟨⟨by linarith [hξ.1], by linarith [hξ.2]⟩, hnot⟩
      linarith [abs_le.mpr hξ, min_le_right (min τ₁ τ_tub) (|F ξ_min| / 2)]
  obtain ⟨τ₀, hτ₀_pos, hτ₀_le, hτ₀_sub⟩ := hslab_sub
  have hK₀_cpt : IsCompact (F ⁻¹' Icc (-τ₀) τ₀) :=
    hslab_cpt.of_isClosed_subset (isClosed_Icc.preimage hF.continuous) fun ξ hξ ↦
      ⟨by linarith [hξ.1, hτ₀_le.trans (min_le_left τ₁ τ_tub)],
       by linarith [hξ.2, hτ₀_le.trans (min_le_left τ₁ τ_tub)]⟩
  obtain ⟨χ, hχ_cd, hχ_cpt, hχ_supp, _, hχ_one⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hK₀_cpt hU_open hτ₀_sub
  obtain ⟨_, C, hC_pos, hC⟩ := hmain (fun ξ ↦ (χ ξ : ℂ) * a ξ)
    ((Complex.ofRealCLM.contDiff.comp hχ_cd).mul ha)
    ((hχ_cpt.comp_left Complex.ofReal_zero).mul_right) (tsupport_ofReal_mul_subset hχ_supp)
  refine ⟨τ₀, C, hτ₀_pos, hC_pos, fun τ hτ x ↦ ?_⟩
  rw [surfaceFourierTransform_congr_eqOn (b := fun ξ ↦ (χ ξ : ℂ) * a ξ)
    (isClosed_singleton.preimage hF.continuous).measurableSet
    (fun ξ hξ ↦ by have hFξ : F ξ = τ := hξ; simp [hχ_one ξ (by rw [mem_preimage, hFξ]; exact hτ)])]
  exact hC τ ⟨by linarith [hτ.1, hτ₀_le.trans (min_le_right τ₁ τ_tub)],
    by linarith [hτ.2, hτ₀_le.trans (min_le_right τ₁ τ_tub)]⟩ x

end LittmanDecay

/-! ### Section 6: Positive Unit-Sphere and Negative Hyperplane Witnesses -/

section Witnesses

/-- **Positive witness (unit sphere $S^{N-1}$)**: for `2 ≤ N` and `F ξ = ‖ξ‖ ^ 2 - 1`, the surface
Fourier transform of `1` on $S^{N-1}$ is strictly positive at `0` and decays as
`O((1 + ‖x‖)^{-(N - 1)/2})` uniformly on nearby spheres `τ ∈ [-τ₀, τ₀]`. -/
theorem unitSphere_surfaceFourierTransform_decay {N : ℕ} (hN : 2 ≤ N) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 - 1
    0 < (surfaceFourierTransform F 0 (fun _ ↦ (1 : ℂ)) 0).re ∧
      ∃ (τ₀ C : ℝ), 0 < τ₀ ∧ 0 < C ∧ ∀ τ ∈ Icc (-τ₀) τ₀, ∀ x : EuclideanSpace ℝ (Fin N),
        ‖surfaceFourierTransform F τ (fun _ ↦ (1 : ℂ)) x‖ ≤
          C * (1 + ‖x‖) ^ (-((N - 1 : ℕ) : ℝ) / 2) := by
  intro F; have hN1 : 1 ≤ N := by omega
  have hF_cd : ContDiff ℝ ∞ F := (contDiff_id.norm_sq ℝ).sub contDiff_const
  have hslab_cpt : IsCompact (F ⁻¹' Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2).of_isClosed_subset
      (isClosed_Icc.preimage hF_cd.continuous) fun ξ hξ ↦ by
        rw [mem_closedBall_zero_iff]; have := hξ.2; dsimp [F] at this; nlinarith [norm_nonneg ξ]
  have hreg : ∀ ξ ∈ F ⁻¹' {0}, gradient F ξ ≠ 0 := fun ξ hξ ↦ by
    have hsq : ‖ξ‖ ^ 2 = 1 := sub_eq_zero.mp hξ
    rw [gradient_norm_sq_sub_one]
    exact smul_ne_zero two_ne_zero fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq
  have hM_cpt : IsCompact (F ⁻¹' {0}) :=
    hslab_cpt.of_isClosed_subset (isClosed_singleton.preimage hF_cd.continuous) fun ξ hξ ↦ by
      have h0 : F ξ = 0 := hξ; rw [mem_preimage, h0]; exact ⟨by norm_num, by norm_num⟩
  have hfin : μHE[N - 1] (F ⁻¹' {0}) < ⊤ := by
    obtain ⟨U, τ₀, hU_open, hM_sub, hτ₀_pos, _, hmain⟩ :=
      exists_tubular_norm_surfaceFourierTransform_le hN (by omega : 1 ≤ N - 1) hF_cd hM_cpt hreg
        unitSphere_hasNonzeroPrincipalCurvatures
    obtain ⟨χ, hχ_cd, hχ_cpt, hχ_supp, _, hχ_one⟩ :=
      exists_smooth_cutoff_of_isCompact_subset_isOpen hM_cpt hU_open hM_sub
    have hint1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℂ)) (F ⁻¹' {0}) μHE[N - 1] :=
      ((hmain (fun ξ ↦ (χ ξ : ℂ) * 1) ((Complex.ofRealCLM.contDiff.comp hχ_cd).mul contDiff_const)
        ((hχ_cpt.comp_left Complex.ofReal_zero).mul_right) (tsupport_ofReal_mul_subset hχ_supp)).1
        0 ⟨neg_nonpos.mpr hτ₀_pos.le, hτ₀_pos.le⟩).congr_fun
        (fun ξ hξ ↦ by simp [hχ_one ξ hξ])
        (isClosed_singleton.preimage hF_cd.continuous).measurableSet
    exact ((integrableOn_const_iff (C := (1 : ℂ))).mp hint1).resolve_left (by simp)
  have hpos_meas : 0 < μHE[N - 1] (F ⁻¹' {0}) := by
    let ϕ : EuclideanSpace ℝ (Fin (N - 1)) → ℝ := fun y ↦ Real.sqrt (1 - ‖y‖ ^ 2)
    have hϕ_diff : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (N - 1))) (1 / 2),
        DifferentiableAt ℝ ϕ y := fun y hy ↦ by
      have hy_lt : ‖y‖ < 1 / 2 := mem_ball_zero_iff.mp hy
      exact (((contDiff_const.sub (contDiff_id.norm_sq ℝ) :
        ContDiff ℝ (1 : WithTop ℕ∞) _).differentiable one_ne_zero) y).sqrt
          (by dsimp; nlinarith [norm_nonneg y])
    have hsub_cap : (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦
        (0 : EuclideanSpace ℝ (Fin N)) + LinearIsometryEquiv.refl ℝ _
          (appendCoord (N := N) y (ϕ y))) '' ball 0 (1 / 2) ⊆ F ⁻¹' {0} := by
      rintro _ ⟨y, hy, rfl⟩; have hy_lt : ‖y‖ < 1 / 2 := mem_ball_zero_iff.mp hy
      have hsq : ‖appendCoord (N := N) y (ϕ y)‖ ^ 2 = ‖y‖ ^ 2 + (ϕ y) ^ 2 := by
        rw [← appendCoordL2_toLp hN1, (appendCoordL2 hN1).norm_map,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs,
          sq_abs, add_comm]
      change ‖(0 : EuclideanSpace ℝ (Fin N)) + appendCoord (N := N) y (ϕ y)‖ ^ 2 - 1 = 0
      rw [zero_add, hsq, Real.sq_sqrt (by nlinarith [norm_nonneg y])]; ring
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (N - 1))) (by norm_num)).trans_le <|
      calc volume (ball (0 : EuclideanSpace ℝ (Fin (N - 1))) (1 / 2))
          = ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) (1 / 2), 1 := by simp
        _ ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin (N - 1))) (1 / 2),
              ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ ϕ y‖ ^ 2)) :=
            setLIntegral_mono' isOpen_ball.measurableSet fun y _ ↦
              ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
                (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖fderiv ℝ ϕ y‖]))
        _ = μHE[N - 1] ((fun y ↦ (0 : EuclideanSpace ℝ (Fin N)) +
              LinearIsometryEquiv.refl ℝ _ (appendCoord (N := N) y (ϕ y))) '' ball 0 (1 / 2)) :=
            (euclideanHausdorffMeasure_localGraph_image_eq hN1 0 (LinearIsometryEquiv.refl ℝ _)
              isOpen_ball.measurableSet hϕ_diff).symm
        _ ≤ μHE[N - 1] (F ⁻¹' {0}) := measure_mono hsub_cap
  refine ⟨?_, exists_norm_surfaceFourierTransform_uniform_le_of_isCompact_slab hN
    (by omega : 1 ≤ N - 1) hF_cd (by norm_num) hslab_cpt hreg
    unitSphere_hasNonzeroPrincipalCurvatures contDiff_const⟩
  rw [surfaceFourierTransform_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    setIntegral_const, Measure.real, Complex.real_smul, Complex.ofReal_re]
  exact ENNReal.toReal_pos hpos_meas.ne' hfin.ne

/-- **Negative sharpness witness (flat coordinate hyperplane)**: for `2 ≤ N` and
`F ξ = ξ ⟨0, _⟩`, there is a smooth compactly supported amplitude `a` with
`0 < (surfaceFourierTransform F 0 a 0).re` whose surface Fourier transform is constant along
`t • e_0`, ruling out any power-law decay `C * (1 + ‖x‖) ^ (-s)` (`s > 0`). -/
theorem hyperplane_surfaceFourierTransform_no_decay {N : ℕ} (hN : 2 ≤ N) :
    let F : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ ξ ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
    ∃ a : EuclideanSpace ℝ (Fin N) → ℂ,
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ 0 < (surfaceFourierTransform F 0 a 0).re ∧
      (∀ t : ℝ, surfaceFourierTransform F 0 a (t • e₀) = surfaceFourierTransform F 0 a 0) ∧
      ∀ {s C : ℝ}, 0 < s → 0 < C →
        ¬ ∀ x : EuclideanSpace ℝ (Fin N),
          ‖surfaceFourierTransform F 0 a x‖ ≤ C * (1 + ‖x‖) ^ (-s) := by
  intro F e₀; have hN1 : 1 ≤ N := by omega
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 2, one_pos, one_lt_two⟩
  let a : EuclideanSpace ℝ (Fin N) → ℂ := fun ξ ↦ ((b : EuclideanSpace ℝ (Fin N) → ℝ) ξ : ℂ)
  let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨N - 1, by omega⟩
  let Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  have himg : (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦
      (0 : EuclideanSpace ℝ (Fin N)) + Q (appendCoord (N := N) y 0)) '' univ = F ⁻¹' {0} := by
    ext ξ; simp only [mem_image, mem_univ, true_and, zero_add, mem_preimage, mem_singleton_iff, F]
    refine ⟨by rintro ⟨y, rfl⟩; change appendCoord (N := N) y 0 (σ.symm ⟨0, by omega⟩) = 0
               simp [σ, appendCoord_apply_last hN1], fun hξ0 ↦ ⟨dropLastCoord (Q.symm ξ), ?_⟩⟩
    have hlast : Q.symm ξ ⟨N - 1, by omega⟩ = 0 := by simp [Q, σ, hξ0]
    rw [← hlast, appendCoord_dropLastCoord hN1, Q.apply_symm_apply]
  have hval0 : surfaceFourierTransform F 0 a 0 = ((∫ y : EuclideanSpace ℝ (Fin (N - 1)),
      (b : EuclideanSpace ℝ (Fin N) → ℝ) (Q (appendCoord (N := N) y 0)) : ℝ) : ℂ) := by
    rw [surfaceFourierTransform_def, ← himg]
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [integral_localGraph_image_eq hN1 0 Q .univ (fun _ _ ↦ differentiableAt_const 0),
      Measure.restrict_univ, show (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦
        Real.sqrt (1 + ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (N - 1)) ↦ (0 : ℝ)) y‖ ^ 2) •
          a (0 + Q (appendCoord (N := N) y 0))) =
        fun y ↦ ((b : EuclideanSpace ℝ (Fin N) → ℝ) (Q (appendCoord (N := N) y 0)) : ℂ) by
          ext y; simp [fderiv_const_apply, a]]
    exact integral_ofReal
  have hpos_re : 0 < (surfaceFourierTransform F 0 a 0).re := by
    rw [hval0, Complex.ofReal_re]
    let g : EuclideanSpace ℝ (Fin (N - 1)) → ℝ :=
      fun y ↦ (b : EuclideanSpace ℝ (Fin N) → ℝ) (Q (appendCoord (N := N) y 0))
    have hg_cont : Continuous g := b.continuous.comp (Q.continuous.comp
      ((appendCoordEquiv hN1).continuous.comp (continuous_id.prodMk continuous_const)))
    have hg_cpt : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun y hy ↦ by
        have hmem : Q (appendCoord (N := N) y 0) ∈ closedBall 0 2 :=
          b.tsupport_eq ▸ subset_tsupport (b : EuclideanSpace ℝ (Fin N) → ℝ) hy
        rw [mem_closedBall_zero_iff, Q.norm_map, ← appendCoordL2_toLp hN1,
          (appendCoordL2 hN1).norm_map] at hmem
        exact mem_closedBall_zero_iff.mpr
          ((WithLp.norm_snd_le (x := WithLp.toLp 2 ((0 : ℝ), y))).trans hmem)
    exact integral_pos_of_integrable_nonneg_ne_zero hg_cont
      (hg_cont.integrable_of_hasCompactSupport hg_cpt) (fun _ ↦ b.nonneg' _)
      (show g 0 ≠ 0 by
        rw [show g 0 = 1 by
          simp only [g, appendCoord_zero_zero, map_zero]
          exact b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]
        exact one_ne_zero)
  have hconst : ∀ t : ℝ,
      surfaceFourierTransform F 0 a (t • e₀) = surfaceFourierTransform F 0 a 0 := fun t ↦ by
    refine setIntegral_congr_fun (isClosed_singleton.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin N)).continuous).measurableSet
      fun ξ hξ ↦ ?_
    have hinner : ⟪t • e₀, ξ⟫_ℝ = 0 := by
      rw [real_inner_smul_left, show ⟪e₀, ξ⟫_ℝ = ξ ⟨0, by omega⟩ from by
        simp [e₀, EuclideanSpace.inner_single_left], show ξ ⟨0, by omega⟩ = 0 from hξ, mul_zero]
    simp [hinner]
  refine ⟨a, Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero, hpos_re, hconst, fun {s C} hs hC hbd ↦ ?_⟩
  set c : ℝ := (surfaceFourierTransform F 0 a 0).re
  let t : ℝ := (2 * C / c) ^ (1 / s) + 1; have ht_pos : 0 < t := by positivity
  have hle := hbd (t • e₀)
  rw [hconst t, show ‖t • e₀‖ = t by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]] at hle
  have hpow : 2 * C / c < (1 + t) ^ s := by
    have h2 := Real.rpow_lt_rpow (by positivity)
      (by dsimp [t]; linarith : (2 * C / c) ^ (1 / s) < 1 + t) hs
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  have hsmall : C * (1 + t) ^ (-s) < c := by
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) s)]
    linarith [(div_lt_iff₀ hpos_re).mp hpow]
  linarith [Complex.re_le_norm (surfaceFourierTransform F 0 a 0)]

end Witnesses

end EuclideanSpace
