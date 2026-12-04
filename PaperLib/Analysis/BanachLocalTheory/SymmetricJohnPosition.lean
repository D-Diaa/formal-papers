module

public import PaperLib.Analysis.BanachLocalTheory.VolumeRatio
public import PaperLib.Analysis.BanachLocalTheory.ProjectiveTensor
public import PaperLib.Geometry.Convex.JohnUniqueness
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Module.TensorProduct.Map

/-!
# Symmetric John Position and Three-Fold Projective Tensor Volume Ratio

This module links symmetry-induced John ellipsoids to maximal-volume ellipsoid operators and
applies the characterization to three-fold `PiLp` projective tensor products
$\ell^p(\iota) \widehat{\otimes}_\pi \ell^q(\iota) \widehat{\otimes}_\pi \ell^r(\iota)$:

1. **Functorial linear isometries (`LinearIsometryEquiv.projectiveTensorMap`)**: lifts linear
   isometric equivalences to `TauCeti.ProjectiveTensor`.
2. **Centered-ball John ellipsoid**
   (`NormedSpace.isMaxVolumeEllipsoid_of_isJohnEllipsoid_closedBall`):
   when $e^{-1}(B_E)$ has a centered ball $B_H(0, r)$ as its John ellipsoid, $0 < \|e\| = r^{-1}$
   and $\|e\|^{-1} e$ is a maximal-volume ellipsoid.
3. **Irreducible-symmetry John position (`NormedSpace.exists_symmetric_johnPosition_closedBall`)**:
   an irreducibly acting isometry subgroup $G \le \mathrm{Isom}_{\mathrm{lin}}(H)$ preserving
   $x \mapsto \|e(x)\|_E$ places $\|e\|^{-1} e$ in maximal-volume ellipsoid position.
4. **Volume ratio scaling (`PiLp.exists_volumeRatio_piLpProjectiveTriple_bounds`)**: two-sided
   $\Theta(n^{3/2} \mathrm{vol}(e^{-1}(B))^{1/n^3} \|\mathrm{id}\|)$ bounds for the volume ratio of
   $\ell^p(\iota) \widehat{\otimes}_\pi \ell^q(\iota) \widehat{\otimes}_\pi \ell^r(\iota)$.

## Main declarations

- `LinearIsometryEquiv.projectiveTensorMap`, `LinearIsometryEquiv.projectiveTensorMap_apply`,
  `LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul`,
  `LinearIsometryEquiv.projectiveTensorMap_symm`
- `NormedSpace.isMaxVolumeEllipsoid_of_isJohnEllipsoid_closedBall`
- `NormedSpace.exists_symmetric_johnPosition_closedBall`
- `PiLp.instNormedAddCommGroupPiLpProjectiveTriple`,
  `PiLp.instFiniteDimensionalPiLpProjectiveTriple`,
  `PiLp.exists_volumeRatio_piLpProjectiveTriple_bounds`
-/

public section

open scoped ENNReal TensorProduct

/-! ### 1. Functorial Linear Isometry Equivalences on Projective Tensors -/

namespace LinearIsometryEquiv

section ProjectiveTensorMap

variable {𝕜 E₁ F₁ E₂ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

private theorem norm_mapL_isometry_le (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂)
    (u : TauCeti.ProjectiveTensor 𝕜 E₁ E₂) :
    ‖TauCeti.ProjectiveTensor.mapL e₁.toLinearIsometry.toContinuousLinearMap
      e₂.toLinearIsometry.toContinuousLinearMap u‖ ≤ ‖u‖ := by
  let f := TauCeti.ProjectiveTensor.mapL e₁.toLinearIsometry.toContinuousLinearMap
    e₂.toLinearIsometry.toContinuousLinearMap
  have hle : ‖f‖ ≤ 1 := by
    refine (TauCeti.ProjectiveTensor.norm_mapL_le _ _).trans ?_
    simpa only [mul_one] using mul_le_mul e₁.toLinearIsometry.norm_toContinuousLinearMap_le
      e₂.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
  calc ‖f u‖ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg u)
    _ = ‖u‖ := one_mul _

private theorem mapL_isometry_comp (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂) :
    TauCeti.ProjectiveTensor.mapL e₁.symm.toLinearIsometry.toContinuousLinearMap
        e₂.symm.toLinearIsometry.toContinuousLinearMap ∘L
      TauCeti.ProjectiveTensor.mapL e₁.toLinearIsometry.toContinuousLinearMap
        e₂.toLinearIsometry.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (TauCeti.ProjectiveTensor 𝕜 E₁ E₂) := by
  rw [← TauCeti.ProjectiveTensor.mapL_comp]
  have h₁ : e₁.symm.toLinearIsometry.toContinuousLinearMap ∘L
      e₁.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E₁ := by ext x; simp
  have h₂ : e₂.symm.toLinearIsometry.toContinuousLinearMap ∘L
      e₂.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E₂ := by ext y; simp
  rw [h₁, h₂, TauCeti.ProjectiveTensor.mapL_id]

/-- Lift a pair of linear isometric equivalences `e₁ : E₁ ≃ₗᵢ[𝕜] F₁` and `e₂ : E₂ ≃ₗᵢ[𝕜] F₂`
to a linear isometric equivalence between projective tensor products. -/
noncomputable def projectiveTensorMap (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂) :
    TauCeti.ProjectiveTensor 𝕜 E₁ E₂ ≃ₗᵢ[𝕜] TauCeti.ProjectiveTensor 𝕜 F₁ F₂ :=
  let fwd := TauCeti.ProjectiveTensor.mapL e₁.toLinearIsometry.toContinuousLinearMap
    e₂.toLinearIsometry.toContinuousLinearMap
  let bwd := TauCeti.ProjectiveTensor.mapL e₁.symm.toLinearIsometry.toContinuousLinearMap
    e₂.symm.toLinearIsometry.toContinuousLinearMap
  LinearIsometryEquiv.ofBounds
    { toLinearMap := fwd.toLinearMap
      invFun := bwd
      left_inv := fun u ↦ by change (bwd ∘L fwd) u = u; rw [mapL_isometry_comp e₁ e₂]; rfl
      right_inv := fun v ↦ by
        change (fwd ∘L bwd) v = v
        have h := mapL_isometry_comp e₁.symm e₂.symm
        rw [LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_symm] at h; rw [h]; rfl }
    (norm_mapL_isometry_le e₁ e₂) (norm_mapL_isometry_le e₁.symm e₂.symm)

/-- Explicit action of `LinearIsometryEquiv.projectiveTensorMap` on the underlying algebraic
tensor. -/
theorem projectiveTensorMap_apply (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂)
    (u : TauCeti.ProjectiveTensor 𝕜 E₁ E₂) :
    e₁.projectiveTensorMap e₂ u =
      ⟨TensorProduct.map e₁.toLinearMap e₂.toLinearMap u.toTensorProduct⟩ :=
  TauCeti.ProjectiveTensor.mapL_apply _ _ u

/-- Action of `LinearIsometryEquiv.projectiveTensorMap` on elementary projective tensors. -/
@[simp]
theorem projectiveTensorMap_apply_mk_tmul (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂)
    (x : E₁) (y : E₂) :
    e₁.projectiveTensorMap e₂ ⟨x ⊗ₜ[𝕜] y⟩ = ⟨e₁ x ⊗ₜ[𝕜] e₂ y⟩ := by
  rw [projectiveTensorMap_apply]; simp

/-- The inverse of `LinearIsometryEquiv.projectiveTensorMap e₁ e₂` is
`LinearIsometryEquiv.projectiveTensorMap e₁.symm e₂.symm`. -/
@[simp]
theorem projectiveTensorMap_symm (e₁ : E₁ ≃ₗᵢ[𝕜] F₁) (e₂ : E₂ ≃ₗᵢ[𝕜] F₂) :
    (e₁.projectiveTensorMap e₂).symm = e₁.symm.projectiveTensorMap e₂.symm := by ext x; rfl

end ProjectiveTensorMap

end LinearIsometryEquiv

/-! ### 2. Centered-Ball John Ellipsoids and Symmetric John Position -/

namespace NormedSpace

section SymmetricJohn

/-- **John ellipsoid ball characterization of maximal-volume ellipsoids.** If `e : H ≃L[ℝ] E` is a
continuous linear equivalence from a nontrivial finite-dimensional real normed space `H` such that
`Metric.closedBall (0 : H) r` (`r > 0`) is a John ellipsoid of `e ⁻¹' Metric.closedBall (0 : E) 1`,
then `0 < ‖(e : H →L[ℝ] E)‖ = r⁻¹` and the rescaled map `‖e‖⁻¹ • e` is a maximal-volume
ellipsoid. -/
theorem isMaxVolumeEllipsoid_of_isJohnEllipsoid_closedBall {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : H ≃L[ℝ] E) {r : ℝ} (hr : 0 < r)
    (hjohn : Convex.IsJohnEllipsoid (e ⁻¹' Metric.closedBall (0 : E) 1)
      (Metric.closedBall (0 : H) r)) :
    ∃ he : 0 < ‖(e : H →L[ℝ] E)‖,
      ‖(e : H →L[ℝ] E)‖ = r⁻¹ ∧
      (e.trans (ContinuousLinearEquiv.smulLeft
        (Units.mk0 ‖(e : H →L[ℝ] E)‖⁻¹ (inv_ne_zero he.ne')))).IsMaxVolumeEllipsoid := by
  let eCLM : H →L[ℝ] E := (e : H →L[ℝ] E)
  have he_ne : eCLM ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hfx : e x = 0 := by simpa [eCLM] using DFunLike.congr_fun h0 x
    exact hx (e.injective (hfx.trans (map_zero e).symm))
  have he_pos : 0 < ‖eCLM‖ := norm_pos_iff.2 he_ne
  let f : H ≃ᵃ[ℝ] H :=
    AffineEquiv.homothetyUnitsMulHom (0 : H) (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))
  have hf_apply (x : H) : f x = r⁻¹ • x := by simp [f, AffineMap.homothety_apply]
  have hf_ball : f '' Metric.closedBall (0 : H) r = Metric.closedBall (0 : H) 1 := by
    ext y; simp only [Set.mem_image, mem_closedBall_zero_iff, hf_apply]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨r • y, ?_, ?_⟩⟩
    · rwa [← hxy, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]
    · rw [norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_of_le_one_right hr.le hy
    · rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have haff : Convex.IsAffineJohnPosition (f '' (e ⁻¹' Metric.closedBall (0 : E) 1)) := by
    rw [← Convex.isJohnEllipsoid_closedBall_one_iff, ← hf_ball,
      Convex.isJohnEllipsoid_image_affineEquiv_iff]; exact hjohn
  have hmem_f (S : Set H) (x : H) : x ∈ f '' S ↔ r • x ∈ S := by
    simp only [Set.mem_image, hf_apply]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨r • x, hx, ?_⟩⟩
    · rwa [← hxy, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hnorm_le : ‖eCLM‖ ≤ r⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hr.le) fun x ↦ ?_
    by_cases hx : x = 0; · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : H) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hmem := haff.closedBall_subset hunit
    rw [hmem_f, Set.mem_preimage, mem_closedBall_zero_iff, map_smul, map_smul,
      smul_comm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_le_one₀ hx_pos,
      norm_smul, Real.norm_of_nonneg hr.le] at hmem
    exact (le_inv_mul_iff₀ hr).2 hmem
  have hmaps_scale : Set.MapsTo (fun x ↦ ((r⁻¹ * ‖eCLM‖⁻¹) • ContinuousLinearMap.id ℝ H) x + 0)
      (Metric.closedBall (0 : H) 1) (f '' (e ⁻¹' Metric.closedBall (0 : E) 1)) := by
    intro x hx; rw [mem_closedBall_zero_iff] at hx; dsimp only
    rw [add_zero, smul_apply, ContinuousLinearMap.id_apply, hmem_f, Set.mem_preimage,
      mem_closedBall_zero_iff, smul_smul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, map_smul,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 he_pos.le), inv_mul_le_one₀ he_pos]
    exact (eCLM.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg eCLM) hx)
  have hdet_scale := haff.abs_det_le_one hmaps_scale
  rw [ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one, abs_pow,
    abs_of_pos (mul_pos (inv_pos.2 hr) (inv_pos.2 he_pos))] at hdet_scale
  have hdim_pos : 0 < Module.finrank ℝ H := Module.finrank_pos
  have hr_inv_mul_le : r⁻¹ * ‖eCLM‖⁻¹ ≤ 1 := by
    by_contra hlt; push Not at hlt; exact (one_lt_pow₀ hlt hdim_pos.ne').not_ge hdet_scale
  have hnorm_ge : r⁻¹ ≤ ‖eCLM‖ := by
    simpa [one_mul] using (mul_inv_le_iff₀ he_pos).1 hr_inv_mul_le
  have hnorm_eq : ‖eCLM‖ = r⁻¹ := le_antisymm hnorm_le hnorm_ge
  let T := e.trans (ContinuousLinearEquiv.smulLeft
    (Units.mk0 ‖eCLM‖⁻¹ (inv_ne_zero he_pos.ne')))
  refine ⟨he_pos, hnorm_eq, ?_, fun U hU ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hTx : T x = ‖eCLM‖⁻¹ • e x := rfl
    rw [ContinuousLinearEquiv.coe_coe, hTx, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 he_pos.le), one_mul]
    calc ‖eCLM‖⁻¹ * ‖e x‖ ≤ ‖eCLM‖⁻¹ * (‖eCLM‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (eCLM.le_opNorm x) (inv_nonneg.2 he_pos.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ he_pos.ne', one_mul]
  · let W : H →L[ℝ] H := (T.symm : E →L[ℝ] H).comp U
    have hmaps_W : Set.MapsTo (fun x ↦ W x + 0)
        (Metric.closedBall (0 : H) 1) (f '' (e ⁻¹' Metric.closedBall (0 : E) 1)) := by
      intro x hx; rw [mem_closedBall_zero_iff] at hx; dsimp only
      rw [add_zero, hmem_f, Set.mem_preimage, mem_closedBall_zero_iff]
      have hW_eq : e (r • W x) = U x := by
        have hr_eq : r = ‖eCLM‖⁻¹ := by rw [hnorm_eq, inv_inv]
        rw [hr_eq, map_smul]; exact T.apply_symm_apply (U x)
      rw [hW_eq]
      calc ‖U x‖ ≤ ‖U‖ * ‖x‖ := U.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hU hx (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    simpa [Real.norm_eq_abs] using haff.abs_det_le_one hmaps_W

/-- **Irreducible symmetry yields John position.** If a subgroup `G` of linear isometric
equivalences on a finite-dimensional real inner product space `H` of dimension at least `2` has
no nontrivial invariant subspaces, and `e : H ≃L[ℝ] E` has `G`-invariant pullback norm
`∀ g ∈ G, ∀ x, ‖e (g x)‖ = ‖e x‖`, then `0 < ‖(e : H →L[ℝ] E)‖` and `‖e‖⁻¹ • e` is a
maximal-volume ellipsoid. -/
theorem exists_symmetric_johnPosition_closedBall {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ H)
    (G : Subgroup (H ≃ₗᵢ[ℝ] H))
    (hG : ∀ W : Submodule ℝ H, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (e : H ≃L[ℝ] E)
    (he_inv : ∀ g ∈ G, ∀ x : H, ‖e (g x)‖ = ‖e x‖) :
    ∃ he : 0 < ‖(e : H →L[ℝ] E)‖,
      (e.trans (ContinuousLinearEquiv.smulLeft
        (Units.mk0 ‖(e : H →L[ℝ] E)‖⁻¹ (inv_ne_zero he.ne')))).IsMaxVolumeEllipsoid := by
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by omega) hdim)
  have : FiniteDimensional ℝ E := e.toLinearEquiv.finiteDimensional
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set H := e ⁻¹' Metric.closedBall (0 : E) 1
  have hK_conv : Convex ℝ K := (convex_closedBall (0 : E) 1).linear_preimage e.toLinearMap
  have hK_comp : IsCompact K := by
    have himg : K = e.symm '' Metric.closedBall (0 : E) 1 := by
      ext x; simp only [K, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, e.apply_symm_apply]⟩
    rw [himg]; exact (isCompact_closedBall (0 : E) 1).image e.symm.continuous
  have hK_int : (interior K).Nonempty :=
    ⟨0, mem_interior.2 ⟨e ⁻¹' Metric.ball (0 : E) 1, fun _ hx ↦ Metric.ball_subset_closedBall hx,
      Metric.isOpen_ball.preimage e.continuous, by simp⟩⟩
  have hK_inv : ∀ g ∈ G, g '' K = K := fun g hg ↦ by
    ext y; simp only [Set.mem_image, K, Set.mem_preimage, mem_closedBall_zero_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨g.symm y, ?_, g.apply_symm_apply y⟩⟩
    · rwa [← hxy, he_inv g hg x]
    · rwa [← he_inv g hg (g.symm y), g.apply_symm_apply]
  obtain ⟨S, hS⟩ := Convex.exists_isJohnEllipsoid hK_comp hK_int
  obtain ⟨r, hr, rfl⟩ :=
    hS.exists_eq_closedBall_zero_of_isIrreducible hdim G hG hK_conv hK_inv
  obtain ⟨he, -, hmax⟩ := isMaxVolumeEllipsoid_of_isJohnEllipsoid_closedBall e hr hS
  exact ⟨he, hmax⟩

end SymmetricJohn

end NormedSpace

/-! ### 3. Volume Ratio Bounds for Three-Fold `PiLp` Projective Tensor Products -/

namespace PiLp

section ProjectiveTripleVolumeRatio

open PaperLib

/-- Canonical `NormedAddCommGroup` on `PaperLib.PiLpProjectiveTriple` wired directly to
`TauCeti.ProjectiveTensor.instSeminormedAddCommGroup` so norm and topology agree definitionally
across nested projective tensor products. -/
noncomputable scoped instance instNormedAddCommGroupPiLpProjectiveTriple
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    NormedAddCommGroup (PiLpProjectiveTriple p q r ι₁ ι₂ ι₃) :=
  @NormedAddCommGroup.ofSeparation _
    TauCeti.ProjectiveTensor.instSeminormedAddCommGroup fun u hu ↦ by
    rw [TauCeti.ProjectiveTensor.norm_def,
      TensorProduct.projectiveSeminorm_eq_zero_iff,
      ← TauCeti.ProjectiveTensor.toTensorProduct_zero] at hu
    exact TauCeti.ProjectiveTensor.ext hu

/-- Finite-dimensionality of `PaperLib.PiLpProjectiveTriple` witnessed by
`PaperLib.piLpTripleBasis`. -/
scoped instance instFiniteDimensionalPiLpProjectiveTriple
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    FiniteDimensional ℝ (PiLpProjectiveTriple p q r ι₁ ι₂ ι₃) :=
  Module.Finite.of_basis (piLpTripleBasis p q r ι₁ ι₂ ι₃)

private noncomputable def piLpSign {ι : Type*} [Fintype ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ι → Bool) :
    PiLp p (fun _ : ι ↦ ℝ) ≃ₗᵢ[ℝ] PiLp p (fun _ : ι ↦ ℝ) :=
  LinearIsometryEquiv.piLpCongrRight p fun i ↦
    if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

private theorem piLpSign_apply {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : ι → Bool) (v : PiLp p (fun _ : ι ↦ ℝ)) (i : ι) :
    piLpSign p s v i = if s i then v i else -v i := by
  cases h : s i <;> simp [piLpSign, h]

private theorem piLpSign_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ι → Bool) (i : ι) :
    piLpSign p s (PiLp.single p i (1 : ℝ)) =
      (if s i then (1 : ℝ) else -1) • PiLp.single p i (1 : ℝ) := by
  ext j
  simp only [piLpSign_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hij : j = i
  · subst hij; cases s j <;> simp
  · simp [hij]

private noncomputable def piLpPerm {ι : Type*} [Fintype ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : Equiv.Perm ι) :
    PiLp p (fun _ : ι ↦ ℝ) ≃ₗᵢ[ℝ] PiLp p (fun _ : ι ↦ ℝ) :=
  LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ σ

private theorem piLpPerm_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : Equiv.Perm ι) (i : ι) :
    piLpPerm p σ (PiLp.single p i (1 : ℝ)) = PiLp.single p (σ i) (1 : ℝ) := by
  simp [piLpPerm]

private theorem piLpProjectiveTriple_johnPosition {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = n)
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] :
    ∃ he : 0 < ‖((piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv :
        EuclideanSpace ℝ (ι × ι × ι) →L[ℝ] PiLpProjectiveTriple p q r ι ι ι)‖,
      ((piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv.trans
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0
            ‖((piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv :
              EuclideanSpace ℝ (ι × ι × ι) →L[ℝ] PiLpProjectiveTriple p q r ι ι ι)‖⁻¹
            (inv_ne_zero he.ne')))).IsMaxVolumeEllipsoid := by
  classical
  let e₀ : EuclideanSpace ℝ (ι × ι × ι) ≃L[ℝ] PiLpProjectiveTriple p q r ι ι ι :=
    (piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv
  let e₀CLM : EuclideanSpace ℝ (ι × ι × ι) →L[ℝ] PiLpProjectiveTriple p q r ι ι ι :=
    e₀.toContinuousLinearMap
  have he_inv_iso : ∀ (g : EuclideanSpace ℝ (ι × ι × ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × ι × ι))
      (h : PiLpProjectiveTriple p q r ι ι ι ≃ₗᵢ[ℝ] PiLpProjectiveTriple p q r ι ι ι),
      (∀ i j k : ι,
        e₀ (g (EuclideanSpace.single (i, j, k) 1)) =
          h (e₀ (EuclideanSpace.single (i, j, k) 1))) →
      ∀ x : EuclideanSpace ℝ (ι × ι × ι), ‖e₀ (g x)‖ = ‖e₀ x‖ := by
    intro g h hbasis x
    have hmap : e₀.toLinearMap ∘ₗ g.toLinearMap = h.toLinearMap ∘ₗ e₀.toLinearMap := by
      refine (PiLp.basisFun 2 ℝ (ι × ι × ι)).ext fun ⟨i, j, k⟩ ↦ ?_
      simpa [PiLp.basisFun_apply] using hbasis i j k
    rw [show e₀ (g x) = h (e₀ x) from LinearMap.congr_fun hmap x, h.norm_map]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have he_single : ‖e₀ (EuclideanSpace.single (i₀, i₀, i₀) (1 : ℝ))‖ = 1 := by
      change ‖piLpProjectiveTripleBasisEquiv p q r ι ι ι
        (EuclideanSpace.single (i₀, i₀, i₀) 1)‖ = 1
      rw [piLpProjectiveTripleBasisEquiv_single, TauCeti.ProjectiveTensor.norm_mk_tmul,
        TauCeti.ProjectiveTensor.norm_mk_tmul, PiLp.norm_single, PiLp.norm_single,
        PiLp.norm_single]
      norm_num
    have hsingle_norm : ‖EuclideanSpace.single (i₀, i₀, i₀) (1 : ℝ)‖ = 1 := by
      change ‖(PiLp.single 2 (i₀, i₀, i₀) (1 : ℝ) : PiLp 2 (fun _ : ι × ι × ι ↦ ℝ))‖ = 1
      rw [PiLp.norm_single, norm_one]
    have hnorm : ∀ x : EuclideanSpace ℝ (ι × ι × ι), ‖e₀ x‖ = ‖x‖ := fun x ↦ by
      have hx : x = x (i₀, i₀, i₀) • EuclideanSpace.single (i₀, i₀, i₀) (1 : ℝ) := by
        ext ⟨i, j, k⟩
        have hi : i = i₀ := Subsingleton.elim _ _
        have hj : j = i₀ := Subsingleton.elim _ _
        have hk : k = i₀ := Subsingleton.elim _ _
        rw [hi, hj, hk]; simp
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_smul, norm_smul, norm_smul, he_single, hsingle_norm]
    let eIso : EuclideanSpace ℝ (ι × ι × ι) ≃ₗᵢ[ℝ] PiLpProjectiveTriple p q r ι ι ι :=
      { e₀.toLinearEquiv with norm_map' := hnorm }
    have hne0 : e₀CLM ≠ 0 := fun h0 ↦ by
      have h0' : e₀ (EuclideanSpace.single (i₀, i₀, i₀) 1) = 0 :=
        DFunLike.congr_fun h0 (EuclideanSpace.single (i₀, i₀, i₀) 1)
      rw [h0', norm_zero] at he_single
      norm_num at he_single
    have he_pos : 0 < ‖e₀CLM‖ := norm_pos_iff.2 hne0
    have he_norm1 : ‖e₀CLM‖ = 1 := by
      refine le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          change ‖e₀ x‖ ≤ 1 * ‖x‖; rw [one_mul, hnorm x]) ?_
      have h1 : ‖e₀ (EuclideanSpace.single (i₀, i₀, i₀) 1)‖ ≤
          ‖e₀CLM‖ * ‖EuclideanSpace.single (i₀, i₀, i₀) (1 : ℝ)‖ :=
        e₀CLM.le_opNorm (EuclideanSpace.single (i₀, i₀, i₀) 1)
      rwa [he_single, hsingle_norm, mul_one] at h1
    refine ⟨he_pos, ?_⟩
    have hT : e₀.trans (ContinuousLinearEquiv.smulLeft
        (Units.mk0 ‖e₀CLM‖⁻¹ (inv_ne_zero he_pos.ne'))) =
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (ι × ι × ι))).trans
          eIso.toContinuousLinearEquiv := by
      refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
      change ‖e₀CLM‖⁻¹ • e₀ x = e₀ x
      rw [he_norm1, inv_one, one_smul]
    rw [hT]
    exact (ContinuousLinearEquiv.IsMaxVolumeEllipsoid.refl_real _).trans_linearIsometryEquiv eIso
  · have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (ι × ι × ι)) := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, hcard]
      calc 2 ≤ n := hn2
        _ = n * (1 * 1) := by ring
        _ ≤ n * (n * n) := by gcongr
    let G : Subgroup (EuclideanSpace ℝ (ι × ι × ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × ι × ι)) :=
      { carrier := { g | ∀ x : EuclideanSpace ℝ (ι × ι × ι), ‖e₀ (g x)‖ = ‖e₀ x‖ }
        one_mem' := fun _ ↦ rfl
        mul_mem' := fun {f g} hf hg x ↦ (hf (g x)).trans (hg x)
        inv_mem' := fun {g} hg x ↦ by simpa using (hg (g.symm x)).symm }
    have he₀ : ∀ y, e₀ y = piLpProjectiveTripleBasisEquiv p q r ι ι ι y := fun _ ↦ rfl
    have he₀_smul : ∀ (c : ℝ) (y : EuclideanSpace ℝ (ι × ι × ι)),
        e₀ (c • y) = c • piLpProjectiveTripleBasisEquiv p q r ι ι ι y := fun c y ↦ by
      rw [map_smul]; rfl
    have hsign₁ : ∀ s : ι → Bool, piLpSign 2 (fun idx ↦ s idx.1) ∈ G := fun s ↦
      he_inv_iso _
        (((piLpSign p s).projectiveTensorMap (LinearIsometryEquiv.refl ℝ _)).projectiveTensorMap
          (LinearIsometryEquiv.refl ℝ _)) fun i j k ↦ by
        rw [piLpSign_single 2]; dsimp only
        rw [he₀_smul, he₀, piLpProjectiveTripleBasisEquiv_single,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul, LinearIsometryEquiv.coe_refl,
          id_eq, LinearIsometryEquiv.coe_refl, id_eq, piLpSign_single, ← TensorProduct.smul_tmul',
          TauCeti.ProjectiveTensor.mk_smul, ← TensorProduct.smul_tmul',
          TauCeti.ProjectiveTensor.mk_smul]
    have hsign₂ : ∀ s : ι → Bool, piLpSign 2 (fun idx ↦ s idx.2.1) ∈ G := fun s ↦
      he_inv_iso _
        (((LinearIsometryEquiv.refl ℝ _).projectiveTensorMap
          (piLpSign q s)).projectiveTensorMap (LinearIsometryEquiv.refl ℝ _)) fun i j k ↦ by
        rw [piLpSign_single 2]; dsimp only
        rw [he₀_smul, he₀, piLpProjectiveTripleBasisEquiv_single,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul, LinearIsometryEquiv.coe_refl,
          id_eq, LinearIsometryEquiv.coe_refl, id_eq, piLpSign_single, TensorProduct.tmul_smul,
          TauCeti.ProjectiveTensor.mk_smul, ← TensorProduct.smul_tmul',
          TauCeti.ProjectiveTensor.mk_smul]
    have hsign₃ : ∀ s : ι → Bool, piLpSign 2 (fun idx ↦ s idx.2.2) ∈ G := fun s ↦
      he_inv_iso _ ((LinearIsometryEquiv.refl ℝ _).projectiveTensorMap (piLpSign r s))
        fun i j k ↦ by
        rw [piLpSign_single 2]; dsimp only
        rw [he₀_smul, he₀, piLpProjectiveTripleBasisEquiv_single,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul, LinearIsometryEquiv.coe_refl,
          id_eq, piLpSign_single, TensorProduct.tmul_smul, TauCeti.ProjectiveTensor.mk_smul]
    have hperm₁ : ∀ σ : Equiv.Perm ι,
        piLpPerm 2 (Equiv.prodCongr σ (Equiv.refl (ι × ι))) ∈ G := fun σ ↦
      he_inv_iso _
        (((piLpPerm p σ).projectiveTensorMap (LinearIsometryEquiv.refl ℝ _)).projectiveTensorMap
          (LinearIsometryEquiv.refl ℝ _)) fun i j k ↦ by
        rw [piLpPerm_single 2]
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
        rw [he₀, he₀, piLpProjectiveTripleBasisEquiv_single, piLpProjectiveTripleBasisEquiv_single,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul, LinearIsometryEquiv.coe_refl,
          id_eq, LinearIsometryEquiv.coe_refl, id_eq, piLpPerm_single]
    have hperm₂ : ∀ σ : Equiv.Perm ι,
        piLpPerm 2 (Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr σ (Equiv.refl ι))) ∈ G :=
      fun σ ↦ he_inv_iso _
        (((LinearIsometryEquiv.refl ℝ _).projectiveTensorMap
          (piLpPerm q σ)).projectiveTensorMap (LinearIsometryEquiv.refl ℝ _)) fun i j k ↦ by
        rw [piLpPerm_single 2]
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
        rw [he₀, he₀, piLpProjectiveTripleBasisEquiv_single, piLpProjectiveTripleBasisEquiv_single,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul, LinearIsometryEquiv.coe_refl,
          id_eq, LinearIsometryEquiv.coe_refl, id_eq, piLpPerm_single]
    have hperm₃ : ∀ σ : Equiv.Perm ι,
        piLpPerm 2 (Equiv.prodCongr (Equiv.refl ι) (Equiv.prodCongr (Equiv.refl ι) σ)) ∈ G :=
      fun σ ↦ he_inv_iso _ ((LinearIsometryEquiv.refl ℝ _).projectiveTensorMap (piLpPerm r σ))
        fun i j k ↦ by
        rw [piLpPerm_single 2]
        simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
        rw [he₀, he₀, piLpProjectiveTripleBasisEquiv_single, piLpProjectiveTripleBasisEquiv_single,
          LinearIsometryEquiv.projectiveTensorMap_apply_mk_tmul, LinearIsometryEquiv.coe_refl,
          id_eq, piLpPerm_single]
    have hG : ∀ W : Submodule ℝ (EuclideanSpace ℝ (ι × ι × ι)),
        (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hW
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · right
        obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hcoord : ∃ idx : ι × ι × ι, v idx ≠ 0 := by
          by_contra hall; push Not at hall; exact hv0 (by ext idx; exact hall idx)
        obtain ⟨⟨i₀, j₀, k₀⟩, hijk0⟩ := hcoord
        let s₁ : ι → Bool := fun i ↦ decide (i ≠ i₀)
        let s₂ : ι → Bool := fun j ↦ decide (j ≠ j₀)
        let s₃ : ι → Bool := fun k ↦ decide (k ≠ k₀)
        let v₁ := v - piLpSign 2 (fun idx ↦ s₁ idx.1) v
        let v₂ := v₁ - piLpSign 2 (fun idx ↦ s₂ idx.2.1) v₁
        let v₃ := v₂ - piLpSign 2 (fun idx ↦ s₃ idx.2.2) v₂
        have hv₁W : v₁ ∈ W := W.sub_mem hvW (hW _ (hsign₁ s₁) v hvW)
        have hv₂W : v₂ ∈ W := W.sub_mem hv₁W (hW _ (hsign₂ s₂) v₁ hv₁W)
        have hv₃W : v₃ ∈ W := W.sub_mem hv₂W (hW _ (hsign₃ s₃) v₂ hv₂W)
        have hv₃_eq : v₃ = (8 * v (i₀, j₀, k₀)) • EuclideanSpace.single (i₀, j₀, k₀) (1 : ℝ) := by
          ext ⟨i, j, k⟩
          have h1 : v₁ (i, j, k) = if i = i₀ then 2 * v (i, j, k) else 0 := by
            simp only [v₁, PiLp.sub_apply, piLpSign_apply, s₁]
            by_cases hi : i = i₀ <;> simp [hi]; ring
          have h2 : v₂ (i, j, k) = if i = i₀ ∧ j = j₀ then 4 * v (i, j, k) else 0 := by
            simp only [v₂, PiLp.sub_apply, piLpSign_apply, s₂, h1]
            by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]; ring
          have h3 : v₃ (i, j, k) = if i = i₀ ∧ j = j₀ ∧ k = k₀ then 8 * v (i, j, k) else 0 := by
            simp only [v₃, PiLp.sub_apply, piLpSign_apply, s₃, h2]
            by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> by_cases hk : k = k₀ <;>
              simp [hi, hj, hk]; ring
          rw [h3, PiLp.smul_apply, smul_eq_mul]
          by_cases hidx : (i, j, k) = (i₀, j₀, k₀)
          · cases hidx; simp
          · have hnot : ¬ (i = i₀ ∧ j = j₀ ∧ k = k₀) := fun ⟨hi, hj, hk⟩ ↦
              hidx (Prod.ext hi (Prod.ext hj hk))
            simp [hnot, hidx]
        have hsingle₀ : EuclideanSpace.single (i₀, j₀, k₀) (1 : ℝ) ∈ W := by
          have hc8 : 8 * v (i₀, j₀, k₀) ≠ 0 := mul_ne_zero (by norm_num) hijk0
          have hmem := W.smul_mem (8 * v (i₀, j₀, k₀))⁻¹ hv₃W
          rwa [hv₃_eq, smul_smul, inv_mul_cancel₀ hc8, one_smul] at hmem
        have hsingle_all : ∀ idx : ι × ι × ι, EuclideanSpace.single idx (1 : ℝ) ∈ W := by
          rintro ⟨i, j, k⟩
          have h1 := hW _ (hperm₁ (Equiv.swap i₀ i)) _ hsingle₀
          rw [piLpPerm_single 2] at h1
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
            Equiv.swap_apply_left] at h1
          have h2 := hW _ (hperm₂ (Equiv.swap j₀ j)) _ h1
          rw [piLpPerm_single 2] at h2
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
            Equiv.swap_apply_left] at h2
          have h3 := hW _ (hperm₃ (Equiv.swap k₀ k)) _ h2
          rw [piLpPerm_single 2] at h3
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
            Equiv.swap_apply_left] at h3
          exact h3
        rw [Submodule.eq_top_iff']
        intro x
        have hx : x = ∑ idx : ι × ι × ι, x idx • EuclideanSpace.single idx (1 : ℝ) := by
          simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
            ((PiLp.basisFun 2 ℝ (ι × ι × ι)).sum_repr x).symm
        rw [hx]
        exact W.sum_mem fun idx _ ↦ W.smul_mem (x idx) (hsingle_all idx)
    exact NormedSpace.exists_symmetric_johnPosition_closedBall hdim G hG e₀
      fun g hg x ↦ hg x

/-- **Two-sided volume ratio scaling for three-fold `PiLp` projective tensor products.** There
exist universal constants `0 < c₁ ≤ c₂` such that for every `n ≥ 1`, every finite index type `ι`
with `Fintype.card ι = n`, and all exponents `1 ≤ p, q, r ≤ ∞`, the volume ratio of
`PaperLib.PiLpProjectiveTriple p q r ι ι ι` is within `[c₁, c₂]` of
`n ^ (3 / 2) * vol(Φ_{p, q, r}⁻¹(B)) ^ (1 / n ^ 3) *`
`‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖`. -/
theorem exists_volumeRatio_piLpProjectiveTriple_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (ι : Type*) [Fintype ι], Fintype.card ι = n →
          ∀ (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)],
            c₁ * (n : ℝ) ^ (3 / 2 : ℝ) *
              (MeasureTheory.volume.real
                (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
                  Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) *
              ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ ≤
                NormedSpace.volumeRatio (PaperLib.PiLpProjectiveTriple p q r ι ι ι) ∧
            NormedSpace.volumeRatio (PaperLib.PiLpProjectiveTriple p q r ι ι ι) ≤
              c₂ * (n : ℝ) ^ (3 / 2 : ℝ) *
                (MeasureTheory.volume.real
                  (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹'
                    Metric.closedBall 0 1)) ^ (1 / (n ^ 3 : ℝ)) *
                ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by
  classical
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hcube⟩ := NormedSpace.exists_johnPosition_volumeRatio_cube_bounds
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun n hn ι _ hcard p q r _ _ _ ↦ ?_⟩
  let eIdx : (ι × ι × ι) ≃ Fin (n ^ 3) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hcard, pow_three])
  let eProd : EuclideanSpace ℝ (Fin (n ^ 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × ι × ι) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eIdx.symm
  let e₀ := (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι).toContinuousLinearEquiv
  let e₀CLM := e₀.toContinuousLinearMap
  let e : EuclideanSpace ℝ (Fin (n ^ 3)) ≃ₗ[ℝ] PaperLib.PiLpProjectiveTriple p q r ι ι ι :=
    eProd.toLinearEquiv.trans (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι)
  let eCLM := e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨he₀_pos, hmax₀⟩ := piLpProjectiveTriple_johnPosition hn hcard p q r
  have he_clm_eq : eCLM = e₀CLM.comp eProd.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext x; rfl
  have hnorm_eProd : ‖eProd.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    eProd.toLinearIsometry.norm_toContinuousLinearMap_le
  have hnorm_eProd_symm : ‖eProd.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    eProd.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have hnorm_eq : ‖eCLM‖ = ‖e₀CLM‖ := by
    rw [he_clm_eq]
    refine le_antisymm ?_ ?_
    · refine (e₀CLM.opNorm_comp_le _).trans ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm_eProd (norm_nonneg e₀CLM)
    · have hid : e₀CLM = (e₀CLM.comp eProd.toContinuousLinearEquiv.toContinuousLinearMap).comp
          eProd.symm.toContinuousLinearEquiv.toContinuousLinearMap := by ext y; simp
      conv_lhs => rw [hid]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm_eProd_symm (norm_nonneg _)
  have he_pos : 0 < ‖eCLM‖ := by rwa [hnorm_eq]
  have hmax : (e.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft
      (Units.mk0 ‖eCLM‖⁻¹ (inv_ne_zero he_pos.ne')))).IsMaxVolumeEllipsoid := by
    have hcomp := hmax₀.comp_linearIsometryEquiv eProd
    have hsmul_eq :
        e.toContinuousLinearEquiv.trans
          (ContinuousLinearEquiv.smulLeft (Units.mk0 ‖eCLM‖⁻¹ (inv_ne_zero he_pos.ne'))) =
        eProd.toContinuousLinearEquiv.trans (e₀.trans
          (ContinuousLinearEquiv.smulLeft (Units.mk0 ‖e₀CLM‖⁻¹ (inv_ne_zero he₀_pos.ne')))) := by
      refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
      simp [e, e₀, hnorm_eq]
    rwa [hsmul_eq]
  have hvol : MeasureTheory.volume.real (e ⁻¹' Metric.closedBall 0 1) =
      MeasureTheory.volume.real
        (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹' Metric.closedBall 0 1) := by
    have hpre : e ⁻¹' Metric.closedBall 0 1 = eProd ⁻¹'
        (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹' Metric.closedBall 0 1) := by
      ext x; rfl
    have hmeas : MeasureTheory.NullMeasurableSet
        (PaperLib.piLpProjectiveTripleBasisEquiv p q r ι ι ι ⁻¹' Metric.closedBall 0 1)
        MeasureTheory.volume :=
      (Metric.isClosed_closedBall.preimage e₀.continuous).nullMeasurableSet
    rw [hpre, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      eProd.measurePreserving.measure_preimage hmeas]
  have hid_norm : ‖eCLM‖ = ‖PaperLib.piLpProjectiveTripleIdCLM p q r ι‖ := by
    rw [hnorm_eq]; rfl
  have hres := hcube n hn e he_pos hmax
  rwa [hvol, hid_norm] at hres

end ProjectiveTripleVolumeRatio

end PiLp
