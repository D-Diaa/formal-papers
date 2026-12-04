module

public import PaperLib.Geometry.MeanCurvatureBernstein.HeightBound
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Vertical Flattening Diffeomorphism & Cylindrical Projection Identity

This module provides the analytic and geometric tools underlying De Giorgi's tilt-excess
Caccioppoli inequality for perimeter minimizers in `ℝ^{n+1}`:

1. **Preimage diffeomorphism perimeter bound**
   (`HasLocallyFinitePerimeterOn.perimeter_image_le_lintegral_cofactor_preimage`): generalizes the
   cofactor area bound to arbitrary open sets `U` without requiring `K ⊆ U`.
2. **Exact cofactor algebra for rank-1 vertical shears**: computes the determinant, inverse, and
   cofactor of `I - ℓ ⊗ eLast n`, together with the sharp pointwise bound
   `‖cof(DΦ) ν‖ ≤ 1 + q² / 2`.
3. **Cylindrical projection identity (`projection_identity_cylinder`)**: when `s` is separated into
   empty upper and full lower slabs inside `openCylinder ρ H`,
   `∫_{∂*s ∩ C(ρ, H)} ⟪ν_s, eLast n⟫ dμHE[n] = vol_n(B'_ρ)`.
4. **Vertical flattening diffeomorphism (`flattenMap`)**: global `C²` vertical compression map
   with continuous inverse, positive Jacobian determinant, sharp cofactor bound, and slab preimage
   estimates.
-/

public section

open Filter Function MeasureTheory Metric Module Set Topology TopologicalSpace TestFunction
open scoped ContDiff ENNReal NNReal RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

open TauCeti
open PaperLib.Geometry.MeanCurvatureBernstein

section DiffeoPreimageBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Universal diffeomorphism perimeter bound on arbitrary open sets**: if `Φ` is a global `C²`
diffeomorphism with positive Jacobian determinant and continuous inverse `Ψ`, and `s` has locally
finite perimeter on `⊤`, then for every open set `U`,
`P(Φ '' s; U) ≤ ∫⁻ x in ∂*(s; ⊤) ∩ Φ⁻¹(U), ‖cof(DΦ x) ν_s(x)‖ₑ`. -/
theorem HasLocallyFinitePerimeterOn.perimeter_image_le_lintegral_cofactor_preimage
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    {Φ Ψ : E → E} (hleft : LeftInverse Ψ Φ) (hright : RightInverse Ψ Φ)
    (hΦ : ContDiff ℝ 2 Φ) (hΨ : Continuous Ψ) (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det)
    (U : Opens E) :
    perimeter volume U (Φ '' s) ≤
      ∫⁻ x in reducedBoundary volume (⊤ : Opens E) s ∩ Φ ⁻¹' (U : Set E),
        ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume (⊤ : Opens E) s x)‖ₑ
          ∂μHE[finrank ℝ E - 1] := by
  have hs_nm : NullMeasurableSet s volume := by simpa using hs.nullMeasurableSet_inter
  have hΦs_nm : NullMeasurableSet (Φ '' s) volume :=
    nullMeasurableSet_image_of_diffeo hleft hright (hΦ.of_le (by norm_num)) hΨ hs_nm
  have hΦs_U_nm : NullMeasurableSet ((Φ '' s) ∩ (U : Set E)) volume :=
    hΦs_nm.inter U.isOpen.measurableSet.nullMeasurableSet
  rw [perimeter_def, totalVariationOn_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hφ_cd : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
  have hdiv_eq : ∫ y, TestFunction.divergenceCLM φ y * (Φ '' s).indicator 1 y =
      ∫ y in Φ '' s, LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) y : E →ₗ[ℝ] E) := by
    have hoff (y : E) (hy : y ∉ (U : Set E)) :
        LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) y : E →ₗ[ℝ] E) = 0 := by
      have h0 : (φ : E → E) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
        hy (φ.tsupport_subset h)
      simp [h0.fderiv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Φ '' s)) hoff,
      Measure.restrict_restrict U.isOpen.measurableSet, inter_comm,
      ← integral_indicator₀ hΦs_U_nm]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change TestFunction.divergenceCLM φ y * (Φ '' s).indicator 1 y = _
    rw [TestFunction.divergenceCLM_apply]
    by_cases hyU : y ∈ (U : Set E)
    · by_cases hys : y ∈ Φ '' s <;> simp [hyU, hys]
    · simp [hyU, hoff y hyU]
  have hoff_R (x : E) (hx : x ∉ Φ ⁻¹' (U : Set E)) :
      ⟪φ (Φ x), (fderiv ℝ Φ x).det •
        (Ring.inverse (fderiv ℝ Φ x)).adjoint
          (outerNormal volume (⊤ : Opens E) s x)⟫ = 0 := by
    have hφ0 : φ (Φ x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
    simp [hφ0]
  have hpre_meas : MeasurableSet (Φ ⁻¹' (U : Set E)) :=
    (U.isOpen.preimage hΦ.continuous).measurableSet
  rw [hdiv_eq, hs.integral_trace_fderiv_image_eq hleft hright hΦ hΨ hdet hφ_cd
    φ.hasCompactSupport (subset_univ _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := μHE[finrank ℝ E - 1].restrict (reducedBoundary volume (⊤ : Opens E) s)) hoff_R,
    Measure.restrict_restrict hpre_meas, inter_comm]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' (measurableSet_reducedBoundary_measurability.inter hpre_meas) fun x _ ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖⟪φ (Φ x), (fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume (⊤ : Opens E) s x)⟫‖
      ≤ ‖φ (Φ x)‖ * ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume (⊤ : Opens E) s x)‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume (⊤ : Opens E) s x)‖ :=
        mul_le_mul_of_nonneg_right (hφ (Φ x)) (norm_nonneg _)
    _ = _ := one_mul _

end DiffeoPreimageBound

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein
open PaperLib.Geometry.MeasureTheory

section ShearLinearAlgebra

private lemma eLast_last (n : ℕ) : (eLast n) (Fin.last n) = 1 := by
  rw [← inner_eLast_right, real_inner_self_eq_norm_sq, norm_eLast, one_pow]

private lemma eLast_of_ne {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    (eLast n) i = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
  rw [← projInit_apply, projInit_eLast]
  rfl

/-- Determinant of a vertical rank-1 shear `I - ℓ ⊗ eLast n` equals `1 - ℓ (eLast n)`. -/
private lemma det_sub_smulRight_eLast {n : ℕ}
    (ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      ℓ.smulRight (eLast n)).det = 1 - ℓ (eLast n) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ _ - ℓ.smulRight (eLast n)
  have hM_entry (i j : Fin (n + 1)) :
      LinearMap.toMatrix e.toBasis e.toBasis (L : _ →ₗ[ℝ] _) i j =
        (if i = j then (1 : ℝ) else 0) - ℓ (e j) * (eLast n) i := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
      ContinuousLinearMap.coe_coe]
    simp only [L, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [show e j = EuclideanSpace.single j (1 : ℝ) from
        EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ j,
      PiLp.single_apply]
  have htri : (LinearMap.toMatrix e.toBasis e.toBasis (L : _ →ₗ[ℝ] _)).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hne : i ≠ j := ne_of_lt hij'
    have hne_last : i ≠ Fin.last n := ne_of_lt (hij'.trans_le (Fin.le_last j))
    rw [hM_entry i j, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), eLast_of_ne hne_last,
      mul_zero, sub_zero]
  rw [show ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      ℓ.smulRight (eLast n) = L from rfl,
    ContinuousLinearMap.det, ← LinearMap.det_toMatrix e.toBasis,
    Matrix.det_of_isLowerTriangular _ htri]
  have hdiag (i : Fin (n + 1)) :
      LinearMap.toMatrix e.toBasis e.toBasis (L : _ →ₗ[ℝ] _) i i =
        if i = Fin.last n then 1 - ℓ (eLast n) else 1 := by
    rw [hM_entry i i]
    simp only [↓reduceIte]
    by_cases hi : i = Fin.last n
    · subst hi
      have hb_last : e (Fin.last n) = eLast n := by
        ext k
        rw [show e (Fin.last n) = EuclideanSpace.single (Fin.last n) (1 : ℝ) from
            EuclideanSpace.basisFun_apply (Fin (n + 1)) ℝ (Fin.last n),
          PiLp.single_apply]
        by_cases hk : k = Fin.last n
        · subst hk; simp [eLast_last]
        · simp [hk, eLast_of_ne hk]
      simp [hb_last, eLast_last]
    · simp [hi, eLast_of_ne hi]
  simp only [hdiag, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact Sherman–Morrison inverse of a vertical rank-1 shear `I - ℓ ⊗ eLast n`. -/
private lemma ringInverse_sub_smulRight_eLast {n : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} (hℓ : ℓ (eLast n) < 1) :
    Ring.inverse (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      ℓ.smulRight (eLast n)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
        ((1 - ℓ (eLast n))⁻¹ • ℓ).smulRight (eLast n) := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ _ - ℓ.smulRight (eLast n)
  let K : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ _ + ((1 - ℓ (eLast n))⁻¹ • ℓ).smulRight (eLast n)
  have hne : 1 - ℓ (eLast n) ≠ 0 := sub_ne_zero.mpr hℓ.ne'
  have hLK : L * K = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [L, K, mul_apply_eq_comp, one_apply_eq_self, sub_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    rw [map_add, map_smul, smul_eq_mul]
    have hcoeff : (1 - ℓ (eLast n))⁻¹ * ℓ w -
        (ℓ w + (1 - ℓ (eLast n))⁻¹ * ℓ w * ℓ (eLast n)) = 0 := by
      field_simp [hne]; ring
    calc w + ((1 - ℓ (eLast n))⁻¹ * ℓ w) • eLast n -
          (ℓ w + (1 - ℓ (eLast n))⁻¹ * ℓ w * ℓ (eLast n)) • eLast n
        = w + ((1 - ℓ (eLast n))⁻¹ * ℓ w -
            (ℓ w + (1 - ℓ (eLast n))⁻¹ * ℓ w * ℓ (eLast n))) • eLast n := by
          rw [add_sub_assoc, ← sub_smul]
      _ = w := by rw [hcoeff, zero_smul, add_zero]
  have hKL : K * L = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [L, K, mul_apply_eq_comp, one_apply_eq_self, sub_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    rw [map_sub, map_smul, smul_eq_mul]
    have hcoeff : -ℓ w + (1 - ℓ (eLast n))⁻¹ * (ℓ w - ℓ w * ℓ (eLast n)) = 0 := by
      field_simp [hne]; ring
    calc w - ℓ w • eLast n +
          ((1 - ℓ (eLast n))⁻¹ * (ℓ w - ℓ w * ℓ (eLast n))) • eLast n
        = w + (-ℓ w + (1 - ℓ (eLast n))⁻¹ *
            (ℓ w - ℓ w * ℓ (eLast n))) • eLast n := by
          rw [sub_eq_add_neg, ← neg_smul, add_assoc, ← add_smul]
      _ = w := by rw [hcoeff, zero_smul, add_zero]
  let u : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))ˣ :=
    ⟨L, K, hLK, hKL⟩
  simpa [u] using Ring.inverse_unit u

/-- Exact cofactor action of a vertical shear `L = I - ℓ ⊗ eLast n` on a vector `ν`:
`cof(L) ν = (1 - ℓ (eLast n)) • ν + ν_n • g` where `ℓ w = ⟪g, w⟫`. -/
private lemma cofactor_sub_smulRight_eLast {n : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} (hℓ : ℓ (eLast n) < 1)
    (ν : EuclideanSpace ℝ (Fin (n + 1))) :
    let L := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      ℓ.smulRight (eLast n)
    let g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm ℓ
    L.det • (Ring.inverse L).adjoint ν =
      (1 - ℓ (eLast n)) • ν + (ν (Fin.last n)) • g := by
  intro L g
  have hne : 1 - ℓ (eLast n) ≠ 0 := sub_ne_zero.mpr hℓ.ne'
  have hadj : ∀ (φ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (v : EuclideanSpace ℝ (Fin (n + 1))),
      (φ.smulRight (eLast n)).adjoint v =
        (v (Fin.last n)) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm φ := by
    intro φ v
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.smulRight_apply,
      real_inner_smul_right, real_inner_smul_left,
      InnerProductSpace.toDual_symm_apply, inner_eLast_right]
    ring
  rw [det_sub_smulRight_eLast ℓ, ringInverse_sub_smulRight_eLast hℓ, map_add,
    add_apply, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, hadj, map_smul, smul_add, smul_smul, smul_smul,
    mul_comm (1 - ℓ (eLast n)), mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Sharp pointwise norm bound for the cofactor of a vertical shear `I - ℓ ⊗ eLast n`:
if `‖ν‖ = 1`, `ℓ (eLast n) = p ∈ [0, 1)`, and `‖projInit n g‖ ≤ √p * q`
(`q ≥ 0`), then `‖cof(L) ν‖ ≤ 1 + q² / 2`. -/
private lemma norm_cofactor_shear_le {n : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q)
    (hℓ_last : ℓ (eLast n) = p)
    (hℓ_horiz : ‖projInit n
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm ℓ)‖ ≤
      Real.sqrt p * q)
    {ν : EuclideanSpace ℝ (Fin (n + 1))} (hν : ‖ν‖ = 1) :
    let L := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      ℓ.smulRight (eLast n)
    ‖L.det • (Ring.inverse L).adjoint ν‖ ≤ 1 + q ^ 2 / 2 := by
  intro L
  set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm ℓ
  set w := L.det • (Ring.inverse L).adjoint ν
  have hw : w = (1 - p) • ν + (ν (Fin.last n)) • g := by
    have h1 := cofactor_sub_smulRight_eLast (hℓ_last.symm ▸ hp1) ν
    rw [hℓ_last] at h1
    exact h1
  have hg_last : g (Fin.last n) = p := by
    have h1 : ⟪g, eLast n⟫ = ℓ (eLast n) := by
      simp [g, InnerProductSpace.toDual_symm_apply]
    rwa [inner_eLast_right, hℓ_last] at h1
  have hw_last : w (Fin.last n) = ν (Fin.last n) := by
    rw [hw]; simp [hg_last]; ring
  have hw_horiz :
      projInit n w = (1 - p) • projInit n ν + (ν (Fin.last n)) • projInit n g := by
    rw [hw, map_add, map_smul, map_smul]
  have hν_sq : ‖projInit n ν‖ ^ 2 + (ν (Fin.last n)) ^ 2 = 1 := by
    rw [← norm_sq_eq_projInit_add_last, hν, one_pow]
  have hν_last_abs : |ν (Fin.last n)| ≤ 1 := by
    have h1 : (ν (Fin.last n)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖projInit n ν‖]
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (ν (Fin.last n))]
  have hhoriz_norm : ‖projInit n w‖ ≤ (1 - p) * ‖projInit n ν‖ +
      |ν (Fin.last n)| * (Real.sqrt p * q) := by
    rw [hw_horiz]
    calc ‖(1 - p) • projInit n ν + (ν (Fin.last n)) • projInit n g‖
        ≤ ‖(1 - p) • projInit n ν‖ + ‖(ν (Fin.last n)) • projInit n g‖ :=
          norm_add_le _ _
      _ = (1 - p) * ‖projInit n ν‖ + |ν (Fin.last n)| * ‖projInit n g‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
      _ ≤ (1 - p) * ‖projInit n ν‖ + |ν (Fin.last n)| * (Real.sqrt p * q) := by
          gcongr
  have hw_sq : ‖w‖ ^ 2 ≤ 1 + q ^ 2 := by
    rw [norm_sq_eq_projInit_add_last, hw_last]
    have hsq1 : ‖projInit n w‖ ^ 2 ≤
        ((1 - p) * ‖projInit n ν‖ + |ν (Fin.last n)| * (Real.sqrt p * q)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hhoriz_norm 2
    have hcross : 2 * (1 - p) * |ν (Fin.last n)| * (Real.sqrt p * q) * ‖projInit n ν‖ ≤
        p * ‖projInit n ν‖ ^ 2 + (1 - p) ^ 2 * q ^ 2 := by
      have hnonneg : 0 ≤ 2 * (1 - p) * (Real.sqrt p * q) * ‖projInit n ν‖ := by positivity
      have h1 : 2 * (1 - p) * |ν (Fin.last n)| * (Real.sqrt p * q) * ‖projInit n ν‖ ≤
          2 * (1 - p) * (Real.sqrt p * q) * ‖projInit n ν‖ := by
        nlinarith [hν_last_abs]
      have h2 : 0 ≤ (Real.sqrt p * ‖projInit n ν‖ - (1 - p) * q) ^ 2 := sq_nonneg _
      have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
      nlinarith
    have hquad : (|ν (Fin.last n)| * (Real.sqrt p * q)) ^ 2 ≤ p * q ^ 2 := by
      have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
      have habs2 : |ν (Fin.last n)| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ν (Fin.last n))]
      have heq : (|ν (Fin.last n)| * (Real.sqrt p * q)) ^ 2 =
          |ν (Fin.last n)| ^ 2 * (p * q ^ 2) := by
        calc (|ν (Fin.last n)| * (Real.sqrt p * q)) ^ 2
            = |ν (Fin.last n)| ^ 2 * (Real.sqrt p ^ 2 * q ^ 2) := by ring
          _ = |ν (Fin.last n)| ^ 2 * (p * q ^ 2) := by rw [hsp]
      rw [heq]
      nlinarith [mul_nonneg hp0 (sq_nonneg q)]
    have hp_comb : (1 - p) ^ 2 + p ≤ 1 := by nlinarith
    have hstep1 : ‖projInit n w‖ ^ 2 + (ν (Fin.last n)) ^ 2 ≤
        ((1 - p) ^ 2 + p) * ‖projInit n ν‖ ^ 2 + (ν (Fin.last n)) ^ 2 +
          ((1 - p) ^ 2 + p) * q ^ 2 := by
      nlinarith
    have hstep2 : ((1 - p) ^ 2 + p) * ‖projInit n ν‖ ^ 2 ≤ ‖projInit n ν‖ ^ 2 := by
      nlinarith [sq_nonneg ‖projInit n ν‖]
    have hstep3 : ((1 - p) ^ 2 + p) * q ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg q]
    linarith
  have hsq_le : ‖w‖ ^ 2 ≤ (1 + q ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg q]
  nlinarith [norm_nonneg w, sq_nonneg q]

end ShearLinearAlgebra

section ProjectionIdentity

/-- **Cylindrical projection identity**: if `s` has locally finite perimeter on `⊤`, its reduced
boundary inside `openCylinder ρ H` lies in `{|z_n| ≤ h}` (`0 ≤ h < H`), and `s` is a.e. empty
on `openSlab ρ h H` and a.e. full on `openSlab ρ (-H) (-h)`, then
`∫_{∂*s ∩ openCylinder ρ H} ⟪ν_s, eLast n⟫ dμHE[n] = volume.real (ball 0 ρ)`. -/
theorem projection_identity_cylinder {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    {ρ h H : ℝ} (hρ : 0 < ρ) (hh0 : 0 ≤ h) (hhH : h < H)
    (hheight : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H,
      |z (Fin.last n)| ≤ h)
    (hempty : volume (s ∩ openSlab (n := n) ρ h H) = 0)
    (hfull : volume (openSlab (n := n) ρ (-H) (-h) \ s) = 0) :
    ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H,
      ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ∂μHE[n] =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
  have hs_nm : NullMeasurableSet s volume := by simpa using hs.nullMeasurableSet_inter
  obtain ⟨s₀, hs₀_meas, hs_ae⟩ := hs_nm
  have hempty₀ : volume (s₀ ∩ openSlab (n := n) ρ h H) = 0 := by
    rw [measure_congr (hs_ae.symm.inter EventuallyEqSet.rfl), hempty]
  have hfull₀ : volume (openSlab (n := n) ρ (-H) (-h) \ s₀) = 0 := by
    rw [measure_congr (EventuallyEqSet.rfl.diff hs_ae.symm), hfull]
  -- Vertical cutoff `ζ(t)` equal to `1` on `|t| ≤ h₁` and `0` on `|t| ≥ H₁`.
  set h₁ : ℝ := h + (H - h) / 4
  set H₁ : ℝ := H - (H - h) / 4
  have hh_lt_h₁ : h < h₁ := by dsimp [h₁]; linarith
  have hh₁_lt_H₁ : h₁ < H₁ := by dsimp [h₁, H₁]; linarith
  have hH₁_lt_H : H₁ < H := by dsimp [H₁]; linarith
  have hh₁_pos : 0 < h₁ := by linarith
  have hh₁_sq : h₁ ^ 2 < H₁ ^ 2 := by nlinarith
  let ζ : ℝ → ℝ := fun t ↦ smoothStepDown (h₁ ^ 2) (H₁ ^ 2) (t ^ 2)
  have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ :=
    (contDiff_smoothStepDown (h₁ ^ 2) (H₁ ^ 2)).comp (contDiff_id.pow 2)
  have hζ_one {t : ℝ} (ht : |t| ≤ h₁) : ζ t = 1 :=
    smoothStepDown_eq_one hh₁_sq (by rw [← sq_abs]; nlinarith [abs_nonneg t])
  have hζ_zero {t : ℝ} (ht : H₁ ≤ |t|) : ζ t = 0 :=
    smoothStepDown_eq_zero hh₁_sq (by
      have : H₁ ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg t]
      rwa [sq_abs] at this)
  have hζ_supp_Icc : support ζ ⊆ Icc (-H₁) H₁ := fun t ht ↦ by
    by_contra hnot
    refine ht (hζ_zero ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hζ_tsupp : tsupport ζ ⊆ Icc (-H₁) H₁ := closure_minimal hζ_supp_Icc isClosed_Icc
  have hζ_deriv_zero_inner {t : ℝ} (ht : |t| < h₁) : deriv ζ t = 0 := by
    have hev : ζ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_Ioo (a := -h₁) (b := h₁)).mem_nhds (abs_lt.mp ht)] with u hu
      exact hζ_one (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
    rw [hev.deriv_eq, deriv_const]
  have hζ_deriv_zero_outer {t : ℝ} (ht : H₁ < |t|) : deriv ζ t = 0 := by
    have hev : ζ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
      exact hζ_zero hu.le
    rw [hev.deriv_eq, deriv_const]
  have hζ_deriv_cont : Continuous (deriv ζ) := (hζ_cd.continuous_deriv (by simp))
  have hζ_deriv_hc : HasCompactSupport (deriv ζ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -H₁) (b := H₁))
      (fun t ht ↦ by
        by_contra hnot
        refine ht (hζ_deriv_zero_outer ?_)
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith)
  have hζ_deriv_int : Integrable (deriv ζ) volume :=
    hζ_deriv_cont.integrable_of_hasCompactSupport hζ_deriv_hc
  have hζ_ftc : ∫ t in Ioo (-H) (-h₁), deriv ζ t = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -H ≤ -h₁ by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hζ_cd.differentiable (by simp) t).hasDerivAt)
        hζ_deriv_int.intervalIntegrable,
      hζ_one (by rw [abs_neg, abs_of_pos hh₁_pos]),
      hζ_zero (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), sub_zero]
  -- Null sets in product space corresponding to the empty upper slab and full lower slab.
  have hnull_pos : (volume.prod volume)
      (graphSplitCLE n ⁻¹' (s₀ ∩ openSlab (n := n) ρ h H)) = 0 := by
    rw [(measurePreserving_graphSplitCLE n).measure_preimage_emb
      (graphSplitCLE n).toHomeomorph.measurableEmbedding, hempty₀]
  have hnull_neg : (volume.prod volume)
      (graphSplitCLE n ⁻¹' (openSlab (n := n) ρ (-H) (-h) \ s₀)) = 0 := by
    rw [(measurePreserving_graphSplitCLE n).measure_preimage_emb
      (graphSplitCLE n).toHomeomorph.measurableEmbedding, hfull₀]
  have hnull_pts : (volume.prod volume)
      ({p : EuclideanSpace ℝ (Fin n) × ℝ |
        p.2 = h₁ ∨ p.2 = -h₁ ∨ p.2 = H₁ ∨ p.2 = -H₁}) = 0 := by
    have hS : ({p : EuclideanSpace ℝ (Fin n) × ℝ |
        p.2 = h₁ ∨ p.2 = -h₁ ∨ p.2 = H₁ ∨ p.2 = -H₁}) =
        univ ×ˢ ({h₁, -h₁, H₁, -H₁} : Set ℝ) := by
      ext ⟨x', t⟩; simp
    rw [hS, Measure.prod_prod]
    have hfin : ({h₁, -h₁, H₁, -H₁} : Set ℝ).Countable :=
      (((Set.countable_singleton (-H₁)).insert H₁).insert (-h₁)).insert h₁
    rw [hfin.measure_zero volume, mul_zero]
  have hmem_cyl {z : EuclideanSpace ℝ (Fin (n + 1))} :
      z ∈ openCylinder (n := n) ρ H ↔ ‖projInit n z‖ < ρ ∧ |z (Fin.last n)| < H := by
    conv_lhs => rw [← graphSplitCLE_projInit_last z]
    rw [graphSplitCLE_mem_openCylinder_iff, mem_ball_zero_iff, mem_Ioo, abs_lt]
  -- Sequence of radial horizontal cutoffs `η_k` increasing to `(ball 0 ρ).indicator 1`.
  let η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x' ↦
    smoothStepDown ((ρ * (1 - 1 / (k + 3 : ℝ))) ^ 2)
      ((ρ * (1 - 1 / (2 * (k + 3 : ℝ)))) ^ 2) (‖x'‖ ^ 2)
  have hrk_lt (k : ℕ) : 0 < ρ * (1 - 1 / (k + 3 : ℝ)) ∧
      ρ * (1 - 1 / (k + 3 : ℝ)) < ρ * (1 - 1 / (2 * (k + 3 : ℝ))) ∧
      ρ * (1 - 1 / (2 * (k + 3 : ℝ))) < ρ := by
    have hk : (0 : ℝ) < k + 3 := by positivity
    have h1 : 1 / (k + 3 : ℝ) < 1 := by rw [div_lt_one hk]; linarith
    have h2 : 1 / (2 * (k + 3 : ℝ)) < 1 / (k + 3 : ℝ) :=
      one_div_lt_one_div_of_lt hk (by linarith)
    have h3 : (0 : ℝ) < 1 / (2 * (k + 3 : ℝ)) := by positivity
    refine ⟨mul_pos hρ (by linarith), mul_lt_mul_of_pos_left (by linarith) hρ, ?_⟩
    nlinarith
  have hη_01 (k : ℕ) (x' : EuclideanSpace ℝ (Fin n)) : 0 ≤ η k x' ∧ η k x' ≤ 1 := by
    have hsq : (ρ * (1 - 1 / (k + 3 : ℝ))) ^ 2 < (ρ * (1 - 1 / (2 * (k + 3 : ℝ)))) ^ 2 := by
      nlinarith [hrk_lt k]
    exact ⟨smoothStepDown_nonneg hsq _, smoothStepDown_le_one hsq _⟩
  have hη_tsupp (k : ℕ) : tsupport (η k) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    have h := hrk_lt k
    exact (tsupport_smoothStepDown_norm_sq_subset h.1 h.2.1).trans
      (ball_subset_ball h.2.2.le)
  have hη_zero_out (k : ℕ) {x' : EuclideanSpace ℝ (Fin n)}
      (hx' : x' ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ρ) : η k x' = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx' (hη_tsupp k hm)
  have hη_cd (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (η k) :=
    (contDiff_smoothStepDown _ _).comp (contDiff_norm_sq ℝ)
  have hη_hc (k : ℕ) : HasCompactSupport (η k) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
      ((subset_tsupport _).trans ((hη_tsupp k).trans ball_subset_closedBall))
  have hη_int (k : ℕ) : Integrable (η k) volume :=
    (hη_cd k).continuous.integrable_of_hasCompactSupport (hη_hc k)
  -- For each `k`, Gauss–Green on `X_k(z) = (η k (projInit n z) * ζ (z_n)) • eLast n`.
  have heq_k (k : ℕ) : ∫ x', η k x' =
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H,
        η k (projInit n z) * ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ∂μHE[n] := by
    let X : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun z ↦ (η k (projInit n z) * ζ (z (Fin.last n))) • eLast n
    have hX_cd : ContDiff ℝ 1 X :=
      ((((hη_cd k).of_le (by simp)).comp (projInit n).contDiff).mul
        ((hζ_cd.of_le (by simp)).comp
          (EuclideanSpace.proj (Fin.last n) :
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff)).smul contDiff_const
    have hX_hc : HasCompactSupport X := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ |>.prod
          (isCompact_Icc (a := -H₁) (b := H₁))).image
          (graphSplitCLE n).continuous) fun z hz ↦ ?_
      have hne : η k (projInit n z) * ζ (z (Fin.last n)) ≠ 0 := fun h0 ↦ hz (by simp [X, h0])
      have h1 : projInit n z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ :=
        ball_subset_closedBall (hη_tsupp k (subset_tsupport _ (left_ne_zero_of_mul hne)))
      have h2 : z (Fin.last n) ∈ Icc (-H₁) H₁ :=
        hζ_tsupp (subset_tsupport _ (right_ne_zero_of_mul hne))
      exact ⟨(projInit n z, z (Fin.last n)), ⟨h1, h2⟩, graphSplitCLE_projInit_last z⟩
    have hdiv_X (z : EuclideanSpace ℝ (Fin (n + 1))) :
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (fderiv ℝ X z : _ →ₗ[ℝ] _) =
          η k (projInit n z) * deriv ζ (z (Fin.last n)) := by
      have hg₁ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ η k (projInit n y))
          ((fderiv ℝ (η k) (projInit n z)).comp (projInit n)) z :=
        (((hη_cd k).differentiable (by simp) (projInit n z)).hasFDerivAt).comp z
          (projInit n).hasFDerivAt
      have hg₂ := ((hζ_cd.differentiable (by simp)
          (z (Fin.last n))).hasDerivAt).comp_hasFDerivAt z
        (EuclideanSpace.proj (Fin.last n) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
      have hmul := hg₁.mul hg₂
      have he : (eLast n) (Fin.last n) = 1 := eLast_last n
      rw [show X = fun y ↦ ((fun y ↦ η k (projInit n y)) *
          (ζ ∘ (EuclideanSpace.proj (Fin.last n) :
            EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))) y • eLast n from rfl,
        trace_fderiv_smul_const hmul.differentiableAt (eLast n), hmul.fderiv]
      simp [projInit_eLast, he]
    have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal hX_cd hX_hc (subset_univ _)
    have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    rw [hfd] at hGG
    have hLHS : ∫ z in s,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (fderiv ℝ X z : _ →ₗ[ℝ] _) =
        ∫ x', η k x' := by
      rw [setIntegral_congr_set hs_ae]
      set G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
        s₀.indicator 1 z * (η k (projInit n z) * deriv ζ (z (Fin.last n)))
      have h1 : ∫ z in s₀,
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (fderiv ℝ X z : _ →ₗ[ℝ] _) = ∫ z, G z := by
        rw [setIntegral_congr_fun hs₀_meas fun z _ ↦ hdiv_X z,
          ← integral_indicator hs₀_meas]
        congr 1; ext z
        by_cases hm : z ∈ s₀ <;> simp [hm, G]
      have h2 : ∫ z, G z = ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, G (graphSplitCLE n p) :=
        ((measurePreserving_graphSplitCLE n).integral_comp
          (graphSplitCLE n).toHomeomorph.measurableEmbedding G).symm
      have hG_ae : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ G (graphSplitCLE n p)) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)]
          fun p ↦ η k p.1 * (Ioo (-H) (-h₁)).indicator (deriv ζ) p.2 := by
        have h1_ae : ∀ᵐ p ∂(volume.prod volume),
            p ∉ graphSplitCLE n ⁻¹' (s₀ ∩ openSlab (n := n) ρ h H) :=
          compl_mem_ae_iff.mpr (by simpa [compl_compl] using hnull_pos)
        have h2_ae : ∀ᵐ p ∂(volume.prod volume),
            p ∉ graphSplitCLE n ⁻¹' (openSlab (n := n) ρ (-H) (-h) \ s₀) :=
          compl_mem_ae_iff.mpr (by simpa [compl_compl] using hnull_neg)
        have h3_ae : ∀ᵐ p ∂(volume.prod volume),
            p ∉ {p : EuclideanSpace ℝ (Fin n) × ℝ |
              p.2 = h₁ ∨ p.2 = -h₁ ∨ p.2 = H₁ ∨ p.2 = -H₁} :=
          compl_mem_ae_iff.mpr (by simpa [compl_compl] using hnull_pts)
        filter_upwards [h1_ae, h2_ae, h3_ae] with ⟨x', t⟩ hp1 hp2 hp3
        simp only [G, projInit_graphSplitCLE, graphSplitCLE_last]
        by_cases hx' : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ
        · by_cases ht_neg : t ∈ Ioo (-H) (-h₁)
          · have hmem_slab : graphSplitCLE n (x', t) ∈ openSlab (n := n) ρ (-H) (-h) :=
              graphSplitCLE_mem_openSlab_iff.mpr ⟨hx', ht_neg.1, by linarith [ht_neg.2]⟩
            have hmem_s₀ : graphSplitCLE n (x', t) ∈ s₀ := by
              by_contra hnot; exact hp2 ⟨hmem_slab, hnot⟩
            simp [hmem_s₀, ht_neg]
          · rw [indicator_of_notMem ht_neg, mul_zero]
            rcases lt_or_ge (|t|) h₁ with hlt | hge
            · simp [hζ_deriv_zero_inner hlt]
            · rcases lt_or_ge H₁ (|t|) with hgt | hle
              · simp [hζ_deriv_zero_outer hgt]
              · have hne : t ≠ h₁ ∧ t ≠ -h₁ ∧ t ≠ H₁ ∧ t ≠ -H₁ := by
                  simp only [not_or] at hp3
                  exact ⟨hp3.1, hp3.2.1, hp3.2.2.1, hp3.2.2.2⟩
                have ht_pos : t ∈ Ioo h₁ H₁ := by
                  rcases lt_or_ge t 0 with hneg | hnn
                  · rw [abs_of_neg hneg] at hge hle
                    exfalso
                    exact ht_neg ⟨by linarith, lt_of_le_of_ne (by linarith) hne.2.1⟩
                  · rw [abs_of_nonneg hnn] at hge hle
                    exact ⟨lt_of_le_of_ne hge hne.1.symm, lt_of_le_of_ne hle hne.2.2.1⟩
                have hmem_slab : graphSplitCLE n (x', t) ∈ openSlab (n := n) ρ h H :=
                  graphSplitCLE_mem_openSlab_iff.mpr
                    ⟨hx', by linarith [ht_pos.1], by linarith [ht_pos.2]⟩
                have hnmem_s₀ : graphSplitCLE n (x', t) ∉ s₀ :=
                  fun hm ↦ hp1 ⟨hm, hmem_slab⟩
                simp [hnmem_s₀]
        · simp [hη_zero_out k hx']
      rw [h1, h2, Measure.volume_eq_prod, integral_congr_ae hG_ae, integral_prod_mul,
        integral_indicator measurableSet_Ioo, hζ_ftc, mul_one]
    have hRHS : ∫ z in reducedBoundary volume (⊤ : Opens _) s,
        ⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ ∂μHE[n] =
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H,
          η k (projInit n z) *
            ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ∂μHE[n] := by
      have hoff (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∉ openCylinder (n := n) ρ H) :
          ⟪X z, outerNormal volume (⊤ : Opens _) s z⟫ = 0 := by
        have hzero : η k (projInit n z) * ζ (z (Fin.last n)) = 0 := by
          by_cases hx' : projInit n z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ
          · have ht_ge : H ≤ |z (Fin.last n)| := by
              by_contra hlt; push Not at hlt
              exact hz (hmem_cyl.mpr ⟨mem_ball_zero_iff.mp hx', hlt⟩)
            rw [hζ_zero (by linarith), mul_zero]
          · rw [hη_zero_out k hx', zero_mul]
        simp [X, hzero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (μ := μHE[n].restrict (reducedBoundary volume (⊤ : Opens _) s)) hoff,
        Measure.restrict_restrict (isOpen_openCylinder ρ H).measurableSet, inter_comm]
      refine setIntegral_congr_fun
        (measurableSet_reducedBoundary_measurability.inter (isOpen_openCylinder ρ H).measurableSet)
        fun z hz ↦ ?_
      have hζ1 : ζ (z (Fin.last n)) = 1 := hζ_one ((hheight z hz).trans hh_lt_h₁.le)
      simp only [X, hζ1, mul_one, real_inner_smul_left, real_inner_comm (eLast n)]
    rw [← hLHS, hGG, hRHS]
  -- Pass `k → ∞` via dominated convergence on both sides.
  have hη_lim (x' : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k ↦ η k x') atTop
        (𝓝 ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator 1 x')) := by
    by_cases hx' : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ
    · rw [indicator_of_mem hx', Pi.one_apply]
      rw [mem_ball_zero_iff] at hx'
      obtain ⟨N, hN⟩ := exists_nat_gt (ρ / (ρ - ‖x'‖))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_gt : ρ / (ρ - ‖x'‖) < k + 3 :=
        hN.trans_le (by exact_mod_cast (hk.trans (Nat.le_add_right k 3)))
      have hnorm_le : ‖x'‖ ≤ ρ * (1 - 1 / (k + 3 : ℝ)) := by
        have h1 : ρ / (k + 3 : ℝ) < ρ - ‖x'‖ :=
          (div_lt_iff₀ (by positivity)).mpr (by
            have h2 := (div_lt_iff₀ (show 0 < ρ - ‖x'‖ by linarith)).mp hk_gt
            linarith)
        have : ρ * (1 - 1 / (k + 3 : ℝ)) = ρ - ρ / (k + 3 : ℝ) := by ring
        linarith
      have hsq : (ρ * (1 - 1 / (k + 3 : ℝ))) ^ 2 < (ρ * (1 - 1 / (2 * (k + 3 : ℝ)))) ^ 2 := by
        nlinarith [hrk_lt k]
      exact smoothStepDown_eq_one hsq (by nlinarith [norm_nonneg x', (hrk_lt k).1])
    · rw [indicator_of_notMem hx']
      exact tendsto_const_nhds.congr fun k ↦ (hη_zero_out k hx').symm
  have hLHS_lim : Tendsto (fun k ↦ ∫ x', η k x') atTop
      (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ))) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun x' ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) x')
      (fun k ↦ (hη_cd k).continuous.aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const (μ := volume) (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)))
      (fun k ↦ Eventually.of_forall fun x' ↦ by
        rw [Real.norm_of_nonneg (hη_01 k x').1]
        by_cases hx' : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ
        · rw [indicator_of_mem hx', Pi.one_apply]; exact (hη_01 k x').2
        · rw [indicator_of_notMem hx', hη_zero_out k hx'])
      (Eventually.of_forall hη_lim)
    rwa [integral_indicator_one measurableSet_ball] at hlim
  have hfin_cyl : μHE[n] (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H) <
      (∞ : ℝ≥0∞) := by
    have hK_cpt : IsCompact (graphSplitCLE n ''
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ×ˢ Icc (-H) H)) :=
      ((isCompact_closedBall 0 ρ).prod isCompact_Icc).image (graphSplitCLE n).continuous
    have hsub : openCylinder (n := n) ρ H ⊆
        graphSplitCLE n '' (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ×ˢ Icc (-H) H) := by
      intro z hz
      have ⟨hx', ht⟩ := hmem_cyl.mp hz
      refine ⟨(projInit n z, z (Fin.last n)),
        ⟨mem_closedBall_zero_iff.mpr hx'.le, abs_le.mp ht.le⟩, graphSplitCLE_projInit_last z⟩
    have hfd : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top
      (Ω := (⊤ : Opens _)) s hK_cpt (subset_univ _)
    rw [hfd] at hlt
    exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ hsub)) hlt
  have hRHS_lim : Tendsto
      (fun k ↦ ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H,
        η k (projInit n z) * ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ∂μHE[n])
      atTop
      (𝓝 (∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H,
        ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫ ∂μHE[n])) := by
    have hmeas_set :
        MeasurableSet (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H) :=
      measurableSet_reducedBoundary_measurability.inter (isOpen_openCylinder ρ H).measurableSet
    have hinner_aesm : AEStronglyMeasurable
        (fun z ↦ ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫)
        (μHE[n].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ openCylinder ρ H)) := by
      refine (((Continuous.inner (f := id) (g := fun _ ↦ eLast n)
        continuous_id continuous_const).measurable).comp
        (measurable_outerNormalBorel (μ := volume) (Ω := (⊤ : Opens _))
          (s := s))).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hmeas_set] with z hz
      simp [outerNormalBorel_of_mem hz.1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (((hη_cd k).continuous.comp (projInit n).continuous).aestronglyMeasurable).mul
        hinner_aesm)
      (integrableOn_const hfin_cyl.ne)
      (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem hmeas_set] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_01 k (projInit n z)).1]
      calc η k (projInit n z) * |⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫|
          ≤ 1 * (‖outerNormal volume (⊤ : Opens _) s z‖ * ‖eLast n‖) :=
            mul_le_mul (hη_01 k _).2 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ = 1 := by rw [norm_outerNormal hz.1, norm_eLast]; ring
    · filter_upwards [ae_restrict_mem hmeas_set] with z hz
      have hx' : projInit n z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
        mem_ball_zero_iff.mpr (hmem_cyl.mp hz.2).1
      have h1 := (hη_lim (projInit n z)).mul_const
        ⟪outerNormal volume (⊤ : Opens _) s z, eLast n⟫
      simpa [indicator_of_mem hx'] using h1
  exact tendsto_nhds_unique (hRHS_lim.congr fun k ↦ (heq_k k).symm) hLHS_lim

end ProjectionIdentity

section FlatteningDiffeo

/-- Universal gradient bound for the horizontal radial cutoff `flattenPsi`. -/
noncomputable def flattenGradBound : ℝ :=
  smoothStepDownBound / ((11 / 16 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) * (2 * (11 / 16 : ℝ))

theorem flattenGradBound_pos : 0 < flattenGradBound := by
  unfold flattenGradBound
  have h1 : (0 : ℝ) < (11 / 16 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 := by norm_num
  have h2 : 0 < smoothStepDownBound := smoothStepDownBound_pos
  positivity

/-- Horizontal smooth cutoff equal to `1` on `B'_{1/2}` and `0` outside `B'_{11/16}`. -/
private noncomputable def flattenPsi {n : ℕ} (x' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  smoothStepDown ((1 / 2 : ℝ) ^ 2) ((11 / 16 : ℝ) ^ 2) (‖x'‖ ^ 2)

/-- Vertical smooth ramp equal to `u` on `|u| ≤ 1/4` and `0` on `|u| ≥ 3/8`. -/
private noncomputable def flattenChi (u : ℝ) : ℝ :=
  u * smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2) (u ^ 2)

/-- Vertical flattening diffeomorphism `Φ_σ(z) = z - (σ ψ(x')² χ(z_n - c)) e_n`. -/
noncomputable def flattenMap {n : ℕ} (σ c : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  z - (σ * flattenPsi (projInit n z) ^ 2 * flattenChi (z (Fin.last n) - c)) • eLast n

@[simp] theorem projInit_flattenMap {n : ℕ} (σ c : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    projInit n (flattenMap σ c z) = projInit n z := by
  simp [flattenMap, projInit_eLast]

@[simp] theorem flattenMap_zero_sigma {n : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    flattenMap 0 c z = z := by
  simp [flattenMap]

private lemma contDiff_flattenPsi {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (flattenPsi (n := n)) :=
  (contDiff_smoothStepDown ((1 / 2 : ℝ) ^ 2) ((11 / 16 : ℝ) ^ 2)).comp (contDiff_norm_sq ℝ)

private lemma flattenPsi_bounds {n : ℕ} (x' : EuclideanSpace ℝ (Fin n)) :
    0 ≤ flattenPsi x' ∧ flattenPsi x' ≤ 1 :=
  ⟨smoothStepDown_nonneg (by norm_num) _, smoothStepDown_le_one (by norm_num) _⟩

private lemma flattenPsi_eq_one {n : ℕ} {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : ‖x'‖ ≤ 1 / 2) : flattenPsi x' = 1 :=
  smoothStepDown_eq_one (by norm_num) (by nlinarith [norm_nonneg x'])

private lemma flattenPsi_eq_zero {n : ℕ} {x' : EuclideanSpace ℝ (Fin n)}
    (hx' : 11 / 16 ≤ ‖x'‖) : flattenPsi x' = 0 :=
  smoothStepDown_eq_zero (by norm_num) (by nlinarith [norm_nonneg x'])

private lemma norm_fderiv_flattenPsi_le {n : ℕ} (x' : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (flattenPsi (n := n)) x'‖ ≤ flattenGradBound := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x')) x' := by
    have h := (hasStrictFDerivAt_norm_sq x').hasFDerivAt
    convert h using 1
    ext v; simp
  have h2 := (hasDerivAt_smoothStepDown ((1 / 2 : ℝ) ^ 2) ((11 / 16 : ℝ) ^ 2)
    (‖x'‖ ^ 2)).comp_hasFDerivAt x' h1
  rw [show flattenPsi (n := n) =
      smoothStepDown ((1 / 2 : ℝ) ^ 2) ((11 / 16 : ℝ) ^ 2) ∘ fun y ↦ ‖y‖ ^ 2 from rfl,
    h2.fderiv]
  by_cases hlt : ‖x'‖ < 11 / 16
  · rw [norm_smul, Real.norm_eq_abs, abs_neg]
    calc |smoothBumpIoo ((1 / 2 : ℝ) ^ 2) ((11 / 16 : ℝ) ^ 2) (‖x'‖ ^ 2)| *
            ‖(2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x'‖
        ≤ (smoothStepDownBound / ((11 / 16 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2)) *
            (2 * (11 / 16 : ℝ)) := by
          have hd := abs_deriv_smoothStepDown_le (a := (1 / 2 : ℝ) ^ 2)
            (b := (11 / 16 : ℝ) ^ 2) (by norm_num) (‖x'‖ ^ 2)
          rw [(hasDerivAt_smoothStepDown _ _ _).deriv, abs_neg, inv_mul_eq_div] at hd
          have hn2 :
              ‖(2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x'‖ =
                2 * ‖x'‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num),
              LinearIsometryEquiv.norm_map]
          rw [hn2]
          exact mul_le_mul hd (by linarith) (by positivity) (by
            have := smoothStepDownBound_pos; positivity)
      _ = flattenGradBound := rfl
  · push Not at hlt
    have hb0 : smoothBumpIoo ((1 / 2 : ℝ) ^ 2) ((11 / 16 : ℝ) ^ 2) (‖x'‖ ^ 2) = 0 :=
      smoothBumpIoo_eq_zero_of_ge (by norm_num) (by nlinarith [norm_nonneg x'])
    rw [hb0, neg_zero, zero_smul, norm_zero]
    exact flattenGradBound_pos.le

private lemma contDiff_flattenChi : ContDiff ℝ (⊤ : ℕ∞) flattenChi :=
  contDiff_id.mul
    ((contDiff_smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2)).comp (contDiff_id.pow 2))

private lemma flattenChi_eq_self {u : ℝ} (hu : |u| ≤ 1 / 4) : flattenChi u = u := by
  unfold flattenChi
  rw [smoothStepDown_eq_one (by norm_num) (by rw [← sq_abs]; nlinarith [abs_nonneg u]), mul_one]

private lemma flattenChi_eq_zero {u : ℝ} (hu : 3 / 8 ≤ |u|) : flattenChi u = 0 := by
  unfold flattenChi
  rw [smoothStepDown_eq_zero (by norm_num) (by
    have : (3 / 8 : ℝ) ^ 2 ≤ |u| ^ 2 := by nlinarith [abs_nonneg u]
    rwa [sq_abs] at this), mul_zero]

private lemma abs_flattenChi_le (u : ℝ) : |flattenChi u| ≤ 3 / 8 := by
  by_cases hu : |u| < 3 / 8
  · unfold flattenChi
    rw [abs_mul, abs_of_nonneg (smoothStepDown_nonneg (by norm_num) _)]
    calc |u| * smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2) (u ^ 2)
        ≤ |u| * 1 :=
          mul_le_mul_of_nonneg_left (smoothStepDown_le_one (by norm_num) _) (abs_nonneg u)
      _ ≤ 3 / 8 := by linarith
  · push Not at hu
    rw [flattenChi_eq_zero hu, abs_zero]; norm_num

private lemma deriv_flattenChi_le_one (u : ℝ) : deriv flattenChi u ≤ 1 := by
  have h1 : HasDerivAt
      (fun t : ℝ ↦ smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2) (t ^ 2))
      (deriv (smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2)) (u ^ 2) * (2 * u)) u := by
    have hd := (hasDerivAt_smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2) (u ^ 2))
    rw [← hd.deriv] at hd
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa [pow_one] using hasDerivAt_pow 2 u
    exact HasDerivAt.comp_of_eq u hd hsq rfl
  have hmul : HasDerivAt flattenChi
      (1 * smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2) (u ^ 2) +
        u * (deriv (smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2)) (u ^ 2) * (2 * u))) u :=
    (hasDerivAt_id u).mul h1
  rw [hmul.deriv, one_mul]
  have hle1 := smoothStepDown_le_one (a := (1 / 4 : ℝ) ^ 2) (b := (3 / 8 : ℝ) ^ 2) (by norm_num)
    (u ^ 2)
  have hnp := deriv_smoothStepDown_nonpos (a := (1 / 4 : ℝ) ^ 2) (b := (3 / 8 : ℝ) ^ 2)
    (by norm_num) (u ^ 2)
  have hprod : u * (deriv (smoothStepDown ((1 / 4 : ℝ) ^ 2) ((3 / 8 : ℝ) ^ 2)) (u ^ 2) *
      (2 * u)) ≤ 0 := by
    nlinarith [sq_nonneg u]
  linarith

private lemma strictMono_sub_smul_flattenChi {σ c : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    StrictMono (fun u : ℝ ↦ u - σ * flattenChi (u - c)) := by
  intro t₁ t₂ hlt
  have hder (t : ℝ) : HasDerivAt (fun u ↦ u - σ * flattenChi (u - c))
      (1 - σ * deriv flattenChi (t - c)) t := by
    have hd := ((contDiff_flattenChi.differentiable (by simp) (t - c)).hasDerivAt).comp t
      ((hasDerivAt_id' t).sub_const c)
    rw [mul_one] at hd
    exact (hasDerivAt_id' t).sub (hd.const_mul σ)
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun u ↦ u - σ * flattenChi (u - c))
    (fun u ↦ 1 - σ * deriv flattenChi (u - c)) hlt
    (fun t _ ↦ (hder t).continuousAt.continuousWithinAt) (fun t _ ↦ hder t)
  have hd_pos : 0 < 1 - σ * deriv flattenChi (ξ - c) := by
    have := deriv_flattenChi_le_one (ξ - c)
    nlinarith
  have hdiff : (t₂ - σ * flattenChi (t₂ - c)) - (t₁ - σ * flattenChi (t₁ - c)) =
      (1 - σ * deriv flattenChi (ξ - c)) * (t₂ - t₁) := by
    rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  nlinarith

/-- Inside the core `‖x'‖ ≤ 1/2`, `|z_n - c| ≤ 1/4`, `flattenMap` compresses vertically
toward `c` by the factor `1 - σ`. -/
theorem flattenMap_last_of_mem {n : ℕ} {σ c : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hx' : ‖projInit n z‖ ≤ 1 / 2) (hzc : |z (Fin.last n) - c| ≤ 1 / 4) :
    (flattenMap σ c z) (Fin.last n) = z (Fin.last n) - σ * (z (Fin.last n) - c) := by
  simp [flattenMap, flattenPsi_eq_one hx', flattenChi_eq_self hzc, eLast_last]

/-- Vertical preimage bound above the compressed slab for `flattenMap σ c`. -/
theorem flattenMap_last_pos_preimage {n : ℕ} {σ c : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hx' : ‖projInit n z‖ ≤ 1 / 2)
    (hlo : (1 - σ) / 4 < (flattenMap σ c z) (Fin.last n) - c)
    (hhi : (flattenMap σ c z) (Fin.last n) - c < 1 / 2) :
    c + 1 / 4 < z (Fin.last n) ∧ z (Fin.last n) < c + 1 / 2 := by
  have hyz : (flattenMap σ c z) (Fin.last n) =
      z (Fin.last n) - σ * flattenChi (z (Fin.last n) - c) := by
    simp [flattenMap, flattenPsi_eq_one hx', eLast_last]
  have hmono := strictMono_sub_smul_flattenChi hσ0 hσ1 (c := c)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hval : (c + 1 / 4) - σ * flattenChi ((c + 1 / 4) - c) = c + (1 - σ) / 4 := by
      rw [show (c + 1 / 4) - c = 1 / 4 by ring, flattenChi_eq_self (by norm_num)]; ring
    have := hmono.monotone hle
    linarith
  · by_contra hge; push Not at hge
    have hval : (c + 1 / 2) - σ * flattenChi ((c + 1 / 2) - c) = c + 1 / 2 := by
      rw [show (c + 1 / 2) - c = 1 / 2 by ring, flattenChi_eq_zero (by norm_num)]; ring
    have := hmono.monotone hge
    linarith

/-- Vertical preimage bound below the compressed slab for `flattenMap σ c`. -/
theorem flattenMap_last_neg_preimage {n : ℕ} {σ c : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hx' : ‖projInit n z‖ ≤ 1 / 2)
    (hlo : -(1 / 2) < (flattenMap σ c z) (Fin.last n) - c)
    (hhi : (flattenMap σ c z) (Fin.last n) - c < -((1 - σ) / 4)) :
    c - 1 / 2 < z (Fin.last n) ∧ z (Fin.last n) < c - 1 / 4 := by
  have hyz : (flattenMap σ c z) (Fin.last n) =
      z (Fin.last n) - σ * flattenChi (z (Fin.last n) - c) := by
    simp [flattenMap, flattenPsi_eq_one hx', eLast_last]
  have hmono := strictMono_sub_smul_flattenChi hσ0 hσ1 (c := c)
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hval : (c - 1 / 2) - σ * flattenChi ((c - 1 / 2) - c) = c - 1 / 2 := by
      rw [show (c - 1 / 2) - c = -(1 / 2) by ring, flattenChi_eq_zero (by norm_num)]; ring
    have := hmono.monotone hle
    linarith
  · by_contra hge; push Not at hge
    have hval : (c - 1 / 4) - σ * flattenChi ((c - 1 / 4) - c) = c - (1 - σ) / 4 := by
      rw [show (c - 1 / 4) - c = -(1 / 4) by ring, flattenChi_eq_self (by norm_num)]; ring
    have := hmono.monotone hge
    linarith

theorem contDiff_flattenMap {n : ℕ} (σ c : ℝ) :
    ContDiff ℝ 2 (flattenMap (n := n) σ c) := by
  unfold flattenMap
  have hpsi : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      flattenPsi (projInit n z) ^ 2) :=
    ((contDiff_flattenPsi.of_le (by simp)).comp (projInit n).contDiff).pow 2
  have hchi : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      flattenChi (z (Fin.last n) - c)) :=
    (contDiff_flattenChi.of_le (by simp)).comp
      ((EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.sub contDiff_const)
  exact contDiff_id.sub (((contDiff_const.mul hpsi).mul hchi).smul contDiff_const)

theorem flattenMap_eq_id_of_notMem {n : ℕ} (σ : ℝ) {c : ℝ} (hc : |c| ≤ 1 / 8)
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∉ graphSplitCLE n ''
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) (11 / 16) ×ˢ Icc (-(5 / 8 : ℝ)) (5 / 8))) :
    flattenMap σ c z = z := by
  unfold flattenMap
  have hor : 11 / 16 < ‖projInit n z‖ ∨ 5 / 8 < |z (Fin.last n)| := by
    by_contra hnot; push Not at hnot
    refine hz ⟨(projInit n z, z (Fin.last n)),
      ⟨mem_closedBall_zero_iff.mpr hnot.1, abs_le.mp hnot.2⟩, graphSplitCLE_projInit_last z⟩
  rcases hor with hx | ht
  · rw [flattenPsi_eq_zero hx.le]; simp
  · have hsub : 3 / 8 ≤ |z (Fin.last n) - c| := by
      have h1 : |z (Fin.last n)| - |c| ≤ |z (Fin.last n) - c| := abs_sub_abs_le_abs_sub _ _
      linarith
    rw [flattenChi_eq_zero hsub]; simp

private lemma fderiv_flattenMap {n : ℕ} (σ c : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (flattenMap σ c) z =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          σ * flattenPsi (projInit n y) ^ 2 * flattenChi (y (Fin.last n) - c)) z).smulRight
          (eLast n) := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ σ * flattenPsi (projInit n y) ^ 2 * flattenChi (y (Fin.last n) - c)
  have hf_diff : DifferentiableAt ℝ f z := by
    have hpsi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        flattenPsi (projInit n y) ^ 2) :=
      ((contDiff_flattenPsi.of_le (by simp)).comp (projInit n).contDiff).pow 2
    have hchi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        flattenChi (y (Fin.last n) - c)) :=
      (contDiff_flattenChi.of_le (by simp)).comp
        ((EuclideanSpace.proj (Fin.last n) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.sub contDiff_const)
    exact ((contDiff_const.mul hpsi).mul hchi).differentiable one_ne_zero z
  have hsub := (hasFDerivAt_id z).sub (hf_diff.hasFDerivAt.smul_const (eLast n))
  exact hsub.fderiv

private lemma fderiv_flattenCoeff_eLast {n : ℕ} (σ c : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        σ * flattenPsi (projInit n y) ^ 2 * flattenChi (y (Fin.last n) - c)) z (eLast n) =
      σ * flattenPsi (projInit n z) ^ 2 * deriv flattenChi (z (Fin.last n) - c) := by
  have hpsi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      σ * flattenPsi (projInit n y) ^ 2)
      ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        σ * flattenPsi (projInit n y) ^ 2) z)) z :=
    (contDiff_const.mul
      (((contDiff_flattenPsi.of_le (by simp)).comp (projInit n).contDiff).pow 2)).differentiable
      one_ne_zero z |>.hasFDerivAt
  have hpsi_eLast : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      σ * flattenPsi (projInit n y) ^ 2) z (eLast n) = 0 := by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        σ * flattenPsi (projInit n y) ^ 2)
        ((fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin n) ↦ σ * flattenPsi x' ^ 2)
          (projInit n z)).comp (projInit n)) z :=
      ((contDiff_const.mul ((contDiff_flattenPsi.of_le (by simp)).pow 2)).differentiable
        one_ne_zero (projInit n z)).hasFDerivAt.comp z (projInit n).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projInit_eLast, map_zero]
  have hchi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      flattenChi (y (Fin.last n) - c))
      (deriv flattenChi (z (Fin.last n) - c) •
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) z := by
    have h1 := ((contDiff_flattenChi.differentiable (by simp)
      (z (Fin.last n) - c)).hasDerivAt).comp_hasFDerivAt z
      ((EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt.sub_const c)
    exact h1
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      σ * flattenPsi (projInit n y) ^ 2 * flattenChi (y (Fin.last n) - c)) _ z :=
    hpsi.mul hchi
  rw [hmul.fderiv]
  simp [hpsi_eLast, eLast_last]

theorem det_fderiv_flattenMap_pos {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    0 < (fderiv ℝ (flattenMap (n := n) σ c) z).det := by
  rw [fderiv_flattenMap, det_sub_smulRight_eLast, fderiv_flattenCoeff_eLast]
  have hpsi := flattenPsi_bounds (projInit n z)
  have hpsi2 : 0 ≤ flattenPsi (projInit n z) ^ 2 ∧ flattenPsi (projInit n z) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, by nlinarith⟩
  have hchi' : deriv flattenChi (z (Fin.last n) - c) ≤ 1 := deriv_flattenChi_le_one _
  have hle : σ * flattenPsi (projInit n z) ^ 2 * deriv flattenChi (z (Fin.last n) - c) ≤ σ := by
    calc σ * flattenPsi (projInit n z) ^ 2 * deriv flattenChi (z (Fin.last n) - c)
        ≤ σ * flattenPsi (projInit n z) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hchi' (mul_nonneg hσ0 hpsi2.1)
      _ ≤ σ * 1 := by nlinarith
      _ = σ := mul_one _
  linarith

theorem exists_inverse_flattenMap {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (c : ℝ) :
    ∃ Ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      LeftInverse Ψ (flattenMap σ c) ∧ RightInverse Ψ (flattenMap σ c) ∧ Continuous Ψ := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x' t ↦ t - σ * flattenPsi x' ^ 2 * flattenChi (t - c)
  have hg_deriv (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
      HasDerivAt (g x') (1 - σ * flattenPsi x' ^ 2 * deriv flattenChi (t - c)) t := by
    have h1 := ((contDiff_flattenChi.differentiable (by simp) (t - c)).hasDerivAt).comp t
      ((hasDerivAt_id' t).sub_const c)
    rw [mul_one] at h1
    exact (hasDerivAt_id' t).sub (h1.const_mul (σ * flattenPsi x' ^ 2))
  have hg_lip_lower (x' : EuclideanSpace ℝ (Fin n)) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
      (1 - σ) * (t₂ - t₁) ≤ g x' t₂ - g x' t₁ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (g x')
        (fun t ↦ 1 - σ * flattenPsi x' ^ 2 * deriv flattenChi (t - c)) hlt
        (fun t _ ↦ (hg_deriv x' t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hg_deriv x' t)
      have hd_ge : 1 - σ ≤ 1 - σ * flattenPsi x' ^ 2 * deriv flattenChi (ξ - c) := by
        have hpsi := flattenPsi_bounds x'
        have hpsi2 : flattenPsi x' ^ 2 ≤ 1 := by nlinarith
        have hchi' := deriv_flattenChi_le_one (ξ - c)
        have hle1 : σ * flattenPsi x' ^ 2 * deriv flattenChi (ξ - c) ≤ σ := by
          calc σ * flattenPsi x' ^ 2 * deriv flattenChi (ξ - c)
              ≤ σ * flattenPsi x' ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hchi' (mul_nonneg hσ0 (sq_nonneg _))
            _ ≤ σ * 1 := by nlinarith
            _ = σ := mul_one _
        linarith
      have hslope : g x' t₂ - g x' t₁ =
          (1 - σ * flattenPsi x' ^ 2 * deriv flattenChi (ξ - c)) * (t₂ - t₁) := by
        rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hslope]
      exact mul_le_mul_of_nonneg_right hd_ge (by linarith)
  have hg_mono (x' : EuclideanSpace ℝ (Fin n)) : StrictMono (g x') := by
    intro t₁ t₂ hlt
    have h1 := hg_lip_lower x' hlt.le
    nlinarith
  have hg_surj (x' : EuclideanSpace ℝ (Fin n)) : Surjective (g x') := by
    intro y
    have hcont : Continuous (g x') := continuous_iff_continuousAt.mpr fun t ↦
      (hg_deriv x' t).continuousAt
    set a := min y (c - 1)
    set b := max y (c + 1)
    have ha : g x' a ≤ y := by
      have habs : 3 / 8 ≤ |a - c| := by
        have : a ≤ c - 1 := min_le_right _ _
        rw [abs_of_neg (by linarith)]; linarith
      simp [g, flattenChi_eq_zero habs, a]
    have hb : y ≤ g x' b := by
      have habs : 3 / 8 ≤ |b - c| := by
        have : c + 1 ≤ b := le_max_right _ _
        rw [abs_of_pos (by linarith)]; linarith
      simp [g, flattenChi_eq_zero habs, b]
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩
    exact ⟨t, ht⟩
  let h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x' ↦ surjInv (hg_surj x')
  let Ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ graphSplitCLE n (projInit n y, h (projInit n y) (y (Fin.last n)))
  have hΦ_coord (z : EuclideanSpace ℝ (Fin (n + 1))) :
      projInit n (flattenMap σ c z) = projInit n z ∧
        (flattenMap σ c z) (Fin.last n) = g (projInit n z) (z (Fin.last n)) := by
    constructor
    · simp [flattenMap, projInit_eLast]
    · simp [flattenMap, g, eLast_last]
  have hleft : LeftInverse Ψ (flattenMap σ c) := fun z ↦ by
    apply (graphSplitCLE n).symm.injective
    ext
    · simp [Ψ, hΦ_coord]
    · simp only [Ψ, graphSplitCLE_symm_apply, graphSplitCLE_last,
        (hΦ_coord z).1, (hΦ_coord z).2]
      exact (hg_mono (projInit n z)).injective (surjInv_eq (hg_surj (projInit n z)) _)
  have hright : RightInverse Ψ (flattenMap σ c) := fun y ↦ by
    apply (graphSplitCLE n).symm.injective
    ext
    · simp [Ψ, hΦ_coord]
    · simp only [Ψ, graphSplitCLE_symm_apply, (hΦ_coord _).1, (hΦ_coord _).2,
        projInit_graphSplitCLE, graphSplitCLE_last]
      exact surjInv_eq (hg_surj (projInit n y)) (y (Fin.last n))
  -- Global Lipschitz bound on `flattenPsi`, hence on `Ψ`, giving `Continuous Ψ`.
  have hpsi_lip (x₁' x₂' : EuclideanSpace ℝ (Fin n)) :
      |flattenPsi x₁' - flattenPsi x₂'| ≤ flattenGradBound * ‖x₁' - x₂'‖ := by
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := flattenPsi (n := n)) (s := univ) (C := flattenGradBound)
      (fun x _ ↦ contDiff_flattenPsi.differentiable (by simp) x)
      (fun x _ ↦ norm_fderiv_flattenPsi_le x) convex_univ (mem_univ x₂') (mem_univ x₁')
    simpa [Real.norm_eq_abs] using h1
  have hΨ_lip (y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))) :
      ‖Ψ y₁ - Ψ y₂‖ ≤
        (1 + (1 - σ)⁻¹ * (1 + 2 * flattenGradBound)) * ‖y₁ - y₂‖ := by
    set x₁' := projInit n y₁
    set x₂' := projInit n y₂
    set t₁ := h x₁' (y₁ (Fin.last n))
    set t₂ := h x₂' (y₂ (Fin.last n))
    have ht_diff : (1 - σ) * |t₁ - t₂| ≤
        |y₁ (Fin.last n) - y₂ (Fin.last n)| + 2 * flattenGradBound * ‖x₁' - x₂'‖ := by
      have hg_abs : (1 - σ) * |t₁ - t₂| ≤ |g x₁' t₁ - g x₁' t₂| := by
        rcases le_or_gt t₁ t₂ with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
            abs_of_nonpos (sub_nonpos.mpr ((hg_mono x₁').monotone hle)), neg_sub]
          exact hg_lip_lower x₁' hle
        · rw [abs_of_pos (sub_pos.mpr hgt),
            abs_of_pos (sub_pos.mpr (hg_mono x₁' hgt))]
          exact hg_lip_lower x₁' hgt.le
      have hy₁ : g x₁' t₁ = y₁ (Fin.last n) := surjInv_eq (hg_surj x₁') _
      have hy₂ : g x₂' t₂ = y₂ (Fin.last n) := surjInv_eq (hg_surj x₂') _
      have hcross :
          |g x₁' t₂ - g x₂' t₂| ≤ 2 * flattenGradBound * ‖x₁' - x₂'‖ := by
        have heq : g x₁' t₂ - g x₂' t₂ =
            -(σ * (flattenPsi x₁' ^ 2 - flattenPsi x₂' ^ 2) * flattenChi (t₂ - c)) := by
          dsimp [g]; ring
        rw [heq, abs_neg, abs_mul, abs_mul, abs_of_nonneg hσ0]
        have hsq : |flattenPsi x₁' ^ 2 - flattenPsi x₂' ^ 2| ≤
            2 * flattenGradBound * ‖x₁' - x₂'‖ := by
          rw [show flattenPsi x₁' ^ 2 - flattenPsi x₂' ^ 2 =
              (flattenPsi x₁' + flattenPsi x₂') * (flattenPsi x₁' - flattenPsi x₂') by ring,
            abs_mul]
          have hsum : |flattenPsi x₁' + flattenPsi x₂'| ≤ 2 := by
            rw [abs_of_nonneg (add_nonneg (flattenPsi_bounds x₁').1 (flattenPsi_bounds x₂').1)]
            linarith [(flattenPsi_bounds x₁').2, (flattenPsi_bounds x₂').2]
          calc |flattenPsi x₁' + flattenPsi x₂'| * |flattenPsi x₁' - flattenPsi x₂'|
              ≤ 2 * (flattenGradBound * ‖x₁' - x₂'‖) :=
                mul_le_mul hsum (hpsi_lip x₁' x₂') (abs_nonneg _) (by norm_num)
            _ = 2 * flattenGradBound * ‖x₁' - x₂'‖ := by ring
        calc σ * |flattenPsi x₁' ^ 2 - flattenPsi x₂' ^ 2| * |flattenChi (t₂ - c)|
            ≤ 1 * (2 * flattenGradBound * ‖x₁' - x₂'‖) * (3 / 8) := by
              have h1 := mul_le_mul hσ1.le hsq (abs_nonneg _) zero_le_one
              exact mul_le_mul h1 (abs_flattenChi_le _) (abs_nonneg _) (by
                have := flattenGradBound_pos; positivity)
          _ ≤ 2 * flattenGradBound * ‖x₁' - x₂'‖ := by
              have := flattenGradBound_pos; nlinarith [norm_nonneg (x₁' - x₂')]
      calc (1 - σ) * |t₁ - t₂|
          ≤ |g x₁' t₁ - g x₁' t₂| := hg_abs
        _ = |(y₁ (Fin.last n) - y₂ (Fin.last n)) + (g x₂' t₂ - g x₁' t₂)| := by
            rw [hy₁, hy₂]; ring_nf
        _ ≤ |y₁ (Fin.last n) - y₂ (Fin.last n)| + |g x₂' t₂ - g x₁' t₂| :=
            abs_add_le _ _
        _ = |y₁ (Fin.last n) - y₂ (Fin.last n)| + |g x₁' t₂ - g x₂' t₂| := by
            rw [abs_sub_comm (g x₂' t₂)]
        _ ≤ |y₁ (Fin.last n) - y₂ (Fin.last n)| +
              2 * flattenGradBound * ‖x₁' - x₂'‖ := by linarith
    have hx_le : ‖x₁' - x₂'‖ ≤ ‖y₁ - y₂‖ := by
      simpa only [x₁', x₂', ← map_sub] using norm_projInit_le (y₁ - y₂)
    have hlast_le : |y₁ (Fin.last n) - y₂ (Fin.last n)| ≤ ‖y₁ - y₂‖ := by
      have hsq := norm_sq_eq_projInit_add_last (y₁ - y₂)
      have h1 : ((y₁ - y₂) (Fin.last n)) ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
        nlinarith [sq_nonneg ‖projInit n (y₁ - y₂)‖]
      simp only [PiLp.sub_apply] at h1
      rw [← sq_abs] at h1
      nlinarith [abs_nonneg (y₁ (Fin.last n) - y₂ (Fin.last n)), norm_nonneg (y₁ - y₂)]
    have ht_le :
        |t₁ - t₂| ≤ (1 - σ)⁻¹ * (1 + 2 * flattenGradBound) * ‖y₁ - y₂‖ := by
      have h1s : 0 < 1 - σ := by linarith
      have hbound :
          (1 - σ) * |t₁ - t₂| ≤ (1 + 2 * flattenGradBound) * ‖y₁ - y₂‖ := by
        have := flattenGradBound_pos
        calc (1 - σ) * |t₁ - t₂|
            ≤ |y₁ (Fin.last n) - y₂ (Fin.last n)| +
                2 * flattenGradBound * ‖x₁' - x₂'‖ := ht_diff
          _ ≤ ‖y₁ - y₂‖ + 2 * flattenGradBound * ‖y₁ - y₂‖ := by nlinarith
          _ = (1 + 2 * flattenGradBound) * ‖y₁ - y₂‖ := by ring
      calc |t₁ - t₂|
          = (1 - σ)⁻¹ * ((1 - σ) * |t₁ - t₂|) := by field_simp [h1s.ne']
        _ ≤ (1 - σ)⁻¹ * ((1 + 2 * flattenGradBound) * ‖y₁ - y₂‖) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h1s.le)
        _ = (1 - σ)⁻¹ * (1 + 2 * flattenGradBound) * ‖y₁ - y₂‖ := by ring
    have hΨ_norm : ‖Ψ y₁ - Ψ y₂‖ ≤ ‖x₁' - x₂'‖ + |t₁ - t₂| := by
      have hsq : ‖Ψ y₁ - Ψ y₂‖ ^ 2 = ‖x₁' - x₂'‖ ^ 2 + |t₁ - t₂| ^ 2 := by
        rw [norm_sq_eq_projInit_add_last, map_sub, sq_abs]
        simp [Ψ, x₁', x₂', t₁, t₂]
      nlinarith [norm_nonneg (Ψ y₁ - Ψ y₂), norm_nonneg (x₁' - x₂'),
        abs_nonneg (t₁ - t₂)]
    linarith
  have hΨ_cont : Continuous Ψ := by
    rw [Metric.continuous_iff]
    intro y ε hε
    set L := 1 + (1 - σ)⁻¹ * (1 + 2 * flattenGradBound)
    have hL_pos : 0 < L := by
      have := flattenGradBound_pos
      have : 0 < (1 - σ)⁻¹ := inv_pos.mpr (by linarith)
      positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun y' hy' ↦ ?_⟩
    rw [dist_eq_norm] at hy' ⊢
    exact (hΨ_lip y' y).trans_lt ((lt_div_iff₀' hL_pos).mp hy')
  exact ⟨Ψ, hleft, hright, hΨ_cont⟩

/-- Sharp cofactor norm bound for `flattenMap σ c` on the slab `|z_n - c| < 1/4`. -/
theorem norm_cofactor_flattenMap_le {n : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    {c : ℝ} {z ν : EuclideanSpace ℝ (Fin (n + 1))} (hz : |z (Fin.last n) - c| < 1 / 4)
    (hν : ‖ν‖ = 1) :
    ‖(fderiv ℝ (flattenMap σ c) z).det •
        (Ring.inverse (fderiv ℝ (flattenMap σ c) z)).adjoint ν‖ ≤
      1 + 2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2 := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ σ * flattenPsi (projInit n y) ^ 2 * flattenChi (y (Fin.last n) - c)
  let ℓ := fderiv ℝ f z
  rw [fderiv_flattenMap]
  have hchi_loc : flattenChi =ᶠ[𝓝 (z (Fin.last n) - c)] id := by
    filter_upwards [(isOpen_Ioo (a := -(1 / 4 : ℝ)) (b := 1 / 4)).mem_nhds (abs_lt.mp hz)]
      with u hu
    exact flattenChi_eq_self (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)
  have hchi_val : flattenChi (z (Fin.last n) - c) = z (Fin.last n) - c :=
    flattenChi_eq_self hz.le
  have hchi_deriv : deriv flattenChi (z (Fin.last n) - c) = 1 := by
    rw [hchi_loc.deriv_eq, deriv_id]
  set p : ℝ := σ * flattenPsi (projInit n z) ^ 2
  set q : ℝ := 2 * Real.sqrt σ * |z (Fin.last n) - c| * flattenGradBound
  have hp0 : 0 ≤ p := mul_nonneg hσ0 (sq_nonneg _)
  have hp1 : p < 1 := by
    have hpsi := flattenPsi_bounds (projInit n z)
    have hpsi2 : flattenPsi (projInit n z) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hq0 : 0 ≤ q := by have := flattenGradBound_pos; positivity
  have hℓ_last : ℓ (eLast n) = p := by
    rw [fderiv_flattenCoeff_eLast, hchi_deriv, mul_one]
  -- Compute the horizontal part of `g = toDual.symm ℓ`.
  set g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm ℓ
  have hℓ_horiz : ‖projInit n g‖ ≤ Real.sqrt p * q := by
    have hpsi_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        σ * flattenPsi (projInit n y) ^ 2)
        ((2 * σ * flattenPsi (projInit n z)) •
          ((fderiv ℝ (flattenPsi (n := n)) (projInit n z)).comp (projInit n))) z := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ flattenPsi (projInit n y))
          ((fderiv ℝ (flattenPsi (n := n)) (projInit n z)).comp (projInit n)) z :=
        (contDiff_flattenPsi.differentiable (by simp) (projInit n z)).hasFDerivAt.comp z
          (projInit n).hasFDerivAt
      have h2 := (h1.pow 2).const_mul σ
      convert h2 using 1
      ext v; simp; ring
    have hchi_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        flattenChi (y (Fin.last n) - c))
        (EuclideanSpace.proj (Fin.last n) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) z := by
      have h1 := ((contDiff_flattenChi.differentiable (by simp)
        (z (Fin.last n) - c)).hasDerivAt).comp_hasFDerivAt z
        ((EuclideanSpace.proj (Fin.last n) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt.sub_const c)
      rw [hchi_deriv, one_smul] at h1
      exact h1
    have hf_deriv : HasFDerivAt f _ z := hpsi_fderiv.mul hchi_fderiv
    have hinner_v (v : EuclideanSpace ℝ (Fin n)) :
        ⟪projInit n g, v⟫ =
          (2 * σ * flattenPsi (projInit n z) * (z (Fin.last n) - c)) *
            fderiv ℝ (flattenPsi (n := n)) (projInit n z) v := by
      have h1 : ⟪projInit n g, v⟫ = ⟪g, graphSplitCLE n (v, 0)⟫ := by
        rw [real_inner_comm, ← inner_graphSplitCLE_zero, real_inner_comm]
      rw [h1, show ⟪g, graphSplitCLE n (v, 0)⟫ = ℓ (graphSplitCLE n (v, 0)) from
          by simp [g, InnerProductSpace.toDual_symm_apply],
        show ℓ = fderiv ℝ f z from rfl, hf_deriv.fderiv]
      simp [hchi_val]
      ring
    have hnorm_inner : ‖projInit n g‖ ^ 2 ≤
        (2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c| * flattenGradBound) *
          ‖projInit n g‖ := by
      rw [← real_inner_self_eq_norm_sq, hinner_v (projInit n g)]
      calc (2 * σ * flattenPsi (projInit n z) * (z (Fin.last n) - c)) *
              fderiv ℝ (flattenPsi (n := n)) (projInit n z) (projInit n g)
          ≤ |(2 * σ * flattenPsi (projInit n z) * (z (Fin.last n) - c)) *
              fderiv ℝ (flattenPsi (n := n)) (projInit n z) (projInit n g)| := le_abs_self _
        _ = (2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c|) *
              ‖fderiv ℝ (flattenPsi (n := n)) (projInit n z) (projInit n g)‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
              abs_of_nonneg hσ0, abs_of_nonneg (flattenPsi_bounds _).1, Real.norm_eq_abs]
        _ ≤ (2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c|) *
              (flattenGradBound * ‖projInit n g‖) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_fderiv_flattenPsi_le _) (norm_nonneg _)))
              (by have := (flattenPsi_bounds (projInit n z)).1; positivity)
        _ = (2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c| * flattenGradBound) *
              ‖projInit n g‖ := by ring
    have hle1 : ‖projInit n g‖ ≤
        2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c| * flattenGradBound := by
      by_cases h0 : ‖projInit n g‖ = 0
      · rw [h0]; have := flattenGradBound_pos; have := (flattenPsi_bounds (projInit n z)).1
        positivity
      · have hpos : 0 < ‖projInit n g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hprod_eq : Real.sqrt p * q =
        2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c| * flattenGradBound := by
      dsimp only [p, q]
      rw [Real.sqrt_mul hσ0, Real.sqrt_sq (flattenPsi_bounds _).1]
      have hss : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ0
      calc Real.sqrt σ * flattenPsi (projInit n z) *
              (2 * Real.sqrt σ * |z (Fin.last n) - c| * flattenGradBound)
          = 2 * (Real.sqrt σ * Real.sqrt σ) * flattenPsi (projInit n z) *
              |z (Fin.last n) - c| * flattenGradBound := by ring
        _ = 2 * σ * flattenPsi (projInit n z) * |z (Fin.last n) - c| * flattenGradBound := by
            rw [hss]
    linarith
  have hmain := norm_cofactor_shear_le hp0 hp1 hq0 hℓ_last hℓ_horiz hν
  have hq_sq : q ^ 2 / 2 ≤ 2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2 := by
    have hsq_s : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ0
    have heq : q ^ 2 / 2 = 2 * σ * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2 := by
      dsimp only [q]
      calc (2 * Real.sqrt σ * |z (Fin.last n) - c| * flattenGradBound) ^ 2 / 2
          = 2 * Real.sqrt σ ^ 2 * flattenGradBound ^ 2 * |z (Fin.last n) - c| ^ 2 := by ring
        _ = 2 * σ * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2 := by rw [hsq_s, sq_abs]
    rw [heq]
    have hAB : 0 ≤ 2 * flattenGradBound ^ 2 * (z (Fin.last n) - c) ^ 2 := by positivity
    nlinarith
  linarith

end FlatteningDiffeo

end TauCeti
