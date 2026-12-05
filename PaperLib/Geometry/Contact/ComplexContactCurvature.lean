module

public import PaperLib.Geometry.Contact.NormalComplexContact
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature Identities of Normal Complex Contact Metric Manifolds

Riemann curvature identities of a normal complex contact metric manifold `(M, g, J, G, H, U, V, σ)`,
derived directly from the Levi-Civita curvature tensor `(leviCivitaConnection I M).curvatureTensor`
under TauCeti's Lee sign convention `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`.

## Main declarations
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.curvatureTensor_U_V_U`,
  `curvatureTensor_U_V_V`, `inner_curvatureTensor_U_V_V_U`, `inner_curvatureTensor_V_U_U_V`:
  vertical curvature `R(U, V) U`, `R(U, V) V`, and `⟪R(U, V) V, U⟫ = -2 dσ(U, V)`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.curvatureTensor_horiz_U_U`,
  `curvatureTensor_horiz_V_V`: `R(w, U) U = w` and `R(w, V) V = w` for horizontal `w`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.curvatureTensor_horiz_U`,
  `curvatureTensor_horiz_V`: `R(w₁, w₂) U` and `R(w₁, w₂) V` on horizontal vectors.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.curvatureTensor_horiz_U_V`,
  `curvatureTensor_horiz_V_U`: `R(w, U) V` and `R(w, V) U` for horizontal `w`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.curvatureTensor_horiz_U_horiz`,
  `curvatureTensor_horiz_V_horiz`: `R(w₁, U) w₂` and `R(w₁, V) w₂` for horizontal `w₁, w₂`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.inner_curvatureTensor_U_V_horiz`,
  `curvatureTensor_U_V_horiz`: exact formulas `⟪R(U, V) w, y⟫ = 2 dσ(w, y) - 2 ⟪J w, y⟫` and
  `R(U, V) w = 2 J w + 2 (∇_U J)(G w)` for horizontal `w`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.inner_curvatureTensor_G_right`,
  `inner_curvatureTensor_G_G_G_G`, `inner_curvatureTensor_H_H_H_H`: Korkmaz's curvature formulas
  for `⟪R(G w₁, G w₂) G w₃, G w₄⟫` and `⟪R(H w₁, H w₂) H w₃, H w₄⟫` on horizontal vectors.
- `covDerivJ_of_isHorizontal`, `inner_curvatureTensor_J_right`,
  `exists_extDerivSigma_horiz_eq_mul_inner_J`, `inner_curvatureTensor_G_G_G_G_eq`,
  `inner_curvatureTensor_H_H_H_H_eq` (in `TauCeti.Manifold.ComplexAlmostContactMetricStructure`):
  automatic proportionality `dσ(a, b) = c ⟪J a, b⟫` on `ℋ` and unconditional `G`- and
  `H`-invariance of horizontal curvature in all dimensions.
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.Manifold

namespace ComplexAlmostContactMetricStructure

/-! ### Auxiliary Dual Structure -/

section DualPointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

/-- Conjugate complex almost contact metric structure `(-J, H, V)`. -/
private def dualCurv : ComplexAlmostContactMetricStructure I M where
  J x := -S.J x
  G := S.H
  U := S.V
  contMDiff_J_apply _ hX := (S.contMDiff_J_apply hX).neg_section
  contMDiff_G_apply _ hX := S.contMDiff_H_apply hX
  contMDiff_U := S.contMDiff_V
  J_sq x w := by simp [S.J_sq]
  inner_J_J x w₁ w₂ := by simp [S.inner_J_J]
  inner_U_U := S.inner_V_V
  G_sq x w := by
    simp only [LinearMap.neg_apply, neg_neg, S.J_V, S.H_sq, S.u_def, S.v_def]
    abel
  G_J x w := by simp [S.H_J, S.J_H]
  G_U := S.H_V
  inner_G_right := S.inner_H_right

private theorem dualCurv_J (x : M) (w : TangentSpace I x) : S.dualCurv.J x w = -S.J x w := rfl

private theorem dualCurv_G (x : M) (w : TangentSpace I x) : S.dualCurv.G x w = S.H x w := rfl

private theorem dualCurv_U (x : M) : S.dualCurv.U x = S.V x := rfl

private theorem dualCurv_V (x : M) : S.dualCurv.V x = S.U x := by
  rw [V_def, dualCurv_J, dualCurv_U, neg_neg, S.J_V]

private theorem dualCurv_H (x : M) (w : TangentSpace I x) : S.dualCurv.H x w = S.G x w := by
  rw [H_def, LinearMap.comp_apply, dualCurv_G, dualCurv_J, map_neg, S.H_J, neg_neg]

private theorem dualCurv_u (x : M) (w : TangentSpace I x) : S.dualCurv.u x w = S.v x w := rfl

private theorem dualCurv_v (x : M) (w : TangentSpace I x) : S.dualCurv.v x w = S.u x w := by
  rw [v_def, dualCurv_V, S.u_def]

private theorem dualCurv_isHorizontal {x : M} {w : TangentSpace I x} :
    S.dualCurv.IsHorizontal x w ↔ S.IsHorizontal x w := by
  rw [isHorizontal_iff, isHorizontal_iff, dualCurv_u, dualCurv_v, and_comm]

end DualPointwise

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

private theorem dualCurv_sigma (x : M) (w : TangentSpace I x) :
    S.dualCurv.sigma x w = -S.sigma x w := by
  rw [sigma_def, covDerivU_def, dualCurv_V]
  change inner ℝ (S.covDerivV x w) (S.U x) = -S.sigma x w
  exact S.inner_covDerivV_U x w

private theorem dualCurv_extDerivSigma (x : M) (w₁ w₂ : TangentSpace I x) :
    S.dualCurv.extDerivSigma x w₁ w₂ = -S.extDerivSigma x w₁ w₂ := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
  have h1 := S.dualCurv.two_mul_extDerivSigma_eq_deriv hX hY x
  have h2 := S.two_mul_extDerivSigma_eq_deriv hX hY x
  have hfn (Z : Π y : M, TangentSpace I y) :
      (fun z ↦ S.dualCurv.sigma z (Z z)) = -(fun z ↦ S.sigma z (Z z)) :=
    funext fun z ↦ S.dualCurv_sigma z (Z z)
  rw [hfn Y, hfn X, mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply, S.dualCurv_sigma] at h1
  linarith

private theorem dualCurv_covDerivG (x : M) (w y : TangentSpace I x) :
    S.dualCurv.covDerivG x w y = S.covDerivH x w y := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  rw [S.dualCurv.covDerivG_apply hY x w, S.covDerivH_apply hY x w]; rfl

private theorem dualCurv_covDerivH (x : M) (w y : TangentSpace I x) :
    S.dualCurv.covDerivH x w y = S.covDerivG x w y := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  have hfn : (fun z ↦ S.dualCurv.H z (Y z)) = fun z ↦ S.G z (Y z) :=
    funext fun z ↦ S.dualCurv_H z (Y z)
  rw [S.dualCurv.covDerivH_apply hY x w, S.covDerivG_apply hY x w, hfn, S.dualCurv_H]

private theorem dualCurv_isComplexContactMetric [S.IsComplexContactMetric] :
    S.dualCurv.IsComplexContactMetric where
  extDerivU_eq x w₁ w₂ := by
    change S.extDerivV x w₁ w₂ = _
    rw [IsComplexContactMetric.extDerivV_eq (S := S), dualCurv_G, wedgeForm_def, wedgeForm_def]
    simp only [dualCurv_sigma, dualCurv_v]; ring
  extDerivV_eq x w₁ w₂ := by
    have h : S.dualCurv.extDerivV x w₁ w₂ = S.extDerivU x w₁ w₂ := by
      have hfn : S.dualCurv.V = S.U := funext S.dualCurv_V
      simp only [extDerivV_def, covDerivVForm_def, covDerivV_def, hfn, S.extDerivU_def,
        S.covDerivUForm_def, S.covDerivU_def]
    rw [h, IsComplexContactMetric.extDerivU_eq (S := S), dualCurv_H, wedgeForm_def, wedgeForm_def]
    simp only [dualCurv_sigma, dualCurv_u]; ring

private theorem dualCurv_isKorkmazNormal [S.IsComplexContactMetric] [S.IsKorkmazNormal] :
    S.dualCurv.IsKorkmazNormal := by
  let _ := S.dualCurv_isComplexContactMetric
  rw [S.dualCurv.isKorkmazNormal_iff_covDeriv]
  have hG := S.isKorkmazNormal_to_hasKorkmazCovDerivG
  have hH := S.isKorkmazNormal_to_hasKorkmazCovDerivH
  refine ⟨fun x w y z ↦ ?_, fun x w y z ↦ ?_⟩
  · have h := hH x w y z
    simp only [dualCurv_covDerivG, dualCurv_sigma, dualCurv_H, dualCurv_v, dualCurv_extDerivSigma,
      dualCurv_G, dualCurv_u, dualCurv_J, S.G_H_eq_neg_H_G, inner_neg_left]
    linarith
  · have h := hG x w y z
    simp only [dualCurv_covDerivH, dualCurv_sigma, dualCurv_G, dualCurv_u, dualCurv_extDerivSigma,
      dualCurv_H, dualCurv_v, dualCurv_J, S.G_H_eq_neg_H_G, inner_neg_left]
    linarith

/-- Master curvature formula for `R(w₁, w₂) U` on a normal complex contact metric manifold:
`R(w₁, w₂) U = (∇_{w₂} G) w₁ - (∇_{w₁} G) w₂ + σ(w₁) H w₂ - σ(w₂) H w₁ + 2 dσ(w₁, w₂) V`. -/
private theorem curvatureTensor_U_master [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w₁ w₂ : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.U x) =
      S.covDerivG x w₂ w₁ - S.covDerivG x w₁ w₂ +
        S.sigma x w₁ • S.H x w₂ - S.sigma x w₂ • S.H x w₁ +
        (2 * S.extDerivSigma x w₁ w₂) • S.V x := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have htf {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov B x (A x) - cov A x (B x) = mlieBracket I A B x :=
    (cov.torsion_eq_zero_iff.mp ht) (hA.contMDiffAt.mdifferentiableAt (by simp))
      (hB.contMDiffAt.mdifferentiableAt (by simp))
  have hcovU (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ cov S.U y (Z y)) = -(fun y ↦ S.G y (Z y)) + (fun y ↦ S.sigma y (Z y)) • S.V := by
    funext y
    change S.covDerivU y (Z y) = -S.G y (Z y) + S.sigma y (Z y) • S.V y
    exact S.covDerivU_eq y (Z y)
  have hstep (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ cov S.U y (B y)) x (A x) =
        -(S.covDerivG x (A x) (B x) + S.G x (cov B x (A x))) +
          mvfderiv I (fun y ↦ S.sigma y (B y)) x (A x) • S.V x +
          S.sigma x (B x) • (-S.H x (A x) - S.sigma x (A x) • S.U x) := by
    have hGB := S.contMDiff_G_apply hB
    have hsB := S.contMDiff_sigma_apply hB
    have hsBV := hsB.smul_section S.contMDiff_V
    rw [hcovU B,
      hcov.add (hGB.neg_section.contMDiffAt.mdifferentiableAt (by simp))
        (hsBV.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply,
      hcov.neg (hGB.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x), neg_apply,
      hcov.leibniz (S.contMDiff_V.contMDiffAt.mdifferentiableAt (by simp))
        (hsB.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have h1 := eq_add_of_sub_eq (S.covDerivG_apply hB x (A x)).symm
    have hV : cov S.V x (A x) = -S.H x (A x) - S.sigma x (A x) • S.U x := S.covDerivV_eq x (A x)
    rw [h1, hV]
    module
  rw [cov.curvatureTensor_apply x hX hY S.contMDiff_U, cov.curvatureOperator_apply,
    hstep X Y hX hY, hstep Y X hY hX]
  change _ - _ - S.covDerivU x (mlieBracket I X Y x) = _
  rw [S.covDerivU_eq, ← htf hX hY]
  have hdσ := S.two_mul_extDerivSigma_eq_deriv hX hY x
  rw [← htf hX hY] at hdσ
  rw [map_sub (S.G x), hdσ]
  module

/-! ### Vertical and Mixed Curvature Identities -/

/-- On a normal complex contact metric manifold, `R(U, V) U = 2 dσ(U, V) V`. -/
theorem curvatureTensor_U_V_U [S.IsComplexContactMetric] [S.IsKorkmazNormal] (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) (S.U x) =
      (2 * S.extDerivSigma x (S.U x) (S.V x)) • S.V x := by
  rw [S.curvatureTensor_U_master, S.covDerivG_U_left, S.H_V, smul_zero, sub_zero, S.H_U,
    smul_zero, sub_zero]
  have hVU : S.covDerivG x (S.V x) (S.U x) = 0 := by
    rw [S.covDerivG_U, S.covDerivU_V, map_smul, S.G_V, smul_zero, neg_zero]
  rw [hVU, zero_add, zero_add]

/-- On a normal complex contact metric manifold, `R(U, V) V = -2 dσ(U, V) U`. -/
theorem curvatureTensor_U_V_V [S.IsComplexContactMetric] [S.IsKorkmazNormal] (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) (S.V x) =
      (-2 * S.extDerivSigma x (S.U x) (S.V x)) • S.U x := by
  let _ := S.dualCurv_isComplexContactMetric
  let _ := S.dualCurv_isKorkmazNormal
  have h := S.dualCurv.curvatureTensor_U_V_U x
  rw [dualCurv_U, dualCurv_V, dualCurv_extDerivSigma,
    (leviCivitaConnection I M).curvatureTensor_antisymm x (S.V x) (S.U x),
    LinearMap.neg_apply, S.extDerivSigma_antisymm x (S.V x) (S.U x)] at h
  have h' := congrArg Neg.neg h
  rw [neg_neg] at h'
  rw [h']; module

/-- Vertical sectional curvature identity `⟪R(U, V) V, U⟫ = -2 dσ(U, V)`. -/
theorem inner_curvatureTensor_U_V_V_U [S.IsComplexContactMetric] [S.IsKorkmazNormal] (x : M) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) (S.V x), S.U x⟫ =
      -2 * S.extDerivSigma x (S.U x) (S.V x) := by
  rw [S.curvatureTensor_U_V_V, inner_smul_left, RCLike.conj_to_real, S.inner_U_U, mul_one]

/-- Vertical sectional curvature identity `⟪R(V, U) U, V⟫ = -2 dσ(U, V)`. -/
theorem inner_curvatureTensor_V_U_U_V [S.IsComplexContactMetric] [S.IsKorkmazNormal] (x : M) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.V x) (S.U x) (S.U x), S.V x⟫ =
      -2 * S.extDerivSigma x (S.U x) (S.V x) := by
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (S.V x) (S.U x),
    LinearMap.neg_apply, inner_neg_left, S.curvatureTensor_U_V_U, inner_smul_left,
    RCLike.conj_to_real, S.inner_V_V]; ring

/-- On a normal complex contact metric manifold, `R(w, U) U = w` for horizontal `w`. -/
theorem curvatureTensor_horiz_U_U [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    (leviCivitaConnection I M).curvatureTensor x w (S.U x) (S.U x) = w := by
  rw [S.curvatureTensor_U_master, S.covDerivG_U_left, S.covDerivG_U, S.covDerivU_eq, S.H_U,
    smul_zero, add_zero, S.extDerivSigma_antisymm x w (S.U x), S.extDerivSigma_U_left, hw.2]
  simp only [map_add, map_neg, map_smul, S.G_V, S.G_sq_of_isHorizontal x hw, smul_zero, add_zero,
    neg_neg, zero_mul, neg_zero, mul_zero, zero_smul]
  module

/-- On a normal complex contact metric manifold, `R(w, V) V = w` for horizontal `w`. -/
theorem curvatureTensor_horiz_V_V [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    (leviCivitaConnection I M).curvatureTensor x w (S.V x) (S.V x) = w := by
  let _ := S.dualCurv_isComplexContactMetric
  let _ := S.dualCurv_isKorkmazNormal
  exact S.dualCurv.curvatureTensor_horiz_U_U x (S.dualCurv_isHorizontal.mpr hw)

/-- For horizontal `w₁, w₂` on a normal complex contact metric manifold,
`R(w₁, w₂) U = (2 (⟪w₁, J w₂⟫ + dσ(w₁, w₂))) • V`. -/
theorem curvatureTensor_horiz_U [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ : TangentSpace I x} (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂) :
    (leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.U x) =
      (2 * (⟪w₁, S.J x w₂⟫ + S.extDerivSigma x w₁ w₂)) • S.V x := by
  apply ext_inner_right ℝ; intro z
  rw [S.curvatureTensor_U_master]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_V_left]
  have hG := S.isKorkmazNormal_to_hasKorkmazCovDerivG
  rw [hG x w₂ w₁ z, hG x w₁ w₂ z]
  simp only [hw₁.1, hw₁.2, hw₂.1, hw₂.2, zero_mul, sub_zero, add_zero]
  rw [real_inner_comm w₁ w₂, real_inner_comm w₁ (S.J x w₂), S.inner_J_left x w₁ w₂]
  ring

/-- For horizontal `w₁, w₂` on a normal complex contact metric manifold,
`R(w₁, w₂) V = (-2 (⟪w₁, J w₂⟫ + dσ(w₁, w₂))) • U`. -/
theorem curvatureTensor_horiz_V [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ : TangentSpace I x} (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂) :
    (leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.V x) =
      (-2 * (⟪w₁, S.J x w₂⟫ + S.extDerivSigma x w₁ w₂)) • S.U x := by
  let _ := S.dualCurv_isComplexContactMetric
  let _ := S.dualCurv_isKorkmazNormal
  have h := S.dualCurv.curvatureTensor_horiz_U x (S.dualCurv_isHorizontal.mpr hw₁)
    (S.dualCurv_isHorizontal.mpr hw₂)
  rw [dualCurv_U, dualCurv_V, dualCurv_J, dualCurv_extDerivSigma, inner_neg_right] at h
  rw [h]; module

/-- For horizontal `w` on a normal complex contact metric manifold,
`R(w, V) U = -σ(V) H w + (∇_V G) w + J w`. -/
theorem curvatureTensor_horiz_V_U [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    (leviCivitaConnection I M).curvatureTensor x w (S.V x) (S.U x) =
      -S.sigma x (S.V x) • S.H x w + S.covDerivG x (S.V x) w + S.J x w := by
  rw [S.curvatureTensor_U_master, S.covDerivG_V, S.covDerivV_eq, S.H_V, smul_zero, add_zero,
    S.extDerivSigma_antisymm x w (S.V x), S.extDerivSigma_V_left, hw.1]
  simp only [map_sub, map_neg, map_smul, S.G_U, S.G_H_of_isHorizontal x hw, smul_zero, sub_zero,
    neg_neg, neg_zero, zero_mul, mul_zero, zero_smul]
  module

/-- For horizontal `w` on a normal complex contact metric manifold,
`R(w, U) V = σ(U) G w + (∇_U H) w - J w`. -/
theorem curvatureTensor_horiz_U_V [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    (leviCivitaConnection I M).curvatureTensor x w (S.U x) (S.V x) =
      S.sigma x (S.U x) • S.G x w + S.covDerivH x (S.U x) w - S.J x w := by
  let _ := S.dualCurv_isComplexContactMetric
  let _ := S.dualCurv_isKorkmazNormal
  have h := S.dualCurv.curvatureTensor_horiz_V_U x (S.dualCurv_isHorizontal.mpr hw)
  rw [dualCurv_U, dualCurv_V, dualCurv_sigma, dualCurv_H, dualCurv_covDerivG, dualCurv_J] at h
  rw [h]; module

/-- For horizontal `w₁, w₂` on a normal complex contact metric manifold,
`R(w₁, U) w₂ = -⟪w₁, w₂⟫ U + (-⟪J w₁, w₂⟫ + dσ(w₁, w₂)) V`. -/
theorem curvatureTensor_horiz_U_horiz [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ : TangentSpace I x} (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂) :
    (leviCivitaConnection I M).curvatureTensor x w₁ (S.U x) w₂ =
      (-⟪w₁, w₂⟫) • S.U x + (-⟪S.J x w₁, w₂⟫ + S.extDerivSigma x w₁ w₂) • S.V x := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  apply ext_inner_right ℝ; intro z
  conv_lhs => rw [S.eq_horizProj_add_vert x z]
  simp only [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, S.inner_U_left, S.inner_V_left]
  have h1 : ⟪(leviCivitaConnection I M).curvatureTensor x w₁ (S.U x) w₂, S.horizProj x z⟫ = 0 := by
    rw [hmc.inner_curvatureTensor_swap_pairs ht, hmc.inner_curvatureTensor_eq_neg,
      S.curvatureTensor_horiz_U x hw₂ (S.isHorizontal_horizProj x z),
      inner_smul_right, S.inner_V_right, hw₁.2, mul_zero, neg_zero]
  have h2 : ⟪(leviCivitaConnection I M).curvatureTensor x w₁ (S.U x) w₂, S.U x⟫ = -⟪w₁, w₂⟫ := by
    rw [hmc.inner_curvatureTensor_eq_neg, S.curvatureTensor_horiz_U_U x hw₁, real_inner_comm]
  have h3 : ⟪(leviCivitaConnection I M).curvatureTensor x w₁ (S.U x) w₂, S.V x⟫ =
      -⟪S.J x w₁, w₂⟫ + S.extDerivSigma x w₁ w₂ := by
    rw [hmc.inner_curvatureTensor_eq_neg, S.curvatureTensor_horiz_U_V x hw₁,
      inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_comm (S.covDerivH x (S.U x) w₁) w₂,
      S.isKorkmazNormal_to_hasKorkmazCovDerivH x (S.U x) w₁ w₂]
    simp only [S.u_U, hw₁.1, hw₁.2, hw₂.1, hw₂.2, S.H_G_of_isHorizontal x hw₁,
      S.extDerivSigma_H_H x w₂ w₁, wedgeForm_def, one_mul, mul_one, zero_mul, sub_zero, add_zero]
    rw [real_inner_comm (S.G x w₁) w₂, real_inner_comm (S.J x w₁) w₂]
    ring
  rw [h1, h2, h3]; ring

/-- For horizontal `w₁, w₂` on a normal complex contact metric manifold,
`R(w₁, V) w₂ = -⟪w₁, w₂⟫ V + (⟪J w₁, w₂⟫ - dσ(w₁, w₂)) U`. -/
theorem curvatureTensor_horiz_V_horiz [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ : TangentSpace I x} (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂) :
    (leviCivitaConnection I M).curvatureTensor x w₁ (S.V x) w₂ =
      (-⟪w₁, w₂⟫) • S.V x + (⟪S.J x w₁, w₂⟫ - S.extDerivSigma x w₁ w₂) • S.U x := by
  let _ := S.dualCurv_isComplexContactMetric
  let _ := S.dualCurv_isKorkmazNormal
  have h := S.dualCurv.curvatureTensor_horiz_U_horiz x (S.dualCurv_isHorizontal.mpr hw₁)
    (S.dualCurv_isHorizontal.mpr hw₂)
  rw [dualCurv_U, dualCurv_V, dualCurv_J, dualCurv_extDerivSigma, inner_neg_left] at h
  rw [h]; module

/-- Inner-product formula for `R(U, V) w` on horizontal vectors `w, y`:
`⟪R(U, V) w, y⟫ = 2 dσ(w, y) - 2 ⟪J w, y⟫`. -/
theorem inner_curvatureTensor_U_V_horiz [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w y : TangentSpace I x} (hw : S.IsHorizontal x w) (hy : S.IsHorizontal x y) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) w, y⟫ =
      2 * S.extDerivSigma x w y - 2 * ⟪S.J x w, y⟫ := by
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have hbi := (leviCivitaConnection I M).curvatureTensor_cyclic_eq_zero ht x (S.U x) (S.V x) w
  have hR : (leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) w =
      (leviCivitaConnection I M).curvatureTensor x w (S.V x) (S.U x) -
        (leviCivitaConnection I M).curvatureTensor x w (S.U x) (S.V x) := by
    rw [(leviCivitaConnection I M).curvatureTensor_antisymm x (S.V x) w, LinearMap.neg_apply] at hbi
    linear_combination (norm := module) hbi
  rw [hR, S.curvatureTensor_horiz_V_U x hw, S.curvatureTensor_horiz_U_V x hw]
  simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [S.isKorkmazNormal_to_hasKorkmazCovDerivG x (S.V x) w y,
    S.isKorkmazNormal_to_hasKorkmazCovDerivH x (S.U x) w y]
  simp only [S.u_U, S.v_V, hw.1, hw.2, hy.1, hy.2, S.H_G_of_isHorizontal x hw,
    S.extDerivSigma_G_G x y w, S.extDerivSigma_H_H x y w, wedgeForm_def,
    one_mul, mul_one, zero_mul, sub_zero, add_zero]
  ring

/-- Vector formula for `R(U, V) w` on a horizontal vector `w`:
`R(U, V) w = 2 J w + 2 (∇_U J)(G w)`. -/
theorem curvatureTensor_U_V_horiz [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w : TangentSpace I x} (hw : S.IsHorizontal x w) :
    (leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) w =
      (2 : ℝ) • S.J x w + (2 : ℝ) • S.covDerivJ x (S.U x) (S.G x w) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  apply ext_inner_right ℝ; intro z
  conv_lhs => rw [S.eq_horizProj_add_vert x z]
  conv_rhs => rw [S.eq_horizProj_add_vert x z]
  simp only [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  have h1 := S.inner_curvatureTensor_U_V_horiz x hw (S.isHorizontal_horizProj x z)
  have h2 := S.extDerivSigma_horiz_eq_foreman x hw (z := S.horizProj x z)
  have hU : ⟪(leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) w, S.U x⟫ = 0 := by
    rw [hmc.inner_curvatureTensor_eq_neg, S.curvatureTensor_U_V_U, inner_smul_right,
      S.inner_V_right, hw.2, mul_zero, neg_zero]
  have hV : ⟪(leviCivitaConnection I M).curvatureTensor x (S.U x) (S.V x) w, S.V x⟫ = 0 := by
    rw [hmc.inner_curvatureTensor_eq_neg, S.curvatureTensor_U_V_V, inner_smul_right,
      S.inner_U_right, hw.1, mul_zero, neg_zero]
  have hJU : ⟪S.J x w, S.U x⟫ = 0 := by rw [S.inner_U_right, S.u_J, hw.2]
  have hJV : ⟪S.J x w, S.V x⟫ = 0 := by rw [S.inner_V_right, S.v_J, hw.1, neg_zero]
  have hcU : ⟪S.covDerivJ x (S.U x) (S.G x w), S.U x⟫ = 0 := by
    rw [S.inner_covDerivJ_left, S.covDerivJ_U_eq_zero, inner_zero_right, neg_zero]
  have hcV : ⟪S.covDerivJ x (S.U x) (S.G x w), S.V x⟫ = 0 := by
    rw [S.inner_covDerivJ_left, S.covDerivJ_V_eq_zero, inner_zero_right, neg_zero]
  rw [h1, h2, hU, hV, hJU, hJV, hcU, hcV]; ring

/-! ### Horizontal `G`- and `H`-Curvature Identities -/

/-- Ricci identity for `G` on smooth vector fields: for any smooth vector fields `X, Y, Z, W`,
`⟪R(X, Y)(G Z) - G(R(X, Y) Z), W⟫` equals the commutator of covariant derivatives of `G`. -/
private theorem inner_curvatureTensor_G_comm_eq_deriv
    {X Y Z W : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (x : M) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (S.G x (Z x)) -
        S.G x ((leviCivitaConnection I M).curvatureTensor x (X x) (Y x) (Z x)), W x⟫ =
      (mvfderiv I (fun y ↦ ⟪S.covDerivG y (Y y) (Z y), W y⟫) x (X x) -
        ⟪S.covDerivG x (Y x) (leviCivitaConnection I M Z x (X x)), W x⟫ -
        ⟪S.covDerivG x (Y x) (Z x), leviCivitaConnection I M W x (X x)⟫) -
      (mvfderiv I (fun y ↦ ⟪S.covDerivG y (X y) (Z y), W y⟫) x (Y x) -
        ⟪S.covDerivG x (X x) (leviCivitaConnection I M Z x (Y x)), W x⟫ -
        ⟪S.covDerivG x (X x) (Z x), leviCivitaConnection I M W x (Y x)⟫) -
      ⟪S.covDerivG x (mlieBracket I X Y x) (Z x), W x⟫ := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hGZ := S.contMDiff_G_apply hZ
  have hstep (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      ⟪cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) x (A x) -
          S.G x (cov (fun y ↦ cov Z y (B y)) x (A x)), W x⟫ =
        mvfderiv I (fun y ↦ ⟪S.covDerivG y (B y) (Z y), W y⟫) x (A x) -
          ⟪S.covDerivG x (B x) (Z x), cov W x (A x)⟫ +
          ⟪S.covDerivG x (A x) (cov Z x (B x)), W x⟫ := by
    have hcovB_GZ : CMDiff ∞ (T% fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) :=
      cov.contMDiff_apply hB hGZ
    have hcovB_Z : CMDiff ∞ (T% fun y ↦ cov Z y (B y)) := cov.contMDiff_apply hB hZ
    have hG_covB_Z : CMDiff ∞ (T% fun y ↦ S.G y (cov Z y (B y))) := S.contMDiff_G_apply hcovB_Z
    have hcovG_BZ : CMDiff ∞ (T% fun y ↦ S.covDerivG y (B y) (Z y)) := by
      have hsec : (T% fun y ↦ S.covDerivG y (B y) (Z y)) =
          (T% ((fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) -
            fun y ↦ S.G y (cov Z y (B y)))) := by
        funext y; exact congrArg (Bundle.TotalSpace.mk y) (S.covDerivG_apply hZ y (B y))
      rw [hsec]; exact hcovB_GZ.sub_section hG_covB_Z
    have hm := hmc.mvfderiv_inner_eq A
      ((hcovG_BZ.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      ((hW.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    dsimp only at hm
    have hsub : cov (fun y ↦ S.covDerivG y (B y) (Z y)) x (A x) =
        cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) x (A x) -
          cov (fun y ↦ S.G y (cov Z y (B y))) x (A x) := by
      have hfun : (fun y ↦ S.covDerivG y (B y) (Z y)) =
          (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) - fun y ↦ S.G y (cov Z y (B y)) :=
        funext fun y ↦ S.covDerivG_apply hZ y (B y)
      rw [hfun, (cov.isCovariantDerivativeOn (s := Set.univ)).sub
        ((hcovB_GZ.contMDiffAt (x := x)).mdifferentiableAt (by simp))
        ((hG_covB_Z.contMDiffAt (x := x)).mdifferentiableAt (by simp)) (Set.mem_univ x), sub_apply]
    have hGA := S.covDerivG_apply hcovB_Z x (A x)
    rw [hsub] at hm
    have hdiff : cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) x (A x) -
          S.G x (cov (fun y ↦ cov Z y (B y)) x (A x)) =
        (cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (B y)) x (A x) -
          cov (fun y ↦ S.G y (cov Z y (B y))) x (A x)) +
          S.covDerivG x (A x) (cov Z x (B x)) := by
      rw [hGA]; abel
    rw [hdiff, inner_add_left]; linarith
  rw [cov.curvatureTensor_apply x hX hY hGZ, cov.curvatureTensor_apply x hX hY hZ,
    cov.curvatureOperator_apply, cov.curvatureOperator_apply]
  have h1 := hstep X Y hX hY
  have h2 := hstep Y X hY hX
  have h3 := S.covDerivG_apply hZ x (mlieBracket I X Y x)
  have hvec : (cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (Y y)) x (X x) -
        cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (X y)) x (Y x) -
        cov (fun z ↦ S.G z (Z z)) x (mlieBracket I X Y x)) -
      S.G x (cov (fun y ↦ cov Z y (Y y)) x (X x) -
        cov (fun y ↦ cov Z y (X y)) x (Y x) - cov Z x (mlieBracket I X Y x)) =
      (cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (Y y)) x (X x) -
        S.G x (cov (fun y ↦ cov Z y (Y y)) x (X x))) -
      (cov (fun y ↦ cov (fun z ↦ S.G z (Z z)) y (X y)) x (Y x) -
        S.G x (cov (fun y ↦ cov Z y (X y)) x (Y x))) -
      S.covDerivG x (mlieBracket I X Y x) (Z x) := by
    rw [map_sub, map_sub, h3]; abel
  rw [hvec, inner_sub_left, inner_sub_left, h1, h2]; ring

/-- Ricci-identity formula for `⟪R(w₁, w₂)(G w₃), G w₄⟫ - ⟪R(w₁, w₂) w₃, w₄⟫` on horizontal
tangent vectors of a normal complex contact metric manifold. -/
theorem inner_curvatureTensor_G_right [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.G x w₃), S.G x w₄⟫ -
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ =
      2 * ⟪S.J x w₃, w₄⟫ * S.extDerivSigma x w₁ w₂ -
        2 * ⟪S.H x w₁, w₂⟫ * S.extDerivSigma x (S.G x w₃) w₄ -
        4 * ⟪S.H x w₁, w₂⟫ * ⟪S.H x w₃, w₄⟫ +
        ⟪w₃, S.G x w₁⟫ * ⟪w₂, S.G x w₄⟫ - ⟪w₃, S.G x w₂⟫ * ⟪w₁, S.G x w₄⟫ +
        ⟪w₃, S.H x w₁⟫ * ⟪S.J x w₂, S.G x w₄⟫ - ⟪w₃, S.H x w₂⟫ * ⟪S.J x w₁, S.G x w₄⟫ -
        ⟪S.G x w₄, S.G x w₁⟫ * ⟪w₂, w₃⟫ + ⟪S.G x w₄, S.G x w₂⟫ * ⟪w₁, w₃⟫ -
        ⟪S.G x w₄, S.H x w₁⟫ * ⟪S.J x w₂, w₃⟫ + ⟪S.G x w₄, S.H x w₂⟫ * ⟪S.J x w₁, w₃⟫ := by
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₃
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (S.G x w₄)
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have hcomm := S.inner_curvatureTensor_G_comm_eq_deriv hX hY hZ hW x
  have hG_R : ⟪S.G x (cov.curvatureTensor x (X x) (Y x) (Z x)), W x⟫ =
      ⟪cov.curvatureTensor x w₁ w₂ w₃, w₄⟫ := by
    rw [hXx, hYx, hZx, hWx, S.inner_G_G, hw₄.1, hw₄.2]; ring
  rw [inner_sub_left, hG_R] at hcomm
  have hW_horiz : S.IsHorizontal x (W x) := by rw [hWx]; exact S.isHorizontal_G x w₄
  have hX_horiz : S.IsHorizontal x (X x) := hXx ▸ hw₁
  have hY_horiz : S.IsHorizontal x (Y x) := hYx ▸ hw₂
  have hZ_horiz : S.IsHorizontal x (Z x) := hZx ▸ hw₃
  have hderiv_zero_left {f g : M → ℝ} (hf : MDiffAt f x) (hg : MDiffAt g x) (hfx : f x = 0)
      (v : TangentSpace I x) : mvfderiv I (f * g) x v = mvfderiv I f x v * g x := by
    rw [mvfderiv_mul hf hg, add_apply, smul_apply, smul_apply, hfx, zero_smul, zero_add,
      smul_eq_mul, mul_comm]
  have hderiv_u (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ S.u y (B y)) x (A x) =
        S.u x (cov B x (A x)) + ⟪B x, -S.G x (A x) + S.sigma x (A x) • S.V x⟫ := by
    have h := S.covDerivUForm_eq_deriv A hB x
    rw [S.covDerivUForm_def, S.covDerivU_eq] at h
    linarith
  have hderiv_v (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ S.v y (B y)) x (A x) =
        S.v x (cov B x (A x)) + ⟪B x, -S.H x (A x) - S.sigma x (A x) • S.U x⟫ := by
    have h := S.covDerivVForm_eq_deriv A hB x
    rw [S.covDerivVForm_def, S.covDerivV_eq] at h
    linarith
  have hdσ_sm : MDiffAt (fun y ↦ S.extDerivSigma y (S.G y (W y)) (S.G y (Z y)) -
      2 * ⟪S.H y (S.G y (Z y)), W y⟫) x := by
    have hGW := S.contMDiff_G_apply hW
    have hGZ := S.contMDiff_G_apply hZ
    have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.extDerivSigma y (S.G y (W y)) (S.G y (Z y))) := by
      have heq : (fun y ↦ S.extDerivSigma y (S.G y (W y)) (S.G y (Z y))) =
          fun y ↦ (1 / 2 : ℝ) *
            (⟪cov.curvatureOperator (fun z ↦ S.G z (W z)) (fun z ↦ S.G z (Z z)) S.U y, S.V y⟫ -
              ⟪cov (fun z ↦ S.G z (S.G z (W z))) y (S.G y (Z y)), S.V y⟫ +
              ⟪cov (fun z ↦ S.G z (S.G z (Z z))) y (S.G y (W y)), S.V y⟫) := by
        funext y
        have hM := congrArg (fun v ↦ ⟪v, S.V y⟫)
          (S.curvatureTensor_U_master y (S.G y (W y)) (S.G y (Z y)))
        rw [cov.curvatureTensor_apply y hGW hGZ S.contMDiff_U] at hM
        simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          S.inner_H_left, S.H_V, inner_zero_right, neg_zero, mul_zero, add_zero, sub_zero,
          S.inner_V_V, mul_one] at hM
        have hc1 : ⟪S.covDerivG y (S.G y (Z y)) (S.G y (W y)), S.V y⟫ =
            ⟪cov (fun z ↦ S.G z (S.G z (W z))) y (S.G y (Z y)), S.V y⟫ := by
          rw [S.covDerivG_apply hGW y (S.G y (Z y)), inner_sub_left, S.inner_G_left, S.G_V,
            inner_zero_right, neg_zero, sub_zero]
        have hc2 : ⟪S.covDerivG y (S.G y (W y)) (S.G y (Z y)), S.V y⟫ =
            ⟪cov (fun z ↦ S.G z (S.G z (Z z))) y (S.G y (W y)), S.V y⟫ := by
          rw [S.covDerivG_apply hGZ y (S.G y (W y)), inner_sub_left, S.inner_G_left, S.G_V,
            inner_zero_right, neg_zero, sub_zero]
        rw [hc1, hc2] at hM
        linarith
      rw [heq]
      have hterm1 : ContMDiff I 𝓘(ℝ) ∞
          (fun y ↦ ⟪cov.curvatureOperator (fun z ↦ S.G z (W z)) (fun z ↦ S.G z (Z z)) S.U y,
            S.V y⟫) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (cov.contMDiff_curvatureOperator hGW hGZ S.contMDiff_U) S.contMDiff_V
      have hterm2 : ContMDiff I 𝓘(ℝ) ∞
          (fun y ↦ ⟪cov (fun z ↦ S.G z (S.G z (W z))) y (S.G y (Z y)), S.V y⟫) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (cov.contMDiff_apply hGZ (S.contMDiff_G_apply hGW)) S.contMDiff_V
      have hterm3 : ContMDiff I 𝓘(ℝ) ∞
          (fun y ↦ ⟪cov (fun z ↦ S.G z (S.G z (Z z))) y (S.G y (W y)), S.V y⟫) :=
        ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (cov.contMDiff_apply hGW (S.contMDiff_G_apply hGZ)) S.contMDiff_V
      exact contMDiff_const.mul ((hterm1.sub hterm2).add hterm3)
    have h2 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ 2 * ⟪S.H y (S.G y (Z y)), W y⟫) :=
      contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
        (E := fun y : M ↦ TangentSpace I y) (S.contMDiff_H_apply hGZ) hW)
    exact (h1.sub h2).contMDiffAt.mdifferentiableAt (by simp)
  have hterm (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hAh : S.IsHorizontal x (A x)) (hBh : S.IsHorizontal x (B x)) :
      mvfderiv I (fun y ↦ ⟪S.covDerivG y (B y) (Z y), W y⟫) x (A x) -
        ⟪S.covDerivG x (B x) (cov Z x (A x)), W x⟫ -
        ⟪S.covDerivG x (B x) (Z x), cov W x (A x)⟫ =
      mvfderiv I (fun y ↦ S.sigma y (B y)) x (A x) * ⟪S.H x (Z x), W x⟫ +
        S.sigma x (B x) * (-S.sigma x (A x) * ⟪S.G x (Z x), W x⟫) +
        (S.v x (cov B x (A x)) - ⟪B x, S.H x (A x)⟫) *
          (S.extDerivSigma x (S.G x (W x)) (S.G x (Z x)) - 2 * ⟪S.H x (S.G x (Z x)), W x⟫) +
        ⟪Z x, S.G x (A x)⟫ * ⟪B x, W x⟫ + ⟪Z x, S.H x (A x)⟫ * ⟪S.J x (B x), W x⟫ -
        ⟪W x, S.G x (A x)⟫ * ⟪B x, Z x⟫ - ⟪W x, S.H x (A x)⟫ * ⟪S.J x (B x), Z x⟫ := by
    have hfun : (fun y ↦ ⟪S.covDerivG y (B y) (Z y), W y⟫) =
        ((fun y ↦ S.sigma y (B y)) * fun y ↦ ⟪S.H y (Z y), W y⟫) +
        ((fun y ↦ S.v y (B y)) *
          fun y ↦ S.extDerivSigma y (S.G y (W y)) (S.G y (Z y)) - 2 * ⟪S.H y (S.G y (Z y)), W y⟫) +
        (-(fun y ↦ S.u y (Z y)) * fun y ↦ ⟪B y, W y⟫) +
        (-(fun y ↦ S.v y (Z y)) * fun y ↦ ⟪S.J y (B y), W y⟫) +
        ((fun y ↦ S.u y (W y)) * fun y ↦ ⟪B y, Z y⟫) +
        ((fun y ↦ S.v y (W y)) * fun y ↦ ⟪S.J y (B y), Z y⟫) := by
      funext y
      have hG := S.isKorkmazNormal_to_hasKorkmazCovDerivG y (B y) (Z y) (W y)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; linarith
    have hsB : MDiffAt (fun y ↦ S.sigma y (B y)) x :=
      (S.contMDiff_sigma_apply hB).contMDiffAt.mdifferentiableAt (by simp)
    have hHZW : MDiffAt (fun y ↦ ⟪S.H y (Z y), W y⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        ((S.contMDiff_H_apply hZ).contMDiffAt.mdifferentiableAt (by simp))
        (hW.contMDiffAt.mdifferentiableAt (by simp))
    have hvB : MDiffAt (fun y ↦ S.v y (B y)) x :=
      (S.contMDiff_v_apply hB).contMDiffAt.mdifferentiableAt (by simp)
    have huZ : MDiffAt (fun y ↦ S.u y (Z y)) x :=
      (S.contMDiff_u_apply hZ).contMDiffAt.mdifferentiableAt (by simp)
    have hvZ : MDiffAt (fun y ↦ S.v y (Z y)) x :=
      (S.contMDiff_v_apply hZ).contMDiffAt.mdifferentiableAt (by simp)
    have huW : MDiffAt (fun y ↦ S.u y (W y)) x :=
      (S.contMDiff_u_apply hW).contMDiffAt.mdifferentiableAt (by simp)
    have hvW : MDiffAt (fun y ↦ S.v y (W y)) x :=
      (S.contMDiff_v_apply hW).contMDiffAt.mdifferentiableAt (by simp)
    have hBW : MDiffAt (fun y ↦ ⟪B y, W y⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (hB.contMDiffAt.mdifferentiableAt (by simp)) (hW.contMDiffAt.mdifferentiableAt (by simp))
    have hJBW : MDiffAt (fun y ↦ ⟪S.J y (B y), W y⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        ((S.contMDiff_J_apply hB).contMDiffAt.mdifferentiableAt (by simp))
        (hW.contMDiffAt.mdifferentiableAt (by simp))
    have hBZ : MDiffAt (fun y ↦ ⟪B y, Z y⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (hB.contMDiffAt.mdifferentiableAt (by simp)) (hZ.contMDiffAt.mdifferentiableAt (by simp))
    have hJBZ : MDiffAt (fun y ↦ ⟪S.J y (B y), Z y⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        ((S.contMDiff_J_apply hB).contMDiffAt.mdifferentiableAt (by simp))
        (hZ.contMDiffAt.mdifferentiableAt (by simp))
    have hf1 := hsB.mul hHZW
    have hf2 := hvB.mul hdσ_sm
    have hf3 := huZ.neg.mul hBW
    have hf4 := hvZ.neg.mul hJBW
    have hf5 := huW.mul hBZ
    have hf6 := hvW.mul hJBZ
    rw [hfun, mvfderiv_add ((((hf1.add hf2).add hf3).add hf4).add hf5) hf6,
      mvfderiv_add (((hf1.add hf2).add hf3).add hf4) hf5,
      mvfderiv_add ((hf1.add hf2).add hf3) hf4,
      mvfderiv_add (hf1.add hf2) hf3, mvfderiv_add hf1 hf2]
    simp only [add_apply]
    rw [mvfderiv_mul hsB hHZW, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hderiv_zero_left hvB hdσ_sm hBh.2,
      hderiv_zero_left huZ.neg hBW (by simp [hZ_horiz.1]),
      hderiv_zero_left hvZ.neg hJBW (by simp [hZ_horiz.2]),
      hderiv_zero_left huW hBZ hW_horiz.1,
      hderiv_zero_left hvW hJBZ hW_horiz.2,
      mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply,
      hderiv_v A B hB, hderiv_u A Z hZ, hderiv_v A Z hZ, hderiv_u A W hW, hderiv_v A W hW]
    have hdHZW : mvfderiv I (fun y ↦ ⟪S.H y (Z y), W y⟫) x (A x) =
        ⟪S.covDerivH x (A x) (Z x) + S.H x (cov Z x (A x)), W x⟫ +
          ⟪S.H x (Z x), cov W x (A x)⟫ := by
      have hm := hmc.mvfderiv_inner_eq A
        (((S.contMDiff_H_apply hZ).contMDiffAt (x := x)).mdifferentiableAt (by simp))
        ((hW.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      dsimp only at hm
      have hH := eq_add_of_sub_eq (S.covDerivH_apply hZ x (A x)).symm
      rw [hm, hH]
    rw [hdHZW, inner_add_left]
    have hHA : ⟪S.covDerivH x (A x) (Z x), W x⟫ = -S.sigma x (A x) * ⟪S.G x (Z x), W x⟫ := by
      rw [S.isKorkmazNormal_to_hasKorkmazCovDerivH x (A x) (Z x) (W x)]
      simp only [hAh.1, hZ_horiz.1, hZ_horiz.2, hW_horiz.1, hW_horiz.2, zero_mul, mul_zero,
        sub_zero, add_zero]
    have hGB_Z : ⟪S.covDerivG x (B x) (cov Z x (A x)), W x⟫ =
        S.sigma x (B x) * ⟪S.H x (cov Z x (A x)), W x⟫ -
          S.u x (cov Z x (A x)) * ⟪B x, W x⟫ - S.v x (cov Z x (A x)) * ⟪S.J x (B x), W x⟫ := by
      rw [S.isKorkmazNormal_to_hasKorkmazCovDerivG x (B x) (cov Z x (A x)) (W x)]
      simp only [hBh.2, hW_horiz.1, hW_horiz.2, zero_mul, mul_zero, sub_zero, add_zero]
    have hGB_W : ⟪S.covDerivG x (B x) (Z x), cov W x (A x)⟫ =
        S.sigma x (B x) * ⟪S.H x (Z x), cov W x (A x)⟫ +
          S.u x (cov W x (A x)) * ⟪B x, Z x⟫ + S.v x (cov W x (A x)) * ⟪S.J x (B x), Z x⟫ := by
      rw [S.isKorkmazNormal_to_hasKorkmazCovDerivG x (B x) (Z x) (cov W x (A x))]
      simp only [hBh.2, hZ_horiz.1, hZ_horiz.2, zero_mul, mul_zero, sub_zero, add_zero]
    rw [hHA, hGB_Z, hGB_W]
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right,
      S.inner_U_right, S.inner_V_right, hBh.1, hZ_horiz.1, hZ_horiz.2,
      hW_horiz.1, hW_horiz.2, mul_zero, add_zero, sub_zero]
    ring
  have hXY := hterm X Y hX hY hX_horiz hY_horiz
  have hYX := hterm Y X hY hX hY_horiz hX_horiz
  have hbr_G : ⟪S.covDerivG x (mlieBracket I X Y x) (Z x), W x⟫ =
      S.sigma x (mlieBracket I X Y x) * ⟪S.H x (Z x), W x⟫ +
        S.v x (mlieBracket I X Y x) *
          (S.extDerivSigma x (S.G x (W x)) (S.G x (Z x)) - 2 * ⟪S.H x (S.G x (Z x)), W x⟫) := by
    rw [S.isKorkmazNormal_to_hasKorkmazCovDerivG x (mlieBracket I X Y x) (Z x) (W x)]
    simp only [hZ_horiz.1, hZ_horiz.2, hW_horiz.1, hW_horiz.2, zero_mul, sub_zero, add_zero]; ring
  have hbr_v : S.v x (mlieBracket I X Y x) = S.v x (cov Y x (X x)) - S.v x (cov X x (Y x)) := by
    rw [← (cov.torsion_eq_zero_iff.mp ht) (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp)), map_sub]
  have hdσ_XY := S.two_mul_extDerivSigma_eq_deriv hX hY x
  rw [hXY, hYX, hbr_G, hbr_v] at hcomm
  rw [hXx, hYx, hZx, hWx] at hcomm
  rw [hXx, hYx] at hdσ_XY
  have h1 : ⟪S.H x w₃, S.G x w₄⟫ = ⟪S.J x w₃, w₄⟫ := by
    rw [S.inner_G_right, S.G_H_of_isHorizontal x hw₃, inner_neg_left, neg_neg]
  have h2 : S.extDerivSigma x (S.G x (S.G x w₄)) (S.G x w₃) = S.extDerivSigma x (S.G x w₃) w₄ := by
    rw [S.G_sq_of_isHorizontal x hw₄]
    have h : -w₄ = (-1 : ℝ) • w₄ := by simp
    rw [h, S.extDerivSigma_smul_left, S.extDerivSigma_antisymm]; ring
  have h3 : ⟪S.H x (S.G x w₃), S.G x w₄⟫ = -⟪S.H x w₃, w₄⟫ := by
    rw [S.H_G_of_isHorizontal x hw₃, S.inner_G_right, S.G_J_eq_H]
  have h4 : -⟪w₂, S.H x w₁⟫ + ⟪w₁, S.H x w₂⟫ = -2 * ⟪S.H x w₁, w₂⟫ := by
    rw [S.inner_H_right x w₁ w₂, real_inner_comm w₂ (S.H x w₁)]; ring
  rw [h1, h2, h3] at hcomm
  linear_combination hcomm - ⟪S.J x w₃, w₄⟫ * hdσ_XY +
    (S.extDerivSigma x (S.G x w₃) w₄ + 2 * ⟪S.H x w₃, w₄⟫) * h4

/-- Korkmaz's curvature formula for `⟪R(G w₁, G w₂) G w₃, G w₄⟫` on horizontal vectors of a normal
complex contact metric manifold. -/
theorem inner_curvatureTensor_G_G_G_G [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.G x w₁) (S.G x w₂) (S.G x w₃), S.G x w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ -
        2 * ⟪S.J x w₃, w₄⟫ * S.extDerivSigma x w₁ w₂ +
        2 * ⟪S.H x w₁, w₂⟫ * S.extDerivSigma x (S.G x w₃) w₄ +
        2 * ⟪S.J x w₁, w₂⟫ * S.extDerivSigma x w₃ w₄ -
        2 * ⟪S.H x w₃, w₄⟫ * S.extDerivSigma x (S.G x w₁) w₂ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have h1 := S.inner_curvatureTensor_G_right x (S.isHorizontal_G x w₁) (S.isHorizontal_G x w₂)
    hw₃ hw₄
  have h2 := S.inner_curvatureTensor_G_right x hw₃ hw₄ hw₁ hw₂
  have hswap1 : ⟪(leviCivitaConnection I M).curvatureTensor x (S.G x w₁) (S.G x w₂) w₃, w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₃ w₄ (S.G x w₁), S.G x w₂⟫ :=
    hmc.inner_curvatureTensor_swap_pairs ht x _ _ _ _
  have hswap2 : ⟪(leviCivitaConnection I M).curvatureTensor x w₃ w₄ w₁, w₂⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ :=
    hmc.inner_curvatureTensor_swap_pairs ht x _ _ _ _
  rw [hswap1] at h1
  rw [hswap2] at h2
  -- Simplify all `G`-transformed terms in `h1` and `h2` to a common basis of inner products:
  have hdσG : S.extDerivSigma x (S.G x w₁) (S.G x w₂) = -S.extDerivSigma x w₁ w₂ := by
    rw [S.extDerivSigma_G_G, wedgeForm_def, hw₁.1, hw₁.2, S.extDerivSigma_antisymm]; ring
  have hHG12 : ⟪S.H x (S.G x w₁), S.G x w₂⟫ = -⟪S.H x w₁, w₂⟫ := by
    rw [S.H_G_of_isHorizontal x hw₁, S.inner_G_right, S.G_J_eq_H]
  have hGG1 : S.G x (S.G x w₁) = -w₁ := S.G_sq_of_isHorizontal x hw₁
  have hGG2 : S.G x (S.G x w₂) = -w₂ := S.G_sq_of_isHorizontal x hw₂
  have hHG1 : S.H x (S.G x w₁) = S.J x w₁ := S.H_G_of_isHorizontal x hw₁
  have hHG2 : S.H x (S.G x w₂) = S.J x w₂ := S.H_G_of_isHorizontal x hw₂
  have hJG1 : S.J x (S.G x w₁) = -S.H x w₁ := S.J_G x w₁
  have hJG2 : S.J x (S.G x w₂) = -S.H x w₂ := S.J_G x w₂
  rw [hdσG, hHG12, hGG1, hGG2, hHG1, hHG2, hJG1, hJG2] at h1
  simp only [inner_neg_left, inner_neg_right] at h1
  -- Normalize the bilinear inner products in `h1` and `h2` to canonical `(w₁/w₂, w₃/w₄)` order:
  have h1_1 : ⟪w₃, w₁⟫ = ⟪w₁, w₃⟫ := real_inner_comm _ _
  have h1_2 : ⟪S.G x w₂, S.G x w₄⟫ = ⟪w₂, w₄⟫ := by rw [S.inner_G_G, hw₂.1, hw₂.2]; ring
  have h1_3 : ⟪w₃, w₂⟫ = ⟪w₂, w₃⟫ := real_inner_comm _ _
  have h1_4 : ⟪S.G x w₁, S.G x w₄⟫ = ⟪w₁, w₄⟫ := by rw [S.inner_G_G, hw₁.1, hw₁.2]; ring
  have h1_5 : ⟪w₃, S.J x w₁⟫ = ⟪S.J x w₁, w₃⟫ := real_inner_comm _ _
  have h1_6 : ⟪S.H x w₂, S.G x w₄⟫ = ⟪S.J x w₂, w₄⟫ := by
    rw [S.inner_G_right, S.G_H_of_isHorizontal x hw₂, inner_neg_left, neg_neg]
  have h1_7 : ⟪w₃, S.J x w₂⟫ = ⟪S.J x w₂, w₃⟫ := real_inner_comm _ _
  have h1_8 : ⟪S.H x w₁, S.G x w₄⟫ = ⟪S.J x w₁, w₄⟫ := by
    rw [S.inner_G_right, S.G_H_of_isHorizontal x hw₁, inner_neg_left, neg_neg]
  have h1_9 : ⟪S.G x w₄, w₁⟫ = -⟪S.G x w₁, w₄⟫ := by rw [S.inner_G_left, real_inner_comm]
  have h1_11 : ⟪S.G x w₄, w₂⟫ = -⟪S.G x w₂, w₄⟫ := by rw [S.inner_G_left, real_inner_comm]
  have h1_12 : ⟪S.G x w₄, S.J x w₁⟫ = -⟪S.H x w₁, w₄⟫ := by
    rw [S.inner_G_left, S.G_J_eq_H, real_inner_comm]
  have h1_13 : ⟪S.G x w₄, S.J x w₂⟫ = -⟪S.H x w₂, w₄⟫ := by
    rw [S.inner_G_left, S.G_J_eq_H, real_inner_comm]
  have h2_1 : ⟪w₁, S.G x w₃⟫ = -⟪S.G x w₁, w₃⟫ := S.inner_G_right x w₁ w₃
  have h2_2 : ⟪w₄, S.G x w₂⟫ = ⟪S.G x w₂, w₄⟫ := real_inner_comm _ _
  have h2_3 : ⟪w₁, S.G x w₄⟫ = -⟪S.G x w₁, w₄⟫ := S.inner_G_right x w₁ w₄
  have h2_4 : ⟪w₃, S.G x w₂⟫ = ⟪S.G x w₂, w₃⟫ := real_inner_comm _ _
  have h2_5 : ⟪w₁, S.H x w₃⟫ = -⟪S.H x w₁, w₃⟫ := S.inner_H_right x w₁ w₃
  have h2_6 : ⟪S.J x w₄, S.G x w₂⟫ = ⟪S.H x w₂, w₄⟫ := by
    rw [S.inner_G_right, S.G_J_eq_H, S.inner_H_left, neg_neg, real_inner_comm]
  have h2_7 : ⟪w₁, S.H x w₄⟫ = -⟪S.H x w₁, w₄⟫ := S.inner_H_right x w₁ w₄
  have h2_8 : ⟪S.J x w₃, S.G x w₂⟫ = ⟪S.H x w₂, w₃⟫ := by
    rw [S.inner_G_right, S.G_J_eq_H, S.inner_H_left, neg_neg, real_inner_comm]
  have h2_9 : ⟪S.G x w₂, S.G x w₃⟫ = ⟪w₂, w₃⟫ := by rw [S.inner_G_G, hw₂.1, hw₂.2]; ring
  have h2_10 : ⟪w₄, w₁⟫ = ⟪w₁, w₄⟫ := real_inner_comm _ _
  have h2_11 : ⟪S.G x w₂, S.H x w₃⟫ = -⟪S.J x w₂, w₃⟫ := by
    rw [S.inner_G_left, S.G_H_of_isHorizontal x hw₃, inner_neg_right, neg_neg,
      S.inner_J_right, real_inner_comm]
  have h2_12 : ⟪S.J x w₄, w₁⟫ = -⟪S.J x w₁, w₄⟫ := by rw [S.inner_J_left, real_inner_comm]
  have h2_13 : ⟪S.G x w₂, S.H x w₄⟫ = -⟪S.J x w₂, w₄⟫ := by
    rw [S.inner_G_left, S.G_H_of_isHorizontal x hw₄, inner_neg_right, neg_neg,
      S.inner_J_right, real_inner_comm]
  have h2_14 : ⟪S.J x w₃, w₁⟫ = -⟪S.J x w₁, w₃⟫ := by rw [S.inner_J_left, real_inner_comm]
  rw [h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_11, h1_12, h1_13] at h1
  rw [h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h1_2, h1_1,
    h2_11, h2_12, h2_13, h2_14] at h2
  linear_combination h1 + h2

/-- Korkmaz's curvature formula for `⟪R(H w₁, H w₂) H w₃, H w₄⟫` on horizontal vectors of a normal
complex contact metric manifold. -/
theorem inner_curvatureTensor_H_H_H_H [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.H x w₁) (S.H x w₂) (S.H x w₃), S.H x w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ -
        2 * ⟪S.J x w₃, w₄⟫ * S.extDerivSigma x w₁ w₂ -
        2 * ⟪S.G x w₁, w₂⟫ * S.extDerivSigma x (S.H x w₃) w₄ +
        2 * ⟪S.J x w₁, w₂⟫ * S.extDerivSigma x w₃ w₄ +
        2 * ⟪S.G x w₃, w₄⟫ * S.extDerivSigma x (S.H x w₁) w₂ := by
  let _ := S.dualCurv_isComplexContactMetric
  let _ := S.dualCurv_isKorkmazNormal
  have h := S.dualCurv.inner_curvatureTensor_G_G_G_G x (S.dualCurv_isHorizontal.mpr hw₁)
    (S.dualCurv_isHorizontal.mpr hw₂) (S.dualCurv_isHorizontal.mpr hw₃)
    (S.dualCurv_isHorizontal.mpr hw₄)
  simp only [dualCurv_G, dualCurv_H, dualCurv_J, dualCurv_extDerivSigma, inner_neg_left] at h
  linarith

/-- Whenever `dσ(a, b) = c ⟪J a, b⟫` on the horizontal distribution `ℋ_x` (for instance when `σ`
is closed on `ℋ_x`, when `∇J = 0`, or on any `6`-dimensional normal complex contact metric
manifold), horizontal curvature is `G`-invariant:
`⟪R(G w₁, G w₂) G w₃, G w₄⟫ = ⟪R(w₁, w₂) w₃, w₄⟫`. -/
theorem inner_curvatureTensor_G_G_G_G_of_extDerivSigma_eq_mul_inner_J
    [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {c : ℝ}
    (hdσ : ∀ a b, S.IsHorizontal x a → S.IsHorizontal x b →
      S.extDerivSigma x a b = c * ⟪S.J x a, b⟫)
    {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.G x w₁) (S.G x w₂) (S.G x w₃), S.G x w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ := by
  rw [S.inner_curvatureTensor_G_G_G_G x hw₁ hw₂ hw₃ hw₄,
    hdσ w₁ w₂ hw₁ hw₂, hdσ (S.G x w₃) w₄ (S.isHorizontal_G x w₃) hw₄,
    hdσ w₃ w₄ hw₃ hw₄, hdσ (S.G x w₁) w₂ (S.isHorizontal_G x w₁) hw₂,
    S.J_G, S.J_G, inner_neg_left, inner_neg_left]
  ring

/-- Whenever `dσ(a, b) = c ⟪J a, b⟫` on `ℋ_x`, horizontal curvature is `H`-invariant:
`⟪R(H w₁, H w₂) H w₃, H w₄⟫ = ⟪R(w₁, w₂) w₃, w₄⟫`. -/
theorem inner_curvatureTensor_H_H_H_H_of_extDerivSigma_eq_mul_inner_J
    [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {c : ℝ}
    (hdσ : ∀ a b, S.IsHorizontal x a → S.IsHorizontal x b →
      S.extDerivSigma x a b = c * ⟪S.J x a, b⟫)
    {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.H x w₁) (S.H x w₂) (S.H x w₃), S.H x w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ := by
  rw [S.inner_curvatureTensor_H_H_H_H x hw₁ hw₂ hw₃ hw₄,
    hdσ w₁ w₂ hw₁ hw₂, hdσ (S.H x w₃) w₄ (S.isHorizontal_H x w₃) hw₄,
    hdσ w₃ w₄ hw₃ hw₄, hdσ (S.H x w₁) w₂ (S.isHorizontal_H x w₁) hw₂,
    S.J_H, S.J_H]
  ring

/-- Along any horizontal tangent vector `w`, `∇_w J = 0` on a normal complex contact metric
manifold. -/
theorem covDerivJ_of_isHorizontal [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w : TangentSpace I x} (hw : S.IsHorizontal x w) (y : TangentSpace I x) :
    S.covDerivJ x w y = 0 := by
  apply ext_inner_right ℝ; intro z
  rw [S.inner_covDerivJ_eq, hw.1, hw.2, zero_mul, zero_mul, add_zero, inner_zero_left]

/-- Ricci-identity formula for `⟪R(w₁, w₂)(J w₃), J w₄⟫ - ⟪R(w₁, w₂) w₃, w₄⟫` on horizontal
tangent vectors of a normal complex contact metric manifold. -/
theorem inner_curvatureTensor_J_right [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ (S.J x w₃), S.J x w₄⟫ -
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ =
      2 * ⟪S.G x w₁, w₂⟫ * S.extDerivSigma x (S.H x w₃) w₄ -
        2 * ⟪S.H x w₁, w₂⟫ * S.extDerivSigma x (S.G x w₃) w₄ -
        4 * ⟪S.G x w₁, w₂⟫ * ⟪S.G x w₃, w₄⟫ -
        4 * ⟪S.H x w₁, w₂⟫ * ⟪S.H x w₃, w₄⟫ := by
  obtain ⟨X₀, hX₀, hX₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
  obtain ⟨Y₀, hY₀, hY₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₃
  let X : Π y : M, TangentSpace I y := fun y ↦ -S.G y (S.G y (X₀ y))
  let Y : Π y : M, TangentSpace I y := fun y ↦ -S.G y (S.G y (Y₀ y))
  have hX : CMDiff ∞ (T% X) := (S.contMDiff_G_apply (S.contMDiff_G_apply hX₀)).neg_section
  have hY : CMDiff ∞ (T% Y) := (S.contMDiff_G_apply (S.contMDiff_G_apply hY₀)).neg_section
  have hXh : ∀ y, S.IsHorizontal y (X y) := fun y ↦ by
    change S.IsHorizontal y (-S.G y (S.G y (X₀ y)))
    rw [← S.horizProj_eq_neg_G_G]; exact S.isHorizontal_horizProj y (X₀ y)
  have hYh : ∀ y, S.IsHorizontal y (Y y) := fun y ↦ by
    change S.IsHorizontal y (-S.G y (S.G y (Y₀ y)))
    rw [← S.horizProj_eq_neg_G_G]; exact S.isHorizontal_horizProj y (Y₀ y)
  have hXx : X x = w₁ := by
    change -S.G x (S.G x (X₀ x)) = w₁
    rw [← S.horizProj_eq_neg_G_G, hX₀x, S.horizProj_of_isHorizontal x hw₁]
  have hYx : Y x = w₂ := by
    change -S.G x (S.G x (Y₀ x)) = w₂
    rw [← S.horizProj_eq_neg_G_G, hY₀x, S.horizProj_of_isHorizontal x hw₂]
  let cov := leviCivitaConnection I M
  have hJZ : CMDiff ∞ (T% fun y ↦ S.J y (Z y)) := S.contMDiff_J_apply hZ
  have hstep (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B))
      (hAh : S.IsHorizontal x (A x)) (hBh : ∀ y, S.IsHorizontal y (B y)) :
      cov (fun y ↦ cov (fun q ↦ S.J q (Z q)) y (B y)) x (A x) =
        S.J x (cov (fun y ↦ cov Z y (B y)) x (A x)) := by
    have hfun : (fun y ↦ cov (fun q ↦ S.J q (Z q)) y (B y)) =
        fun y ↦ S.J y (cov Z y (B y)) := by
      funext y
      have hJ := S.covDerivJ_apply hZ y (B y)
      rw [S.covDerivJ_of_isHorizontal y (hBh y) (Z y)] at hJ
      exact sub_eq_zero.mp hJ.symm
    rw [hfun]
    have hJA := S.covDerivJ_apply (cov.contMDiff_apply hB hZ) x (A x)
    rw [S.covDerivJ_of_isHorizontal x hAh] at hJA
    exact sub_eq_zero.mp hJA.symm
  have hR : cov.curvatureTensor x w₁ w₂ (S.J x w₃) -
      S.J x (cov.curvatureTensor x w₁ w₂ w₃) =
      -S.covDerivJ x (mlieBracket I X Y x) w₃ := by
    rw [← hXx, ← hYx, ← hZx,
      cov.curvatureTensor_apply x hX hY hJZ, cov.curvatureTensor_apply x hX hY hZ,
      cov.curvatureOperator_apply, cov.curvatureOperator_apply,
      hstep X Y hY (hXh x) hYh, hstep Y X hX (hYh x) hXh]
    have hbr := S.covDerivJ_apply hZ x (mlieBracket I X Y x)
    rw [map_sub, map_sub, hbr]
    abel
  have hu_br : S.u x (mlieBracket I X Y x) = 2 * ⟪S.G x w₁, w₂⟫ := by
    have hdu := S.two_mul_extDerivU_eq_deriv hX hY x
    have huX : (fun y ↦ S.u y (X y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ (hXh y).1
    have huY : (fun y ↦ S.u y (Y y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ (hYh y).1
    rw [huX, huY, mvfderiv_const, zero_apply, zero_apply,
      hXx, hYx, IsComplexContactMetric.extDerivU_eq (S := S) x w₁ w₂, wedgeForm_def,
      hw₁.2, hw₂.2, S.inner_G_right] at hdu
    linarith
  have hv_br : S.v x (mlieBracket I X Y x) = 2 * ⟪S.H x w₁, w₂⟫ := by
    have hdv := S.two_mul_extDerivV_eq_deriv hX hY x
    have hvX : (fun y ↦ S.v y (X y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ (hXh y).2
    have hvY : (fun y ↦ S.v y (Y y)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ (hYh y).2
    rw [hvX, hvY, mvfderiv_const, zero_apply, zero_apply,
      hXx, hYx, IsComplexContactMetric.extDerivV_eq (S := S) x w₁ w₂, wedgeForm_def,
      hw₁.1, hw₂.1, S.inner_H_right] at hdv
    linarith
  have hdH_swap {a b : TangentSpace I x} (ha : S.IsHorizontal x a) (hb : S.IsHorizontal x b) :
      S.extDerivSigma x a (S.H x b) = S.extDerivSigma x (S.H x a) b := by
    have h := S.extDerivSigma_H_H x (S.H x a) b
    rw [S.H_sq_of_isHorizontal x ha, wedgeForm_def, hb.1, hb.2] at h
    have hn : S.extDerivSigma x (-a) (S.H x b) = -S.extDerivSigma x a (S.H x b) := by
      have h' : -a = (-1 : ℝ) • a := by simp
      rw [h', S.extDerivSigma_smul_left]; ring
    rw [hn, S.extDerivSigma_antisymm x b (S.H x a)] at h; linarith
  have hdG_swap {a b : TangentSpace I x} (ha : S.IsHorizontal x a) (hb : S.IsHorizontal x b) :
      S.extDerivSigma x a (S.G x b) = S.extDerivSigma x (S.G x a) b := by
    have h := S.extDerivSigma_G_G x (S.G x a) b
    rw [S.G_sq_of_isHorizontal x ha, wedgeForm_def, hb.1, hb.2] at h
    have hn : S.extDerivSigma x (-a) (S.G x b) = -S.extDerivSigma x a (S.G x b) := by
      have h' : -a = (-1 : ℝ) • a := by simp
      rw [h', S.extDerivSigma_smul_left]; ring
    rw [hn, S.extDerivSigma_antisymm x b (S.G x a)] at h; linarith
  have hd1 : S.extDerivSigma x (S.J x w₄) (S.G x w₃) = -S.extDerivSigma x (S.H x w₃) w₄ := by
    have h := S.extDerivSigma_G_G x (S.H x w₄) w₃
    rw [S.G_H_of_isHorizontal x hw₄, wedgeForm_def, hw₃.1, hw₃.2] at h
    have hn : S.extDerivSigma x (-S.J x w₄) (S.G x w₃) =
        -S.extDerivSigma x (S.J x w₄) (S.G x w₃) := by
      have h' : -S.J x w₄ = (-1 : ℝ) • S.J x w₄ := by simp
      rw [h', S.extDerivSigma_smul_left]; ring
    rw [hn, hdH_swap hw₃ hw₄] at h; linarith
  have hd2 : S.extDerivSigma x (S.J x w₄) (S.H x w₃) = S.extDerivSigma x (S.G x w₃) w₄ := by
    have h := S.extDerivSigma_H_H x (S.G x w₄) w₃
    rw [S.H_G_of_isHorizontal x hw₄, wedgeForm_def, hw₃.1, hw₃.2, hdG_swap hw₃ hw₄] at h
    linarith
  have hi1 : ⟪S.H x w₃, S.J x w₄⟫ = -⟪S.G x w₃, w₄⟫ := by rw [S.inner_J_right, S.J_H]
  have hi2 : ⟪S.G x w₃, S.J x w₄⟫ = ⟪S.H x w₃, w₄⟫ := by
    rw [S.inner_J_right, S.J_G, inner_neg_left, neg_neg]
  have hinner := congrArg (fun v ↦ ⟪v, S.J x w₄⟫) hR
  rw [inner_sub_left, S.inner_J_J, inner_neg_left, S.inner_covDerivJ_eq, hu_br, hv_br,
    hd1, hd2, hi1, hi2] at hinner
  linarith

private theorem inner_J_mul_extDerivSigma_horiz_comm
    [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪S.J x w₃, w₄⟫ * S.extDerivSigma x w₁ w₂ =
      ⟪S.J x w₁, w₂⟫ * S.extDerivSigma x w₃ w₄ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have hJ1 := S.inner_curvatureTensor_J_right x ((S.isHorizontal_J_iff x w₁).mpr hw₁)
    ((S.isHorizontal_J_iff x w₂).mpr hw₂) hw₃ hw₄
  have hJ2 := S.inner_curvatureTensor_J_right x hw₃ hw₄ hw₁ hw₂
  have hswap1 : ⟪(leviCivitaConnection I M).curvatureTensor x (S.J x w₁) (S.J x w₂) w₃, w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₃ w₄ (S.J x w₁), S.J x w₂⟫ :=
    hmc.inner_curvatureTensor_swap_pairs ht x _ _ _ _
  have hswap2 : ⟪(leviCivitaConnection I M).curvatureTensor x w₃ w₄ w₁, w₂⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ :=
    hmc.inner_curvatureTensor_swap_pairs ht x _ _ _ _
  have hGJ : ⟪S.G x (S.J x w₁), S.J x w₂⟫ = -⟪S.G x w₁, w₂⟫ := by
    rw [S.G_J_eq_H, S.inner_J_right, S.J_H]
  have hHJ : ⟪S.H x (S.J x w₁), S.J x w₂⟫ = -⟪S.H x w₁, w₂⟫ := by
    rw [S.H_J, inner_neg_left, S.inner_J_right, S.J_G, inner_neg_left, neg_neg]
  rw [hswap1, hGJ, hHJ] at hJ1
  rw [hswap2] at hJ2
  have hHG := S.inner_curvatureTensor_H_H_H_H x (S.isHorizontal_G x w₁) (S.isHorizontal_G x w₂)
    (S.isHorizontal_G x w₃) (S.isHorizontal_G x w₄)
  have hGG := S.inner_curvatureTensor_G_G_G_G x hw₁ hw₂ hw₃ hw₄
  rw [S.H_G_of_isHorizontal x hw₁, S.H_G_of_isHorizontal x hw₂,
    S.H_G_of_isHorizontal x hw₃, S.H_G_of_isHorizontal x hw₄] at hHG
  have hJG_in {a b : TangentSpace I x} (ha : S.IsHorizontal x a) :
      ⟪S.J x (S.G x a), S.G x b⟫ = -⟪S.J x a, b⟫ := by
    rw [S.J_G, inner_neg_left, S.inner_G_right, S.G_H_of_isHorizontal x ha, inner_neg_left,
      neg_neg]
  have hdσ_GG {a b : TangentSpace I x} (ha : S.IsHorizontal x a) :
      S.extDerivSigma x (S.G x a) (S.G x b) = -S.extDerivSigma x a b := by
    rw [S.extDerivSigma_G_G, wedgeForm_def, ha.1, ha.2, S.extDerivSigma_antisymm]; ring
  have hGG_in {a b : TangentSpace I x} (ha : S.IsHorizontal x a) :
      ⟪S.G x (S.G x a), S.G x b⟫ = ⟪S.G x a, b⟫ := by
    rw [S.G_sq_of_isHorizontal x ha, inner_neg_left, S.inner_G_right, neg_neg]
  have hdσ_JG {a b : TangentSpace I x} (ha : S.IsHorizontal x a) (hb : S.IsHorizontal x b) :
      S.extDerivSigma x (S.J x a) (S.G x b) = S.extDerivSigma x (S.H x a) b := by
    have h := S.extDerivSigma_G_G x (S.H x a) b
    rw [S.G_H_of_isHorizontal x ha, wedgeForm_def, hb.1, hb.2] at h
    have hn : S.extDerivSigma x (-S.J x a) (S.G x b) =
        -S.extDerivSigma x (S.J x a) (S.G x b) := by
      have h' : -S.J x a = (-1 : ℝ) • S.J x a := by simp
      rw [h', S.extDerivSigma_smul_left]; ring
    rw [hn, S.extDerivSigma_antisymm x b (S.H x a)] at h; linarith
  rw [hJG_in hw₃, hJG_in hw₁, hdσ_GG hw₁, hdσ_GG hw₃, hGG_in hw₁, hGG_in hw₃,
    hdσ_JG hw₃ hw₄, hdσ_JG hw₁ hw₂] at hHG
  linarith

/-- On any normal complex contact metric manifold of arbitrary dimension, the horizontal
restriction of `dσ` is automatically a scalar multiple of `⟪J ·, ·⟫`. -/
theorem exists_extDerivSigma_horiz_eq_mul_inner_J
    [S.IsComplexContactMetric] [S.IsKorkmazNormal] (x : M) :
    ∃ c : ℝ, ∀ a b, S.IsHorizontal x a → S.IsHorizontal x b →
      S.extDerivSigma x a b = c * ⟪S.J x a, b⟫ := by
  by_cases h : ∃ e : TangentSpace I x, S.IsHorizontal x e ∧ e ≠ 0
  · obtain ⟨e, he, hne⟩ := h
    have hee : (⟪e, e⟫ : ℝ) ≠ 0 := inner_self_eq_zero.not.mpr hne
    refine ⟨S.extDerivSigma x e (S.J x e) / ⟪e, e⟫, fun a b ha hb ↦ ?_⟩
    have hcomm := S.inner_J_mul_extDerivSigma_horiz_comm x ha hb he
      ((S.isHorizontal_J_iff x e).mpr he)
    rw [S.inner_J_J] at hcomm
    rw [div_mul_eq_mul_div, eq_div_iff hee]
    linarith
  · push Not at h
    refine ⟨0, fun a b ha hb ↦ ?_⟩
    rw [h a ha, h b hb, S.extDerivSigma_self, zero_mul]

/-- On any normal complex contact metric manifold of arbitrary dimension, horizontal curvature is
`G`-invariant: `⟪R(G w₁, G w₂) G w₃, G w₄⟫ = ⟪R(w₁, w₂) w₃, w₄⟫`. -/
theorem inner_curvatureTensor_G_G_G_G_eq
    [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.G x w₁) (S.G x w₂) (S.G x w₃), S.G x w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ := by
  obtain ⟨c, hc⟩ := S.exists_extDerivSigma_horiz_eq_mul_inner_J x
  exact S.inner_curvatureTensor_G_G_G_G_of_extDerivSigma_eq_mul_inner_J x hc hw₁ hw₂ hw₃ hw₄

/-- On any normal complex contact metric manifold of arbitrary dimension, horizontal curvature is
`H`-invariant: `⟪R(H w₁, H w₂) H w₃, H w₄⟫ = ⟪R(w₁, w₂) w₃, w₄⟫`. -/
theorem inner_curvatureTensor_H_H_H_H_eq
    [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {w₁ w₂ w₃ w₄ : TangentSpace I x}
    (hw₁ : S.IsHorizontal x w₁) (hw₂ : S.IsHorizontal x w₂)
    (hw₃ : S.IsHorizontal x w₃) (hw₄ : S.IsHorizontal x w₄) :
    ⟪(leviCivitaConnection I M).curvatureTensor x (S.H x w₁) (S.H x w₂) (S.H x w₃), S.H x w₄⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x w₁ w₂ w₃, w₄⟫ := by
  obtain ⟨c, hc⟩ := S.exists_extDerivSigma_horiz_eq_mul_inner_J x
  exact S.inner_curvatureTensor_H_H_H_H_of_extDerivSigma_eq_mul_inner_J x hc hw₁ hw₂ hw₃ hw₄

end Curvature

end ComplexAlmostContactMetricStructure

end TauCeti.Manifold
