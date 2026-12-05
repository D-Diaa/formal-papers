module

public import PaperLib.Geometry.Contact.ComplexAlmostContact
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Normal Complex Contact Metric Manifolds

Covariant-derivative theory of normal complex contact metric manifolds: Korkmaz's characterization
via `∇G` and `∇H`, the induced formulas for `∇U`, `∇V`, `∇J`, and `dσ`, and Foreman's formula on
horizontal vectors.

## Main declarations
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.HasKorkmazCovDerivG`,
  `HasKorkmazCovDerivH`, `IsNormalComplexContactMetric`:
  Korkmaz covariant-derivative predicates and normal complex contact metric class.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.isKorkmazNormal_iff_covDeriv`:
  Korkmaz's characterization of normality via `∇G` and `∇H`.
- `TauCeti.Manifold.ComplexAlmostContactMetricStructure.inner_covDerivJ_eq`,
  `extDerivSigma_U_left`, `extDerivSigma_V_left`, `extDerivSigma_G_G`, `extDerivSigma_H_H`,
  `extDerivSigma_horiz_eq_foreman`:
  covariant derivative of `J`, exterior derivative `dσ` identities, and Foreman's formula.
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.Manifold

namespace ComplexAlmostContactMetricStructure

/-! ### Korkmaz Covariant-Derivative Predicates and Normal Complex Contact Metric Class -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

/-- Korkmaz's covariant-derivative formula for `G` on a normal complex contact metric manifold:
`⟪(∇_w G) y, z⟫ = σ(w) ⟪H y, z⟫ + v(w) dσ(G z, G y) - 2 v(w) ⟪H (G y), z⟫
  - u(y) ⟪w, z⟫ - v(y) ⟪J w, z⟫ + u(z) ⟪w, y⟫ + v(z) ⟪J w, y⟫`. -/
@[expose] def HasKorkmazCovDerivG : Prop :=
  ∀ (x : M) (w y z : TangentSpace I x),
    ⟪S.covDerivG x w y, z⟫ =
      S.sigma x w * ⟪S.H x y, z⟫ + S.v x w * S.extDerivSigma x (S.G x z) (S.G x y) -
        2 * S.v x w * ⟪S.H x (S.G x y), z⟫ - S.u x y * ⟪w, z⟫ -
        S.v x y * ⟪S.J x w, z⟫ + S.u x z * ⟪w, y⟫ + S.v x z * ⟪S.J x w, y⟫

theorem hasKorkmazCovDerivG_def :
    S.HasKorkmazCovDerivG ↔
      ∀ (x : M) (w y z : TangentSpace I x),
        ⟪S.covDerivG x w y, z⟫ =
          S.sigma x w * ⟪S.H x y, z⟫ + S.v x w * S.extDerivSigma x (S.G x z) (S.G x y) -
            2 * S.v x w * ⟪S.H x (S.G x y), z⟫ - S.u x y * ⟪w, z⟫ -
            S.v x y * ⟪S.J x w, z⟫ + S.u x z * ⟪w, y⟫ + S.v x z * ⟪S.J x w, y⟫ := Iff.rfl

/-- Korkmaz's covariant-derivative formula for `H` on a normal complex contact metric manifold
(with `+2 u(w) ⟪H (G y), z⟫`):
`⟪(∇_w H) y, z⟫ = -σ(w) ⟪G y, z⟫ - u(w) dσ(H z, H y) + 2 u(w) ⟪H (G y), z⟫
  + u(y) ⟪J w, z⟫ - v(y) ⟪w, z⟫ - u(z) ⟪J w, y⟫ + v(z) ⟪w, y⟫`. -/
@[expose] def HasKorkmazCovDerivH : Prop :=
  ∀ (x : M) (w y z : TangentSpace I x),
    ⟪S.covDerivH x w y, z⟫ =
      -S.sigma x w * ⟪S.G x y, z⟫ - S.u x w * S.extDerivSigma x (S.H x z) (S.H x y) +
        2 * S.u x w * ⟪S.H x (S.G x y), z⟫ + S.u x y * ⟪S.J x w, z⟫ -
        S.v x y * ⟪w, z⟫ - S.u x z * ⟪S.J x w, y⟫ + S.v x z * ⟪w, y⟫

theorem hasKorkmazCovDerivH_def :
    S.HasKorkmazCovDerivH ↔
      ∀ (x : M) (w y z : TangentSpace I x),
        ⟪S.covDerivH x w y, z⟫ =
          -S.sigma x w * ⟪S.G x y, z⟫ - S.u x w * S.extDerivSigma x (S.H x z) (S.H x y) +
            2 * S.u x w * ⟪S.H x (S.G x y), z⟫ + S.u x y * ⟪S.J x w, z⟫ -
            S.v x y * ⟪w, z⟫ - S.u x z * ⟪S.J x w, y⟫ + S.v x z * ⟪w, y⟫ := Iff.rfl

/-- A *normal complex contact metric structure* is a complex contact metric structure that is
normal in the sense of Korkmaz. -/
class IsNormalComplexContactMetric : Prop extends IsComplexContactMetric S, IsKorkmazNormal S

theorem isNormalComplexContactMetric_iff :
    S.IsNormalComplexContactMetric ↔ S.IsComplexContactMetric ∧ S.IsKorkmazNormal :=
  ⟨fun h ↦ ⟨h.toIsComplexContactMetric, h.toIsKorkmazNormal⟩, fun ⟨h₁, h₂⟩ ↦
    { toIsComplexContactMetric := h₁, toIsKorkmazNormal := h₂ }⟩

end Predicates

/-! ### Conjugate Structure and Backward Direction of Korkmaz Normality -/

section DualPointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

/-- Conjugate complex almost contact metric structure `(-J, H, V)`, exchanging `(G, U, u, S)`
with `(H, V, v, T)` and negating `σ`. -/
private def dual : ComplexAlmostContactMetricStructure I M where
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

private theorem dual_J (x : M) (w : TangentSpace I x) : S.dual.J x w = -S.J x w := rfl

private theorem dual_G (x : M) (w : TangentSpace I x) : S.dual.G x w = S.H x w := rfl

private theorem dual_U (x : M) : S.dual.U x = S.V x := rfl

private theorem dual_V (x : M) : S.dual.V x = S.U x := by
  rw [V_def, dual_J, dual_U, neg_neg, S.J_V]

private theorem dual_H (x : M) (w : TangentSpace I x) : S.dual.H x w = S.G x w := by
  rw [H_def, LinearMap.comp_apply, dual_G, dual_J, map_neg, S.H_J, neg_neg]

private theorem dual_u (x : M) (w : TangentSpace I x) : S.dual.u x w = S.v x w := rfl

private theorem dual_v (x : M) (w : TangentSpace I x) : S.dual.v x w = S.u x w := by
  rw [v_def, dual_V, S.u_def]

private theorem dual_isHorizontal {x : M} {w : TangentSpace I x} :
    S.dual.IsHorizontal x w ↔ S.IsHorizontal x w := by
  rw [isHorizontal_iff, isHorizontal_iff, dual_u, dual_v, and_comm]

end DualPointwise

section DualAndBackward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

omit [T2Space M] in
private theorem dual_covDerivU (x : M) (w : TangentSpace I x) :
    S.dual.covDerivU x w = S.covDerivV x w := rfl

omit [T2Space M] in
private theorem dual_covDerivV (x : M) (w : TangentSpace I x) :
    S.dual.covDerivV x w = S.covDerivU x w := by
  have hfn : S.dual.V = S.U := funext S.dual_V
  rw [covDerivV_def, S.covDerivU_def, hfn]

private theorem dual_sigma (x : M) (w : TangentSpace I x) :
    S.dual.sigma x w = -S.sigma x w := by
  rw [sigma_def, dual_covDerivU, dual_V, S.inner_U_right, S.u_covDerivV]

private theorem dual_extDerivSigma (x : M) (w₁ w₂ : TangentSpace I x) :
    S.dual.extDerivSigma x w₁ w₂ = -S.extDerivSigma x w₁ w₂ := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
  have h1 := S.dual.two_mul_extDerivSigma_eq_deriv hX hY x
  have h2 := S.two_mul_extDerivSigma_eq_deriv hX hY x
  have hfn (Z : Π y : M, TangentSpace I y) :
      (fun z ↦ S.dual.sigma z (Z z)) = -(fun z ↦ S.sigma z (Z z)) :=
    funext fun z ↦ S.dual_sigma z (Z z)
  rw [hfn Y, hfn X, mvfderiv_neg, mvfderiv_neg, neg_apply, neg_apply, S.dual_sigma] at h1
  linarith

private theorem dual_covDerivG (x : M) (w y : TangentSpace I x) :
    S.dual.covDerivG x w y = S.covDerivH x w y := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  rw [S.dual.covDerivG_apply hY x w, S.covDerivH_apply hY x w]; rfl

private theorem dual_covDerivH (x : M) (w y : TangentSpace I x) :
    S.dual.covDerivH x w y = S.covDerivG x w y := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  have hfn : (fun z ↦ S.dual.H z (Y z)) = fun z ↦ S.G z (Y z) := funext fun z ↦ S.dual_H z (Y z)
  rw [S.dual.covDerivH_apply hY x w, S.covDerivG_apply hY x w, hfn, S.dual_H]

private theorem dual_covDerivJ (x : M) (w y : TangentSpace I x) :
    S.dual.covDerivJ x w y = -S.covDerivJ x w y := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  have hJY := S.contMDiff_J_apply hY
  have hfn : (fun z ↦ S.dual.J z (Y z)) = -fun z ↦ S.J z (Y z) := rfl
  rw [S.dual.covDerivJ_apply hY x w, S.covDerivJ_apply hY x w, hfn,
    (leviCivitaConnection I M).isCovariantDerivativeOn.neg
      (hJY.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    neg_apply, S.dual_J]
  abel

private theorem dual_ishiharaKonishiS (x : M) (w₁ w₂ : TangentSpace I x) :
    S.dual.ishiharaKonishiS x w₁ w₂ = S.ishiharaKonishiT x w₁ w₂ := by
  rw [ishiharaKonishiS_def, S.ishiharaKonishiT_def, nijenhuisG_def, S.nijenhuisH_def]
  simp only [dual_G, dual_H, dual_U, dual_V, dual_v, dual_sigma, dual_covDerivG,
    S.G_H_eq_neg_H_G]
  module

private theorem dual_ishiharaKonishiT (x : M) (w₁ w₂ : TangentSpace I x) :
    S.dual.ishiharaKonishiT x w₁ w₂ = S.ishiharaKonishiS x w₁ w₂ := by
  rw [ishiharaKonishiT_def, S.ishiharaKonishiS_def, nijenhuisH_def, S.nijenhuisG_def]
  simp only [dual_G, dual_H, dual_U, dual_V, dual_u, dual_sigma, dual_covDerivH,
    S.G_H_eq_neg_H_G]
  module

private theorem dual_hasKorkmazCovDerivG :
    S.dual.HasKorkmazCovDerivG ↔ S.HasKorkmazCovDerivH := by
  refine forall_congr' fun x ↦ forall_congr' fun w ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_
  simp only [dual_covDerivG, dual_sigma, dual_H, dual_v, dual_extDerivSigma, dual_G, dual_u,
    dual_J, S.G_H_eq_neg_H_G, inner_neg_left]
  constructor <;> intro h <;> linarith

private theorem dual_isComplexContactMetric [S.IsComplexContactMetric] :
    S.dual.IsComplexContactMetric where
  extDerivU_eq x w₁ w₂ := by
    change S.extDerivV x w₁ w₂ = _
    rw [IsComplexContactMetric.extDerivV_eq (S := S), dual_G, wedgeForm_def, wedgeForm_def]
    simp only [dual_sigma, dual_v]; ring
  extDerivV_eq x w₁ w₂ := by
    have h : S.dual.extDerivV x w₁ w₂ = S.extDerivU x w₁ w₂ := by
      simp only [extDerivV_def, covDerivVForm_def, dual_covDerivV, S.extDerivU_def,
        S.covDerivUForm_def]
    rw [h, IsComplexContactMetric.extDerivU_eq (S := S), dual_H, wedgeForm_def, wedgeForm_def]
    simp only [dual_sigma, dual_u]; ring

private theorem dual_isKorkmazNormal [S.IsKorkmazNormal] : S.dual.IsKorkmazNormal where
  ishiharaKonishiS_horiz x w₁ w₂ hw₁ hw₂ := by
    rw [dual_ishiharaKonishiS]
    exact IsKorkmazNormal.ishiharaKonishiT_horiz x w₁ w₂
      (S.dual_isHorizontal.mp hw₁) (S.dual_isHorizontal.mp hw₂)
  ishiharaKonishiT_horiz x w₁ w₂ hw₁ hw₂ := by
    rw [dual_ishiharaKonishiT]
    exact IsKorkmazNormal.ishiharaKonishiS_horiz x w₁ w₂
      (S.dual_isHorizontal.mp hw₁) (S.dual_isHorizontal.mp hw₂)
  ishiharaKonishiS_U x w := by
    rw [dual_ishiharaKonishiS, dual_U]; exact IsKorkmazNormal.ishiharaKonishiT_V x w
  ishiharaKonishiT_V x w := by
    rw [dual_ishiharaKonishiT, dual_V]; exact IsKorkmazNormal.ishiharaKonishiS_U x w

private theorem extDerivSigma_zero_right (x : M) (w : TangentSpace I x) :
    S.extDerivSigma x w 0 = 0 := by
  simpa using S.extDerivSigma_smul_right x w 0 0

private theorem extDerivSigma_zero_left (x : M) (w : TangentSpace I x) :
    S.extDerivSigma x 0 w = 0 := by
  rw [S.extDerivSigma_antisymm, S.extDerivSigma_zero_right, neg_zero]

/-- Korkmaz's covariant-derivative formula for `G` implies `∇_w U = -G w + σ(w) V`. -/
theorem covDerivU_of_hasKorkmazCovDerivG {S : ComplexAlmostContactMetricStructure I M}
    (hG : S.HasKorkmazCovDerivG) (x : M) (w : TangentSpace I x) :
    S.covDerivU x w = -S.G x w + S.sigma x w • S.V x := by
  have hGU : S.G x (S.covDerivU x w) = S.horizProj x w := by
    apply ext_inner_right ℝ; intro z
    have hz := hG x w (S.U x) z
    rw [S.covDerivG_U, inner_neg_left, S.H_U, inner_zero_left, mul_zero,
      S.G_U, S.extDerivSigma_zero_right, mul_zero, map_zero, inner_zero_left, mul_zero,
      S.u_U, one_mul, S.v_U, zero_mul, S.inner_U_right, S.inner_U_right, S.u_J] at hz
    rw [S.inner_horizProj_left]; linarith
  have hG2 := congrArg (S.G x) hGU
  rw [S.G_apply_G, S.u_covDerivU, zero_smul, add_zero, S.v_covDerivU, S.G_horizProj] at hG2
  linear_combination (norm := module) -hG2

/-- Korkmaz's covariant-derivative formula for `H` implies `∇_w V = -H w - σ(w) U`. -/
theorem covDerivV_of_hasKorkmazCovDerivH {S : ComplexAlmostContactMetricStructure I M}
    (hH : S.HasKorkmazCovDerivH) (x : M) (w : TangentSpace I x) :
    S.covDerivV x w = -S.H x w - S.sigma x w • S.U x := by
  have h := covDerivU_of_hasKorkmazCovDerivG (S.dual_hasKorkmazCovDerivG.mpr hH) x w
  rw [dual_covDerivU, dual_G, dual_sigma, dual_V, neg_smul, ← sub_eq_add_neg] at h
  exact h

private theorem extDerivU_of_hasKorkmazCovDerivG {S : ComplexAlmostContactMetricStructure I M}
    (hG : S.HasKorkmazCovDerivG) (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivU x w₁ w₂ = ⟪w₁, S.G x w₂⟫ + wedgeForm (S.sigma x) (S.v x) w₁ w₂ := by
  rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def,
    covDerivU_of_hasKorkmazCovDerivG hG, covDerivU_of_hasKorkmazCovDerivG hG,
    inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
    inner_smul_right, inner_smul_right, S.inner_V_right, S.inner_V_right, wedgeForm_def]
  linarith [S.inner_G_left x w₁ w₂, real_inner_comm w₂ (S.G x w₁)]

/-- Korkmaz's covariant-derivative formulas for `G` and `H` imply the complex contact metric
condition. -/
theorem hasKorkmazCovDeriv_to_isComplexContactMetric {S : ComplexAlmostContactMetricStructure I M}
    (hG : S.HasKorkmazCovDerivG) (hH : S.HasKorkmazCovDerivH) :
    S.IsComplexContactMetric where
  extDerivU_eq := extDerivU_of_hasKorkmazCovDerivG hG
  extDerivV_eq x w₁ w₂ := by
    have h := extDerivU_of_hasKorkmazCovDerivG (S.dual_hasKorkmazCovDerivG.mpr hH) x w₁ w₂
    change S.extDerivV x w₁ w₂ = _ at h
    rw [h, dual_G, wedgeForm_def, wedgeForm_def]
    simp only [dual_sigma, dual_v]; ring

private theorem ishiharaKonishiS_of_hasKorkmazCovDerivG
    {S : ComplexAlmostContactMetricStructure I M} (hG : S.HasKorkmazCovDerivG) (x : M) :
    (∀ w₁ w₂, S.IsHorizontal x w₁ → S.IsHorizontal x w₂ → S.ishiharaKonishiS x w₁ w₂ = 0) ∧
    (∀ w, S.ishiharaKonishiS x w (S.U x) = 0) := by
  refine ⟨fun w₁ w₂ hw₁ hw₂ ↦ ?_, fun w ↦ ?_⟩
  · apply ext_inner_right ℝ; intro z
    rw [S.ishiharaKonishiS_def, S.nijenhuisG_def, inner_zero_left]
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      S.inner_U_left, S.inner_V_left, S.inner_G_left]
    rw [hG x (S.G x w₁) w₂ z, hG x (S.G x w₂) w₁ z,
      hG x w₁ w₂ (S.G x z), hG x w₂ w₁ (S.G x z)]
    simp only [hw₁.1, hw₁.2, hw₂.1, hw₂.2, S.v_G, S.u_G, S.J_G, inner_neg_left,
      zero_mul, mul_zero, add_zero, sub_zero]
    rw [S.inner_G_right x (S.H x w₁) z, S.inner_G_right x (S.H x w₂) z,
      S.inner_G_left x w₁ w₂, real_inner_comm (S.G x w₂) w₁,
      S.inner_H_left x w₁ w₂, real_inner_comm (S.H x w₂) w₁]; ring
  · apply ext_inner_right ℝ; intro z
    rw [S.ishiharaKonishiS_def, S.nijenhuisG_def, inner_zero_left]
    simp only [S.G_U, S.H_U, S.v_U, S.sigma_zero, map_zero, LinearMap.zero_apply, zero_smul,
      smul_zero, sub_zero, add_zero, inner_zero_right, mul_zero, inner_add_left, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, S.inner_G_left]
    rw [hG x (S.G x w) (S.U x) z, hG x w (S.U x) (S.G x z), hG x (S.U x) w (S.G x z)]
    simp only [S.G_U, S.H_U, S.u_U, S.v_U, S.u_G, S.v_G, S.J_U, S.J_G, S.u_H,
      S.extDerivSigma_zero_right, map_zero, map_neg, inner_zero_left, inner_neg_left,
      S.inner_U_left, S.inner_U_right, S.inner_V_left, mul_zero, zero_mul, one_mul, add_zero,
      sub_zero]
    rw [S.inner_G_right x (S.H x w) z, S.inner_G_right x w z]; ring

/-- Korkmaz's covariant-derivative formulas for `G` and `H` imply Korkmaz normality. -/
theorem hasKorkmazCovDeriv_to_isKorkmazNormal {S : ComplexAlmostContactMetricStructure I M}
    (hG : S.HasKorkmazCovDerivG) (hH : S.HasKorkmazCovDerivH) :
    S.IsKorkmazNormal where
  ishiharaKonishiS_horiz x := (ishiharaKonishiS_of_hasKorkmazCovDerivG hG x).1
  ishiharaKonishiS_U x := (ishiharaKonishiS_of_hasKorkmazCovDerivG hG x).2
  ishiharaKonishiT_horiz x w₁ w₂ hw₁ hw₂ := by
    rw [← S.dual_ishiharaKonishiS]
    exact (ishiharaKonishiS_of_hasKorkmazCovDerivG (S.dual_hasKorkmazCovDerivG.mpr hH) x).1
      w₁ w₂ (S.dual_isHorizontal.mpr hw₁) (S.dual_isHorizontal.mpr hw₂)
  ishiharaKonishiT_V x w := by
    rw [← S.dual_ishiharaKonishiS, ← S.dual_U]
    exact (ishiharaKonishiS_of_hasKorkmazCovDerivG (S.dual_hasKorkmazCovDerivG.mpr hH) x).2 w

end DualAndBackward

/-! ### Covariant Derivatives on Complex Contact Metric Manifolds and Forward Direction -/

section Forward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (S : ComplexAlmostContactMetricStructure I M)

/-- On any complex contact metric manifold, `∇_U U = σ(U) V`. -/
theorem covDerivU_U [S.IsComplexContactMetric] (x : M) :
    S.covDerivU x (S.U x) = S.sigma x (S.U x) • S.V x := by
  apply ext_inner_right ℝ; intro y
  have hdu := IsComplexContactMetric.extDerivU_eq (S := S) x (S.U x) y
  rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def, S.inner_U_left, S.u_covDerivU,
    S.inner_G_right, S.G_U, inner_zero_left, neg_zero, zero_add, wedgeForm_def, S.v_U] at hdu
  rw [inner_smul_left, RCLike.conj_to_real, S.inner_V_left]
  linarith [real_inner_comm y (S.covDerivU x (S.U x))]

omit [T2Space M] in
/-- On any complex contact metric manifold, `∇_V U = σ(V) V`. -/
theorem covDerivU_V [S.IsComplexContactMetric] (x : M) :
    S.covDerivU x (S.V x) = S.sigma x (S.V x) • S.V x := by
  apply ext_inner_right ℝ; intro y
  have hdu := IsComplexContactMetric.extDerivU_eq (S := S) x (S.V x) y
  rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def, S.inner_V_left, S.v_covDerivU,
    S.inner_G_right, S.G_V, inner_zero_left, neg_zero, zero_add, wedgeForm_def, S.v_V] at hdu
  rw [inner_smul_left, RCLike.conj_to_real, S.inner_V_left]
  linarith [real_inner_comm y (S.covDerivU x (S.V x))]

/-- On any complex contact metric manifold, `∇_U V = -σ(U) U`. -/
theorem covDerivV_U [S.IsComplexContactMetric] (x : M) :
    S.covDerivV x (S.U x) = -S.sigma x (S.U x) • S.U x := by
  let _ := S.dual_isComplexContactMetric
  simpa [dual_covDerivU, dual_V, dual_sigma, neg_smul] using S.dual.covDerivU_V x

/-- On any complex contact metric manifold, `∇_V V = -σ(V) U`. -/
theorem covDerivV_V [S.IsComplexContactMetric] (x : M) :
    S.covDerivV x (S.V x) = -S.sigma x (S.V x) • S.U x := by
  let _ := S.dual_isComplexContactMetric
  simpa [dual_covDerivU, dual_U, dual_V, dual_sigma, neg_smul] using S.dual.covDerivU_U x

omit [T2Space M] in
private theorem leviCivita_torsion_free {X Y : Π y : M, TangentSpace I y} {y : M}
    (hX : MDiffAt (T% X) y) (hY : MDiffAt (T% Y) y) :
    leviCivitaConnection I M Y y (X y) - leviCivitaConnection I M X y (Y y) =
      mlieBracket I X Y y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hX hY

private theorem cyclic_deriv_two_mul_extDeriv {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (let α : ∀ y, TangentSpace I y → TangentSpace I y → ℝ := fun y u v ↦
        ⟪v, leviCivitaConnection I M W y u⟫ - ⟪u, leviCivitaConnection I M W y v⟫;
      mvfderiv I (fun y ↦ α y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ α y (Z y) (X y)) x (Y x) +
        mvfderiv I (fun y ↦ α y (X y) (Y y)) x (Z x) -
        α x (mlieBracket I X Y x) (Z x) -
        α x (mlieBracket I Y Z x) (X x) -
        α x (mlieBracket I Z X x) (Y x)) = 0 := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion
  have hXd : ∀ y, MDiffAt (T% X) y := fun y ↦ hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : ∀ y, MDiffAt (T% Y) y := fun y ↦ hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : ∀ y, MDiffAt (T% Z) y := fun y ↦ hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hd (A B C : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ ⟪C y, cov W y (B y)⟫ - ⟪B y, cov W y (C y)⟫) x (A x) =
        (⟪cov C x (A x), cov W x (B x)⟫ + ⟪C x, cov (fun y ↦ cov W y (B y)) x (A x)⟫) -
          (⟪cov B x (A x), cov W x (C x)⟫ + ⟪B x, cov (fun y ↦ cov W y (C y)) x (A x)⟫) := by
    have hBW := cov.contMDiff_apply hB hW
    have hCW := cov.contMDiff_apply hC hW
    have hCd : MDiffAt (T% C) x := hC.contMDiffAt.mdifferentiableAt (by simp)
    have hBd : MDiffAt (T% B) x := hB.contMDiffAt.mdifferentiableAt (by simp)
    have hBWd : MDiffAt (T% fun y ↦ cov W y (B y)) x := hBW.contMDiffAt.mdifferentiableAt (by simp)
    have hCWd : MDiffAt (T% fun y ↦ cov W y (C y)) x := hCW.contMDiffAt.mdifferentiableAt (by simp)
    have hf1 : MDiffAt (fun y ↦ ⟪C y, cov W y (B y)⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        hCd hBWd
    have hf2 : MDiffAt (fun y ↦ ⟪B y, cov W y (C y)⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        hBd hCWd
    change mvfderiv I ((fun y ↦ ⟪C y, cov W y (B y)⟫) - fun y ↦ ⟪B y, cov W y (C y)⟫) x (A x) = _
    rw [mvfderiv_sub hf1 hf2, sub_apply,
      hmc.mvfderiv_inner_eq A hCd hBWd, hmc.mvfderiv_inner_eq A hBd hCWd]
  dsimp only
  change mvfderiv I (fun y ↦ ⟪Z y, cov W y (Y y)⟫ - ⟪Y y, cov W y (Z y)⟫) x (X x) +
      mvfderiv I (fun y ↦ ⟪X y, cov W y (Z y)⟫ - ⟪Z y, cov W y (X y)⟫) x (Y x) +
      mvfderiv I (fun y ↦ ⟪Y y, cov W y (X y)⟫ - ⟪X y, cov W y (Y y)⟫) x (Z x) -
      (⟪Z x, cov W x (mlieBracket I X Y x)⟫ - ⟪mlieBracket I X Y x, cov W x (Z x)⟫) -
      (⟪X x, cov W x (mlieBracket I Y Z x)⟫ - ⟪mlieBracket I Y Z x, cov W x (X x)⟫) -
      (⟪Y x, cov W x (mlieBracket I Z X x)⟫ - ⟪mlieBracket I Z X x, cov W x (Y x)⟫) = 0
  rw [hd X Y Z hX hY hZ, hd Y Z X hY hZ hX, hd Z X Y hZ hX hY,
    ← leviCivita_torsion_free (hXd x) (hYd x),
    ← leviCivita_torsion_free (hYd x) (hZd x),
    ← leviCivita_torsion_free (hZd x) (hXd x)]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  have hR1 : ⟪cov (fun y ↦ cov W y (Z y)) x (Y x) - cov (fun y ↦ cov W y (Y y)) x (Z x) -
      cov W x (cov Z x (Y x) - cov Y x (Z x)), X x⟫ =
      ⟪cov.curvatureTensor x (Y x) (Z x) (W x), X x⟫ := by
    rw [leviCivita_torsion_free (hYd x) (hZd x), ← cov.curvatureOperator_apply,
      ← cov.curvatureTensor_apply x hY hZ hW]
  have hR2 : ⟪cov (fun y ↦ cov W y (X y)) x (Z x) - cov (fun y ↦ cov W y (Z y)) x (X x) -
      cov W x (cov X x (Z x) - cov Z x (X x)), Y x⟫ =
      ⟪cov.curvatureTensor x (Z x) (X x) (W x), Y x⟫ := by
    rw [leviCivita_torsion_free (hZd x) (hXd x), ← cov.curvatureOperator_apply,
      ← cov.curvatureTensor_apply x hZ hX hW]
  have hR3 : ⟪cov (fun y ↦ cov W y (Y y)) x (X x) - cov (fun y ↦ cov W y (X y)) x (Y x) -
      cov W x (cov Y x (X x) - cov X x (Y x)), Z x⟫ =
      ⟪cov.curvatureTensor x (X x) (Y x) (W x), Z x⟫ := by
    rw [leviCivita_torsion_free (hXd x) (hYd x), ← cov.curvatureOperator_apply,
      ← cov.curvatureTensor_apply x hX hY hW]
  have hbi : ⟪cov.curvatureTensor x (Y x) (Z x) (W x), X x⟫ +
      ⟪cov.curvatureTensor x (Z x) (X x) (W x), Y x⟫ +
      ⟪cov.curvatureTensor x (X x) (Y x) (W x), Z x⟫ = 0 := by
    rw [hmc.inner_curvatureTensor_eq_neg x (Y x) (Z x) (W x) (X x),
      hmc.inner_curvatureTensor_eq_neg x (Z x) (X x) (W x) (Y x),
      hmc.inner_curvatureTensor_eq_neg x (X x) (Y x) (W x) (Z x)]
    have hcyc :=
      congrArg (inner ℝ (W x)) (cov.curvatureTensor_cyclic_eq_zero ht x (X x) (Y x) (Z x))
    rw [inner_add_right, inner_add_right, inner_zero_right] at hcyc
    linarith
  simp only [map_sub, inner_sub_left] at hR1 hR2 hR3
  linarith [real_inner_comm (X x) (cov (fun y ↦ cov W y (Z y)) x (Y x)),
    real_inner_comm (X x) (cov (fun y ↦ cov W y (Y y)) x (Z x)),
    real_inner_comm (X x) (cov W x (cov Z x (Y x))),
    real_inner_comm (X x) (cov W x (cov Y x (Z x))),
    real_inner_comm (Y x) (cov (fun y ↦ cov W y (X y)) x (Z x)),
    real_inner_comm (Y x) (cov (fun y ↦ cov W y (Z y)) x (X x)),
    real_inner_comm (Y x) (cov W x (cov X x (Z x))),
    real_inner_comm (Y x) (cov W x (cov Z x (X x))),
    real_inner_comm (Z x) (cov (fun y ↦ cov W y (Y y)) x (X x)),
    real_inner_comm (Z x) (cov (fun y ↦ cov W y (X y)) x (Y x)),
    real_inner_comm (Z x) (cov W x (cov Y x (X x))),
    real_inner_comm (Z x) (cov W x (cov X x (Y x))),
    real_inner_comm (cov Z x (X x)) (cov W x (Y x)),
    real_inner_comm (cov Y x (X x)) (cov W x (Z x)),
    real_inner_comm (cov X x (Y x)) (cov W x (Z x)),
    real_inner_comm (cov Z x (Y x)) (cov W x (X x)),
    real_inner_comm (cov Y x (Z x)) (cov W x (X x)),
    real_inner_comm (cov X x (Z x)) (cov W x (Y x))]

omit [T2Space M] in
private theorem cyclic_deriv_inner_endo (A : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hA : ∀ ⦃X : Π z : M, TangentSpace I z⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun z ↦ A z (X z)))
    (hskew : ∀ z u v, ⟪A z u, v⟫ = -⟪u, A z v⟫)
    {covA_fn : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (covA : ∀ {Y : Π z : M, TangentSpace I z}, CMDiff ∞ (T% Y) →
      ∀ (x : M) (w : TangentSpace I x),
        (leviCivitaConnection I M (fun z ↦ A z (Y z)) x w -
          A x (leviCivitaConnection I M Y x w)) = covA_fn x w (Y x))
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mvfderiv I (fun y ↦ ⟪Y y, A y (Z y)⟫) x (X x) +
      mvfderiv I (fun y ↦ ⟪Z y, A y (X y)⟫) x (Y x) +
      mvfderiv I (fun y ↦ ⟪X y, A y (Y y)⟫) x (Z x) -
      ⟪mlieBracket I X Y x, A x (Z x)⟫ -
      ⟪mlieBracket I Y Z x, A x (X x)⟫ -
      ⟪mlieBracket I Z X x, A x (Y x)⟫ =
      -(⟪covA_fn x (X x) (Y x), Z x⟫ + ⟪covA_fn x (Y x) (Z x), X x⟫ +
        ⟪covA_fn x (Z x) (X x), Y x⟫) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hXd : MDiffAt (T% X) x := hX.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.contMDiffAt.mdifferentiableAt (by simp)
  have hd (U V W : Π y : M, TangentSpace I y) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
      mvfderiv I (fun y ↦ ⟪V y, A y (W y)⟫) x (U x) =
        ⟪cov V x (U x), A x (W x)⟫ + ⟪V x, covA_fn x (U x) (W x) + A x (cov W x (U x))⟫ := by
    have hAW := hA hW
    have hm := hmc.mvfderiv_inner_eq U (hV.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
      (hAW.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    dsimp only at hm
    have hc := covA hW x (U x)
    have hc' : cov (fun z ↦ A z (W z)) x (U x) = covA_fn x (U x) (W x) + A x (cov W x (U x)) := by
      rw [← hc]; abel
    rw [hm, hc']
  rw [hd X Y Z hY hZ, hd Y Z X hZ hX, hd Z X Y hX hY,
    ← leviCivita_torsion_free hXd hYd,
    ← leviCivita_torsion_free hYd hZd,
    ← leviCivita_torsion_free hZd hXd]
  simp only [inner_add_right, inner_sub_left]
  have hs1 (u v : TangentSpace I x) : ⟪u, A x v⟫ = -⟪A x u, v⟫ := by rw [hskew, neg_neg]
  have hcs1 : ⟪Y x, covA_fn x (X x) (Z x)⟫ = -⟪covA_fn x (X x) (Y x), Z x⟫ := by
    have h1 := covA hZ x (X x); have h2 := covA hY x (X x)
    have hAW := hA hZ; have hAY := hA hY
    have hm1 := hmc.mvfderiv_inner_eq X hYd
      (hAW.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    have hm2 := hmc.mvfderiv_inner_eq X
      (hAY.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)) hZd
    dsimp only at hm1 hm2
    have hfun : (fun y ↦ ⟪A y (Y y), Z y⟫) = -(fun y ↦ ⟪Y y, A y (Z y)⟫) :=
      funext fun y ↦ hskew y (Y y) (Z y)
    rw [hfun, mvfderiv_neg, neg_apply, hm1] at hm2
    rw [← h1, ← h2, inner_sub_right, inner_sub_left]
    linarith [hm2, hskew x (cov Y x (X x)) (Z x), hskew x (Y x) (cov Z x (X x))]
  have hcs2 : ⟪Z x, covA_fn x (Y x) (X x)⟫ = -⟪covA_fn x (Y x) (Z x), X x⟫ := by
    have h1 := covA hX x (Y x); have h2 := covA hZ x (Y x)
    have hAX := hA hX; have hAZ := hA hZ
    have hm1 := hmc.mvfderiv_inner_eq Y hZd
      (hAX.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    have hm2 := hmc.mvfderiv_inner_eq Y
      (hAZ.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)) hXd
    dsimp only at hm1 hm2
    have hfun : (fun y ↦ ⟪A y (Z y), X y⟫) = -(fun y ↦ ⟪Z y, A y (X y)⟫) :=
      funext fun y ↦ hskew y (Z y) (X y)
    rw [hfun, mvfderiv_neg, neg_apply, hm1] at hm2
    rw [← h1, ← h2, inner_sub_right, inner_sub_left]
    linarith [hm2, hskew x (cov Z x (Y x)) (X x), hskew x (Z x) (cov X x (Y x))]
  have hcs3 : ⟪X x, covA_fn x (Z x) (Y x)⟫ = -⟪covA_fn x (Z x) (X x), Y x⟫ := by
    have h1 := covA hY x (Z x); have h2 := covA hX x (Z x)
    have hAY := hA hY; have hAX := hA hX
    have hm1 := hmc.mvfderiv_inner_eq Z hXd
      (hAY.contMDiffAt (x := x) |>.mdifferentiableAt (by simp))
    have hm2 := hmc.mvfderiv_inner_eq Z
      (hAX.contMDiffAt (x := x) |>.mdifferentiableAt (by simp)) hYd
    dsimp only at hm1 hm2
    have hfun : (fun y ↦ ⟪A y (X y), Y y⟫) = -(fun y ↦ ⟪X y, A y (Y y)⟫) :=
      funext fun y ↦ hskew y (X y) (Y y)
    rw [hfun, mvfderiv_neg, neg_apply, hm1] at hm2
    rw [← h1, ← h2, inner_sub_right, inner_sub_left]
    linarith [hm2, hskew x (cov X x (Z x)) (Y x), hskew x (X x) (cov Y x (Z x))]
  linarith [hskew x (cov Z x (X x)) (Y x), hskew x (cov Y x (X x)) (Z x),
    hskew x (cov X x (Y x)) (Z x), hskew x (cov Z x (Y x)) (X x),
    hskew x (cov Y x (Z x)) (X x), hskew x (cov X x (Z x)) (Y x),
    real_inner_comm (Y x) (A x (cov Z x (X x))),
    real_inner_comm (Z x) (A x (cov X x (Y x))),
    real_inner_comm (X x) (A x (cov Y x (Z x)))]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_const_mul_eq (c : ℝ) {f : M → ℝ} {x : M} (hf : MDiffAt f x) :
    mvfderiv I (fun y ↦ c * f y) x = c • mvfderiv I f x := by
  have hfun : (fun y ↦ c * f y) = (fun _ : M ↦ c) * f := rfl
  have hc : MDiffAt (fun _ : M ↦ c) x :=
    (contMDiffAt_const (c := c) : ContMDiffAt I 𝓘(ℝ) ∞ _ x).mdifferentiableAt (by simp)
  rw [hfun, mvfderiv_mul hc hf, mvfderiv_const, smul_zero, add_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem cyclic_deriv_wedgeForm {α β : ∀ y : M, TangentSpace I y → ℝ}
    (hα_sm : ∀ {W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% W) → ContMDiff I 𝓘(ℝ) ∞ fun y ↦ α y (W y))
    (hβ_sm : ∀ {W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% W) → ContMDiff I 𝓘(ℝ) ∞ fun y ↦ β y (W y))
    {dα dβ : ∀ y : M, TangentSpace I y → TangentSpace I y → ℝ}
    (hdα : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → ∀ y,
      2 * dα y (U y) (V y) =
        mvfderiv I (fun z ↦ α z (V z)) y (U y) - mvfderiv I (fun z ↦ α z (U z)) y (V y) -
          α y (mlieBracket I U V y))
    (hdβ : ∀ {U V : Π y : M, TangentSpace I y}, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → ∀ y,
      2 * dβ y (U y) (V y) =
        mvfderiv I (fun z ↦ β z (V z)) y (U y) - mvfderiv I (fun z ↦ β z (U z)) y (V y) -
          β y (mlieBracket I U V y))
    {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mvfderiv I (fun y ↦ wedgeForm (α y) (β y) (Y y) (Z y)) x (X x) +
      mvfderiv I (fun y ↦ wedgeForm (α y) (β y) (Z y) (X y)) x (Y x) +
      mvfderiv I (fun y ↦ wedgeForm (α y) (β y) (X y) (Y y)) x (Z x) -
      wedgeForm (α x) (β x) (mlieBracket I X Y x) (Z x) -
      wedgeForm (α x) (β x) (mlieBracket I Y Z x) (X x) -
      wedgeForm (α x) (β x) (mlieBracket I Z X x) (Y x) =
      (dα x (X x) (Y x) * β x (Z x) - α x (Z x) * dβ x (X x) (Y x)) +
      (dα x (Y x) (Z x) * β x (X x) - α x (X x) * dβ x (Y x) (Z x)) +
      (dα x (Z x) (X x) * β x (Y x) - α x (Y x) * dβ x (Z x) (X x)) := by
  have hd (A B C : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ wedgeForm (α y) (β y) (B y) (C y)) x (A x) =
        (1 / 2 : ℝ) *
          ((mvfderiv I (fun y ↦ α y (B y)) x (A x) * β x (C x) +
              α x (B x) * mvfderiv I (fun y ↦ β y (C y)) x (A x)) -
            (mvfderiv I (fun y ↦ α y (C y)) x (A x) * β x (B x) +
              α x (C x) * mvfderiv I (fun y ↦ β y (B y)) x (A x))) := by
    have hαB : MDiffAt (fun y ↦ α y (B y)) x := (hα_sm hB).contMDiffAt.mdifferentiableAt (by simp)
    have hβC : MDiffAt (fun y ↦ β y (C y)) x := (hβ_sm hC).contMDiffAt.mdifferentiableAt (by simp)
    have hαC : MDiffAt (fun y ↦ α y (C y)) x := (hα_sm hC).contMDiffAt.mdifferentiableAt (by simp)
    have hβB : MDiffAt (fun y ↦ β y (B y)) x := (hβ_sm hB).contMDiffAt.mdifferentiableAt (by simp)
    have hfun : (fun y ↦ wedgeForm (α y) (β y) (B y) (C y)) =
        fun y ↦ (1 / 2 : ℝ) *
          ((((fun z ↦ α z (B z)) * fun z ↦ β z (C z)) -
            ((fun z ↦ α z (C z)) * fun z ↦ β z (B z))) y) := by
      funext y; simp [wedgeForm_def]
    rw [hfun, mvfderiv_const_mul_eq (1 / 2 : ℝ) ((hαB.mul hβC).sub (hαC.mul hβB)),
      mvfderiv_sub (hαB.mul hβC) (hαC.mul hβB),
      mvfderiv_mul hαB hβC, mvfderiv_mul hαC hβB]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]; ring
  rw [hd X Y Z hY hZ, hd Y Z X hZ hX, hd Z X Y hX hY,
    wedgeForm_def, wedgeForm_def, wedgeForm_def]
  have ha1 := hdα hX hY x; have ha2 := hdα hY hZ x; have ha3 := hdα hZ hX x
  have hb1 := hdβ hX hY x; have hb2 := hdβ hY hZ x; have hb3 := hdβ hZ hX x
  linear_combination
    -(1 / 2 : ℝ) * β x (Z x) * ha1 + (1 / 2 : ℝ) * α x (Z x) * hb1 -
    (1 / 2 : ℝ) * β x (X x) * ha2 + (1 / 2 : ℝ) * α x (X x) * hb2 -
    (1 / 2 : ℝ) * β x (Y x) * ha3 + (1 / 2 : ℝ) * α x (Y x) * hb3

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mdifferentiableAt_wedgeForm_apply {α β : ∀ y : M, TangentSpace I y → ℝ}
    (hα : ∀ {W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% W) → ContMDiff I 𝓘(ℝ) ∞ fun y ↦ α y (W y))
    (hβ : ∀ {W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% W) → ContMDiff I 𝓘(ℝ) ∞ fun y ↦ β y (W y))
    {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (x : M) :
    MDiffAt (fun y ↦ wedgeForm (α y) (β y) (A y) (B y)) x := by
  have hfun : (fun y ↦ wedgeForm (α y) (β y) (A y) (B y)) =
      (fun _ : M ↦ (1 / 2 : ℝ)) *
        (((fun y ↦ α y (A y)) * fun y ↦ β y (B y)) -
          ((fun y ↦ α y (B y)) * fun y ↦ β y (A y))) := by
    funext y; simp [wedgeForm_def]
  rw [hfun]
  exact ((contMDiff_const.mul (((hα hA).mul (hβ hB)).sub ((hα hB).mul (hβ hA)))).contMDiffAt)
    |>.mdifferentiableAt (by simp)

private theorem cyclic_covDerivG [S.IsComplexContactMetric] (x : M)
    (w₁ w₂ w₃ : TangentSpace I x) :
    -(⟪S.covDerivG x w₁ w₂, w₃⟫ + ⟪S.covDerivG x w₂ w₃, w₁⟫ + ⟪S.covDerivG x w₃ w₁, w₂⟫) =
      (S.sigma x w₃ * S.extDerivV x w₁ w₂ - S.extDerivSigma x w₁ w₂ * S.v x w₃) +
      (S.sigma x w₁ * S.extDerivV x w₂ w₃ - S.extDerivSigma x w₂ w₃ * S.v x w₁) +
      (S.sigma x w₂ * S.extDerivV x w₃ w₁ - S.extDerivSigma x w₃ w₁ * S.v x w₂) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₃
  have hcycU := cyclic_deriv_two_mul_extDeriv S.contMDiff_U hX hY hZ x
  dsimp only at hcycU
  have hα_eq : ∀ A B : Π y : M, TangentSpace I y,
      (fun y ↦ ⟪B y, leviCivitaConnection I M S.U y (A y)⟫ -
        ⟪A y, leviCivitaConnection I M S.U y (B y)⟫) =
      fun y ↦ (2 : ℝ) * (((fun z ↦ ⟪A z, S.G z (B z)⟫) +
        fun z ↦ wedgeForm (S.sigma z) (S.v z) (A z) (B z)) y) := by
    intro A B; funext y
    have hdu := IsComplexContactMetric.extDerivU_eq (S := S) y (A y) (B y)
    rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def, S.covDerivU_def,
      S.covDerivU_def] at hdu
    simp only [Pi.add_apply]; linarith
  have hbr_eq : ∀ u v : TangentSpace I x,
      ⟪v, leviCivitaConnection I M S.U x u⟫ - ⟪u, leviCivitaConnection I M S.U x v⟫ =
      2 * (⟪u, S.G x v⟫ + wedgeForm (S.sigma x) (S.v x) u v) := fun u v ↦ by
    have hdu := IsComplexContactMetric.extDerivU_eq (S := S) x u v
    rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def, S.covDerivU_def,
      S.covDerivU_def] at hdu
    linarith
  rw [hα_eq Y Z, hα_eq Z X, hα_eq X Y, hbr_eq, hbr_eq, hbr_eq] at hcycU
  have hsm (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ (2 : ℝ) * (((fun z ↦ ⟪A z, S.G z (B z)⟫) +
        fun z ↦ wedgeForm (S.sigma z) (S.v z) (A z) (B z)) y)) x =
      (2 : ℝ) • (mvfderiv I (fun y ↦ ⟪A y, S.G y (B y)⟫) x +
        mvfderiv I (fun y ↦ wedgeForm (S.sigma y) (S.v y) (A y) (B y)) x) := by
    have hf1 : MDiffAt (fun y ↦ ⟪A y, S.G y (B y)⟫) x :=
      MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (hA.contMDiffAt.mdifferentiableAt (by simp))
        ((S.contMDiff_G_apply hB).contMDiffAt.mdifferentiableAt (by simp))
    have hf2 := mdifferentiableAt_wedgeForm_apply
      (fun hW ↦ S.contMDiff_sigma_apply hW) (fun hW ↦ S.contMDiff_v_apply hW) hA hB x
    rw [mvfderiv_const_mul_eq (2 : ℝ) (hf1.add hf2), mvfderiv_add hf1 hf2]
  rw [hsm Y Z hY hZ, hsm Z X hZ hX, hsm X Y hX hY] at hcycU
  simp only [smul_apply, add_apply, smul_eq_mul] at hcycU
  have hG := cyclic_deriv_inner_endo S.G S.contMDiff_G_apply S.inner_G_left
    (fun hW x w ↦ (S.covDerivG_apply hW x w).symm) hX hY hZ x
  have hW := cyclic_deriv_wedgeForm (α := S.sigma) (β := fun y ↦ S.v y)
    (fun hW ↦ S.contMDiff_sigma_apply hW) (fun hW ↦ S.contMDiff_v_apply hW)
    (fun hU hV y ↦ S.two_mul_extDerivSigma_eq_deriv hU hV y)
    (fun hU hV y ↦ S.two_mul_extDerivV_eq_deriv hU hV y) hX hY hZ x
  linarith

private theorem inner_covDerivG_G_G_horiz (x : M) (w : TangentSpace I x)
    {y z : TangentSpace I x} (hy : S.IsHorizontal x y) (hz : S.IsHorizontal x z) :
    ⟪S.covDerivG x w (S.G x y), S.G x z⟫ = -⟪S.covDerivG x w y, z⟫ := by
  obtain ⟨Y, hY, hYy⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ y
  have hGY : CMDiff ∞ (T% fun q ↦ S.G q (Y q)) := S.contMDiff_G_apply hY
  have hleib : leviCivitaConnection I M (fun q ↦ S.G q (S.G q (Y q))) x w =
      S.covDerivG x w (S.G x (Y x)) + S.G x (S.covDerivG x w (Y x)) +
        S.G x (S.G x (leviCivitaConnection I M Y x w)) := by
    have h1 := eq_add_of_sub_eq (S.covDerivG_apply hGY x w).symm
    have h2 := eq_add_of_sub_eq (S.covDerivG_apply hY x w).symm
    rw [h1, h2, map_add, add_assoc]
  have hfun : (fun q ↦ S.G q (S.G q (Y q))) =
      (-Y + (fun q ↦ S.u q (Y q)) • S.U) + (fun q ↦ S.v q (Y q)) • S.V := by
    funext q; exact S.G_apply_G q (Y q)
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have huY : ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ S.u q (Y q)) := S.contMDiff_u_apply hY
  have hvY : ContMDiff I 𝓘(ℝ) ∞ (fun q ↦ S.v q (Y q)) := S.contMDiff_v_apply hY
  have h1s : CMDiff ∞ (T% ((fun q ↦ S.u q (Y q)) • S.U)) := huY.smul_section S.contMDiff_U
  have h2s : CMDiff ∞ (T% ((fun q ↦ S.v q (Y q)) • S.V)) := hvY.smul_section S.contMDiff_V
  have hlhs : cov (fun q ↦ S.G q (S.G q (Y q))) x w =
      -cov Y x w + mvfderiv I (fun q ↦ S.u q (Y q)) x (Classical.choose
        (FiberBundle.exists_contMDiff_section_eq I E ∞ w) x) • S.U x +
        S.u x (Y x) • cov S.U x w +
        mvfderiv I (fun q ↦ S.v q (Y q)) x (Classical.choose
          (FiberBundle.exists_contMDiff_section_eq I E ∞ w) x) • S.V x +
        S.v x (Y x) • cov S.V x w := by
    have hw_spec := Classical.choose_spec (FiberBundle.exists_contMDiff_section_eq I E ∞ w)
    conv_lhs => rw [← hw_spec.2]
    rw [hfun,
      hcov.add ((hY.neg_section.add_section h1s).contMDiffAt.mdifferentiableAt (by simp))
        (h2s.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply,
      hcov.add (hY.neg_section.contMDiffAt.mdifferentiableAt (by simp))
        (h1s.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      add_apply,
      hcov.neg hYd (Set.mem_univ x), neg_apply,
      hcov.leibniz (S.contMDiff_U.contMDiffAt.mdifferentiableAt (by simp))
        (huY.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      hcov.leibniz (S.contMDiff_V.contMDiffAt.mdifferentiableAt (by simp))
        (hvY.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hw_spec.2]
    abel
  rw [hYy] at hleib hlhs
  rw [hy.1, hy.2, zero_smul, zero_smul, add_zero, add_zero] at hlhs
  have heq := congrArg (fun u ↦ ⟪u, S.G x z⟫) (hlhs.symm.trans hleib)
  simp only [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
    S.inner_U_left, S.inner_V_left, S.u_G, S.v_G, mul_zero, add_zero] at heq
  rw [S.inner_G_left x (S.covDerivG x w y) (S.G x z), S.G_sq_of_isHorizontal x hz,
    inner_neg_right, neg_neg,
    S.inner_G_left x (S.G x (cov Y x w)) (S.G x z), S.G_sq_of_isHorizontal x hz,
    inner_neg_right, neg_neg, S.inner_G_left x (cov Y x w) z] at heq
  linarith

/-- On a normal complex contact metric manifold, `∇_w U = -G w + σ(w) V`. -/
theorem covDerivU_eq [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w : TangentSpace I x) :
    S.covDerivU x w = -S.G x w + S.sigma x w • S.V x := by
  have hhoriz : ∀ (w₁ w₂ : TangentSpace I x), S.IsHorizontal x w₁ → S.IsHorizontal x w₂ →
      ⟪S.covDerivU x w₁ + S.G x w₁, w₂⟫ = 0 := by
    have hcyc_eq : ∀ u v, S.IsHorizontal x u → S.IsHorizontal x v →
        ⟪S.covDerivG x (S.U x) u, S.G x v⟫ + ⟪S.covDerivU x u, v⟫ +
          ⟪S.covDerivU x (S.G x v), S.G x u⟫ =
          -S.sigma x (S.U x) * ⟪u, S.H x (S.G x v)⟫ := by
      intro u v hu hv
      have hcyc := S.cyclic_covDerivG x (S.U x) u (S.G x v)
      rw [S.inner_covDerivG_left x u (S.G x v) (S.U x), S.covDerivG_U, S.covDerivG_U,
        inner_neg_right, neg_neg, inner_neg_left, S.inner_G_right,
        S.inner_G_left x (S.covDerivU x (S.G x v)), S.v_U, hu.2, S.v_G,
        IsComplexContactMetric.extDerivV_eq (S := S) x u (S.G x v),
        IsComplexContactMetric.extDerivV_eq (S := S) x (S.G x v) (S.U x),
        IsComplexContactMetric.extDerivV_eq (S := S) x (S.U x) u,
        wedgeForm_def, wedgeForm_def, wedgeForm_def, hu.1, S.u_G, S.u_U,
        S.H_U, inner_zero_right, inner_U_left, S.u_H] at hcyc
      have hG_uv : ⟪S.G x v, S.G x (S.covDerivU x u)⟫ = ⟪v, S.covDerivU x u⟫ := by
        rw [S.inner_G_G, hv.1, hv.2]; ring
      have hG_cg : ⟪S.G x (S.covDerivG x (S.U x) u), v⟫ =
          -⟪S.covDerivG x (S.U x) u, S.G x v⟫ := S.inner_G_left x _ _
      rw [hG_uv, hG_cg] at hcyc
      linarith [real_inner_comm v (S.covDerivU x u),
        mul_comm (S.sigma x (S.G x v)) (S.sigma x u)]
    intro w₁ w₂ hw₁ hw₂
    have h1 := hcyc_eq (S.G x w₁) (S.G x w₂) (S.isHorizontal_G x w₁) (S.isHorizontal_G x w₂)
    have hSU := congrArg (fun q ↦ ⟪q, S.G x w₂⟫)
      (IsKorkmazNormal.ishiharaKonishiS_U (S := S) x (S.G x w₁))
    rw [S.ishiharaKonishiS_def, S.nijenhuisG_def, inner_zero_left] at hSU
    simp only [S.G_U, S.H_U, S.v_U, S.sigma_zero, map_zero, LinearMap.zero_apply, zero_smul,
      smul_zero, sub_zero, add_zero, inner_zero_right, mul_zero, inner_add_left, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real] at hSU
    rw [S.covDerivG_U, S.covDerivG_U,
      S.inner_G_left x (S.covDerivG x (S.U x) (S.G x w₁)) (S.G x w₂),
      S.inner_G_left x (-S.G x (S.covDerivU x (S.G x w₁))) (S.G x w₂),
      inner_neg_left, inner_neg_left, S.inner_G_left x (S.covDerivU x (S.G x (S.G x w₁)))] at hSU
    have hGH : ⟪S.G x w₁, S.H x (S.G x (S.G x w₂))⟫ = ⟪S.G x (S.H x (S.G x w₁)), S.G x w₂⟫ := by
      rw [S.H_G_of_isHorizontal x (S.isHorizontal_G x w₂),
        S.G_H_of_isHorizontal x (S.isHorizontal_G x w₁), inner_neg_left, S.inner_J_right]
    have hG_inner : ⟪S.G x (S.covDerivU x (S.G x w₁)), S.G x (S.G x w₂)⟫ =
        ⟪S.covDerivU x (S.G x w₁), S.G x w₂⟫ := by
      rw [S.G_sq_of_isHorizontal x hw₂, inner_neg_right, S.inner_G_left, neg_neg]
    have hG1 : ⟪S.covDerivU x (S.G x (S.G x w₁)), S.G x (S.G x w₂)⟫ =
        ⟪S.covDerivU x w₁, w₂⟫ := by
      rw [S.G_sq_of_isHorizontal x hw₁, S.G_sq_of_isHorizontal x hw₂, map_neg,
        inner_neg_left, inner_neg_right, neg_neg]
    have hG2 : ⟪S.covDerivU x (S.G x (S.G x w₂)), S.G x (S.G x w₁)⟫ =
        ⟪S.covDerivU x w₂, w₁⟫ := by
      rw [S.G_sq_of_isHorizontal x hw₁, S.G_sq_of_isHorizontal x hw₂, map_neg,
        inner_neg_left, inner_neg_right, neg_neg]
    rw [hGH, hG2] at h1
    rw [hG_inner, hG1] at hSU
    have hdu := IsComplexContactMetric.extDerivU_eq (S := S) x w₁ w₂
    rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def, wedgeForm_def,
      hw₁.2, hw₂.2] at hdu
    rw [inner_add_left]
    linarith [real_inner_comm w₂ (S.covDerivU x w₁), real_inner_comm w₁ (S.covDerivU x w₂),
      S.inner_G_left x w₁ w₂]
  have hdecomp := S.eq_horizProj_add_vert x w
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, map_smul, map_smul, S.covDerivU_U, S.covDerivU_V]
  have hh : S.covDerivU x (S.horizProj x w) =
      -S.G x w + S.sigma x (S.horizProj x w) • S.V x := by
    apply ext_inner_right ℝ; intro z
    rw [S.eq_horizProj_add_vert x z]
    simp only [inner_add_right, inner_smul_right, inner_add_left, inner_neg_left,
      inner_smul_left, RCLike.conj_to_real, S.inner_U_right, S.inner_V_right,
      S.u_covDerivU, S.v_covDerivU, map_add, map_neg, map_smul, smul_eq_mul,
      S.inner_V_left, S.u_G, S.v_G, S.u_V, S.v_V, S.v_horizProj]
    have hh0 := hhoriz (S.horizProj x w) (S.horizProj x z)
      (S.isHorizontal_horizProj x w) (S.isHorizontal_horizProj x z)
    rw [inner_add_left, S.G_horizProj] at hh0
    linarith
  rw [hh]
  have hsig : S.sigma x w = S.sigma x (S.horizProj x w) + S.u x w * S.sigma x (S.U x) +
      S.v x w * S.sigma x (S.V x) := by
    conv_lhs => rw [hdecomp]
    rw [S.sigma_add, S.sigma_add, S.sigma_smul, S.sigma_smul]
  rw [hsig, ← S.G_horizProj x w, hdecomp]
  simp only [map_add, map_smul, S.G_horizProj, S.G_U, S.G_V, smul_zero, add_zero]
  module

/-- On a normal complex contact metric manifold, `∇_w V = -H w - σ(w) U`. -/
theorem covDerivV_eq [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w : TangentSpace I x) :
    S.covDerivV x w = -S.H x w - S.sigma x w • S.U x := by
  let _ := S.dual_isComplexContactMetric
  let _ := S.dual_isKorkmazNormal
  have h := S.dual.covDerivU_eq x w
  rw [dual_covDerivU, dual_G, dual_sigma, dual_V, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- On a normal complex contact metric manifold, `(∇_U G) y = σ(U) H y`. -/
theorem covDerivG_U_left [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (y : TangentSpace I x) :
    S.covDerivG x (S.U x) y = S.sigma x (S.U x) • S.H x y := by
  apply ext_inner_right ℝ; intro z
  rw [S.eq_horizProj_add_vert x y, S.eq_horizProj_add_vert x z]
  simp only [map_add, map_smul, S.covDerivG_U, S.covDerivG_V, S.covDerivU_U, S.covDerivV_U,
    S.G_U, S.G_V, S.H_U, S.H_V, smul_zero, neg_zero, add_zero]
  simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hyh := S.isHorizontal_horizProj x y
  have hzh := S.isHorizontal_horizProj x z
  have hcyc := S.cyclic_covDerivG x (S.U x) (S.horizProj x y) (S.horizProj x z)
  rw [S.inner_covDerivG_left x (S.horizProj x y) (S.horizProj x z) (S.U x),
    S.covDerivG_U, S.covDerivG_U, S.covDerivU_eq, S.covDerivU_eq,
    S.G_horizProj, S.G_horizProj,
    IsComplexContactMetric.extDerivV_eq (S := S) x (S.horizProj x y) (S.horizProj x z),
    IsComplexContactMetric.extDerivV_eq (S := S) x (S.horizProj x z) (S.U x),
    IsComplexContactMetric.extDerivV_eq (S := S) x (S.U x) (S.horizProj x y),
    wedgeForm_def, wedgeForm_def, wedgeForm_def,
    hyh.1, hyh.2, hzh.1, hzh.2, S.u_U, S.v_U, S.H_U] at hcyc
  simp only [map_add, map_neg, map_smul, S.G_V, smul_zero, add_zero, neg_neg,
    inner_zero_right, S.inner_U_left, S.u_H, mul_zero, sub_zero, zero_sub] at hcyc
  have hU1 : ⟪S.covDerivG x (S.U x) (S.horizProj x y), S.U x⟫ = 0 := by
    rw [S.inner_covDerivG_left, S.covDerivG_U, S.covDerivU_U, map_smul, S.G_V, smul_zero,
      neg_zero, inner_zero_right, neg_zero]
  have hV1 : ⟪S.covDerivG x (S.U x) (S.horizProj x y), S.V x⟫ = 0 := by
    rw [S.inner_covDerivG_left, S.covDerivG_V, S.covDerivV_U, map_smul, S.G_U,
      smul_zero, neg_zero, inner_zero_right, neg_zero]
  rw [hU1, hV1, S.inner_U_right x (S.H x _), S.u_H, S.inner_V_right x (S.H x _), S.v_H]
  have hG2y : S.G x (S.G x y) = -S.horizProj x y := by rw [S.horizProj_eq_neg_G_G, neg_neg]
  have hG2z : S.G x (S.G x z) = -S.horizProj x z := by rw [S.horizProj_eq_neg_G_G, neg_neg]
  rw [hG2y, hG2z, inner_neg_right, inner_neg_left, neg_neg,
    S.inner_H_right x (S.horizProj x y) (S.horizProj x z)] at hcyc
  linarith [real_inner_comm (S.horizProj x z) (S.horizProj x y),
    mul_comm (S.sigma x (S.horizProj x z)) (S.sigma x (S.horizProj x y))]

/-- On a normal complex contact metric manifold, `(∇_V H) y = -σ(V) G y`. -/
theorem covDerivH_V_left [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (y : TangentSpace I x) :
    S.covDerivH x (S.V x) y = -S.sigma x (S.V x) • S.G x y := by
  let _ := S.dual_isComplexContactMetric
  let _ := S.dual_isKorkmazNormal
  simpa [dual_covDerivG, dual_U, dual_sigma, dual_H, neg_smul] using S.dual.covDerivG_U_left x y

/-- Forward direction (first part) of Korkmaz's characterization: a Korkmaz-normal complex contact
metric structure satisfies `HasKorkmazCovDerivG`. -/
theorem isKorkmazNormal_to_hasKorkmazCovDerivG [S.IsComplexContactMetric] [S.IsKorkmazNormal] :
    S.HasKorkmazCovDerivG := by
  intro x w y z
  have hV_horiz : ∀ {y₀ z₀ : TangentSpace I x}, S.IsHorizontal x y₀ → S.IsHorizontal x z₀ →
      ⟪S.covDerivG x (S.V x) y₀, z₀⟫ =
        S.sigma x (S.V x) * ⟪S.H x y₀, z₀⟫ + S.extDerivSigma x y₀ z₀ -
          2 * ⟪S.H x (S.G x y₀), z₀⟫ ∧
      S.extDerivSigma x (S.G x z₀) (S.G x y₀) = S.extDerivSigma x y₀ z₀ := by
    have hV_raw : ∀ {a b : TangentSpace I x}, S.IsHorizontal x a → S.IsHorizontal x b →
        ⟪S.covDerivG x (S.V x) a, b⟫ =
          S.sigma x (S.V x) * ⟪S.H x a, b⟫ + S.extDerivSigma x a b -
            2 * ⟪S.H x (S.G x a), b⟫ := by
      intro a b ha hb
      have hcyc := S.cyclic_covDerivG x (S.V x) a b
      rw [S.inner_covDerivG_left x a b (S.V x), S.covDerivG_V, S.covDerivG_V,
        S.covDerivV_eq, S.covDerivV_eq,
        IsComplexContactMetric.extDerivV_eq (S := S) x a b,
        IsComplexContactMetric.extDerivV_eq (S := S) x b (S.V x),
        IsComplexContactMetric.extDerivV_eq (S := S) x (S.V x) a,
        wedgeForm_def, wedgeForm_def, wedgeForm_def,
        ha.1, ha.2, hb.1, hb.2, S.u_V, S.v_V, S.H_V] at hcyc
      simp only [map_sub, map_neg, map_smul, S.G_U, smul_zero, sub_zero, neg_neg,
        inner_zero_right, S.inner_V_left, S.v_H, mul_zero, add_zero] at hcyc
      rw [S.G_H_of_isHorizontal x ha, S.G_H_of_isHorizontal x hb,
        inner_neg_left, inner_neg_right, neg_neg, S.inner_H_right x a b] at hcyc
      rw [S.H_G_of_isHorizontal x ha]
      have hJskew : ⟪b, S.J x a⟫ = ⟪S.J x a, b⟫ := real_inner_comm _ _
      have hJskew2 : ⟪S.J x b, a⟫ = -⟪S.J x a, b⟫ := by rw [real_inner_comm, S.inner_J_right]
      linarith
    intro y₀ z₀ hy₀ hz₀
    have h1 := hV_raw hy₀ hz₀
    have h2 := hV_raw (S.isHorizontal_G x y₀) (S.isHorizontal_G x z₀)
    rw [S.inner_covDerivG_G_G_horiz x (S.V x) hy₀ hz₀,
      S.H_G_of_isHorizontal x hy₀, S.G_sq_of_isHorizontal x hy₀, map_neg, inner_neg_left] at h2
    have hJG : ⟪S.J x y₀, S.G x z₀⟫ = -⟪S.H x y₀, z₀⟫ := by
      rw [S.inner_G_right, S.G_J_eq_H]
    have hHG : ⟪S.H x y₀, S.G x z₀⟫ = ⟪S.H x (S.G x y₀), z₀⟫ := by
      rw [S.inner_G_right, S.G_H_eq_neg_H_G, inner_neg_left, neg_neg]
    rw [hJG, hHG] at h2
    have hdσ : S.extDerivSigma x (S.G x y₀) (S.G x z₀) = -S.extDerivSigma x y₀ z₀ := by linarith
    exact ⟨h1, by rw [S.extDerivSigma_antisymm x (S.G x z₀), hdσ, neg_neg]⟩
  have hH_horiz : ∀ {w₀ y₀ z₀ : TangentSpace I x},
      S.IsHorizontal x w₀ → S.IsHorizontal x y₀ → S.IsHorizontal x z₀ →
      ⟪S.covDerivG x w₀ y₀, z₀⟫ = S.sigma x w₀ * ⟪S.H x y₀, z₀⟫ := by
    intro w₀ y₀ z₀ hw₀ hy₀ hz₀
    have hcyc1 := S.cyclic_covDerivG x w₀ y₀ z₀
    have hS := congrArg (fun u ↦ ⟪u, S.G x w₀⟫)
      (IsKorkmazNormal.ishiharaKonishiS_horiz (S := S) x y₀ z₀ hy₀ hz₀)
    rw [S.ishiharaKonishiS_def, S.nijenhuisG_def, inner_zero_left] at hS
    simp only [hy₀.2, hz₀.2, zero_smul, sub_zero, inner_add_left, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, S.inner_U_left, S.inner_V_left, S.u_G, S.v_G,
      mul_zero, add_zero, inner_zero_left] at hS
    rw [S.inner_G_left x (S.covDerivG x y₀ z₀) (S.G x w₀),
      S.inner_G_left x (S.covDerivG x z₀ y₀) (S.G x w₀),
      S.G_sq_of_isHorizontal x hw₀, inner_neg_right, neg_neg] at hS
    have hcyc2 := S.cyclic_covDerivG x w₀ (S.G x y₀) (S.G x z₀)
    have t1 := S.inner_covDerivG_G_G_horiz x w₀ hy₀ hz₀
    have t2 : ⟪S.covDerivG x (S.G x y₀) (S.G x z₀), w₀⟫ =
        ⟪S.covDerivG x (S.G x y₀) z₀, S.G x w₀⟫ := by
      have h := S.inner_covDerivG_G_G_horiz x (S.G x y₀) hz₀ (S.isHorizontal_G x w₀)
      rw [S.G_sq_of_isHorizontal x hw₀, inner_neg_right] at h
      linarith
    have t3 : ⟪S.covDerivG x (S.G x z₀) w₀, S.G x y₀⟫ =
        -⟪S.covDerivG x (S.G x z₀) y₀, S.G x w₀⟫ := by
      have h := S.inner_covDerivG_G_G_horiz x (S.G x z₀) (S.isHorizontal_G x w₀) hy₀
      rw [S.G_sq_of_isHorizontal x hw₀, map_neg, inner_neg_left,
        S.inner_covDerivG_left x (S.G x z₀) (S.G x w₀) y₀] at h
      linarith [real_inner_comm (S.G x w₀) (S.covDerivG x (S.G x z₀) y₀)]
    have t4 : ⟪S.covDerivG x z₀ w₀, y₀⟫ = -⟪S.covDerivG x z₀ y₀, w₀⟫ := by
      rw [S.inner_covDerivG_left, real_inner_comm]
    simp only [hw₀.2, hy₀.2, hz₀.2, S.v_G, mul_zero, sub_zero,
      IsComplexContactMetric.extDerivV_eq (S := S), wedgeForm_def,
      hw₀.1, hy₀.1, hz₀.1, S.u_G] at hcyc1 hcyc2
    have hH1 : ⟪S.G x y₀, S.H x (S.G x z₀)⟫ = -⟪y₀, S.H x z₀⟫ := by
      rw [S.H_G_of_isHorizontal x hz₀, S.inner_G_left, S.G_J_eq_H]
    have hH2 : ⟪S.G x z₀, S.H x w₀⟫ = -⟪S.H x z₀, S.G x w₀⟫ := by
      rw [S.inner_G_left, S.G_H_of_isHorizontal x hw₀, S.inner_H_left x z₀ (S.G x w₀),
        S.H_G_of_isHorizontal x hw₀, inner_neg_right, neg_neg, S.inner_J_right]
    have hH3 : ⟪w₀, S.H x (S.G x y₀)⟫ = ⟪S.H x y₀, S.G x w₀⟫ := by
      rw [S.inner_G_right, S.G_H_eq_neg_H_G, inner_neg_left, neg_neg, real_inner_comm]
    have hH4 : ⟪S.G x (S.H x y₀), S.G x w₀⟫ = ⟪S.H x y₀, w₀⟫ := by
      rw [S.inner_G_G, S.u_H, S.v_H]; ring
    have hH5 : ⟪S.G x (S.H x z₀), S.G x w₀⟫ = ⟪S.H x z₀, w₀⟫ := by
      rw [S.inner_G_G, S.u_H, S.v_H]; ring
    have hH6 : ⟪y₀, S.H x z₀⟫ = -⟪S.H x y₀, z₀⟫ := S.inner_H_right x y₀ z₀
    have hH7 : ⟪w₀, S.H x y₀⟫ = ⟪S.H x y₀, w₀⟫ := real_inner_comm _ _
    have hH8 : ⟪z₀, S.H x w₀⟫ = -⟪S.H x z₀, w₀⟫ := S.inner_H_right x z₀ w₀
    have hS' : ⟪S.covDerivG x (S.G x y₀) z₀, S.G x w₀⟫ -
        ⟪S.covDerivG x (S.G x z₀) y₀, S.G x w₀⟫ -
        ⟪S.covDerivG x y₀ z₀, w₀⟫ + ⟪S.covDerivG x z₀ y₀, w₀⟫ +
        S.sigma x (S.G x z₀) * ⟪S.H x y₀, S.G x w₀⟫ -
        S.sigma x (S.G x y₀) * ⟪S.H x z₀, S.G x w₀⟫ +
        S.sigma x y₀ * ⟪S.G x (S.H x z₀), S.G x w₀⟫ -
        S.sigma x z₀ * ⟪S.G x (S.H x y₀), S.G x w₀⟫ = 0 := by
      rw [inner_neg_right, neg_neg] at hS; exact hS
    rw [t4, hH6, hH7, hH8] at hcyc1
    rw [t1, t2, t3, hH1, hH2, hH3, hH6] at hcyc2
    rw [hH4, hH5] at hS'
    linarith
  have hboth_horiz : ∀ {y₀ z₀ : TangentSpace I x},
      S.IsHorizontal x y₀ → S.IsHorizontal x z₀ →
      ⟪S.covDerivG x w y₀, z₀⟫ =
        S.sigma x w * ⟪S.H x y₀, z₀⟫ + S.v x w * S.extDerivSigma x (S.G x z₀) (S.G x y₀) -
          2 * S.v x w * ⟪S.H x (S.G x y₀), z₀⟫ := by
    intro y₀ z₀ hy₀ hz₀
    conv_lhs => rw [S.eq_horizProj_add_vert x w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [hH_horiz (S.isHorizontal_horizProj x w) hy₀ hz₀, S.covDerivG_U_left,
      inner_smul_left, RCLike.conj_to_real, (hV_horiz hy₀ hz₀).1, (hV_horiz hy₀ hz₀).2]
    have hsig : S.sigma x w = S.sigma x (S.horizProj x w) + S.u x w * S.sigma x (S.U x) +
        S.v x w * S.sigma x (S.V x) := by
      conv_lhs => rw [S.eq_horizProj_add_vert x w]
      rw [S.sigma_add, S.sigma_add, S.sigma_smul, S.sigma_smul]
    rw [hsig]; ring
  conv_lhs => rw [S.eq_horizProj_add_vert x y, S.eq_horizProj_add_vert x z]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [hboth_horiz (S.isHorizontal_horizProj x y) (S.isHorizontal_horizProj x z),
    S.inner_covDerivG_left x w (S.horizProj x y) (S.U x),
    S.inner_covDerivG_left x w (S.horizProj x y) (S.V x),
    S.covDerivG_U, S.covDerivG_V, S.covDerivU_eq, S.covDerivV_eq]
  simp only [S.G_horizProj, S.H_horizProj, map_add, map_sub, map_neg, map_smul, smul_eq_mul,
    S.G_U, S.G_V, smul_zero, add_zero, sub_zero, neg_neg,
    S.G_apply_G, S.G_H, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    S.inner_U_left, S.inner_U_right, S.inner_V_left, S.inner_V_right,
    S.u_horizProj, S.v_horizProj, S.u_U, S.u_V, S.v_U, S.v_V, S.u_J, S.v_J]
  have hHyz : ⟪S.H x y, S.horizProj x z⟫ = ⟪S.H x y, z⟫ := by
    rw [S.inner_horizProj_right, S.u_H, S.v_H]; ring
  have hHGyz : ⟪S.H x (S.G x y), S.horizProj x z⟫ = ⟪S.H x (S.G x y), z⟫ := by
    rw [S.inner_horizProj_right, S.u_H, S.v_H]; ring
  have hJwy : ⟪S.J x w, S.horizProj x y⟫ =
      ⟪S.J x w, y⟫ - S.v x w * S.u x y + S.u x w * S.v x y := by
    rw [S.inner_horizProj_right, S.u_J, S.v_J]; ring
  have hJwz : ⟪S.J x w, S.horizProj x z⟫ =
      ⟪S.J x w, z⟫ - S.v x w * S.u x z + S.u x w * S.v x z := by
    rw [S.inner_horizProj_right, S.u_J, S.v_J]; ring
  rw [hHyz, hHGyz, real_inner_comm w (S.horizProj x y),
    real_inner_comm (S.J x w) (S.horizProj x y),
    S.inner_horizProj_right x w y, S.inner_horizProj_right x w z, hJwy, hJwz]
  ring

/-- Forward direction (second part) of Korkmaz's characterization: a Korkmaz-normal complex contact
metric structure satisfies `HasKorkmazCovDerivH`. -/
theorem isKorkmazNormal_to_hasKorkmazCovDerivH [S.IsComplexContactMetric] [S.IsKorkmazNormal] :
    S.HasKorkmazCovDerivH := by
  let _ := S.dual_isComplexContactMetric
  let _ := S.dual_isKorkmazNormal
  exact S.dual_hasKorkmazCovDerivG.mp S.dual.isKorkmazNormal_to_hasKorkmazCovDerivG

/-- Korkmaz's characterization of normality: on a complex contact metric manifold, Korkmaz normality
is equivalent to the covariant-derivative formulas `HasKorkmazCovDerivG` and
`HasKorkmazCovDerivH`. -/
theorem isKorkmazNormal_iff_covDeriv [S.IsComplexContactMetric] :
    S.IsKorkmazNormal ↔ S.HasKorkmazCovDerivG ∧ S.HasKorkmazCovDerivH :=
  ⟨fun h ↦ by
    let _ := h
    exact ⟨S.isKorkmazNormal_to_hasKorkmazCovDerivG, S.isKorkmazNormal_to_hasKorkmazCovDerivH⟩,
    fun ⟨hG, hH⟩ ↦ hasKorkmazCovDeriv_to_isKorkmazNormal hG hH⟩

/-- On a normal complex contact metric manifold, `dσ(U, w) = v(w) dσ(U, V)`. -/
theorem extDerivSigma_U_left [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w : TangentSpace I x) :
    S.extDerivSigma x (S.U x) w = S.v x w * S.extDerivSigma x (S.U x) (S.V x) := by
  have hhoriz : ∀ w₀ : TangentSpace I x, S.IsHorizontal x w₀ →
      S.extDerivSigma x (S.U x) w₀ = 0 := by
    intro w₀ hw₀
    have hcyc := S.cyclic_covDerivG x (S.U x) (S.V x) w₀
    have hG := S.isKorkmazNormal_to_hasKorkmazCovDerivG
    rw [S.covDerivG_U_left, hG x (S.V x) w₀ (S.U x), hG x w₀ (S.U x) (S.V x),
      IsComplexContactMetric.extDerivV_eq (S := S) x (S.U x) (S.V x),
      IsComplexContactMetric.extDerivV_eq (S := S) x (S.V x) w₀,
      IsComplexContactMetric.extDerivV_eq (S := S) x w₀ (S.U x),
      wedgeForm_def, wedgeForm_def, wedgeForm_def] at hcyc
    simp only [S.H_V, S.H_U, S.G_U, S.G_V, S.u_U, S.u_V, S.v_U, S.v_V, hw₀.1, hw₀.2,
      S.J_V, S.u_H, S.v_H, S.extDerivSigma_zero_left,
      S.inner_U_left, S.inner_U_right, S.inner_V_left, S.inner_V_right, S.u_J, S.v_J,
      map_zero, smul_zero, inner_zero_left, inner_zero_right,
      mul_zero, zero_mul, add_zero, sub_zero, zero_sub, mul_one] at hcyc
    linarith [S.extDerivSigma_antisymm x w₀ (S.U x), mul_comm (S.sigma x w₀) (S.sigma x (S.V x))]
  conv_lhs => rw [S.eq_horizProj_add_vert x w]
  rw [S.extDerivSigma_add_right, S.extDerivSigma_add_right, S.extDerivSigma_smul_right,
    S.extDerivSigma_smul_right, hhoriz _ (S.isHorizontal_horizProj x w), S.extDerivSigma_self]
  ring

/-- On a normal complex contact metric manifold, `dσ(V, w) = -u(w) dσ(U, V)`. -/
theorem extDerivSigma_V_left [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w : TangentSpace I x) :
    S.extDerivSigma x (S.V x) w = -S.u x w * S.extDerivSigma x (S.U x) (S.V x) := by
  let _ := S.dual_isComplexContactMetric
  let _ := S.dual_isKorkmazNormal
  have h := S.dual.extDerivSigma_U_left x w
  rw [dual_extDerivSigma, dual_extDerivSigma, dual_U, dual_V, dual_v,
    S.extDerivSigma_antisymm x (S.V x) (S.U x)] at h
  linarith

/-- On a normal complex contact metric manifold, `dσ(G w₁, G w₂) = dσ(w₂, w₁)
- 2 (u ∧ v)(w₂, w₁) dσ(U, V)`. -/
theorem extDerivSigma_G_G [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivSigma x (S.G x w₁) (S.G x w₂) =
      S.extDerivSigma x w₂ w₁ -
        2 * wedgeForm (S.u x) (S.v x) w₂ w₁ * S.extDerivSigma x (S.U x) (S.V x) := by
  have hhoriz : ∀ {y₀ z₀ : TangentSpace I x}, S.IsHorizontal x y₀ → S.IsHorizontal x z₀ →
      S.extDerivSigma x (S.G x y₀) (S.G x z₀) = S.extDerivSigma x z₀ y₀ := by
    intro y₀ z₀ hy₀ hz₀
    have h1 := S.isKorkmazNormal_to_hasKorkmazCovDerivG x (S.V x) y₀ z₀
    have h2 := S.isKorkmazNormal_to_hasKorkmazCovDerivG x (S.V x) (S.G x y₀) (S.G x z₀)
    have hneg : S.extDerivSigma x (-z₀) (-y₀) = S.extDerivSigma x z₀ y₀ := by
      have ha : -z₀ = (-1 : ℝ) • z₀ := by simp
      have hb : -y₀ = (-1 : ℝ) • y₀ := by simp
      rw [ha, hb, S.extDerivSigma_smul_left, S.extDerivSigma_smul_right]; ring
    rw [S.inner_covDerivG_G_G_horiz x (S.V x) hy₀ hz₀, S.G_sq_of_isHorizontal x hy₀,
      S.G_sq_of_isHorizontal x hz₀, S.H_G_of_isHorizontal x hy₀, map_neg, inner_neg_left,
      hneg] at h2
    simp only [hy₀.1, hy₀.2, hz₀.1, hz₀.2, S.u_G, S.v_G, S.v_V, one_mul, mul_one,
      zero_mul, sub_zero, add_zero] at h1 h2
    have hJG : ⟪S.J x y₀, S.G x z₀⟫ = -⟪S.H x y₀, z₀⟫ := by rw [S.inner_G_right, S.G_J_eq_H]
    have hHG : ⟪S.H x y₀, S.G x z₀⟫ = ⟪S.H x (S.G x y₀), z₀⟫ := by
      rw [S.inner_G_right, S.G_H_eq_neg_H_G, inner_neg_left, neg_neg]
    rw [hJG, hHG] at h2
    linarith [S.extDerivSigma_antisymm x (S.G x z₀) (S.G x y₀), S.extDerivSigma_antisymm x z₀ y₀]
  have h1 : S.extDerivSigma x (S.G x w₁) (S.G x w₂) =
      S.extDerivSigma x (S.horizProj x w₂) (S.horizProj x w₁) := by
    rw [← S.G_horizProj x w₁, ← S.G_horizProj x w₂]
    exact hhoriz (S.isHorizontal_horizProj x w₁) (S.isHorizontal_horizProj x w₂)
  have h2 : S.extDerivSigma x w₂ w₁ =
      S.extDerivSigma x (S.horizProj x w₂) (S.horizProj x w₁) +
        (S.u x w₂ * S.v x w₁ - S.v x w₂ * S.u x w₁) * S.extDerivSigma x (S.U x) (S.V x) := by
    have hU_r : S.extDerivSigma x (S.horizProj x w₂) (S.U x) = 0 := by
      rw [S.extDerivSigma_antisymm, S.extDerivSigma_U_left, S.v_horizProj]; ring
    have hV_r : S.extDerivSigma x (S.horizProj x w₂) (S.V x) = 0 := by
      rw [S.extDerivSigma_antisymm, S.extDerivSigma_V_left, S.u_horizProj]; ring
    have hU_l : S.extDerivSigma x (S.U x) (S.horizProj x w₁) = 0 := by
      rw [S.extDerivSigma_U_left, S.v_horizProj]; ring
    have hV_l : S.extDerivSigma x (S.V x) (S.horizProj x w₁) = 0 := by
      rw [S.extDerivSigma_V_left, S.u_horizProj]; ring
    have hVU : S.extDerivSigma x (S.V x) (S.U x) = -S.extDerivSigma x (S.U x) (S.V x) :=
      S.extDerivSigma_antisymm x (S.V x) (S.U x)
    conv_lhs => rw [S.eq_horizProj_add_vert x w₂, S.eq_horizProj_add_vert x w₁]
    simp only [S.extDerivSigma_add_left, S.extDerivSigma_add_right,
      S.extDerivSigma_smul_left, S.extDerivSigma_smul_right,
      S.extDerivSigma_self, hU_r, hV_r, hU_l, hV_l, hVU]
    ring
  rw [h1, h2, wedgeForm_def]; ring

/-- On a normal complex contact metric manifold, `dσ(H w₁, H w₂) = dσ(w₂, w₁)
- 2 (u ∧ v)(w₂, w₁) dσ(U, V)`. -/
theorem extDerivSigma_H_H [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w₁ w₂ : TangentSpace I x) :
    S.extDerivSigma x (S.H x w₁) (S.H x w₂) =
      S.extDerivSigma x w₂ w₁ -
        2 * wedgeForm (S.u x) (S.v x) w₂ w₁ * S.extDerivSigma x (S.U x) (S.V x) := by
  let _ := S.dual_isComplexContactMetric
  let _ := S.dual_isKorkmazNormal
  have h := S.dual.extDerivSigma_G_G x w₁ w₂
  rw [wedgeForm_def, dual_extDerivSigma, dual_extDerivSigma, dual_extDerivSigma, dual_G, dual_G,
    dual_u, dual_u, dual_v, dual_v, dual_U, dual_V, S.extDerivSigma_antisymm x (S.V x) (S.U x)] at h
  rw [wedgeForm_def]; linarith

/-- On a normal complex contact metric manifold, `(∇_w J) U = 0`. -/
@[simp] theorem covDerivJ_U_eq_zero [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w : TangentSpace I x) : S.covDerivJ x w (S.U x) = 0 := by
  rw [S.covDerivJ_U, S.covDerivV_eq, S.covDerivU_eq]
  simp only [map_add, map_neg, map_smul, S.J_G, S.J_V]; module

/-- On a normal complex contact metric manifold, `(∇_w J) V = 0`. -/
@[simp] theorem covDerivJ_V_eq_zero [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w : TangentSpace I x) : S.covDerivJ x w (S.V x) = 0 := by
  rw [S.covDerivJ_V, S.covDerivU_eq, S.covDerivV_eq]
  simp only [map_sub, map_neg, map_smul, S.J_H, S.J_U]; module

/-- On a normal complex contact metric manifold,
`⟪(∇_w J) y, z⟫ = u(w) (dσ(z, G y) - 2 ⟪H y, z⟫) + v(w) (dσ(z, H y) + 2 ⟪G y, z⟫)`. -/
theorem inner_covDerivJ_eq [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) (w y z : TangentSpace I x) :
    ⟪S.covDerivJ x w y, z⟫ =
      S.u x w * (S.extDerivSigma x z (S.G x y) - 2 * ⟪S.H x y, z⟫) +
        S.v x w * (S.extDerivSigma x z (S.H x y) + 2 * ⟪S.G x y, z⟫) := by
  have hJ_horiz : ∀ {y₀ z₀ : TangentSpace I x}, S.IsHorizontal x y₀ → S.IsHorizontal x z₀ →
      ⟪S.covDerivJ x w y₀, z₀⟫ =
        S.u x w * (S.extDerivSigma x z₀ (S.G x y₀) - 2 * ⟪S.H x y₀, z₀⟫) +
          S.v x w * (S.extDerivSigma x z₀ (S.H x y₀) + 2 * ⟪S.G x y₀, z₀⟫) := by
    intro y₀ z₀ hy₀ hz₀
    have hleib := congrArg (fun q ↦ ⟪q, S.G x z₀⟫) (S.covDerivH_eq_covDerivG_add_covDerivJ x w y₀)
    rw [inner_add_left, S.inner_G_left x (S.covDerivJ x w y₀) (S.G x z₀),
      S.G_sq_of_isHorizontal x hz₀, inner_neg_right, neg_neg] at hleib
    have hH := S.isKorkmazNormal_to_hasKorkmazCovDerivH x w y₀ (S.G x z₀)
    have hG := S.isKorkmazNormal_to_hasKorkmazCovDerivG x w (S.J x y₀) (S.G x z₀)
    simp only [hy₀.1, hy₀.2, S.u_G, S.v_G, S.u_J, S.v_J, neg_zero, zero_mul,
      sub_zero, add_zero] at hH hG
    rw [S.G_J_eq_H, S.H_J, S.H_sq_of_isHorizontal x hy₀, inner_neg_left,
      S.G_sq_of_isHorizontal x hz₀] at hG
    rw [S.extDerivSigma_H_H x (S.G x z₀) y₀, wedgeForm_def, hy₀.1, hy₀.2] at hH
    have hneg_l : S.extDerivSigma x (-z₀) (S.H x y₀) = -S.extDerivSigma x z₀ (S.H x y₀) := by
      have h : -z₀ = (-1 : ℝ) • z₀ := by simp
      rw [h, S.extDerivSigma_smul_left]; ring
    have hGz : S.extDerivSigma x y₀ (S.G x z₀) = -S.extDerivSigma x z₀ (S.G x y₀) := by
      have h := S.extDerivSigma_G_G x (S.G x y₀) z₀
      rw [S.G_sq_of_isHorizontal x hy₀, wedgeForm_def, S.u_G, S.v_G, hz₀.1, hz₀.2] at h
      have hn : S.extDerivSigma x (-y₀) (S.G x z₀) = -S.extDerivSigma x y₀ (S.G x z₀) := by
        have h' : -y₀ = (-1 : ℝ) • y₀ := by simp
        rw [h', S.extDerivSigma_smul_left]; ring
      rw [hn] at h
      linarith
    have h3 : ⟪S.H x (S.G x y₀), S.G x z₀⟫ = -⟪S.H x y₀, z₀⟫ := by
      rw [S.H_G_of_isHorizontal x hy₀, S.inner_G_right, S.G_J_eq_H]
    rw [hneg_l, inner_neg_left, S.inner_G_right x y₀ z₀] at hG
    rw [hGz, h3] at hH
    linarith
  have hdσ_U : ∀ a, S.extDerivSigma x (S.U x) (S.G x a) = 0 := fun a ↦ by
    rw [S.extDerivSigma_U_left, S.v_G, zero_mul]
  have hdσ_V : ∀ a, S.extDerivSigma x (S.V x) (S.G x a) = 0 := fun a ↦ by
    rw [S.extDerivSigma_V_left, S.u_G, neg_zero, zero_mul]
  have hdσ_UH : ∀ a, S.extDerivSigma x (S.U x) (S.H x a) = 0 := fun a ↦ by
    rw [S.extDerivSigma_U_left, S.v_H, zero_mul]
  have hdσ_VH : ∀ a, S.extDerivSigma x (S.V x) (S.H x a) = 0 := fun a ↦ by
    rw [S.extDerivSigma_V_left, S.u_H, neg_zero, zero_mul]
  conv_lhs => rw [S.eq_horizProj_add_vert x y, S.eq_horizProj_add_vert x z]
  simp only [map_add, map_smul, S.covDerivJ_U_eq_zero, S.covDerivJ_V_eq_zero,
    smul_zero, add_zero, inner_add_right, inner_smul_right]
  have hU_r : ⟪S.covDerivJ x w (S.horizProj x y), S.U x⟫ = 0 := by
    rw [S.inner_covDerivJ_left, S.covDerivJ_U_eq_zero, inner_zero_right, neg_zero]
  have hV_r : ⟪S.covDerivJ x w (S.horizProj x y), S.V x⟫ = 0 := by
    rw [S.inner_covDerivJ_left, S.covDerivJ_V_eq_zero, inner_zero_right, neg_zero]
  rw [hU_r, hV_r, hJ_horiz (S.isHorizontal_horizProj x y) (S.isHorizontal_horizProj x z),
    S.G_horizProj, S.H_horizProj]
  conv_rhs => rw [S.eq_horizProj_add_vert x z]
  simp only [S.extDerivSigma_add_left, S.extDerivSigma_smul_left, hdσ_U, hdσ_V, hdσ_UH, hdσ_VH,
    inner_add_right, inner_smul_right, S.inner_U_right, S.inner_V_right, S.u_G, S.v_G, S.u_H, S.v_H]
  ring

/-- Foreman's identity on horizontal vectors of a normal complex contact metric manifold:
`dσ(y, z) = 2 ⟪J y, z⟫ + ⟪(∇_U J)(G y), z⟫`. -/
theorem extDerivSigma_horiz_eq_foreman [S.IsComplexContactMetric] [S.IsKorkmazNormal]
    (x : M) {y z : TangentSpace I x} (hy : S.IsHorizontal x y) :
    S.extDerivSigma x y z = 2 * ⟪S.J x y, z⟫ + ⟪S.covDerivJ x (S.U x) (S.G x y), z⟫ := by
  have h := S.inner_covDerivJ_eq x (S.U x) (S.G x y) z
  rw [S.u_U, S.v_U, S.G_sq_of_isHorizontal x hy, S.H_G_of_isHorizontal x hy] at h
  have hneg : S.extDerivSigma x z (-y) = S.extDerivSigma x y z := by
    have h' : -y = (-1 : ℝ) • y := by simp
    rw [h', S.extDerivSigma_smul_right, S.extDerivSigma_antisymm]; ring
  rw [hneg] at h; linarith

end Forward

end ComplexAlmostContactMetricStructure

end TauCeti.Manifold
