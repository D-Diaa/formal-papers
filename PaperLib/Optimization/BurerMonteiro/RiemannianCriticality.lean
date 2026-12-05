module

public import PaperLib.Optimization.BurerMonteiro.SubmanifoldRegularity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Riemannian Gradient, Dual Slack, Riemannian Hessian, and Criticality Conditions

Orthogonal tangent projector, Lagrange multipliers, dual slack certificate, Riemannian gradient and
Hessian, and first- and second-order criticality conditions on regular Burer–Monteiro manifolds:

- `Optimization.bmTangentProj`, `Optimization.bmMultipliers`, `Optimization.bmDualSlack`.
- `Optimization.bmGrad`, `Optimization.bmHess`, and ambient connection derivative
  `Optimization.hasDerivAt_bmGrad_and_proj_eq_bmHess`.
- `Optimization.IsFirstOrderCritical`, `Optimization.IsSecondOrderCritical`, and local-minimum
  necessity `Optimization.isSecondOrderCritical_of_isLocalMin`.

## Main declarations

- `Optimization.bmTangentProj`, `Optimization.bmTangentProj_mem_and_self_adjoint`,
  `Optimization.bmMultipliers`, `Optimization.bmDualSlack`.
- `Optimization.bmGrad`, `Optimization.bmGrad_eq_two_smul_bmDualSlack_mul`,
  `Optimization.bmHess`, `Optimization.bmHess_self_adjoint_and_quad`,
  `Optimization.hasDerivAt_bmGrad_and_proj_eq_bmHess`.
- `Optimization.IsFirstOrderCritical`,
  `Optimization.isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero`,
  `Optimization.IsSecondOrderCritical`,
  `Optimization.isSecondOrderCritical_iff_bmDualSlack_quad_nonneg`,
  `Optimization.isSecondOrderCritical_of_isLocalMin`,
  `Optimization.isSecondOrderCritical_of_isMinOn`.
-/

@[expose] public section

open Matrix Set Filter Topology Metric
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Optimization

section FrobeniusHelpers

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_real_inner_smul_left (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r A B

private lemma frobenius_real_inner_smul_right (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

end FrobeniusHelpers

section ProjectorAndDualSlack
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
/-- Orthogonal projection operator $\mathrm{Proj}_Y : \mathbb{R}^{\iota \times \tau} \to
\mathbb{R}^{\iota \times \tau}$ onto the linearized tangent space `bmLinearizedTangent A Y`:
$\mathrm{Proj}_Y(Z) = Z - \mathcal{A}^*(G(Y)^{-1}\mathcal{A}(Z Y^\top)) Y$. -/
noncomputable def bmTangentProj (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    Matrix ι τ ℝ →ₗ[ℝ] Matrix ι τ ℝ where
  toFun Z := by
    classical
    exact Z - bmNormalMap A Y ((bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (Z * Yᵀ))
  map_add' Z₁ Z₂ := by
    classical
    rw [Matrix.add_mul, sdpLinearMap_add, mulVec_add, map_add]
    abel
  map_smul' c Z := by
    classical
    simp only [RingHom.id_apply, Matrix.smul_mul, sdpLinearMap_smul, mulVec_smul, map_smul,
      smul_sub]

theorem bmTangentProj_def [DecidableEq κ] (A : κ → Matrix ι ι ℝ) (Y Z : Matrix ι τ ℝ) :
    bmTangentProj A Y Z =
      Z - bmNormalMap A Y ((bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (Z * Yᵀ)) := by
  simp only [bmTangentProj, LinearMap.coe_mk, AddHom.coe_mk]
  convert rfl

@[simp, grind =]
theorem bmTangentProj_apply [DecidableEq κ] (A : κ → Matrix ι ι ℝ) (Y Z : Matrix ι τ ℝ) :
    bmTangentProj A Y Z =
      Z - bmNormalMap A Y ((bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (Z * Yᵀ)) :=
  bmTangentProj_def A Y Z

/-- **Projector properties**: at any regular point (`IsRegularBMPoint A Y`) with symmetric $A_k$,
`bmTangentProj A Y` maps into `bmLinearizedTangent A Y`, acts as the identity on
`bmLinearizedTangent A Y`, vanishes on `bmNormalSpace A Y`, and is self-adjoint with respect to the
Frobenius inner product. -/
theorem bmTangentProj_mem_and_self_adjoint {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) :
    (∀ Z : Matrix ι τ ℝ, bmTangentProj A Y Z ∈ bmLinearizedTangent A Y) ∧
      (∀ V ∈ bmLinearizedTangent A Y, bmTangentProj A Y V = V) ∧
      (∀ w : κ → ℝ, bmTangentProj A Y (bmNormalMap A Y w) = 0) ∧
      (∀ Z₁ Z₂ : Matrix ι τ ℝ,
        ⟪bmTangentProj A Y Z₁, Z₂⟫_ℝ = ⟪Z₁, bmTangentProj A Y Z₂⟫_ℝ) := by
  classical
  let G := bmGramMatrix A Y
  have hG_pd : G.PosDef := (isRegularBMPoint_iff_posDef_bmGramMatrix A Y).mp hreg
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hmem : ∀ Z : Matrix ι τ ℝ, bmTangentProj A Y Z ∈ bmLinearizedTangent A Y := fun Z ↦ by
    rw [(mem_bmLinearizedTangent_iff_normal_orth hA Y _).1, bmTangentProj_apply,
      Matrix.sub_mul, sdpLinearMap_sub, bmNormalMap_apply, Matrix.mul_assoc,
      ← (bmGramMatrix_quad_and_mulVec hA Y _).2, mulVec_mulVec,
      mul_nonsing_inv G hG_unit, one_mulVec, sub_self]
  have hid : ∀ V ∈ bmLinearizedTangent A Y, bmTangentProj A Y V = V := fun V hV ↦ by
    have h0 : sdpLinearMap A (V * Yᵀ) = 0 :=
      (mem_bmLinearizedTangent_iff_normal_orth hA Y V).1.mp hV
    rw [bmTangentProj_apply, h0, mulVec_zero, map_zero, sub_zero]
  have hnorm_zero : ∀ w : κ → ℝ, bmTangentProj A Y (bmNormalMap A Y w) = 0 := fun w ↦ by
    rw [bmTangentProj_def, bmNormalMap_apply]
    change bmNormalMap A Y w - bmNormalMap A Y (G⁻¹ *ᵥ
      sdpLinearMap A ((sdpAdjoint A w * Y) * Yᵀ)) = 0
    rw [Matrix.mul_assoc, ← (bmGramMatrix_quad_and_mulVec hA Y w).2, mulVec_mulVec,
      nonsing_inv_mul G hG_unit, one_mulVec, sub_self]
  refine ⟨hmem, hid, hnorm_zero, fun Z₁ Z₂ ↦ ?_⟩
  let P₁ := bmTangentProj A Y Z₁
  let P₂ := bmTangentProj A Y Z₂
  let N₁ := bmNormalMap A Y (G⁻¹ *ᵥ sdpLinearMap A (Z₁ * Yᵀ))
  let N₂ := bmNormalMap A Y (G⁻¹ *ᵥ sdpLinearMap A (Z₂ * Yᵀ))
  have hZ₁ : Z₁ = P₁ + N₁ := by
    change Z₁ = (Z₁ - N₁) + N₁; abel
  have hZ₂ : Z₂ = P₂ + N₂ := by
    change Z₂ = (Z₂ - N₂) + N₂; abel
  have horth₁ : ⟪P₁, N₂⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (mem_bmLinearizedTangent_iff_normal_orth hA Y P₁).2.2.mp (hmem Z₁) N₂ ⟨_, rfl⟩
  have horth₂ : ⟪N₁, P₂⟫_ℝ = 0 :=
    (mem_bmLinearizedTangent_iff_normal_orth hA Y P₂).2.2.mp (hmem Z₂) N₁ ⟨_, rfl⟩
  calc ⟪P₁, Z₂⟫_ℝ = ⟪P₁, P₂ + N₂⟫_ℝ := by rw [← hZ₂]
    _ = ⟪P₁, P₂⟫_ℝ + ⟪P₁, N₂⟫_ℝ := inner_add_right P₁ P₂ N₂
    _ = ⟪P₁, P₂⟫_ℝ + ⟪N₁, P₂⟫_ℝ := by rw [horth₁, horth₂]
    _ = ⟪P₁ + N₁, P₂⟫_ℝ := (inner_add_left P₁ N₁ P₂).symm
    _ = ⟪Z₁, P₂⟫_ℝ := by rw [← hZ₁]

/-- Least-squares Lagrange multiplier map $\mu(Y) = G(Y)^{-1}\mathcal{A}(C Y Y^\top)$ defined on
all matrices $Y \in \mathbb{R}^{\iota \times \tau}$. -/
noncomputable def bmMultipliers (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    κ → ℝ := by
  classical
  exact (bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (C * (Y * Yᵀ))

theorem bmMultipliers_def [DecidableEq κ] (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) :
    bmMultipliers A C Y = (bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (C * (Y * Yᵀ)) := by
  unfold bmMultipliers
  convert rfl

/-- Dual slack certificate matrix
$S(Y) = C - \mathcal{A}^*(\mu(Y)) \in \mathbb{R}^{\iota \times \iota}$. -/
noncomputable def bmDualSlack (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) : Matrix ι ι ℝ :=
  C - sdpAdjoint A (bmMultipliers A C Y)

theorem bmDualSlack_def (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    bmDualSlack A C Y = C - sdpAdjoint A (bmMultipliers A C Y) := rfl

/-- Symmetry of the dual slack matrix $S(Y)$ when $A_k$ and $C$ are symmetric. -/
theorem isSymm_bmDualSlack {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    {C : Matrix ι ι ℝ} (hC : C.IsSymm) (Y : Matrix ι τ ℝ) :
    (bmDualSlack A C Y).IsSymm :=
  hC.sub (isSymm_sdpAdjoint hA _)

/-- Under regularity (`IsRegularBMPoint A Y`) and symmetric $A_k$, $\mu(Y)$ solves the normal
equation $\mathcal{A}(\mathcal{A}^*(\mu(Y)) Y Y^\top) = \mathcal{A}(C Y Y^\top)$. -/
theorem sdpLinearMap_sdpAdjoint_bmMultipliers {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (C : Matrix ι ι ℝ) {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) :
    sdpLinearMap A (sdpAdjoint A (bmMultipliers A C Y) * (Y * Yᵀ)) =
      sdpLinearMap A (C * (Y * Yᵀ)) := by
  classical
  have hG_pd : (bmGramMatrix A Y).PosDef :=
    (isRegularBMPoint_iff_posDef_bmGramMatrix A Y).mp hreg
  have hG_unit : IsUnit (bmGramMatrix A Y).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  rw [← (bmGramMatrix_quad_and_mulVec hA Y _).2]
  have hmu : bmMultipliers A C Y = (bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (C * (Y * Yᵀ)) := rfl
  rw [hmu, mulVec_mulVec, mul_nonsing_inv _ hG_unit, one_mulVec]
end ProjectorAndDualSlack
section HeterogeneousProductInvariance
/-- **Heterogeneous Gram-matrix invariance**: if $Y_1 \in \mathbb{R}^{\iota \times \tau_1}$ and
$Y_2 \in \mathbb{R}^{\iota \times \tau_2}$ satisfy $Y_1 Y_1^\top = Y_2 Y_2^\top$, then
`bmGramMatrix A Y₁ = bmGramMatrix A Y₂`. -/
theorem bmGramMatrix_eq_of_mul_transpose_eq {ι κ τ₁ τ₂ : Type*} [Fintype ι] [Fintype τ₁]
    [Fintype τ₂] (A : κ → Matrix ι ι ℝ) {Y₁ : Matrix ι τ₁ ℝ} {Y₂ : Matrix ι τ₂ ℝ}
    (hYY : Y₁ * Y₁ᵀ = Y₂ * Y₂ᵀ) :
    bmGramMatrix A Y₁ = bmGramMatrix A Y₂ := by
  ext i j
  rw [bmGramMatrix_apply, bmGramMatrix_apply,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, transpose_mul, Matrix.mul_assoc Y₁ᵀ, Matrix.mul_assoc Y₂ᵀ,
    trace_mul_comm Y₁ᵀ, trace_mul_comm Y₂ᵀ]
  simp only [Matrix.mul_assoc, hYY]

/-- Regularity `IsRegularBMPoint A Y` depends only on the Gram product $Y Y^\top$. -/
theorem isRegularBMPoint_iff_of_mul_transpose_eq {ι κ τ₁ τ₂ : Type*} [Fintype ι] [Finite κ]
    [Fintype τ₁] [Fintype τ₂] (A : κ → Matrix ι ι ℝ) {Y₁ : Matrix ι τ₁ ℝ} {Y₂ : Matrix ι τ₂ ℝ}
    (hYY : Y₁ * Y₁ᵀ = Y₂ * Y₂ᵀ) :
    IsRegularBMPoint A Y₁ ↔ IsRegularBMPoint A Y₂ := by
  rw [isRegularBMPoint_iff_posDef_bmGramMatrix, isRegularBMPoint_iff_posDef_bmGramMatrix,
    bmGramMatrix_eq_of_mul_transpose_eq A hYY]

/-- Multiplier invariance $\mu(Y_1) = \mu(Y_2)$ whenever $Y_1 Y_1^\top = Y_2 Y_2^\top$. -/
theorem bmMultipliers_eq_of_mul_transpose_eq {ι κ τ₁ τ₂ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ₁] [Fintype τ₂] (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    {Y₁ : Matrix ι τ₁ ℝ} {Y₂ : Matrix ι τ₂ ℝ} (hYY : Y₁ * Y₁ᵀ = Y₂ * Y₂ᵀ) :
    bmMultipliers A C Y₁ = bmMultipliers A C Y₂ := by
  classical
  have h1 : bmMultipliers A C Y₁ = (bmGramMatrix A Y₁)⁻¹ *ᵥ sdpLinearMap A (C * (Y₁ * Y₁ᵀ)) := rfl
  have h2 : bmMultipliers A C Y₂ = (bmGramMatrix A Y₂)⁻¹ *ᵥ sdpLinearMap A (C * (Y₂ * Y₂ᵀ)) := rfl
  rw [h1, h2, bmGramMatrix_eq_of_mul_transpose_eq A hYY, hYY]

/-- Dual slack invariance $S(Y_1) = S(Y_2)$ whenever $Y_1 Y_1^\top = Y_2 Y_2^\top$. -/
theorem bmDualSlack_eq_of_mul_transpose_eq {ι κ τ₁ τ₂ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ₁] [Fintype τ₂] (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    {Y₁ : Matrix ι τ₁ ℝ} {Y₂ : Matrix ι τ₂ ℝ} (hYY : Y₁ * Y₁ᵀ = Y₂ * Y₂ᵀ) :
    bmDualSlack A C Y₁ = bmDualSlack A C Y₂ := by
  rw [bmDualSlack_def, bmDualSlack_def, bmMultipliers_eq_of_mul_transpose_eq A C hYY]
end HeterogeneousProductInvariance
section GradAndHess
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
/-- Riemannian gradient $\mathrm{grad}\,f(Y) = \mathrm{Proj}_Y(2 C Y) \in
\mathbb{R}^{\iota \times \tau}$ of the Burer–Monteiro objective $f(Y) = \langle C Y, Y \rangle$. -/
noncomputable def bmGrad (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) : Matrix ι τ ℝ :=
  bmTangentProj A Y ((2 : ℝ) • (C * Y))

theorem bmGrad_def (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    bmGrad A C Y = bmTangentProj A Y ((2 : ℝ) • (C * Y)) := rfl

/-- Closed-form gradient identity $\mathrm{grad}\,f(Y) = 2 S(Y) Y$. -/
theorem bmGrad_eq_two_smul_bmDualSlack_mul (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) :
    bmGrad A C Y = (2 : ℝ) • (bmDualSlack A C Y * Y) := by
  classical
  have hg : bmGrad A C Y = (2 : ℝ) • (C * Y) -
      bmNormalMap A Y ((bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (((2 : ℝ) • (C * Y)) * Yᵀ)) := rfl
  have hmu : bmMultipliers A C Y = (bmGramMatrix A Y)⁻¹ *ᵥ sdpLinearMap A (C * (Y * Yᵀ)) := rfl
  rw [hg, Matrix.smul_mul, Matrix.mul_assoc C Y Yᵀ, sdpLinearMap_smul, mulVec_smul, map_smul,
    ← smul_sub, ← hmu, bmNormalMap_apply, ← Matrix.sub_mul, ← bmDualSlack_def]

/-- Under regularity and symmetric $A_k$, `bmGrad A C Y` lies in `bmLinearizedTangent A Y`. -/
theorem bmGrad_mem_bmLinearizedTangent {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (C : Matrix ι ι ℝ) {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) :
    bmGrad A C Y ∈ bmLinearizedTangent A Y :=
  (bmTangentProj_mem_and_self_adjoint hA hreg).1 _

/-- Pairing identity $\langle \mathrm{grad}\,f(Y), Y \rangle_F = 2 \mathrm{tr}(S(Y) Y Y^\top)$ and
squared-norm identity $\|\mathrm{grad}\,f(Y)\|_F^2 = 4 \mathrm{tr}(S(Y)^2 Y Y^\top)$ for symmetric
$A_k$ and $C$. -/
theorem inner_and_norm_sq_bmGrad {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    {C : Matrix ι ι ℝ} (hC : C.IsSymm) (Y : Matrix ι τ ℝ) :
    ⟪bmGrad A C Y, Y⟫_ℝ = 2 * (bmDualSlack A C Y * (Y * Yᵀ)).trace ∧
      ‖bmGrad A C Y‖ ^ 2 =
        4 * ((bmDualSlack A C Y * bmDualSlack A C Y) * (Y * Yᵀ)).trace := by
  have hS : (bmDualSlack A C Y).IsSymm := isSymm_bmDualSlack hA hC Y
  refine ⟨?_, ?_⟩
  · rw [bmGrad_eq_two_smul_bmDualSlack_mul, frobenius_real_inner_smul_left,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, hS.eq, Matrix.mul_assoc Yᵀ, trace_mul_comm Yᵀ, Matrix.mul_assoc]
  · rw [← real_inner_self_eq_norm_sq, bmGrad_eq_two_smul_bmDualSlack_mul,
      frobenius_real_inner_smul_left, frobenius_real_inner_smul_right,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, hS.eq]
    have htr : (Yᵀ * bmDualSlack A C Y * (bmDualSlack A C Y * Y)).trace =
        ((bmDualSlack A C Y * bmDualSlack A C Y) * (Y * Yᵀ)).trace := by
      rw [Matrix.mul_assoc Yᵀ, trace_mul_comm Yᵀ]
      simp only [Matrix.mul_assoc]
    rw [htr]; ring

/-- Frobenius norm invariance $\|\mathrm{grad}\,f(Y_1)\|_F = \|\mathrm{grad}\,f(Y_2)\|_F$ whenever
$Y_1 Y_1^\top = Y_2 Y_2^\top$ (even across distinct column types $\tau_1, \tau_2$). -/
theorem norm_bmGrad_eq_of_mul_transpose_eq {τ₁ τ₂ : Type*} [Fintype τ₁] [Fintype τ₂]
    {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) {C : Matrix ι ι ℝ} (hC : C.IsSymm)
    {Y₁ : Matrix ι τ₁ ℝ} {Y₂ : Matrix ι τ₂ ℝ} (hYY : Y₁ * Y₁ᵀ = Y₂ * Y₂ᵀ) :
    ‖bmGrad A C Y₁‖ = ‖bmGrad A C Y₂‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [(inner_and_norm_sq_bmGrad hA hC Y₁).2, (inner_and_norm_sq_bmGrad hA hC Y₂).2,
    bmDualSlack_eq_of_mul_transpose_eq A C hYY, hYY]

/-- Riemannian Hessian operator $\mathrm{Hess}\,f(Y)[\dot{Y}] = 2\,\mathrm{Proj}_Y(S(Y)\dot{Y})$. -/
noncomputable def bmHess (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) : Matrix ι τ ℝ →ₗ[ℝ] Matrix ι τ ℝ where
  toFun V := (2 : ℝ) • bmTangentProj A Y (bmDualSlack A C Y * V)
  map_add' V₁ V₂ := by rw [Matrix.mul_add, map_add, smul_add]
  map_smul' c V := by simp only [RingHom.id_apply, Matrix.mul_smul, map_smul, smul_comm (2 : ℝ) c]

theorem bmHess_def (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) (Y V : Matrix ι τ ℝ) :
    bmHess A C Y V = (2 : ℝ) • bmTangentProj A Y (bmDualSlack A C Y * V) := rfl

@[grind =]
theorem bmHess_apply (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) (Y V : Matrix ι τ ℝ) :
    bmHess A C Y V = (2 : ℝ) • bmTangentProj A Y (bmDualSlack A C Y * V) := rfl

/-- Under regularity and symmetric $A_k$, `bmHess A C Y` maps into `bmLinearizedTangent A Y`. -/
theorem bmHess_mem_bmLinearizedTangent {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (C : Matrix ι ι ℝ) {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) (V : Matrix ι τ ℝ) :
    bmHess A C Y V ∈ bmLinearizedTangent A Y :=
  (bmLinearizedTangent A Y).smul_mem 2 ((bmTangentProj_mem_and_self_adjoint hA hreg).1 _)

/-- **Riemannian Hessian symmetry and quadratic form**: under regularity and symmetric $A_k, C$,
`bmHess A C Y` is symmetric on `bmLinearizedTangent A Y` and satisfies
$\langle V, \mathrm{Hess}\,f(Y)[V] \rangle_F = 2 \langle V, S(Y) V \rangle_F =
2\,\mathrm{tr}(V^\top S(Y) V)$ for every $V \in \mathrm{bmLinearizedTangent}\;A\;Y$. -/
theorem bmHess_self_adjoint_and_quad {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    {C : Matrix ι ι ℝ} (hC : C.IsSymm) {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) :
    (∀ U ∈ bmLinearizedTangent A Y, ∀ V ∈ bmLinearizedTangent A Y,
      ⟪U, bmHess A C Y V⟫_ℝ = ⟪bmHess A C Y U, V⟫_ℝ) ∧
    (∀ V ∈ bmLinearizedTangent A Y,
      ⟪V, bmHess A C Y V⟫_ℝ = 2 * ⟪V, bmDualSlack A C Y * V⟫_ℝ ∧
      ⟪V, bmHess A C Y V⟫_ℝ = 2 * (Vᵀ * (bmDualSlack A C Y * V)).trace) := by
  have hproj := bmTangentProj_mem_and_self_adjoint hA hreg
  have hS : (bmDualSlack A C Y).IsSymm := isSymm_bmDualSlack hA hC Y
  have hbilin : ∀ U ∈ bmLinearizedTangent A Y, ∀ V : Matrix ι τ ℝ,
      ⟪U, bmHess A C Y V⟫_ℝ = 2 * ⟪U, bmDualSlack A C Y * V⟫_ℝ := fun U hU V ↦ by
    rw [bmHess_apply, frobenius_real_inner_smul_right, ← hproj.2.2.2 U (bmDualSlack A C Y * V),
      hproj.2.1 U hU]
  refine ⟨fun U hU V hV ↦ ?_, fun V hV ↦ ⟨hbilin V hV V, ?_⟩⟩
  · have hcomm : ⟪bmHess A C Y U, V⟫_ℝ = ⟪V, bmHess A C Y U⟫_ℝ := real_inner_comm _ _
    rw [hcomm, hbilin U hU V, hbilin V hV U]
    congr 1
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
    calc (Uᵀ * (bmDualSlack A C Y * V)).trace
        = ((Uᵀ * (bmDualSlack A C Y * V))ᵀ).trace := (trace_transpose _).symm
      _ = (Vᵀ * (bmDualSlack A C Y)ᵀ * U).trace := by
          rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = (Vᵀ * (bmDualSlack A C Y * U)).trace := by rw [hS.eq, Matrix.mul_assoc]
  · rw [hbilin V hV V, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
end GradAndHess
section ConnectionDerivativeAndPullback
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
private lemma tendsto_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {l : Filter ℝ}
    {g : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun t ↦ ∑ a ∈ s, f a t) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma hasDerivAt_matrix_inv [DecidableEq κ] {G : ℝ → Matrix κ κ ℝ} {G' : Matrix κ κ ℝ}
    (hG : HasDerivAt G G' 0) (hunit : IsUnit (G 0).det) :
    HasDerivAt (fun t ↦ (G t)⁻¹) (-(G 0)⁻¹ * G' * (G 0)⁻¹) 0 := by
  have hcontG : ContinuousAt G 0 := hG.continuousAt
  have hdet0 : (G 0).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  have hcont_det : ContinuousAt (fun t ↦ (G t).det) 0 :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hcontG
  have hev_det : ∀ᶠ t in 𝓝 (0 : ℝ), (G t).det ≠ 0 :=
    hcont_det.eventually_ne hdet0
  have hcont_inv : ContinuousAt (fun t ↦ (G t)⁻¹) 0 := by
    have heq : (fun t ↦ (G t)⁻¹) =ᶠ[𝓝 0] fun t ↦ ((G t).det)⁻¹ • (G t).adjugate :=
      hev_det.mono fun t _ ↦ by dsimp only; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousAt.congr ?_ heq.symm
    exact (hcont_det.inv₀ hdet0).smul
      ((Continuous.matrix_adjugate continuous_id).continuousAt.comp hcontG)
  rw [hasDerivAt_matrix_iff]
  have hentryG := hasDerivAt_matrix_iff.mp hG
  intro i j
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslopeG : ∀ a b : κ,
      Tendsto (fun t : ℝ ↦ t⁻¹ * (G t a b - G 0 a b)) (𝓝[≠] 0) (𝓝 (G' a b)) := fun a b ↦ by
    simpa [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (hentryG a b)
  let rhs : ℝ → ℝ := fun t ↦
    ∑ a : κ, ∑ b : κ, -((G t)⁻¹ i a * (t⁻¹ * (G t a b - G 0 a b)) * (G 0)⁻¹ b j)
  have htend_rhs : Tendsto rhs (𝓝[≠] 0) (𝓝 ((-(G 0)⁻¹ * G' * (G 0)⁻¹) i j)) := by
    have htarget : (-(G 0)⁻¹ * G' * (G 0)⁻¹) i j =
        ∑ a : κ, ∑ b : κ, -((G 0)⁻¹ i a * G' a b * (G 0)⁻¹ b j) := by
      simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul, neg_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_neg_distrib]
    rw [htarget]
    refine tendsto_sum_real _ fun a _ ↦ tendsto_sum_real _ fun b _ ↦ ?_
    have hc_inv : Tendsto (fun t ↦ (G t)⁻¹ i a) (𝓝[≠] 0) (𝓝 ((G 0)⁻¹ i a)) :=
      ((continuous_id.matrix_elem i a).continuousAt.comp hcont_inv).tendsto.mono_left
        nhdsWithin_le_nhds
    exact ((hc_inv.mul (hslopeG a b)).mul_const ((G 0)⁻¹ b j)).neg
  refine htend_rhs.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev_det] with t ht
  have hu : IsUnit (G t).det := isUnit_iff_ne_zero.mpr ht
  have hmat_id : (G t)⁻¹ - (G 0)⁻¹ = -(G t)⁻¹ * (G t - G 0) * (G 0)⁻¹ := by
    have h1 : (G t)⁻¹ * G 0 * (G 0)⁻¹ = (G t)⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv _ hunit, Matrix.mul_one]
    have h2 : (G t)⁻¹ * G t * (G 0)⁻¹ = (G 0)⁻¹ := by
      rw [nonsing_inv_mul _ hu, Matrix.one_mul]
    calc (G t)⁻¹ - (G 0)⁻¹
        = (G t)⁻¹ * G 0 * (G 0)⁻¹ - (G t)⁻¹ * G t * (G 0)⁻¹ := by rw [h1, h2]
      _ = -(G t)⁻¹ * (G t - G 0) * (G 0)⁻¹ := by
          ext a b
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
            Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [zero_add, smul_eq_mul, rhs]
  have hij := congr_fun (congr_fun hmat_id i) j
  rw [Matrix.sub_apply] at hij
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.sub_apply, Finset.sum_mul,
    Finset.mul_sum, neg_mul, mul_neg, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Riemannian connection formula for `bmHess`**: along any differentiable ambient curve
$\gamma : \mathbb{R} \to \mathbb{R}^{\iota \times \tau}$ with $\gamma(0) = Y$ and
$\gamma'(0) = V$ at a regular point $Y$ (`IsRegularBMPoint A Y`) with symmetric $A_k$, the
multiplier curve $t \mapsto \mu(\gamma(t))$ and gradient curve
$t \mapsto \mathrm{grad}\,f(\gamma(t))$
are differentiable at $0$, and projecting $\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t=0}
\mathrm{grad}\,f(\gamma(t))$ onto `bmLinearizedTangent A Y` yields `bmHess A C Y V`. -/
theorem hasDerivAt_bmGrad_and_proj_eq_bmHess {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (C : Matrix ι ι ℝ) {Y V : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y)
    {γ : ℝ → Matrix ι τ ℝ} (hγ0 : γ 0 = Y) (hγ : HasDerivAt γ V 0) :
    ∃ μdot : κ → ℝ,
      HasDerivAt (fun t ↦ bmMultipliers A C (γ t)) μdot 0 ∧
      HasDerivAt (fun t ↦ bmGrad A C (γ t))
        ((2 : ℝ) • (bmDualSlack A C Y * V - bmNormalMap A Y μdot)) 0 ∧
      bmTangentProj A Y ((2 : ℝ) • (bmDualSlack A C Y * V - bmNormalMap A Y μdot)) =
        bmHess A C Y V := by
  classical
  have hγ_ent := hasDerivAt_matrix_iff.mp hγ
  let G : ℝ → Matrix κ κ ℝ := fun t ↦ bmGramMatrix A (γ t)
  have hG0 : G 0 = bmGramMatrix A Y := by rw [← hγ0]
  have hG_unit : IsUnit (G 0).det := by
    rw [hG0]
    exact isUnit_iff_ne_zero.mpr
      ((isRegularBMPoint_iff_posDef_bmGramMatrix A Y).mp hreg).det_pos.ne'
  have hAγ : ∀ (k : κ) (i : ι) (r : τ),
      HasDerivAt (fun t ↦ (A k * γ t) i r) ((A k * V) i r) 0 := fun k i r ↦ by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ ↦ (hγ_ent j r).const_mul (A k i j)
  let G' : Matrix κ κ ℝ := Matrix.of fun i j ↦
    ⟪A i * V, A j * Y⟫_ℝ + ⟪A i * Y, A j * V⟫_ℝ
  have hG_deriv : HasDerivAt G G' 0 := by
    rw [hasDerivAt_matrix_iff]
    intro i j
    simp only [G, G', bmGramMatrix_apply, of_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    have hd := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
        (hAγ i a r).fun_mul (hAγ j a r)
    convert hd using 1
    simp only [hγ0, ← Finset.sum_add_distrib]
  have hGinv_deriv := hasDerivAt_matrix_inv hG_deriv hG_unit
  have hGinv_ent := hasDerivAt_matrix_iff.mp hGinv_deriv
  let u : ℝ → (κ → ℝ) := fun t ↦ sdpLinearMap A (C * (γ t * (γ t)ᵀ))
  let u' : κ → ℝ := sdpLinearMap A (C * (V * Yᵀ + Y * Vᵀ))
  have hu_deriv : ∀ k : κ, HasDerivAt (fun t ↦ u t k) (u' k) 0 := fun k ↦ by
    have hent : ∀ a b : ι,
        HasDerivAt (fun t ↦ ∑ r : τ, γ t a r * γ t b r)
          (∑ r : τ, (V a r * Y b r + Y a r * V b r)) 0 := fun a b ↦
      HasDerivAt.fun_sum fun r _ ↦ by simpa [hγ0] using (hγ_ent a r).fun_mul (hγ_ent b r)
    let B : Matrix ι ι ℝ := A k * C
    have htr : (fun t ↦ u t k) = fun t ↦
        ∑ i : ι, ∑ a : ι, B i a * ∑ r : τ, γ t a r * γ t i r := by
      ext t
      have hmul : A k * (C * (γ t * (γ t)ᵀ)) = B * (γ t * (γ t)ᵀ) :=
        (Matrix.mul_assoc (A k) C _).symm
      simp only [u, sdpLinearMap_apply, hmul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        transpose_apply]
    rw [htr]
    have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
        (hent a i).const_mul (B i a)
    convert hd using 1
    have hmul' : A k * (C * (V * Yᵀ + Y * Vᵀ)) = B * (V * Yᵀ + Y * Vᵀ) :=
      (Matrix.mul_assoc (A k) C _).symm
    simp only [u', sdpLinearMap_apply, hmul', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.add_apply, transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [← Finset.sum_add_distrib]
  let Ginv0 : Matrix κ κ ℝ := (bmGramMatrix A Y)⁻¹
  let Ginv' : Matrix κ κ ℝ := -(G 0)⁻¹ * G' * (G 0)⁻¹
  let μdot : κ → ℝ := fun i ↦ ∑ j : κ, (Ginv' i j * u 0 j + Ginv0 i j * u' j)
  have hmu_ent : ∀ i : κ, HasDerivAt (fun t ↦ bmMultipliers A C (γ t) i) (μdot i) 0 := fun i ↦ by
    have hfun : (fun t ↦ bmMultipliers A C (γ t) i) =
        fun t ↦ ∑ j : κ, (G t)⁻¹ i j * u t j := by
      ext t
      have hm : bmMultipliers A C (γ t) = (G t)⁻¹ *ᵥ u t := rfl
      rw [hm]; rfl
    rw [hfun]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have h1 := (hGinv_ent i j).fun_mul (hu_deriv j)
    have hGinv0_eq : (G 0)⁻¹ i j = Ginv0 i j := by rw [hG0]
    rw [hGinv0_eq] at h1
    exact h1
  have hmu_deriv : HasDerivAt (fun t ↦ bmMultipliers A C (γ t)) μdot 0 :=
    hasDerivAt_pi.mpr hmu_ent
  refine ⟨μdot, hmu_deriv, ?_, ?_⟩
  · rw [hasDerivAt_matrix_iff]
    intro i r
    have hfun : (fun t ↦ bmGrad A C (γ t) i r) =
        fun t ↦ 2 * (( ∑ j : ι, C i j * γ t j r) -
          ∑ k : κ, bmMultipliers A C (γ t) k * (A k * γ t) i r) := by
      ext t
      rw [bmGrad_eq_two_smul_bmDualSlack_mul, bmDualSlack_def, Matrix.sub_mul,
        ← bmNormalMap_apply, bmNormalMap_eq_sum]
      simp [Matrix.mul_apply, Matrix.sum_apply]
    rw [hfun]
    have hCγ : HasDerivAt (fun t ↦ ∑ j : ι, C i j * γ t j r)
        (∑ j : ι, C i j * V j r) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ (hγ_ent j r).const_mul (C i j)
    have hNγ : HasDerivAt (fun t ↦ ∑ k : κ, bmMultipliers A C (γ t) k * (A k * γ t) i r)
        (∑ k : κ, (μdot k * (A k * Y) i r + bmMultipliers A C Y k * (A k * V) i r)) 0 :=
      HasDerivAt.fun_sum fun k _ ↦ by
        simpa [hγ0] using (hmu_ent k).fun_mul (hAγ k i r)
    have hd := (hCγ.fun_sub hNγ).const_mul 2
    convert hd using 1
    rw [bmDualSlack_def, Matrix.sub_mul, ← bmNormalMap_apply, bmNormalMap_eq_sum,
      bmNormalMap_eq_sum]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.sum_add_distrib]
    ring
  · rw [map_smul, map_sub, (bmTangentProj_mem_and_self_adjoint hA hreg).2.2.1 μdot,
      sub_zero, bmHess_apply]

/-- **Exact normal-retraction pullback identity**: for symmetric $A_k, C$, regular feasible point
$Y \in \mathrm{bmManifold}\;A\;b\;\tau$, tangent step $\eta \in \mathrm{bmLinearizedTangent}\;A\;Y$,
and normal correction $w \in \mathbb{R}^\kappa$ with
$Y + \eta + \mathrm{bmNormalMap}\;A\;Y\;w \in \mathrm{bmManifold}\;A\;b\;\tau$,
$$f(Y + \eta + N_Y(w)) = f(Y) + \langle \mathrm{grad}\,f(Y), \eta \rangle_F +
  \frac{1}{2} \langle \eta, \mathrm{Hess}\,f(Y)[\eta] \rangle_F +
  2 \langle S(Y)\eta, N_Y(w) \rangle_F + \langle S(Y) N_Y(w), N_Y(w) \rangle_F.$$ -/
theorem bmObj_retraction_pullback_eq {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) {Y η : Matrix ι τ ℝ} {w : κ → ℝ}
    (hY : Y ∈ bmManifold A b τ) (hreg : IsRegularBMPoint A Y)
    (hη : η ∈ bmLinearizedTangent A Y)
    (hret : Y + η + bmNormalMap A Y w ∈ bmManifold A b τ) :
    bmObj C (Y + η + bmNormalMap A Y w) =
      bmObj C Y + ⟪bmGrad A C Y, η⟫_ℝ + (1 / 2 : ℝ) * ⟪η, bmHess A C Y η⟫_ℝ +
        2 * ⟪bmDualSlack A C Y * η, bmNormalMap A Y w⟫_ℝ +
        ⟪bmDualSlack A C Y * bmNormalMap A Y w, bmNormalMap A Y w⟫_ℝ := by
  let N := bmNormalMap A Y w
  let δ := η + N
  have hS : (bmDualSlack A C Y).IsSymm := isSymm_bmDualSlack hA hC Y
  have hfeas_δ : 2 • sdpLinearMap A (δ * Yᵀ) + sdpLinearMap A (δ * δᵀ) = 0 := by
    have h1 : sdpLinearMap A ((Y + δ) * (Y + δ)ᵀ) = b := by
      simpa [δ, N, add_assoc] using hret
    have hexp : (Y + δ) * (Y + δ)ᵀ = Y * Yᵀ + (δ * Yᵀ + Y * δᵀ) + δ * δᵀ := by
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
    have hsym : sdpLinearMap A (δ * Yᵀ + Y * δᵀ) = 2 • sdpLinearMap A (δ * Yᵀ) := by
      have ht : (δ * Yᵀ)ᵀ = Y * δᵀ := by rw [transpose_mul, transpose_transpose]
      rw [sdpLinearMap_add, ← ht, sdpLinearMap_transpose hA, two_nsmul]
    rw [hexp, sdpLinearMap_add, sdpLinearMap_add, hY, hsym] at h1
    ext k
    have hk := congr_fun h1 k
    simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
    linarith
  let μ := bmMultipliers A C Y
  have hmu_cancel : 2 * ⟪sdpAdjoint A μ * Y, δ⟫_ℝ + ⟪sdpAdjoint A μ * δ, δ⟫_ℝ = 0 := by
    have h1 : ⟪sdpAdjoint A μ * Y, δ⟫_ℝ = μ ⬝ᵥ sdpLinearMap A (δ * Yᵀ) := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        transpose_mul, (isSymm_sdpAdjoint hA μ).eq, Matrix.mul_assoc Yᵀ, trace_mul_comm Yᵀ,
        Matrix.mul_assoc, trace_sdpAdjoint_mul]
    have h2 : ⟪sdpAdjoint A μ * δ, δ⟫_ℝ = μ ⬝ᵥ sdpLinearMap A (δ * δᵀ) := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        transpose_mul, (isSymm_sdpAdjoint hA μ).eq, Matrix.mul_assoc δᵀ, trace_mul_comm δᵀ,
        Matrix.mul_assoc, trace_sdpAdjoint_mul]
    rw [h1, h2]
    have hd : 2 * (μ ⬝ᵥ sdpLinearMap A (δ * Yᵀ)) + μ ⬝ᵥ sdpLinearMap A (δ * δᵀ) =
        μ ⬝ᵥ (2 • sdpLinearMap A (δ * Yᵀ) + sdpLinearMap A (δ * δᵀ)) := by
      simp only [dotProduct, Pi.add_apply, two_nsmul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hd, hfeas_δ, dotProduct_zero]
  have hf_diff : bmObj C (Y + δ) - bmObj C Y =
      2 * ⟪C * Y, δ⟫_ℝ + ⟪C * δ, δ⟫_ℝ := by
    have hquad : ∀ M : Matrix ι τ ℝ, bmObj C M = ⟪C * M, M⟫_ℝ := fun M ↦ by
      rw [bmObj_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, transpose_mul, hC.eq, Matrix.mul_assoc]
    have hcomm : ⟪C * δ, Y⟫_ℝ = ⟪C * Y, δ⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
        transpose_mul, transpose_mul, hC.eq]
      calc (δᵀ * C * Y).trace = ((δᵀ * C * Y)ᵀ).trace := (trace_transpose _).symm
        _ = (Yᵀ * C * δ).trace := by
            rw [transpose_mul, transpose_mul, transpose_transpose, hC.eq, Matrix.mul_assoc]
    calc bmObj C (Y + δ) - bmObj C Y
        = (⟪C * Y, Y⟫_ℝ + ⟪C * Y, δ⟫_ℝ) + (⟪C * δ, Y⟫_ℝ + ⟪C * δ, δ⟫_ℝ) - ⟪C * Y, Y⟫_ℝ := by
          rw [hquad (Y + δ), hquad Y, Matrix.mul_add, inner_add_left,
            inner_add_right (C * Y) Y δ, inner_add_right (C * δ) Y δ]
      _ = 2 * ⟪C * Y, δ⟫_ℝ + ⟪C * δ, δ⟫_ℝ := by rw [hcomm]; ring
  have hf_S : bmObj C (Y + δ) - bmObj C Y =
      ⟪bmGrad A C Y, δ⟫_ℝ + ⟪bmDualSlack A C Y * δ, δ⟫_ℝ := by
    have h1 : 2 * ⟪C * Y, δ⟫_ℝ - 2 * ⟪sdpAdjoint A μ * Y, δ⟫_ℝ = ⟪bmGrad A C Y, δ⟫_ℝ := by
      rw [bmGrad_eq_two_smul_bmDualSlack_mul, bmDualSlack_def, Matrix.sub_mul,
        frobenius_real_inner_smul_left, inner_sub_left]
      ring
    have h2 : ⟪C * δ, δ⟫_ℝ - ⟪sdpAdjoint A μ * δ, δ⟫_ℝ = ⟪bmDualSlack A C Y * δ, δ⟫_ℝ := by
      rw [bmDualSlack_def, Matrix.sub_mul, inner_sub_left]
    linarith
  have hgrad_N : ⟪bmGrad A C Y, δ⟫_ℝ = ⟪bmGrad A C Y, η⟫_ℝ := by
    dsimp [δ]
    rw [inner_add_right]
    have horth : ⟪bmGrad A C Y, N⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (mem_bmLinearizedTangent_iff_normal_orth hA Y _).2.2.mp
        (bmGrad_mem_bmLinearizedTangent hA C hreg) N ⟨w, rfl⟩
    rw [horth, add_zero]
  have hS_quad : ⟪bmDualSlack A C Y * δ, δ⟫_ℝ =
      (1 / 2 : ℝ) * ⟪η, bmHess A C Y η⟫_ℝ + 2 * ⟪bmDualSlack A C Y * η, N⟫_ℝ +
        ⟪bmDualSlack A C Y * N, N⟫_ℝ := by
    change ⟪bmDualSlack A C Y * (η + N), η + N⟫_ℝ = _
    rw [Matrix.mul_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym_cross : ⟪bmDualSlack A C Y * N, η⟫_ℝ = ⟪bmDualSlack A C Y * η, N⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
        transpose_mul, transpose_mul, hS.eq]
      calc (Nᵀ * bmDualSlack A C Y * η).trace
          = ((Nᵀ * bmDualSlack A C Y * η)ᵀ).trace := (trace_transpose _).symm
        _ = (ηᵀ * bmDualSlack A C Y * N).trace := by
            rw [transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
    have hhess := ((bmHess_self_adjoint_and_quad hA hC hreg).2 η hη).1
    have hcomm_η : ⟪bmDualSlack A C Y * η, η⟫_ℝ = ⟪η, bmDualSlack A C Y * η⟫_ℝ :=
      real_inner_comm _ _
    linarith
  have hgoal : bmObj C (Y + η + N) = bmObj C (Y + δ) := by simp [δ, add_assoc]
  linarith
end ConnectionDerivativeAndPullback
section CriticalityAndNecessaryConditions
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
/-- **First-order critical point** of the Burer–Monteiro problem:
$Y \in \mathrm{bmManifold}\;A\;b\;\tau$
satisfying $\mathrm{grad}\,f(Y) = 0$. -/
def IsFirstOrderCritical (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) : Prop :=
  Y ∈ bmManifold A b τ ∧ bmGrad A C Y = 0

theorem isFirstOrderCritical_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) :
    IsFirstOrderCritical A b C Y = (Y ∈ bmManifold A b τ ∧ bmGrad A C Y = 0) := rfl

@[simp, grind =]
theorem isFirstOrderCritical_iff {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    {Y : Matrix ι τ ℝ} :
    IsFirstOrderCritical A b C Y ↔ Y ∈ bmManifold A b τ ∧ bmGrad A C Y = 0 := Iff.rfl

/-- Characterization of first-order criticality via $S(Y) Y = 0$. -/
theorem isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    {C : Matrix ι ι ℝ} {Y : Matrix ι τ ℝ} :
    IsFirstOrderCritical A b C Y ↔
      Y ∈ bmManifold A b τ ∧ bmDualSlack A C Y * Y = 0 := by
  rw [isFirstOrderCritical_iff, bmGrad_eq_two_smul_bmDualSlack_mul, smul_eq_zero]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.resolve_left two_ne_zero, fun h ↦ Or.inr h⟩

/-- **Second-order critical point** of the Burer–Monteiro problem: a first-order critical point $Y$
whose Riemannian Hessian is positive semidefinite on `bmLinearizedTangent A Y`. -/
def IsSecondOrderCritical (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) : Prop :=
  IsFirstOrderCritical A b C Y ∧
    ∀ V ∈ bmLinearizedTangent A Y, 0 ≤ ⟪V, bmHess A C Y V⟫_ℝ

theorem isSecondOrderCritical_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (C : Matrix ι ι ℝ)
    (Y : Matrix ι τ ℝ) :
    IsSecondOrderCritical A b C Y =
      (IsFirstOrderCritical A b C Y ∧
        ∀ V ∈ bmLinearizedTangent A Y, 0 ≤ ⟪V, bmHess A C Y V⟫_ℝ) := rfl

@[simp, grind =]
theorem isSecondOrderCritical_iff {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    {Y : Matrix ι τ ℝ} :
    IsSecondOrderCritical A b C Y ↔
      IsFirstOrderCritical A b C Y ∧
        ∀ V ∈ bmLinearizedTangent A Y, 0 ≤ ⟪V, bmHess A C Y V⟫_ℝ := Iff.rfl

/-- Characterization of second-order criticality via $S(Y) Y = 0$ and
$\forall V \in K_Y, 0 \le \mathrm{tr}(V^\top S(Y) V)$. -/
theorem isSecondOrderCritical_iff_bmDualSlack_quad_nonneg {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    {C : Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm)
    {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) :
    IsSecondOrderCritical A b C Y ↔
      Y ∈ bmManifold A b τ ∧
      bmDualSlack A C Y * Y = 0 ∧
      ∀ V ∈ bmLinearizedTangent A Y, 0 ≤ (Vᵀ * (bmDualSlack A C Y * V)).trace := by
  rw [isSecondOrderCritical_iff, isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h V hV; linarith [((bmHess_self_adjoint_and_quad hA hC hreg).2 V hV).2, h V hV]
  · intro h V hV; linarith [((bmHess_self_adjoint_and_quad hA hC hreg).2 V hV).2, h V hV]

private lemma nonneg_of_cubic_lower {a q K t₀ : ℝ} (ht₀ : 0 < t₀) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → 0 ≤ t * a + (t ^ 2 / 2) * q + K * t ^ 3) :
    0 ≤ a ∧ (a = 0 → 0 ≤ q) := by
  have ha : 0 ≤ a := by
    by_contra hlt; push Not at hlt
    have hna : 0 < -a := neg_pos.mpr hlt
    let M₂ : ℝ := |(1 / 2 : ℝ) * q| + K + 1
    have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
    let t : ℝ := min t₀ (min 1 ((-a) / (2 * M₂)))
    have ht_pos : 0 < t := lt_min ht₀ (lt_min zero_lt_one (by positivity))
    have ht_le1 : t ≤ 1 := (min_le_right t₀ _).trans (min_le_left 1 _)
    have ht_sub : t ≤ (-a) / (2 * M₂) := (min_le_right t₀ _).trans (min_le_right 1 _)
    have ht_bound : t * M₂ ≤ (-a) / 2 := by
      have hm := mul_le_mul_of_nonneg_right ht_sub hM₂_pos.le
      rwa [show (-a / (2 * M₂)) * M₂ = -a / 2 by field_simp] at hm
    have hstep := h t ht_pos (min_le_left _ _)
    have hdiv : 0 ≤ a + t * ((1 / 2 : ℝ) * q + K * t) := by
      rw [show t * a + (t ^ 2 / 2) * q + K * t ^ 3 =
        t * (a + t * ((1 / 2 : ℝ) * q + K * t)) by ring] at hstep
      exact nonneg_of_mul_nonneg_right hstep ht_pos
    have hupper : (1 / 2 : ℝ) * q + K * t ≤ M₂ := by
      have h1 := le_abs_self ((1 / 2 : ℝ) * q)
      have h2 := mul_le_mul_of_nonneg_left ht_le1 hK
      dsimp [M₂]; linarith
    linarith [mul_le_mul_of_nonneg_left hupper ht_pos.le]
  refine ⟨ha, fun ha0 ↦ ?_⟩
  by_contra hq_lt; push Not at hq_lt
  have hnq : 0 < -q := neg_pos.mpr hq_lt
  let t : ℝ := min t₀ ((-q) / (4 * (K + 1)))
  have ht_pos : 0 < t := lt_min ht₀ (by positivity)
  have hstep := h t ht_pos (min_le_left _ _)
  rw [ha0, mul_zero, zero_add] at hstep
  have hdiv : 0 ≤ q / 2 + K * t := by
    rw [show (t ^ 2 / 2) * q + K * t ^ 3 = t ^ 2 * (q / 2 + K * t) by ring] at hstep
    exact nonneg_of_mul_nonneg_right hstep (sq_pos_of_pos ht_pos)
  have ht_q : (K + 1) * t ≤ (-q) / 4 := by
    have h1 : t ≤ (-q) / (4 * (K + 1)) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K + 1)
    rwa [show (K + 1) * ((-q) / (4 * (K + 1))) = (-q) / 4 by field_simp] at hm
  nlinarith

/-- **Necessary second-order optimality conditions**: every regular local minimizer $Y$ of `bmObj C`
on `bmManifold A b τ` (with symmetric $A_k, C$) is a second-order critical point. -/
theorem isSecondOrderCritical_of_isLocalMin {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    {C : Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm)
    {Y : Matrix ι τ ℝ} (hY : Y ∈ bmManifold A b τ) (hreg : IsRegularBMPoint A Y)
    (hmin : IsLocalMinOn (bmObj C) (bmManifold A b τ) Y) :
    IsSecondOrderCritical A b C Y := by
  obtain ⟨r_loc, hr_loc, hloc⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmin)
  obtain ⟨Δ_Y, r_Y, C_Y, hΔ_pos, hr_pos, hCY_nn, hret⟩ :=
    exists_bmNormalRetraction hA hY hreg
  let M_N : ℝ := (∑ k : κ, ‖A k * Y‖) + 1
  have hMN_pos : 0 < M_N := by
    dsimp [M_N]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (A k * Y)]
  have hLN_le : ∀ w : κ → ℝ, ‖bmNormalMap A Y w‖ ≤ M_N * ‖w‖ := fun w ↦ by
    rw [bmNormalMap_eq_sum]
    calc ‖∑ k : κ, w k • (A k * Y)‖
        ≤ ∑ k : κ, ‖w k • (A k * Y)‖ := norm_sum_le _ _
      _ ≤ ∑ k : κ, ‖w‖ * ‖A k * Y‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w k) (norm_nonneg _)
      _ = (∑ k : κ, ‖A k * Y‖) * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M_N * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp [M_N]; linarith) (norm_nonneg w)
  let S := bmDualSlack A C Y
  have hray : ∀ V ∈ bmLinearizedTangent A Y,
      ∃ (t₀ K : ℝ), 0 < t₀ ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        0 ≤ t * ⟪bmGrad A C Y, V⟫_ℝ +
          (t ^ 2 / 2) * ⟪V, bmHess A C Y V⟫_ℝ + K * t ^ 3 := fun V hV ↦ by
    let B : ℝ := ‖V‖ + 1
    have hB_pos : 0 < B := by dsimp [B]; linarith [norm_nonneg V]
    let t₀ : ℝ := min (Δ_Y / B) (min (1 / (C_Y * B ^ 2 + 1)) (r_loc / (2 * B * (M_N + 1))))
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    let K : ℝ := 2 * ‖S‖ * M_N * C_Y * B ^ 3 + ‖S‖ * M_N ^ 2 * C_Y ^ 2 * B ^ 4
    refine ⟨t₀, K, ht₀_pos, by positivity, fun t ht_pos ht_le ↦ ?_⟩
    have hV_le : ‖V‖ ≤ B := by dsimp [B]; linarith
    have ht_Δ : ‖t • V‖ ≤ Δ_Y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have h1 : t ≤ Δ_Y / B := ht_le.trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hB_pos.le
      have hc : (Δ_Y / B) * B = Δ_Y := div_mul_cancel₀ Δ_Y hB_pos.ne'
      rw [hc] at h2
      exact (mul_le_mul_of_nonneg_left hV_le ht_pos.le).trans h2
    obtain ⟨w, hw_mem, _, hw_sq⟩ :=
      hret (t • V) ((bmLinearizedTangent A Y).smul_mem t hV) ht_Δ
    have hw_le : ‖w‖ ≤ C_Y * B ^ 2 * t ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow] at hw_sq
      have hsq : ‖V‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg V) hV_le 2
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)) hCY_nn
      linarith
    have ht_small : C_Y * B ^ 2 * t ≤ 1 := by
      have h1 : t ≤ 1 / (C_Y * B ^ 2 + 1) :=
        ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C_Y * B ^ 2)
      have hle1 : C_Y * B ^ 2 * (1 / (C_Y * B ^ 2 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    have hdist : dist (Y + t • V + bmNormalMap A Y w) Y < r_loc := by
      rw [dist_eq_norm, show Y + t • V + bmNormalMap A Y w - Y = t • V + bmNormalMap A Y w by abel]
      have hNw : ‖bmNormalMap A Y w‖ ≤ M_N * t * B := by
        have h1 := (hLN_le w).trans (mul_le_mul_of_nonneg_left hw_le hMN_pos.le)
        have h2 : M_N * (C_Y * B ^ 2 * t ^ 2) = M_N * t * (C_Y * B ^ 2 * t) := by ring
        rw [h2] at h1
        have h3 : M_N * t * (C_Y * B ^ 2 * t) ≤ M_N * t * 1 :=
          mul_le_mul_of_nonneg_left ht_small (by positivity)
        have h4 : M_N * t * 1 ≤ M_N * t * B :=
          mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [norm_nonneg V]) (by positivity)
        exact (h1.trans h3).trans h4
      have htv : ‖t • V‖ ≤ t * B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact mul_le_mul_of_nonneg_left hV_le ht_pos.le
      have hsum : ‖t • V + bmNormalMap A Y w‖ ≤ t * B * (M_N + 1) := by
        linarith [norm_add_le (t • V) (bmNormalMap A Y w)]
      have ht_r : t ≤ r_loc / (2 * B * (M_N + 1)) :=
        ht_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_right ht_r (by positivity : 0 ≤ B * (M_N + 1))
      have hc : (r_loc / (2 * B * (M_N + 1))) * (B * (M_N + 1)) = r_loc / 2 := by
        field_simp
      rw [hc] at hm
      linarith
    have hge : bmObj C Y ≤ bmObj C (Y + t • V + bmNormalMap A Y w) := hloc hdist hw_mem
    have hpull := bmObj_retraction_pullback_eq hA hC hY hreg
      ((bmLinearizedTangent A Y).smul_mem t hV) hw_mem
    have hlin_t : ⟪bmGrad A C Y, t • V⟫_ℝ = t * ⟪bmGrad A C Y, V⟫_ℝ :=
      frobenius_real_inner_smul_right t _ V
    have hquad_t : (1 / 2 : ℝ) * ⟪t • V, bmHess A C Y (t • V)⟫_ℝ =
        (t ^ 2 / 2) * ⟪V, bmHess A C Y V⟫_ℝ := by
      rw [map_smul, frobenius_real_inner_smul_left, frobenius_real_inner_smul_right]
      ring
    have hrem1 : 2 * ⟪S * (t • V), bmNormalMap A Y w⟫_ℝ ≤
        2 * ‖S‖ * M_N * C_Y * B ^ 3 * t ^ 3 := by
      have hcs := abs_real_inner_le_norm (S * (t • V)) (bmNormalMap A Y w)
      have hSV : ‖S * (t • V)‖ ≤ ‖S‖ * (t * B) := by
        rw [Matrix.mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul S V) ht_pos.le).trans_eq
          (by ring) |>.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hV_le ht_pos.le) (norm_nonneg S))
      have hNw : ‖bmNormalMap A Y w‖ ≤ M_N * (C_Y * B ^ 2 * t ^ 2) :=
        (hLN_le w).trans (mul_le_mul_of_nonneg_left hw_le hMN_pos.le)
      have hm := mul_le_mul hSV hNw (norm_nonneg _) (by positivity)
      linarith [(le_abs_self _).trans hcs]
    have hrem2 : ⟪S * bmNormalMap A Y w, bmNormalMap A Y w⟫_ℝ ≤
        ‖S‖ * M_N ^ 2 * C_Y ^ 2 * B ^ 4 * t ^ 3 := by
      have hcs := abs_real_inner_le_norm (S * bmNormalMap A Y w) (bmNormalMap A Y w)
      have hNw : ‖bmNormalMap A Y w‖ ≤ M_N * (C_Y * B ^ 2 * t ^ 2) :=
        (hLN_le w).trans (mul_le_mul_of_nonneg_left hw_le hMN_pos.le)
      have hSNw : ‖S * bmNormalMap A Y w‖ ≤ ‖S‖ * (M_N * (C_Y * B ^ 2 * t ^ 2)) :=
        (Matrix.frobenius_norm_mul S _).trans (mul_le_mul_of_nonneg_left hNw (norm_nonneg S))
      have hm := mul_le_mul hSNw hNw (norm_nonneg _) (by positivity)
      have hpow : ‖S‖ * (M_N * (C_Y * B ^ 2 * t ^ 2)) * (M_N * (C_Y * B ^ 2 * t ^ 2)) ≤
          ‖S‖ * M_N ^ 2 * C_Y ^ 2 * B ^ 4 * t ^ 3 := by
        have ht1 : t ≤ 1 := by
          have : C_Y * B ^ 2 * t ≤ 1 := ht_small
          have : t ≤ 1 / (C_Y * B ^ 2 + 1) :=
            ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hden : 1 ≤ C_Y * B ^ 2 + 1 := by
            have hnn : 0 ≤ C_Y * B ^ 2 := by positivity
            linarith
          exact this.trans ((div_le_one (by positivity)).mpr hden)
        have hfac : ‖S‖ * (M_N * (C_Y * B ^ 2 * t ^ 2)) * (M_N * (C_Y * B ^ 2 * t ^ 2)) =
            (‖S‖ * M_N ^ 2 * C_Y ^ 2 * B ^ 4 * t ^ 3) * t := by ring
        rw [hfac]
        exact mul_le_of_le_one_right (by positivity) ht1
      linarith [(le_abs_self _).trans hcs]
    dsimp [K]
    linarith
  have hgrad0 : bmGrad A C Y = 0 := by
    let g := bmGrad A C Y
    have hg_mem : -g ∈ bmLinearizedTangent A Y :=
      (bmLinearizedTangent A Y).neg_mem (bmGrad_mem_bmLinearizedTangent hA C hreg)
    obtain ⟨t₀, K, ht₀_pos, hK_nn, hineq⟩ := hray (-g) hg_mem
    have hnn := (nonneg_of_cubic_lower ht₀_pos hK_nn hineq).1
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at hnn
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg g])
  refine ⟨⟨hY, hgrad0⟩, fun V hV ↦ ?_⟩
  obtain ⟨t₀, K, ht₀_pos, hK_nn, hineq⟩ := hray V hV
  exact (nonneg_of_cubic_lower ht₀_pos hK_nn hineq).2 (by rw [hgrad0, inner_zero_left])

/-- Every regular global minimizer on `bmManifold A b τ` is a second-order critical point. -/
theorem isSecondOrderCritical_of_isMinOn {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    {C : Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm)
    {Y : Matrix ι τ ℝ} (hY : Y ∈ bmManifold A b τ) (hreg : IsRegularBMPoint A Y)
    (hmin : IsMinOn (bmObj C) (bmManifold A b τ) Y) :
    IsSecondOrderCritical A b C Y :=
  isSecondOrderCritical_of_isLocalMin hA hC hY hreg hmin.isLocalMinOn
end CriticalityAndNecessaryConditions
section Fin2CriticalityWitnesses
/-- **Nontrivial `Fin 2` criticality classification witness**: for the unit-sphere trace constraint
$\mathrm{tr}(X) = 1$ (`A₀ = I₂, b₀ = 1`) and diagonal cost $C = \mathrm{diag}(1, 2)$ on `Fin 2`:
1. $Y_{\min} = (1, 0)^\top$ is regular and second-order critical;
2. $Y_{\mathrm{sad}} = (0, 1)^\top$ is regular and first-order critical, yet NOT second-order
   critical;
3. $Y_{\mathrm{gen}} = (3/5, 4/5)^\top$ is regular and feasible, yet NOT first-order critical. -/
theorem exists_critical_and_noncritical_fin2 :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    let Ymin : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Ysad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let Ygen : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5]]
    IsRegularBMPoint A Ymin ∧ IsSecondOrderCritical A b C Ymin ∧
      IsRegularBMPoint A Ysad ∧ IsFirstOrderCritical A b C Ysad ∧
      ¬ IsSecondOrderCritical A b C Ysad ∧
      IsRegularBMPoint A Ygen ∧ Ygen ∈ bmManifold A b (Fin 1) ∧
      ¬ IsFirstOrderCritical A b C Ygen := by
  dsimp only
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  let Ymin : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let Ysad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let Ygen : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5]]
  have hA : ∀ k, (A k).IsSymm := fun _ ↦ isSymm_one
  have hC : C.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hreg_of_ne : ∀ Y : Matrix (Fin 2) (Fin 1) ℝ, Y ≠ 0 → IsRegularBMPoint A Y :=
      fun Y hY0 ↦ by
    rw [isRegularBMPoint_iff, Fintype.linearIndependent_iff]
    intro w hw k
    fin_cases k
    simp only [Fin.sum_univ_one, A, Matrix.one_mul] at hw
    exact (smul_eq_zero.mp hw).resolve_right hY0
  have hYmin_reg : IsRegularBMPoint A Ymin := hreg_of_ne Ymin fun h0 ↦
    one_ne_zero (α := ℝ) (by simpa [Ymin] using congr_fun (congr_fun h0 (0 : Fin 2)) (0 : Fin 1))
  have hYsad_reg : IsRegularBMPoint A Ysad := hreg_of_ne Ysad fun h0 ↦
    one_ne_zero (α := ℝ) (by simpa [Ysad] using congr_fun (congr_fun h0 (1 : Fin 2)) (0 : Fin 1))
  have hYgen_reg : IsRegularBMPoint A Ygen := hreg_of_ne Ygen fun h0 ↦ by
    have h1 : (3 / 5 : ℝ) = 0 := by
      simpa [Ygen] using congr_fun (congr_fun h0 (0 : Fin 2)) (0 : Fin 1)
    norm_num at h1
  have hYmin_mem : Ymin ∈ bmManifold A b (Fin 1) := by
    ext k; fin_cases k
    simp [sdpLinearMap_apply, A, b, Ymin, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      vecHead, Function.swap]
  have hYsad_mem : Ysad ∈ bmManifold A b (Fin 1) := by
    ext k; fin_cases k
    simp [sdpLinearMap_apply, A, b, Ysad, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      vecHead, Function.swap]
  have hYgen_mem : Ygen ∈ bmManifold A b (Fin 1) := by
    ext k; fin_cases k
    simp [sdpLinearMap_apply, A, b, Ygen, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      vecHead, Function.swap]
    norm_num
  have hYmin_min : IsMinOn (bmObj C) (bmManifold A b (Fin 1)) Ymin := fun Y hY ↦ by
    have h0 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (Y * Yᵀ)).trace = 1 := congr_fun hY 0
    simp only [one_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.mul_apply, transpose_apply] at h0
    change bmObj C Ymin ≤ bmObj C Y
    simp only [bmObj_def, C, Ymin, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.mul_apply, transpose_apply, of_apply, cons_val_zero, cons_val_one,
      Fin.isValue]
    nlinarith [sq_nonneg (Y 1 0)]
  have hYmin_socp : IsSecondOrderCritical A b C Ymin :=
    isSecondOrderCritical_of_isMinOn hA hC hYmin_mem hYmin_reg hYmin_min
  have hG_sad : bmGramMatrix A Ysad = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [bmGramMatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [A, Ysad, Fin.sum_univ_two]
  have hmu_sad : bmMultipliers A C Ysad = fun _ ↦ 2 := by
    ext k; fin_cases k
    have hm : bmMultipliers A C Ysad =
        (bmGramMatrix A Ysad)⁻¹ *ᵥ sdpLinearMap A (C * (Ysad * Ysadᵀ)) :=
      bmMultipliers_def A C Ysad
    rw [hm, hG_sad, inv_one, one_mulVec]
    simp [sdpLinearMap_apply, A, C, Ysad, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      vecHead, Function.swap]
  have hS_sad : bmDualSlack A C Ysad = Matrix.of ![![-1, 0], ![0, 0]] := by
    rw [bmDualSlack_def, hmu_sad]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, sdpAdjoint_def, A]; norm_num
  have hYsad_foc : IsFirstOrderCritical A b C Ysad := by
    rw [isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero]
    refine ⟨hYsad_mem, ?_⟩
    rw [hS_sad]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ysad, Matrix.mul_apply]
  have hYsad_not_socp : ¬ IsSecondOrderCritical A b C Ysad := by
    rw [isSecondOrderCritical_iff_bmDualSlack_quad_nonneg hA hC hYsad_reg]
    rintro ⟨_, _, hquad⟩
    have htan : Ymin ∈ bmLinearizedTangent A Ysad := by
      rw [mem_bmLinearizedTangent_iff]
      ext k; fin_cases k
      simp [sdpLinearMap_apply, A, Ymin, Ysad, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        vecHead, Function.swap]
    have hle := hquad Ymin htan
    rw [hS_sad] at hle
    simp [Ymin, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply] at hle
    norm_num at hle
  have hYgen_not_foc : ¬ IsFirstOrderCritical A b C Ygen := by
    rw [isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero]
    rintro ⟨_, hSY0⟩
    have hS_eq : bmDualSlack A C Ygen = C - bmMultipliers A C Ygen 0 • 1 := by
      rw [bmDualSlack_def, sdpAdjoint_def, Fin.sum_univ_one]
    rw [hS_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hSY0
    have h00 := congr_fun (congr_fun hSY0 (0 : Fin 2)) (0 : Fin 1)
    have h10 := congr_fun (congr_fun hSY0 (1 : Fin 2)) (0 : Fin 1)
    simp [C, Ygen] at h00 h10
    linarith
  exact ⟨hYmin_reg, hYmin_socp, hYsad_reg, hYsad_foc, hYsad_not_socp,
    hYgen_reg, hYgen_mem, hYgen_not_foc⟩
end Fin2CriticalityWitnesses
end Optimization
