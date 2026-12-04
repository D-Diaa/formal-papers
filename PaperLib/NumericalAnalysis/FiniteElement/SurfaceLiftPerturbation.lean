/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.TangentialCalculus.EvolvingSurface
public import PaperLib.NumericalAnalysis.FiniteElement.EvolvingSpace

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Surface Closest-Point Lift Perturbations and Evolving Bilinear Transport Calculus

This module develops general surface finite element closest-point lift perturbation identities,
projector and normal-discrepancy estimates, closest-point chain-rule gradient transfer formulas,
parametric evolving-patch Jacobian evolution, normal and tangential-gradient material-derivative
commutation laws, Reynolds surface transport on evolving patches, and measure-parametric bilinear
transport identities for evolving variational forms:

1. **Unit-normal & tangential-projector discrepancy algebra**: `one_sub_dotProduct_of_unitNormal`,
   `tangentProj_sub_tangentProj`, `frobenius_norm_tangentProj_sub_le`,
   `tangentProj_nh_mul_tangentProj_sub`, `sandwich_tangentProj_sub_eq_neg_vecMulVec`,
   `frobenius_norm_sandwich_tangentProj_sub_le`, and
   `sandwich_tangentProj_tensorMaterialDeriv_eq_zero` (`P * (∂^∘ P) * P = 0`).
2. **Closest-point lift error & metric-distortion decompositions and chain-rule transfer**:
   `liftGradErrorMatrix_decomp`, `tangentProj_mul_liftGradErrorMatrix_decomp`,
   `liftMetricMatrix_sub_tangentProj_decomp`, `scalarTangentialGrad_comp_map`,
   `dirVecSurfaceGrad_comp_map`, `scalarTangentialGrad_eq_liftGradMatrixInv_mulVec_comp`, and
   `dirVecSurfaceGrad_eq_comp_mul_transpose_liftGradMatrixInv`.
3. **Evolving-patch area evolution, material-gradient commutation & Reynolds transport**:
   `hasDerivAt_det_fin_two`, `hasDerivAt_metricTensor_det_evolvingPatch`,
   `hasDerivAt_surfaceAreaElement_evolvingPatch`, `hasDerivAt_unitNormal_of_orth_jacobian`,
   `vecMaterialDeriv_unitNormal_evolvingPatch`,
   `tensorMaterialDeriv_tangentProj_of_vecMaterialDeriv_normal`,
   `vecMaterialDeriv_scalarTangentialGrad_evolvingPatch`,
   `tensorMaterialDeriv_dirVecSurfaceGrad_evolvingPatch`, and `reynoldsTransport_evolvingPatch`.

## Main declarations

* `FiniteElement.SurfaceLift.one_sub_dotProduct_of_unitNormal`,
  `FiniteElement.SurfaceLift.tangentProj_sub_tangentProj`,
  `FiniteElement.SurfaceLift.frobenius_norm_tangentProj_sub_le`,
  `FiniteElement.SurfaceLift.sandwich_tangentProj_sub_eq_neg_vecMulVec`,
  `FiniteElement.SurfaceLift.frobenius_norm_sandwich_tangentProj_sub_le`,
  `FiniteElement.SurfaceLift.sandwich_tangentProj_tensorMaterialDeriv_eq_zero`: unit-normal and
  tangential-projector quadratic cancellation and material-derivative annihilation laws.
* `FiniteElement.SurfaceLift.liftGradErrorMatrix_decomp`,
  `FiniteElement.SurfaceLift.tangentProj_mul_liftGradErrorMatrix_decomp`,
  `FiniteElement.SurfaceLift.liftMetricMatrix_sub_tangentProj_decomp`,
  `FiniteElement.SurfaceLift.scalarTangentialGrad_comp_map`,
  `FiniteElement.SurfaceLift.dirVecSurfaceGrad_comp_map`,
  `FiniteElement.SurfaceLift.scalarTangentialGrad_eq_liftGradMatrixInv_mulVec_comp`,
  `FiniteElement.SurfaceLift.dirVecSurfaceGrad_eq_comp_mul_transpose_liftGradMatrixInv`: lift
  error/metric matrix decompositions and forward/inverse closest-point gradient transfer formulas.
* `FiniteElement.SurfaceLift.hasDerivAt_surfaceAreaElement_evolvingPatch`,
  `FiniteElement.SurfaceLift.vecMaterialDeriv_unitNormal_evolvingPatch`,
  `FiniteElement.SurfaceLift.tensorMaterialDeriv_tangentProj_of_vecMaterialDeriv_normal`,
  `FiniteElement.SurfaceLift.vecMaterialDeriv_scalarTangentialGrad_evolvingPatch`,
  `FiniteElement.SurfaceLift.tensorMaterialDeriv_dirVecSurfaceGrad_evolvingPatch`,
  `FiniteElement.SurfaceLift.reynoldsTransport_evolvingPatch`: evolving parametric patch Jacobian
  time-derivative, Dziuk–Kröner–Müller material-gradient commutation, and Reynolds transport.
-/

public section

open Filter Function Matrix MeasureTheory Measure Set TangentialCalculus WithLp
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace FiniteElement.SurfaceLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Unit-normal and tangential-projector discrepancy algebra -/

section ProjectorDiscrepancy

/-- **Quadratic normal-alignment identity**: for unit normal vectors `n, nh : Fin 3 → ℝ`,
`1 - n ⬝ᵥ nh = 2⁻¹ * ((n - nh) ⬝ᵥ (n - nh))`. -/
theorem one_sub_dotProduct_of_unitNormal {n nh : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (hnh : IsUnitNormal nh) :
    1 - dotProduct n nh = (2 : ℝ)⁻¹ * dotProduct (n - nh) (n - nh) := by
  have h1 := hn.dotProduct_self
  have h2 := hnh.dotProduct_self
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- **Bilinear outer-product splitting of `tangentProj n - tangentProj nh`**. -/
theorem tangentProj_sub_tangentProj (n nh : Fin 3 → ℝ) :
    tangentProj n - tangentProj nh =
      Matrix.vecMulVec (nh - n) nh + Matrix.vecMulVec n (nh - n) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, tangentProj_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply]
  ring

private lemma frobenius_norm_vecMulVec_eq (u v : Fin 3 → ℝ) :
    ‖Matrix.vecMulVec u v‖ = Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have hnn : 0 ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_u : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hsq_v : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine (sq_eq_sq₀ (norm_nonneg _) hnn).mp ?_
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_vecMulVec, vecMulVec_mulVec_real,
    dotProduct_smul, smul_eq_mul, mul_comm (dotProduct v v), mul_pow, Real.sq_sqrt hsq_u,
    Real.sq_sqrt hsq_v]

/-- **Frobenius-norm Lipschitz bound for `tangentProj`**: for unit normals `n, nh`,
`‖tangentProj n - tangentProj nh‖ ≤ 2 * √((n - nh) ⬝ᵥ (n - nh))`. -/
theorem frobenius_norm_tangentProj_sub_le {n nh : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (hnh : IsUnitNormal nh) :
    ‖tangentProj n - tangentProj nh‖ ≤ (2 : ℝ) * Real.sqrt (dotProduct (n - nh) (n - nh)) := by
  rw [tangentProj_sub_tangentProj]
  have hdiff_symm : dotProduct (nh - n) (nh - n) = dotProduct (n - nh) (n - nh) := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]; ring
  calc ‖Matrix.vecMulVec (nh - n) nh + Matrix.vecMulVec n (nh - n)‖
      ≤ ‖Matrix.vecMulVec (nh - n) nh‖ + ‖Matrix.vecMulVec n (nh - n)‖ := norm_add_le _ _
    _ = Real.sqrt (dotProduct (nh - n) (nh - n)) * Real.sqrt (dotProduct nh nh) +
          Real.sqrt (dotProduct n n) * Real.sqrt (dotProduct (nh - n) (nh - n)) := by
        rw [frobenius_norm_vecMulVec_eq, frobenius_norm_vecMulVec_eq]
    _ = (2 : ℝ) * Real.sqrt (dotProduct (n - nh) (n - nh)) := by
        rw [hn.dotProduct_self, hnh.dotProduct_self, Real.sqrt_one, mul_one, one_mul, hdiff_symm]
        ring

/-- **Mixed projector product identity**: `P(nh) * P(n) - P(n) = - nh ⊗ (P(n) *ᵥ nh)`. -/
theorem tangentProj_nh_mul_tangentProj_sub (n nh : Fin 3 → ℝ) :
    tangentProj nh * tangentProj n - tangentProj n =
      -Matrix.vecMulVec nh (tangentProj n *ᵥ nh) := by
  rw [tangentProj_eq_one_sub_normalProj nh, sub_mul, one_mul, sub_sub_cancel_left]
  ext i j
  simp only [Matrix.neg_apply, Matrix.mul_apply, normalProj_apply, Matrix.vecMulVec_apply,
    mulVec, dotProduct, Finset.mul_sum]
  congr 1
  have hsymm : ∀ k, tangentProj n k j = tangentProj n j k := fun k ↦
    congrFun (congrFun (transpose_tangentProj n) j) k
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hsymm k]; ring

/-- **Sandwiched projector quadratic cancellation**:
`P(n) * P(nh) * P(n) - P(n) = - (P(n) *ᵥ nh) ⊗ (P(n) *ᵥ nh)` for unit normal `n`. -/
theorem sandwich_tangentProj_sub_eq_neg_vecMulVec {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (nh : Fin 3 → ℝ) :
    tangentProj n * tangentProj nh * tangentProj n - tangentProj n =
      -Matrix.vecMulVec (tangentProj n *ᵥ nh) (tangentProj n *ᵥ nh) := by
  have h1 : tangentProj n * tangentProj nh * tangentProj n - tangentProj n =
      tangentProj n * (tangentProj nh * tangentProj n - tangentProj n) := by
    rw [mul_sub, ← Matrix.mul_assoc, tangentProj_mul_tangentProj hn]
  rw [h1, tangentProj_nh_mul_tangentProj_sub, Matrix.mul_neg]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **Super-approximating quadratic Frobenius bound for sandwiched projectors**: for unit normal
`n`, `‖P(n) * P(nh) * P(n) - P(n)‖ ≤ (n - nh) ⬝ᵥ (n - nh)`. -/
theorem frobenius_norm_sandwich_tangentProj_sub_le {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (nh : Fin 3 → ℝ) :
    ‖tangentProj n * tangentProj nh * tangentProj n - tangentProj n‖ ≤
      dotProduct (n - nh) (n - nh) := by
  have hnn : 0 ≤ dotProduct (tangentProj n *ᵥ nh) (tangentProj n *ᵥ nh) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [sandwich_tangentProj_sub_eq_neg_vecMulVec hn, norm_neg, frobenius_norm_vecMulVec_eq,
    Real.mul_self_sqrt hnn]
  have hsub : tangentProj n *ᵥ nh = -(tangentProj n *ᵥ (n - nh)) := by
    rw [mulVec_sub, tangentProj_mulVec_self hn, zero_sub, neg_neg]
  have hpyth := dotProduct_self_eq_tangentialPart_add_normalComponent_sq hn (n - nh)
  rw [tangentialPart_def] at hpyth
  have hneg_sq : dotProduct (tangentProj n *ᵥ nh) (tangentProj n *ᵥ nh) =
      dotProduct (tangentProj n *ᵥ (n - nh)) (tangentProj n *ᵥ (n - nh)) := by
    rw [hsub, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hneg_sq]
  nlinarith [sq_nonneg (normalComponent n (n - nh))]

/-- **Projector material-derivative sandwich annihilation (`P * (∂^∘ P) * P = 0`)**: whenever
`n(s, Φ_s(Φ_{-t}(x)))` is a differentiable unit-normal trajectory through `x ∈ Φ.surface t`,
`tangentProj (n t x) * tensorMaterialDeriv Φ (fun s y ↦ tangentProj (n s y)) t x *
  tangentProj (n t x) = 0`. -/
theorem sandwich_tangentProj_tensorMaterialDeriv_eq_zero (Φ : EvolvingSurfaceFlow)
    {n : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φ.surface t)
    (hn_unit : ∀ s, IsUnitNormal (n s (Φ.toFun s (Φ.invFun t x))))
    (hn_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ n s (Φ.toFun s (Φ.invFun t x)) k) t) :
    tangentProj (n t x) * tensorMaterialDeriv Φ (fun s y ↦ tangentProj (n s y)) t x *
      tangentProj (n t x) = 0 := by
  have hright : Φ.toFun t (Φ.invFun t x) = x := Φ.right_inv t hx
  let Pcurve : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    tangentProj (n s (Φ.toFun s (Φ.invFun t x)))
  let P' : Matrix (Fin 3) (Fin 3) ℝ := tensorMaterialDeriv Φ (fun s y ↦ tangentProj (n s y)) t x
  have hP_deriv : ∀ i j : Fin 3, HasDerivAt (fun s ↦ Pcurve s i j) (P' i j) t := by
    intro i j
    have hfn : (fun s ↦ Pcurve s i j) = fun s ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
          n s (Φ.toFun s (Φ.invFun t x)) i * n s (Φ.toFun s (Φ.invFun t x)) j :=
      funext fun s ↦ tangentProj_apply _ i j
    have hd : DifferentiableAt ℝ (fun s ↦ Pcurve s i j) t := by
      rw [hfn]
      exact (differentiableAt_const _).sub ((hn_diff i).mul (hn_diff j))
    simpa [P', Pcurve, tensorMaterialDeriv_apply, scalarMaterialDeriv_def] using hd.hasDerivAt
  have hsq_eq : ∀ s, Pcurve s * Pcurve s = Pcurve s :=
    fun s ↦ tangentProj_mul_tangentProj (hn_unit s)
  have hmul_deriv : ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ (Pcurve s * Pcurve s) i j)
        ((P' * Pcurve t + Pcurve t * P') i j) t := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.add_apply]
    have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hP_deriv i k).mul (hP_deriv k j)
    refine (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_deriv ?_
    rw [Finset.sum_add_distrib]
  have hP'_eq : P' * Pcurve t + Pcurve t * P' = P' := by
    ext i j
    have h1 := hmul_deriv i j
    simp_rw [hsq_eq] at h1
    exact h1.unique (hP_deriv i j)
  have hPt : Pcurve t = tangentProj (n t x) := by simp [Pcurve, hright]
  rw [hPt] at hP'_eq
  have hPt_idem : tangentProj (n t x) * tangentProj (n t x) = tangentProj (n t x) :=
    tangentProj_mul_tangentProj (hright ▸ hn_unit t)
  have hlhs := congrArg (fun M ↦ tangentProj (n t x) * M * tangentProj (n t x)) hP'_eq
  have ht1 : tangentProj (n t x) * (P' * tangentProj (n t x)) * tangentProj (n t x) =
      tangentProj (n t x) * P' * tangentProj (n t x) := by
    simp only [Matrix.mul_assoc]; rw [hPt_idem]
  have ht2 : tangentProj (n t x) * (tangentProj (n t x) * P') * tangentProj (n t x) =
      tangentProj (n t x) * P' * tangentProj (n t x) := by
    rw [← Matrix.mul_assoc (tangentProj (n t x)) (tangentProj (n t x)) P', hPt_idem]
  rw [Matrix.mul_add, Matrix.add_mul, ht1, ht2] at hlhs
  ext i j
  have hij := congrFun (congrFun hlhs i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
  linarith

end ProjectorDiscrepancy

/-! ### 2. Closest-point lift transfer decompositions and Fréchet chain-rule transfer -/

section LiftMatrixTransfer

/-- **Algebraic decomposition of `liftGradErrorMatrix` (`W_h = μ_h⁻¹ B_h - P`)**. -/
theorem liftGradErrorMatrix_decomp (μh d : ℝ) (nh n : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    liftGradErrorMatrix μh (liftGradMatrix nh n d H) n =
      (μh⁻¹ - 1) • liftGradMatrix nh n d H +
        (tangentProj nh * tangentProj n - tangentProj n) -
        d • (tangentProj nh * H * tangentProj n) := by
  have hsplit : liftGradErrorMatrix μh (liftGradMatrix nh n d H) n =
      (μh⁻¹ - 1) • liftGradMatrix nh n d H + (liftGradMatrix nh n d H - tangentProj n) := by
    rw [liftGradErrorMatrix_def, sub_smul, one_smul]
    abel
  have hBh : liftGradMatrix nh n d H =
      tangentProj nh * tangentProj n - d • (tangentProj nh * H * tangentProj n) := by
    rw [liftGradMatrix_def, mul_sub, mul_one, mul_smul_comm, sub_mul, smul_mul_assoc]
  rw [hsplit, hBh]
  abel

/-- **Tangential left-projected decomposition of `P * W_h`** exhibiting cancellation of the
first-order normal tilt into the second-order sandwich `P * P_h * P - P` when `n` is unit normal. -/
theorem tangentProj_mul_liftGradErrorMatrix_decomp {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (μh d : ℝ) (nh : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    tangentProj n * liftGradErrorMatrix μh (liftGradMatrix nh n d H) n =
      (μh⁻¹ - 1) • (tangentProj n * liftGradMatrix nh n d H) +
        (tangentProj n * tangentProj nh * tangentProj n - tangentProj n) -
        d • (tangentProj n * tangentProj nh * H * tangentProj n) := by
  rw [liftGradErrorMatrix_decomp, Matrix.mul_sub, Matrix.mul_add, mul_smul_comm,
    Matrix.mul_sub, tangentProj_mul_tangentProj hn, mul_smul_comm]
  simp only [Matrix.mul_assoc]

/-- **Symmetric decomposition of the metric distortion error `Q_h - P`** for unit normal `n`,
unit discrete normal `nh`, and symmetric curvature matrix `Hᵀ = H`. -/
theorem liftMetricMatrix_sub_tangentProj_decomp {n nh : Fin 3 → ℝ}
    (hn : IsUnitNormal n) (hnh : IsUnitNormal nh) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : Hᵀ = H)
    (μh d : ℝ) :
    liftMetricMatrix μh (liftGradMatrix nh n d H) - tangentProj n =
      (μh⁻¹ - 1) • (tangentProj n * tangentProj nh * tangentProj n) +
        (tangentProj n * tangentProj nh * tangentProj n - tangentProj n) -
        (μh⁻¹ * d) • (tangentProj n * (H * tangentProj nh + tangentProj nh * H) * tangentProj n) +
        (μh⁻¹ * d ^ 2) • (tangentProj n * H * tangentProj nh * H * tangentProj n) := by
  have hBtB : (liftGradMatrix nh n d H)ᵀ * liftGradMatrix nh n d H =
      tangentProj n * (1 - d • H) * tangentProj nh * (1 - d • H) * tangentProj n := by
    rw [liftGradMatrix_def, transpose_mul, transpose_mul, transpose_tangentProj,
      transpose_tangentProj, transpose_sub, transpose_one, transpose_smul, hH]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (tangentProj nh) (tangentProj nh), tangentProj_mul_tangentProj hnh]
  have hexp : tangentProj n * (1 - d • H) * tangentProj nh * (1 - d • H) * tangentProj n =
      tangentProj n * tangentProj nh * tangentProj n -
        d • (tangentProj n * (H * tangentProj nh + tangentProj nh * H) * tangentProj n) +
        (d ^ 2) • (tangentProj n * H * tangentProj nh * H * tangentProj n) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul, ← sq, Matrix.mul_assoc]
    abel
  rw [liftMetricMatrix_def, hBtB, hexp]
  have _ := hn
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Closest-point chain-rule scalar tangential-gradient transfer**: for any differentiable scalar
field `f` at `π(x)` and differentiable map `π : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `x` whose Jacobian
satisfies `ambientJacobian π x = (1 - d • Hx) * tangentProj n` with symmetric in-plane `Hx` and unit
normal `n`,
`scalarTangentialGrad nh (f ∘ π) x = liftGradMatrix nh n d Hx *ᵥ scalarTangentialGrad n f (π x)`. -/
theorem scalarTangentialGrad_comp_map {f : (Fin 3 → ℝ) → ℝ} {π : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x nh n : Fin 3 → ℝ} {d : ℝ} {Hx : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal n) (hHx_symm : Hxᵀ = Hx) (hHx_ip : IsInPlaneTensor n Hx)
    (hf : DifferentiableAt ℝ f (π x)) (hπ : DifferentiableAt ℝ π x)
    (hJ : ambientJacobian π x = (1 - d • Hx) * tangentProj n) :
    scalarTangentialGrad nh (f ∘ π) x =
      liftGradMatrix nh n d Hx *ᵥ scalarTangentialGrad n f (π x) := by
  have hcomp : fderiv ℝ (f ∘ π) x = (fderiv ℝ f (π x)).comp (fderiv ℝ π x) :=
    (hf.hasFDerivAt.comp x hπ.hasFDerivAt).fderiv
  have hag : ambientGrad (f ∘ π) x = (ambientJacobian π x)ᵀ *ᵥ ambientGrad f (π x) := by
    ext i
    rw [ambientGrad_apply, hcomp, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_ambientJacobian_mulVec hπ, fderiv_apply_eq_dotProduct_ambientGrad,
      dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]
  have hJT : (ambientJacobian π x)ᵀ = (1 - d • Hx) * tangentProj n * tangentProj n := by
    have h1 : (ambientJacobian π x)ᵀ = tangentProj n - d • Hx := by
      rw [hJ, transpose_mul, transpose_tangentProj, transpose_sub, transpose_one, transpose_smul,
        hHx_symm, mul_sub, mul_one, mul_smul_comm, hHx_ip.tangentProj_mul_eq_self]
    have h2 : (1 - d • Hx) * tangentProj n * tangentProj n = tangentProj n - d • Hx := by
      rw [Matrix.mul_assoc, tangentProj_mul_tangentProj hn, sub_mul, one_mul, smul_mul_assoc,
        hHx_ip.mul_tangentProj_eq_self]
    rw [h1, h2]
  rw [scalarTangentialGrad_def, hag, hJT, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← liftGradMatrix_def, ← mulVec_mulVec, ← scalarTangentialGrad_def]

/-- **Closest-point chain-rule vector directional-gradient transfer**: for any differentiable
vector field `w` at `π(x)` and differentiable map `π` at `x` with
`ambientJacobian π x = (1 - d • Hx) * tangentProj n` (`Hx` symmetric in-plane, `n` unit normal),
`dirVecSurfaceGrad nh (w ∘ π) x = dirVecSurfaceGrad n w (π x) * (liftGradMatrix nh n d Hx)ᵀ`. -/
theorem dirVecSurfaceGrad_comp_map {w : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {π : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x nh n : Fin 3 → ℝ} {d : ℝ} {Hx : Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal n) (hHx_symm : Hxᵀ = Hx) (hHx_ip : IsInPlaneTensor n Hx)
    (hw : DifferentiableAt ℝ w (π x)) (hπ : DifferentiableAt ℝ π x)
    (hJ : ambientJacobian π x = (1 - d • Hx) * tangentProj n) :
    dirVecSurfaceGrad nh (w ∘ π) x =
      dirVecSurfaceGrad n w (π x) * (liftGradMatrix nh n d Hx)ᵀ := by
  ext i j
  have hwi : DifferentiableAt ℝ (fun y ↦ w y i) (π x) := differentiableAt_pi.mp hw i
  have hrow := congrFun (scalarTangentialGrad_comp_map (nh := nh) hn hHx_symm hHx_ip hwi hπ hJ) j
  rw [dirVecSurfaceGrad_apply, show (fun y ↦ (w ∘ π) y i) = (fun y ↦ w y i) ∘ π from rfl, hrow]
  simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply, dirVecSurfaceGrad_apply,
    mul_comm]

/-- **Inverse closest-point scalar tangential-gradient transfer**: when `nh ⬝ᵥ n ≠ 0` and
`Minv * (1 - d • Hx) = 1`,
`scalarTangentialGrad n f (π x) =
  liftGradMatrixInv nh n Minv *ᵥ scalarTangentialGrad nh (f ∘ π) x`. -/
theorem scalarTangentialGrad_eq_liftGradMatrixInv_mulVec_comp
    {f : (Fin 3 → ℝ) → ℝ} {π : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x nh n : Fin 3 → ℝ} {d : ℝ} {Hx Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hnh : IsUnitNormal nh) (hn : IsUnitNormal n) (hdot : dotProduct nh n ≠ 0)
    (hHx_symm : Hxᵀ = Hx) (hHx_ip : IsInPlaneTensor n Hx)
    (hinv : Minv * (1 - d • Hx) = 1)
    (hf : DifferentiableAt ℝ f (π x)) (hπ : DifferentiableAt ℝ π x)
    (hJ : ambientJacobian π x = (1 - d • Hx) * tangentProj n) :
    scalarTangentialGrad n f (π x) =
      liftGradMatrixInv nh n Minv *ᵥ scalarTangentialGrad nh (f ∘ π) x := by
  rw [scalarTangentialGrad_comp_map hn hHx_symm hHx_ip hf hπ hJ, mulVec_mulVec,
    liftGradMatrixInv_mul_liftGradMatrix hnh hn hdot hHx_ip hinv, scalarTangentialGrad_def,
    mulVec_mulVec, tangentProj_mul_tangentProj hn]

/-- **Inverse closest-point vector directional-gradient transfer**: when `nh ⬝ᵥ n ≠ 0` and
`Minv * (1 - d • Hx) = 1`,
`dirVecSurfaceGrad n w (π x) = dirVecSurfaceGrad nh (w ∘ π) x * (liftGradMatrixInv nh n Minv)ᵀ`. -/
theorem dirVecSurfaceGrad_eq_comp_mul_transpose_liftGradMatrixInv
    {w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {π : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x nh n : Fin 3 → ℝ} {d : ℝ} {Hx Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hnh : IsUnitNormal nh) (hn : IsUnitNormal n) (hdot : dotProduct nh n ≠ 0)
    (hHx_symm : Hxᵀ = Hx) (hHx_ip : IsInPlaneTensor n Hx)
    (hinv : Minv * (1 - d • Hx) = 1)
    (hw : DifferentiableAt ℝ w (π x)) (hπ : DifferentiableAt ℝ π x)
    (hJ : ambientJacobian π x = (1 - d • Hx) * tangentProj n) :
    dirVecSurfaceGrad n w (π x) =
      dirVecSurfaceGrad nh (w ∘ π) x * (liftGradMatrixInv nh n Minv)ᵀ := by
  rw [dirVecSurfaceGrad_comp_map hn hHx_symm hHx_ip hw hπ hJ, Matrix.mul_assoc, ← transpose_mul,
    liftGradMatrixInv_mul_liftGradMatrix hnh hn hdot hHx_ip hinv, transpose_tangentProj,
    dirVecSurfaceGrad_def, Matrix.mul_assoc, tangentProj_mul_tangentProj hn]

end LiftMatrixTransfer

/-! ### 3. Parametric evolving-patch Jacobian evolution, commutation & Reynolds transport -/

section EvolvingPatchTransport

/-- **Jacobi determinant derivative for `2 × 2` real matrix curves**: if `G : ℝ → Matrix (Fin 2)
(Fin 2) ℝ` has entrywise derivative `G'` at `t` and `(G t).det ≠ 0`, then
`HasDerivAt (fun s ↦ (G s).det) ((G t).det * ((G t)⁻¹ * G').trace) t`. -/
theorem hasDerivAt_det_fin_two {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {G' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hG : ∀ a b : Fin 2, HasDerivAt (fun s ↦ G s a b) (G' a b) t)
    (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun s ↦ (G s).det) ((G t).det * ((G t)⁻¹ * G').trace) t := by
  have hd : HasDerivAt (fun s ↦ G s 0 0 * G s 1 1 - G s 0 1 * G s 1 0)
      ((G' 0 0 * G t 1 1 + G t 0 0 * G' 1 1) - (G' 0 1 * G t 1 0 + G t 0 1 * G' 1 0)) t :=
    ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hfn : (fun s ↦ (G s).det) = fun s ↦ G s 0 0 * G s 1 1 - G s 0 1 * G s 1 0 :=
    funext fun s ↦ Matrix.det_fin_two (G s)
  rw [hfn]
  refine hd.congr_deriv ?_
  have hinv : (G t)⁻¹ = ((G t).det)⁻¹ • !![G t 1 1, -G t 0 1; -G t 1 0, G t 0 0] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  rw [hinv, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hdet, one_mul]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma contDiffAt_eventually_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : E → F} {p₀ : E} (hψ : ContDiffAt ℝ 2 ψ p₀) :
    ∀ᶠ p in 𝓝 p₀, HasFDerivAt ψ (fderiv ℝ ψ p) p := by
  obtain ⟨U, hU_mem, hU_c2⟩ := hψ.contDiffOn (n := 2) le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hp_W⟩ := mem_nhds_iff.mp hU_mem
  refine Filter.eventually_of_mem (hW_open.mem_nhds hp_W) fun p hp ↦ ?_
  have hU_nhds : U ∈ 𝓝 p := Filter.mem_of_superset (hW_open.mem_nhds hp) hW_sub
  exact ((hU_c2.contDiffAt hU_nhds).differentiableAt (by norm_num)).hasFDerivAt

private lemma hasDerivAt_prodMk_left_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (r : E) : HasDerivAt (fun s : ℝ ↦ (s, r)) (1, (0 : E)) t := by
  let inlE : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  have hsum := (inlE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add
    (hasDerivAt_const t ((0 : ℝ), r))
  refine (show HasDerivAt (fun s ↦ inlE s + (0, r)) _ t from hsum).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by ext <;> simp [inlE]) |>.congr_deriv ?_
  ext <;> simp [inlE]

private lemma eventually_differentiableAt_slice {Φ : EvolvingSurfaceFlow}
    {φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {r₀ : Fin 2 → ℝ}
    (hφ_c2 : ContDiffAt ℝ 2 (Function.uncurry fun s r ↦ Φ.toFun s (φ₀ r)) (t, r₀)) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun r ↦ Φ.toFun s (φ₀ r)) r₀ := by
  have hev := contDiffAt_eventually_hasFDerivAt hφ_c2
  have hcont_l : Continuous (fun s : ℝ ↦ (s, r₀)) := Continuous.prodMk_left r₀
  filter_upwards [hcont_l.continuousAt.preimage_mem_nhds hev] with s hs
  exact (HasFDerivAt.comp r₀ hs (hasFDerivAt_prodMk_right s r₀)).differentiableAt

private lemma hasDerivAt_paramGrad_spaceTime {ψ : ℝ × (Fin 2 → ℝ) → ℝ} {t : ℝ} {r₀ : Fin 2 → ℝ}
    (hψ_c2 : ContDiffAt ℝ 2 ψ (t, r₀)) (a : Fin 2) :
    HasDerivAt (fun s ↦ paramGrad (fun r ↦ ψ (s, r)) r₀ a)
      (paramGrad (fun r ↦ deriv (fun s ↦ ψ (s, r)) t) r₀ a) t := by
  have hsymm := hψ_c2.isSymmSndFDerivAt (by norm_num)
  let inr2 : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)
  have hψ_fderiv_nhds := contDiffAt_eventually_hasFDerivAt hψ_c2
  have hpartial_r : ∀ᶠ s in 𝓝 t,
      paramGrad (fun r ↦ ψ (s, r)) r₀ a = fderiv ℝ ψ (s, r₀) (0, Pi.single a 1) := by
    have hcont_l : Continuous (fun s : ℝ ↦ (s, r₀)) := Continuous.prodMk_left r₀
    filter_upwards [hcont_l.continuousAt.preimage_mem_nhds hψ_fderiv_nhds] with s hs
    have hr_only : HasFDerivAt (fun r ↦ ψ (s, r)) ((fderiv ℝ ψ (s, r₀)).comp inr2) r₀ :=
      HasFDerivAt.comp r₀ hs (hasFDerivAt_prodMk_right s r₀)
    rw [paramGrad_apply, hr_only.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hψ' : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (t, r₀)) (t, r₀) :=
    ((hψ_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt
  let eval_a : ((ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single a (1 : ℝ))
  have hd_lhs : HasDerivAt (fun s ↦ fderiv ℝ ψ (s, r₀) (0, Pi.single a 1))
      (fderiv ℝ (fderiv ℝ ψ) (t, r₀) (1, 0) (0, Pi.single a 1)) t := by
    simpa [Function.comp_def, eval_a] using
      (eval_a.hasFDerivAt.comp (t, r₀) hψ').comp_hasDerivAt t (hasDerivAt_prodMk_left_const t r₀)
  have hd_lhs' : HasDerivAt (fun s ↦ paramGrad (fun r ↦ ψ (s, r)) r₀ a)
      (fderiv ℝ (fderiv ℝ ψ) (t, r₀) (0, Pi.single a 1) (1, 0)) t := by
    rw [← hsymm.eq (1, 0) (0, Pi.single a 1)]
    exact hd_lhs.congr_of_eventuallyEq hpartial_r
  let eval_t : ((ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin 2 → ℝ))
  have hd_rhs_fderiv : HasFDerivAt (fun r ↦ fderiv ℝ ψ (t, r) (1, 0))
      ((eval_t.comp (fderiv ℝ (fderiv ℝ ψ) (t, r₀))).comp inr2) r₀ :=
    (eval_t.hasFDerivAt.comp (t, r₀) hψ').comp r₀ (hasFDerivAt_prodMk_right t r₀)
  have hderiv_eq : (fun r ↦ fderiv ℝ ψ (t, r) (1, 0)) =ᶠ[𝓝 r₀]
      fun r ↦ deriv (fun s ↦ ψ (s, r)) t := by
    have hcont_r : Continuous (fun r : Fin 2 → ℝ ↦ (t, r)) := Continuous.prodMk_right t
    filter_upwards [hcont_r.continuousAt.preimage_mem_nhds hψ_fderiv_nhds] with r hr
    have hr' : HasFDerivAt ψ (fderiv ℝ ψ (t, r)) (t, r) := hr
    exact (hr'.comp_hasDerivAt t (hasDerivAt_prodMk_left_const t r)).deriv.symm
  refine hd_lhs'.congr_deriv ?_
  rw [paramGrad_apply]
  change eval_t (fderiv ℝ (fderiv ℝ ψ) (t, r₀) (inr2 (Pi.single a 1))) = _
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← hd_rhs_fderiv.fderiv, hderiv_eq.fderiv_eq]

private lemma evolvedJacobian_time_deriv {Φ : EvolvingSurfaceFlow}
    {φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r₀ : Fin 2 → ℝ} {t : ℝ} {n : Fin 3 → ℝ}
    (hφ₀_mem : ∀ᶠ r in 𝓝 r₀, φ₀ r ∈ Φ.surface 0)
    (hφ_c2 : ContDiffAt ℝ 2 (Function.uncurry fun s r ↦ Φ.toFun s (φ₀ r)) (t, r₀))
    (hV_diff : DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (φ₀ r₀)))
    (h0 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ i 0) n = 0)
    (h1 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ i 1) n = 0) :
    ∀ i : Fin 3, ∀ a : Fin 2,
      HasDerivAt (fun s ↦ paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) r₀ i a)
        ((dirVecSurfaceGrad n (Φ.vel t) (Φ.toFun t (φ₀ r₀)) *
          paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀) i a) t := by
  intro i a
  let ψ : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ Φ.toFun p.1 (φ₀ p.2) i
  have hψ_c2 : ContDiffAt ℝ 2 ψ (t, r₀) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt).comp
      (t, r₀) hφ_c2
  have hd_lhs' := hasDerivAt_paramGrad_spaceTime hψ_c2 a
  have hvel_eq : (fun r ↦ deriv (fun s ↦ ψ (s, r)) t) =ᶠ[𝓝 r₀]
      ((fun y ↦ Φ.vel t y i) ∘ fun r ↦ Φ.toFun t (φ₀ r)) := by
    filter_upwards [hφ₀_mem] with r hrmem
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt t (Φ.hasDerivAt_flow t hrmem))).deriv
  have hφt_diff : DifferentiableAt ℝ (fun r ↦ Φ.toFun t (φ₀ r)) r₀ :=
    (eventually_differentiableAt_slice hφ_c2).self_of_nhds
  have hVi_diff : DifferentiableAt ℝ (fun y ↦ Φ.vel t y i) (Φ.toFun t (φ₀ r₀)) :=
    differentiableAt_pi.mp hV_diff i
  have hchain := congrFun (paramGrad_comp_eq_transpose_paramJacobian_mulVec hVi_diff hφt_diff) a
  have hPJ : tangentProj n * paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ =
      paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ := by
    ext k b
    have horth_b : dotProduct (fun m ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ m b) n = 0 := by
      fin_cases b <;> assumption
    have hv := congrFun (tangentProj_mulVec n
      (fun m ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ m b)) k
    rw [dotProduct_comm, horth_b, zero_smul, sub_zero] at hv
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hv
  refine (show HasDerivAt (fun s ↦ paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) r₀ i a) _ t
    from hd_lhs').congr_deriv ?_
  rw [paramGrad_apply, hvel_eq.fderiv_eq, ← paramGrad_apply ((fun y ↦ Φ.vel t y i) ∘ _), hchain]
  conv_rhs => rw [dirVecSurfaceGrad_def, Matrix.mul_assoc, hPJ]
  simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply, ambientJacobian_apply,
    mul_comm]

/-- **First fundamental form determinant evolution on an evolving `C²` patch**:
`(d/ds)|_{s=t} det(J(s)ᵀ J(s)) = 2 * vecSurfaceDiv n (Φ.vel t) x * det(J(t)ᵀ J(t))`. -/
theorem hasDerivAt_metricTensor_det_evolvingPatch {Φ : EvolvingSurfaceFlow}
    {φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r₀ : Fin 2 → ℝ} {t : ℝ} {n : Fin 3 → ℝ}
    (hn : IsUnitNormal n)
    (hφ₀_mem : ∀ᶠ r in 𝓝 r₀, φ₀ r ∈ Φ.surface 0)
    (hφ_c2 : ContDiffAt ℝ 2 (Function.uncurry fun s r ↦ Φ.toFun s (φ₀ r)) (t, r₀))
    (hV_diff : DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (φ₀ r₀)))
    (hJ_reg : crossProduct
      (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ i 0)
      (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ i 1) ≠ 0)
    (h0 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ i 0) n = 0)
    (h1 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀ i 1) n = 0) :
    HasDerivAt (fun s ↦ (metricTensor (paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) r₀)).det)
      ((2 : ℝ) * vecSurfaceDiv n (Φ.vel t) (Φ.toFun t (φ₀ r₀)) *
        (metricTensor (paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) r₀)).det) t := by
  let J : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun s ↦ paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) r₀
  let L : Matrix (Fin 3) (Fin 3) ℝ := dirVecSurfaceGrad n (Φ.vel t) (Φ.toFun t (φ₀ r₀))
  have hJ' : ∀ i a, HasDerivAt (fun s ↦ J s i a) ((L * J t) i a) t :=
    evolvedJacobian_time_deriv hφ₀_mem hφ_c2 hV_diff h0 h1
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ metricTensor (J s)
  let G' : Matrix (Fin 2) (Fin 2) ℝ := (L * J t)ᵀ * J t + (J t)ᵀ * (L * J t)
  have hG_deriv : ∀ a b : Fin 2, HasDerivAt (fun s ↦ G s a b) (G' a b) t := by
    intro a b
    have hfn : (fun s ↦ G s a b) = fun s ↦ ∑ i : Fin 3, J s i a * J s i b := by
      funext s; simp [G, metricTensor_def, Matrix.mul_apply]
    rw [hfn]
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hJ' i a).mul (hJ' i b)
    refine (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_deriv ?_
    simp only [G', Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hdet_pos : 0 < (G t).det := det_metricTensor_pos_of_cross_ne_zero hJ_reg
  have hd_det := hasDerivAt_det_fin_two hG_deriv hdet_pos.ne'
  refine hd_det.congr_deriv ?_
  have hfact := jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth hJ_reg hn h0 h1
  have hLP : L * tangentProj n = L := by
    dsimp only [L]
    rw [dirVecSurfaceGrad_def, Matrix.mul_assoc, tangentProj_mul_tangentProj hn]
  have htr1 : ((G t)⁻¹ * ((L * J t)ᵀ * J t)).trace = L.trace := by
    calc ((G t)⁻¹ * ((L * J t)ᵀ * J t)).trace
        = ((G t)⁻¹ * ((J t)ᵀ * (Lᵀ * J t))).trace := by
            rw [transpose_mul, Matrix.mul_assoc]
      _ = (((J t)ᵀ * Lᵀ) * (J t * (G t)⁻¹)).trace := by
            rw [Matrix.trace_mul_comm (G t)⁻¹]
            simp only [Matrix.mul_assoc]
      _ = ((J t * (G t)⁻¹ * (J t)ᵀ) * Lᵀ).trace := by
            rw [Matrix.trace_mul_comm ((J t)ᵀ * Lᵀ)]
            simp only [← Matrix.mul_assoc]
      _ = (tangentProj n * Lᵀ).trace := by rw [hfact]
      _ = (L * tangentProj n).trace := by
            rw [← Matrix.trace_transpose (tangentProj n * Lᵀ), transpose_mul, transpose_transpose,
              transpose_tangentProj]
      _ = L.trace := by rw [hLP]
  have htr2 : ((G t)⁻¹ * ((J t)ᵀ * (L * J t))).trace = L.trace := by
    calc ((G t)⁻¹ * ((J t)ᵀ * (L * J t))).trace
        = (((J t)ᵀ * L) * (J t * (G t)⁻¹)).trace := by
            rw [Matrix.trace_mul_comm (G t)⁻¹]
            simp only [Matrix.mul_assoc]
      _ = ((J t * (G t)⁻¹ * (J t)ᵀ) * L).trace := by
            rw [Matrix.trace_mul_comm ((J t)ᵀ * L)]
            simp only [← Matrix.mul_assoc]
      _ = (tangentProj n * L).trace := by rw [hfact]
      _ = (L * tangentProj n).trace := Matrix.trace_mul_comm _ _
      _ = L.trace := by rw [hLP]
  dsimp only [G']
  rw [Matrix.mul_add, Matrix.trace_add, htr1, htr2]
  dsimp only [L]
  rw [← vecSurfaceDiv_def]
  ring

private lemma paramJacobian_col_eq_paramTangent_of_diff {φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    {ξ : ℝ²} (hd : DifferentiableAt ℝ φ ξ.ofLp) (c : Fin 2) :
    (fun i ↦ paramJacobian φ ξ.ofLp i c) =
      (ParametricSurface.paramTangent (fun ζ ↦ toLp 2 (φ ζ.ofLp)) ξ c).ofLp := by
  let toLp3 : (Fin 3 → ℝ) →L[ℝ] ℝ³ :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ofLp2 : ℝ² →L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun ζ : ℝ² ↦ toLp 2 (φ ζ.ofLp))
      (toLp3.comp ((fderiv ℝ φ ξ.ofLp).comp ofLp2)) ξ :=
    (toLp3.hasFDerivAt.comp ξ.ofLp hd.hasFDerivAt).comp ξ ofLp2.hasFDerivAt
  ext i
  rw [paramJacobian_apply, ParametricSurface.paramTangent_def, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hsingle : ofLp2 (EuclideanSpace.single c 1) = Pi.single c 1 := by
    ext b; fin_cases c <;> fin_cases b <;> simp [ofLp2, EuclideanSpace.single]
  rw [hsingle, fderiv_apply_eq_paramJacobian_mulVec hd]
  change paramJacobian φ ξ.ofLp i c = (paramJacobian φ ξ.ofLp *ᵥ Pi.single c 1) i
  simp [Matrix.mulVec_single]

private lemma eventually_toLp_nhds {P : ℝ² → Prop} {ξ : ℝ²} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ r in 𝓝 ξ.ofLp, P (toLp 2 r) := by
  let toLp2CLM : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact toLp2CLM.continuous.continuousAt.preimage_mem_nhds h

private lemma crossProduct_paramJacobian_ne_zero {Φ : EvolvingSurfaceFlow}
    {σ₀ : ℝ² → ℝ³} {ξ : ℝ²} {t : ℝ}
    (hd : DifferentiableAt ℝ (fun r ↦ Φ.toFun t (σ₀ (toLp 2 r)).ofLp) ξ.ofLp)
    (hnc : ParametricSurface.normalCross (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ ≠ 0) :
    crossProduct
      (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (σ₀ (toLp 2 r)).ofLp) ξ.ofLp i 0)
      (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (σ₀ (toLp 2 r)).ofLp) ξ.ofLp i 1) ≠ 0 := by
  have hcol := paramJacobian_col_eq_paramTangent_of_diff hd
  rw [hcol 0, hcol 1]
  intro h0; apply hnc; rw [ParametricSurface.normalCross_def, h0]; rfl

/-- **Evolving parametric patch area-element derivative**: for a `C²` evolving surface patch
`σ_s(ξ) = toLp 2 (Φ.toFun s (σ₀ ξ).ofLp)`,
`(d/ds)|_{s=t} surfaceAreaElement σ_s ξ =
  vecSurfaceDiv n (Φ.vel t) x * surfaceAreaElement σ_t ξ`. -/
theorem hasDerivAt_surfaceAreaElement_evolvingPatch {Φ : EvolvingSurfaceFlow}
    {σ₀ : ℝ² → ℝ³} {ξ : ℝ²} {t : ℝ} {n : Fin 3 → ℝ}
    (hn : IsUnitNormal n)
    (hσ₀_mem : ∀ᶠ ζ in 𝓝 ξ, (σ₀ ζ).ofLp ∈ Φ.surface 0)
    (hσ_c2 : ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ Φ.toFun s (σ₀ (toLp 2 r)).ofLp) (t, ξ.ofLp))
    (hV_diff : DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (σ₀ ξ).ofLp))
    (hnc : ParametricSurface.normalCross (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ ≠ 0)
    (hn_orth : ∀ c : Fin 2,
      dotProduct (ParametricSurface.paramTangent (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ c).ofLp
        n = 0) :
    HasDerivAt
      (fun s ↦ ParametricSurface.surfaceAreaElement (fun ζ ↦ toLp 2 (Φ.toFun s (σ₀ ζ).ofLp)) ξ)
      (vecSurfaceDiv n (Φ.vel t) (Φ.toFun t (σ₀ ξ).ofLp) *
        ParametricSurface.surfaceAreaElement (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ) t := by
  let φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (σ₀ (toLp 2 r)).ofLp
  have hφ₀_mem : ∀ᶠ r in 𝓝 ξ.ofLp, φ₀ r ∈ Φ.surface 0 := eventually_toLp_nhds hσ₀_mem
  let σ : ℝ → ℝ² → ℝ³ := fun s ζ ↦ toLp 2 (Φ.toFun s (σ₀ ζ).ofLp)
  have hφs_diff_nhds := eventually_differentiableAt_slice hσ_c2
  have hcol_t := paramJacobian_col_eq_paramTangent_of_diff hφs_diff_nhds.self_of_nhds
  have hJ_reg := crossProduct_paramJacobian_ne_zero hφs_diff_nhds.self_of_nhds hnc
  have h0 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) ξ.ofLp i 0) n = 0 := by
    rw [hcol_t 0]; exact hn_orth 0
  have h1 : dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) ξ.ofLp i 1) n = 0 := by
    rw [hcol_t 1]; exact hn_orth 1
  have hdet_eq_of_diff : ∀ {s : ℝ}, DifferentiableAt ℝ (fun r ↦ Φ.toFun s (φ₀ r)) ξ.ofLp →
      (ParametricSurface.firstFundForm (σ s) ξ).det =
        (metricTensor (paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) ξ.ofLp)).det := by
    intro s hds
    congr 1; ext a b
    rw [ParametricSurface.firstFundForm_apply, metricTensor_apply,
      paramJacobian_col_eq_paramTangent_of_diff hds a,
      paramJacobian_col_eq_paramTangent_of_diff hds b,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hae_eq : (fun s ↦ ParametricSurface.surfaceAreaElement (σ s) ξ) =ᶠ[𝓝 t]
      fun s ↦ Real.sqrt ((metricTensor (paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) ξ.ofLp)).det) := by
    filter_upwards [hφs_diff_nhds] with s hds
    rw [ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm, hdet_eq_of_diff hds]
  have hdet_pos : 0 < (metricTensor (paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) ξ.ofLp)).det :=
    det_metricTensor_pos_of_cross_ne_zero hJ_reg
  have hd_sqrt := (hasDerivAt_metricTensor_det_evolvingPatch hn hφ₀_mem hσ_c2 hV_diff
    hJ_reg h0 h1).sqrt hdet_pos.ne'
  refine (hd_sqrt.congr_of_eventuallyEq hae_eq).congr_deriv ?_
  set rt := Real.sqrt ((metricTensor (paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) ξ.ofLp)).det)
  have harea_t : ParametricSurface.surfaceAreaElement (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ =
      rt := hae_eq.self_of_nhds
  have hrt_pos : 0 < rt := Real.sqrt_pos.mpr hdet_pos
  have hsq : rt ^ 2 = (metricTensor (paramJacobian (fun r ↦ Φ.toFun t (φ₀ r)) ξ.ofLp)).det :=
    Real.sq_sqrt hdet_pos.le
  have hφξ : φ₀ ξ.ofLp = (σ₀ ξ).ofLp := by simp [φ₀]
  rw [harea_t, ← hsq, hφξ]
  field_simp [hrt_pos.ne']

private lemma hasDerivAt_pi_fin {k : ℕ} {f : ℝ → Fin k → ℝ} {f' : Fin k → ℝ} {t : ℝ}
    (hf : ∀ i : Fin k, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  let e : Fin k → Fin k → ℝ := fun i j ↦ if j = i then 1 else 0
  let u : Fin k → ℝ → Fin k → ℝ := fun i s ↦ f s i • e i
  have hu : ∀ i ∈ (Finset.univ : Finset (Fin k)), HasDerivAt (u i) (f' i • e i) t :=
    fun i _ ↦ (hf i).smul_const (e i)
  have hsum := HasDerivAt.sum hu
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · ext j; simp [u, e]
  · ext j; simp [e]

/-- **Unit-normal trajectory derivative from tangent-frame orthogonality**: if a differentiable
unit-normal curve `ν : ℝ → Fin 3 → ℝ` is orthogonal near `t` to the evolving Jacobian `J(s)` whose
derivative at `t` is `L * J(t)` (`L = dirVecSurfaceGrad (ν t) V x`), then
`HasDerivAt ν (-(Lᵀ *ᵥ ν t)) t`. -/
theorem hasDerivAt_unitNormal_of_orth_jacobian {J : ℝ → Matrix (Fin 3) (Fin 2) ℝ}
    {ν : ℝ → Fin 3 → ℝ} {V : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {t : ℝ}
    (hJ_reg : crossProduct (fun i ↦ J t i 0) (fun i ↦ J t i 1) ≠ 0)
    (hJ' : ∀ i a, HasDerivAt (fun s ↦ J s i a)
      ((dirVecSurfaceGrad (ν t) V x * J t) i a) t)
    (hν_unit : ∀ᶠ s in 𝓝 t, IsUnitNormal (ν s))
    (hν_orth : ∀ᶠ s in 𝓝 t, ∀ a : Fin 2, dotProduct (fun i ↦ J s i a) (ν s) = 0)
    (hν_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ ν s i) t) :
    HasDerivAt ν (-(dirVecSurfaceGrad (ν t) V x)ᵀ *ᵥ ν t) t := by
  let ν' : Fin 3 → ℝ := fun i ↦ deriv (fun s ↦ ν s i) t
  have hν_hd : HasDerivAt ν ν' t := hasDerivAt_pi_fin fun i ↦ (hν_diff i).hasDerivAt
  refine hν_hd.congr_deriv ?_
  have hn_t : IsUnitNormal (ν t) := hν_unit.self_of_nhds
  have horth_t : ∀ a : Fin 2, dotProduct (fun i ↦ J t i a) (ν t) = 0 := hν_orth.self_of_nhds
  have hunit_deriv : dotProduct ν' (ν t) = 0 := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, ν s i * ν s i)
        (∑ i : Fin 3, (ν' i * ν t i + ν t i * ν' i)) t := by
      have hd := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hν_diff i).hasDerivAt.mul (hν_diff i).hasDerivAt
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
    have hev : (fun s ↦ ∑ i : Fin 3, ν s i * ν s i) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hν_unit] with s hs using hs.dotProduct_self
    have h0 := hsum.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev)
    simp only [dotProduct, Fin.sum_univ_three] at h0 ⊢
    linarith
  let L := dirVecSurfaceGrad (ν t) V x
  have horth_deriv : (J t)ᵀ *ᵥ ν' = -((J t)ᵀ *ᵥ (Lᵀ *ᵥ ν t)) := by
    ext a
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, J s i a * ν s i)
        (∑ i : Fin 3, ((L * J t) i a * ν t i + J t i a * ν' i)) t := by
      have hd := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hJ' i a).mul (hν_diff i).hasDerivAt
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])
    have hev : (fun s ↦ ∑ i : Fin 3, J s i a * ν s i) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hν_orth] with s hs using hs a
    have h0 := hsum.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    simp only [Finset.sum_add_distrib] at h0
    have hlhs : (∑ i : Fin 3, J t i a * ν' i) = ((J t)ᵀ *ᵥ ν') a := by
      simp [mulVec, dotProduct]
    have hrhs : (∑ i : Fin 3, (L * J t) i a * ν t i) = ((J t)ᵀ *ᵥ (Lᵀ *ᵥ ν t)) a := by
      simp only [Matrix.mul_apply, mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Pi.neg_apply]
    linarith
  have hfact := jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth
    hJ_reg hn_t (horth_t 0) (horth_t 1)
  have hmul : (J t * (metricTensor (J t))⁻¹ * (J t)ᵀ) *ᵥ ν' =
      -((J t * (metricTensor (J t))⁻¹ * (J t)ᵀ) *ᵥ (Lᵀ *ᵥ ν t)) := by
    calc (J t * (metricTensor (J t))⁻¹ * (J t)ᵀ) *ᵥ ν'
        = J t *ᵥ ((metricTensor (J t))⁻¹ *ᵥ ((J t)ᵀ *ᵥ ν')) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = J t *ᵥ ((metricTensor (J t))⁻¹ *ᵥ (-((J t)ᵀ *ᵥ (Lᵀ *ᵥ ν t)))) := by rw [horth_deriv]
      _ = -((J t * (metricTensor (J t))⁻¹ * (J t)ᵀ) *ᵥ (Lᵀ *ᵥ ν t)) := by
            rw [mulVec_neg, mulVec_neg]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hfact] at hmul
  have hPν' : tangentProj (ν t) *ᵥ ν' = ν' := by
    rw [tangentProj_mulVec, dotProduct_comm, hunit_deriv, zero_smul, sub_zero]
  have hPLn : tangentProj (ν t) *ᵥ (Lᵀ *ᵥ ν t) = Lᵀ *ᵥ ν t := by
    have hLn0 : dotProduct (ν t) (Lᵀ *ᵥ ν t) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, dirVecSurfaceGrad_mulVec_normal hn_t,
        zero_dotProduct]
    rw [tangentProj_mulVec, hLn0, zero_smul, sub_zero]
  rw [hPν', hPLn] at hmul
  rw [Matrix.neg_mulVec]
  exact hmul

/-- **Material derivative of the unit normal on an evolving `C²` patch**:
`vecMaterialDeriv Φ nField t x = -(dirVecSurfaceGrad (nField t x) (Φ.vel t) x)ᵀ *ᵥ nField t x`. -/
theorem vecMaterialDeriv_unitNormal_evolvingPatch {Φ : EvolvingSurfaceFlow}
    {σ₀ : ℝ² → ℝ³} {ξ : ℝ²} {t : ℝ} {nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hσ₀_mem : ∀ᶠ ζ in 𝓝 ξ, (σ₀ ζ).ofLp ∈ Φ.surface 0)
    (hσ_c2 : ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ Φ.toFun s (σ₀ (toLp 2 r)).ofLp) (t, ξ.ofLp))
    (hV_diff : DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (σ₀ ξ).ofLp))
    (hnc : ParametricSurface.normalCross (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ ≠ 0)
    (hn_unit : ∀ᶠ s in 𝓝 t, IsUnitNormal (nField s (Φ.toFun s (σ₀ ξ).ofLp)))
    (hn_orth : ∀ᶠ s in 𝓝 t, ∀ c : Fin 2,
      dotProduct (ParametricSurface.paramTangent (fun ζ ↦ toLp 2 (Φ.toFun s (σ₀ ζ).ofLp)) ξ c).ofLp
        (nField s (Φ.toFun s (σ₀ ξ).ofLp)) = 0)
    (hn_diff : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ nField s (Φ.toFun s (σ₀ ξ).ofLp) i) t) :
    vecMaterialDeriv Φ nField t (Φ.toFun t (σ₀ ξ).ofLp) =
      -(dirVecSurfaceGrad (nField t (Φ.toFun t (σ₀ ξ).ofLp)) (Φ.vel t)
        (Φ.toFun t (σ₀ ξ).ofLp))ᵀ *ᵥ nField t (Φ.toFun t (σ₀ ξ).ofLp) := by
  let φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (σ₀ (toLp 2 r)).ofLp
  have hφ₀_mem : ∀ᶠ r in 𝓝 ξ.ofLp, φ₀ r ∈ Φ.surface 0 := eventually_toLp_nhds hσ₀_mem
  have hx₀ : (σ₀ ξ).ofLp ∈ Φ.surface 0 := hσ₀_mem.self_of_nhds
  let x := Φ.toFun t (σ₀ ξ).ofLp
  have hinv_x : Φ.invFun t x = (σ₀ ξ).ofLp := Φ.left_inv t hx₀
  have hφs_diff_nhds := eventually_differentiableAt_slice hσ_c2
  have hJ_reg := crossProduct_paramJacobian_ne_zero hφs_diff_nhds.self_of_nhds hnc
  have horth_J : ∀ᶠ s in 𝓝 t, ∀ c : Fin 2,
      dotProduct (fun i ↦ paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) ξ.ofLp i c)
        (nField s (Φ.toFun s (σ₀ ξ).ofLp)) = 0 := by
    filter_upwards [hφs_diff_nhds, hn_orth] with s hds ho c
    rw [paramJacobian_col_eq_paramTangent_of_diff hds c]; exact ho c
  let J : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun s ↦ paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) ξ.ofLp
  let ν : ℝ → Fin 3 → ℝ := fun s ↦ nField s (Φ.toFun s (σ₀ ξ).ofLp)
  have hJ' : ∀ i a, HasDerivAt (fun s ↦ J s i a)
      ((dirVecSurfaceGrad (ν t) (Φ.vel t) x * J t) i a) t := by
    have hraw := evolvedJacobian_time_deriv hφ₀_mem hσ_c2
      (by simpa [φ₀] using hV_diff) (horth_J.self_of_nhds 0) (horth_J.self_of_nhds 1)
    rw [show φ₀ ξ.ofLp = (σ₀ ξ).ofLp from rfl] at hraw
    exact hraw
  have hd_ν := hasDerivAt_unitNormal_of_orth_jacobian
    (J := J) (ν := ν) (V := Φ.vel t) (x := x) hJ_reg hJ' hn_unit horth_J hn_diff
  ext i
  rw [vecMaterialDeriv_apply, scalarMaterialDeriv_def, hinv_x]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
    |>.comp_hasDerivAt t hd_ν).deriv

/-- **Projector material-derivative identity `∂^∘ P = P_∘`**: whenever
`vecMaterialDeriv Φ nField t x = -(dirVecSurfaceGrad (nField t x) (Φ.vel t) x)ᵀ *ᵥ nField t x` and
`s ↦ nField s (Φ.toFun s (Φ.invFun t x))` is differentiable at `t` for `x ∈ Φ.surface t`,
`tensorMaterialDeriv Φ (fun s y ↦ tangentProj (nField s y)) t x =
  projectorMaterialDerivMatrix (nField t x) (Φ.vel t) x`. -/
theorem tensorMaterialDeriv_tangentProj_of_vecMaterialDeriv_normal (Φ : EvolvingSurfaceFlow)
    {nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φ.surface t)
    (hn_diff : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun s ↦ nField s (Φ.toFun s (Φ.invFun t x)) i) t)
    (hn_mat : vecMaterialDeriv Φ nField t x =
      -(dirVecSurfaceGrad (nField t x) (Φ.vel t) x)ᵀ *ᵥ nField t x) :
    tensorMaterialDeriv Φ (fun s y ↦ tangentProj (nField s y)) t x =
      projectorMaterialDerivMatrix (nField t x) (Φ.vel t) x := by
  have hright : Φ.toFun t (Φ.invFun t x) = x := Φ.right_inv t hx
  ext i j
  rw [tensorMaterialDeriv_apply, scalarMaterialDeriv_def]
  have hfn : (fun s ↦ tangentProj (nField s (Φ.toFun s (Φ.invFun t x))) i j) =
      fun s ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
        nField s (Φ.toFun s (Φ.invFun t x)) i * nField s (Φ.toFun s (Φ.invFun t x)) j :=
    funext fun s ↦ tangentProj_apply _ i j
  have hd : HasDerivAt (fun s ↦ tangentProj (nField s (Φ.toFun s (Φ.invFun t x))) i j)
      (0 - (vecMaterialDeriv Φ nField t x i * nField t x j +
        nField t x i * vecMaterialDeriv Φ nField t x j)) t := by
    rw [hfn]
    refine ((hasDerivAt_const t _).sub ((hn_diff i).hasDerivAt.mul (hn_diff j).hasDerivAt))
      |>.congr_deriv ?_
    simp [vecMaterialDeriv_apply, scalarMaterialDeriv_def, hright]
  rw [hd.deriv, hn_mat, projectorMaterialDerivMatrix_def]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, normalProj_apply,
    mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- **Dziuk–Kröner–Müller scalar tangential-gradient commutation law on an evolving `C²` patch**:
`vecMaterialDeriv Φ (fun s y ↦ scalarTangentialGrad (nField s y) (g s) y) t x =
  scalarTangentialGrad n g_dot x - surfaceDeformationTensor n (Φ.vel t) x *ᵥ ∇_Γ(g t)(x)`. -/
theorem vecMaterialDeriv_scalarTangentialGrad_evolvingPatch {Φ : EvolvingSurfaceFlow}
    {σ₀ : ℝ² → ℝ³} {ξ : ℝ²} {t : ℝ} {nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {g : ℝ → (Fin 3 → ℝ) → ℝ} {g_dot : (Fin 3 → ℝ) → ℝ}
    (hσ₀_mem : ∀ᶠ ζ in 𝓝 ξ, (σ₀ ζ).ofLp ∈ Φ.surface 0)
    (hσ_c2 : ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ Φ.toFun s (σ₀ (toLp 2 r)).ofLp) (t, ξ.ofLp))
    (hV_diff : DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (σ₀ ξ).ofLp))
    (hnc : ParametricSurface.normalCross (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ ≠ 0)
    (hn_unit : ∀ᶠ s in 𝓝 t, IsUnitNormal (nField s (Φ.toFun s (σ₀ ξ).ofLp)))
    (hn_orth : ∀ᶠ s in 𝓝 t, ∀ c : Fin 2,
      dotProduct (ParametricSurface.paramTangent (fun ζ ↦ toLp 2 (Φ.toFun s (σ₀ ζ).ofLp)) ξ c).ofLp
        (nField s (Φ.toFun s (σ₀ ξ).ofLp)) = 0)
    (hg_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (g s) (Φ.toFun s (σ₀ ξ).ofLp))
    (hg_c2 : ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ g s (Φ.toFun s (σ₀ (toLp 2 r)).ofLp)) (t, ξ.ofLp))
    (hg_dot_diff : DifferentiableAt ℝ g_dot (Φ.toFun t (σ₀ ξ).ofLp))
    (hg_dot_eq : ∀ᶠ ζ in 𝓝 ξ,
      g_dot (Φ.toFun t (σ₀ ζ).ofLp) = scalarMaterialDeriv Φ g t (Φ.toFun t (σ₀ ζ).ofLp)) :
    let x := Φ.toFun t (σ₀ ξ).ofLp
    let n := nField t x
    vecMaterialDeriv Φ (fun s y ↦ scalarTangentialGrad (nField s y) (g s) y) t x =
      scalarTangentialGrad n g_dot x -
        surfaceDeformationTensor n (Φ.vel t) x *ᵥ scalarTangentialGrad n (g t) x := by
  intro x n
  let φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (σ₀ (toLp 2 r)).ofLp
  have hφ₀_mem : ∀ᶠ r in 𝓝 ξ.ofLp, φ₀ r ∈ Φ.surface 0 := eventually_toLp_nhds hσ₀_mem
  have hx₀ : (σ₀ ξ).ofLp ∈ Φ.surface 0 := hσ₀_mem.self_of_nhds
  have hinv_x : Φ.invFun t x = (σ₀ ξ).ofLp := Φ.left_inv t hx₀
  have hφs_diff_nhds := eventually_differentiableAt_slice hσ_c2
  let J : ℝ → Matrix (Fin 3) (Fin 2) ℝ := fun s ↦ paramJacobian (fun r ↦ Φ.toFun s (φ₀ r)) ξ.ofLp
  have hJ_reg_t : crossProduct (fun i ↦ J t i 0) (fun i ↦ J t i 1) ≠ 0 :=
    crossProduct_paramJacobian_ne_zero hφs_diff_nhds.self_of_nhds hnc
  have horth_J : ∀ᶠ s in 𝓝 t, ∀ c : Fin 2,
      dotProduct (fun i ↦ J s i c) (nField s (Φ.toFun s (σ₀ ξ).ofLp)) = 0 := by
    filter_upwards [hφs_diff_nhds, hn_orth] with s hds ho c
    rw [paramJacobian_col_eq_paramTangent_of_diff hds c]; exact ho c
  let L : Matrix (Fin 3) (Fin 3) ℝ := dirVecSurfaceGrad n (Φ.vel t) x
  have hJ'_entry : ∀ i a, HasDerivAt (fun s ↦ J s i a) ((L * J t) i a) t :=
    evolvedJacobian_time_deriv hφ₀_mem hσ_c2 (by simpa [φ₀] using hV_diff)
      (horth_J.self_of_nhds 0) (horth_J.self_of_nhds 1)
  have hJ_hd : HasDerivAt J (L * J t) t := hasDerivAt_matrix_iff_entrywise.mpr hJ'_entry
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ metricTensor (J s)
  let G' : Matrix (Fin 2) (Fin 2) ℝ := (L * J t)ᵀ * J t + (J t)ᵀ * (L * J t)
  have hG_hd : HasDerivAt G G' t := by
    refine hasDerivAt_matrix_iff_entrywise.mpr fun a b ↦ ?_
    have hfn : (fun s ↦ G s a b) = fun s ↦ ∑ i : Fin 3, J s i a * J s i b := by
      funext s; simp [G, metricTensor_def, Matrix.mul_apply]
    rw [hfn]
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hJ'_entry i a).mul (hJ'_entry i b)
    refine (hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_deriv ?_
    simp only [G', Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hG_det_unit : IsUnit (G t).det :=
    isUnit_iff_ne_zero.mpr (det_metricTensor_pos_of_cross_ne_zero hJ_reg_t).ne'
  let v : ℝ → Fin 2 → ℝ := fun s ↦ paramGrad (fun r ↦ g s (Φ.toFun s (φ₀ r))) ξ.ofLp
  let v' : Fin 2 → ℝ := (J t)ᵀ *ᵥ ambientGrad g_dot x
  have hv_hd : HasDerivAt v v' t := by
    refine hasDerivAt_pi_fin fun a ↦ ?_
    have hd_a := hasDerivAt_paramGrad_spaceTime hg_c2 a
    have hg_dot_r : (fun r ↦ deriv (fun s ↦ g s (Φ.toFun s (φ₀ r))) t) =ᶠ[𝓝 ξ.ofLp]
        (g_dot ∘ fun r ↦ Φ.toFun t (φ₀ r)) := by
      filter_upwards [hφ₀_mem, eventually_toLp_nhds hg_dot_eq] with r hrmem hgd
      have hgd' : g_dot (Φ.toFun t (φ₀ r)) = scalarMaterialDeriv Φ g t (Φ.toFun t (φ₀ r)) := hgd
      change deriv (fun s ↦ g s (Φ.toFun s (φ₀ r))) t = g_dot (Φ.toFun t (φ₀ r))
      rw [hgd', scalarMaterialDeriv_def, Φ.left_inv t hrmem]
    have hchain := congrFun (paramGrad_comp_eq_transpose_paramJacobian_mulVec
      (by simpa [φ₀] using hg_dot_diff) hφs_diff_nhds.self_of_nhds) a
    refine (show HasDerivAt (fun s ↦ v s a) _ t from hd_a).congr_deriv ?_
    change paramGrad (fun r ↦ deriv (fun s ↦ g s (Φ.toFun s (φ₀ r))) t) ξ.ofLp a = v' a
    rw [paramGrad_apply, hg_dot_r.fderiv_eq, ← paramGrad_apply (g_dot ∘ _), hchain]
  have hcross_nhds : ∀ᶠ s in 𝓝 t, crossProduct (fun i ↦ J s i 0) (fun i ↦ J s i 1) ≠ 0 := by
    have hcont_c : ContinuousAt (fun s ↦ crossProduct (fun i ↦ J s i 0) (fun i ↦ J s i 1)) t := by
      rw [continuousAt_pi]; intro k
      fin_cases k <;> simp only [cross_apply] <;>
        exact (((hJ'_entry _ _).continuousAt.mul (hJ'_entry _ _).continuousAt).sub
          ((hJ'_entry _ _).continuousAt.mul (hJ'_entry _ _).continuousAt))
    exact hcont_c.eventually_ne hJ_reg_t
  have hexpl_eq : (fun s ↦ scalarTangentialGrad (nField s (Φ.toFun s (σ₀ ξ).ofLp))
      (g s) (Φ.toFun s (σ₀ ξ).ofLp)) =ᶠ[𝓝 t] fun s ↦ J s *ᵥ ((G s)⁻¹ *ᵥ v s) := by
    filter_upwards [hφs_diff_nhds, hg_diff, hcross_nhds, hn_unit, horth_J]
      with s hφs hgs hcs hns hos
    have heq := explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad
      (by simpa [φ₀] using hgs) hφs hcs hns (hos 0) (hos 1)
    simpa [explicitScalarTangentialGrad_def, G, v, Function.comp_def, φ₀] using heq.symm
  have hd_3 := (hasDerivAt_matrix_mul_inv_mulVec hJ_hd hG_hd hG_det_unit hv_hd)
    |>.congr_of_eventuallyEq hexpl_eq
  have hn_t : IsUnitNormal n := hn_unit.self_of_nhds
  have hfact := jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth
    hJ_reg_t hn_t (horth_J.self_of_nhds 0) (horth_J.self_of_nhds 1)
  have hgt_eq : J t *ᵥ ((G t)⁻¹ *ᵥ v t) = scalarTangentialGrad n (g t) x :=
    hexpl_eq.self_of_nhds.symm
  have hG'_eq : G' = (J t)ᵀ * (Lᵀ + L) * J t := by
    dsimp only [G']
    rw [transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hterm3 : J t *ᵥ ((G t)⁻¹ *ᵥ v') = scalarTangentialGrad n g_dot x := by
    rw [show v' = (J t)ᵀ *ᵥ ambientGrad g_dot x from rfl, mulVec_mulVec, mulVec_mulVec,
      hfact, scalarTangentialGrad_def]
  have hterm2 : J t *ᵥ ((-(G t)⁻¹ * G' * (G t)⁻¹) *ᵥ v t) =
      -(tangentProj n *ᵥ ((Lᵀ + L) *ᵥ scalarTangentialGrad n (g t) x)) := by
    rw [hG'_eq, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, mulVec_neg]
    congr 1
    calc J t *ᵥ (((G t)⁻¹ * ((J t)ᵀ * (Lᵀ + L) * J t) * (G t)⁻¹) *ᵥ v t)
        = (J t * (G t)⁻¹ * (J t)ᵀ) *ᵥ ((Lᵀ + L) *ᵥ (J t *ᵥ ((G t)⁻¹ *ᵥ v t))) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = tangentProj n *ᵥ ((Lᵀ + L) *ᵥ scalarTangentialGrad n (g t) x) := by
            rw [hfact, hgt_eq]
  have hPLt : tangentProj n *ᵥ (Lᵀ *ᵥ scalarTangentialGrad n (g t) x) =
      Lᵀ *ᵥ scalarTangentialGrad n (g t) x := by
    have h0 : dotProduct n (Lᵀ *ᵥ scalarTangentialGrad n (g t) x) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, dirVecSurfaceGrad_mulVec_normal hn_t,
        zero_dotProduct]
    rw [tangentProj_mulVec, h0, zero_smul, sub_zero]
  have hterm1 : (L * J t) *ᵥ ((G t)⁻¹ *ᵥ v t) = L *ᵥ scalarTangentialGrad n (g t) x := by
    rw [← mulVec_mulVec, hgt_eq]
  have hsum_alg :
      (L * J t) *ᵥ ((G t)⁻¹ *ᵥ v t) + J t *ᵥ ((-(G t)⁻¹ * G' * (G t)⁻¹) *ᵥ v t) +
        J t *ᵥ ((G t)⁻¹ *ᵥ v') =
      scalarTangentialGrad n g_dot x -
        surfaceDeformationTensor n (Φ.vel t) x *ᵥ scalarTangentialGrad n (g t) x := by
    rw [hterm1, hterm2, hterm3, Matrix.add_mulVec, mulVec_add, hPLt,
      tangentProj_eq_one_sub_normalProj, sub_mulVec, one_mulVec, surfaceDeformationTensor_def,
      sub_mulVec, ← mulVec_mulVec]
    dsimp only [L]
    ext i; simp; ring
  have hd_final := hd_3.congr_deriv hsum_alg
  ext i
  rw [vecMaterialDeriv_apply, scalarMaterialDeriv_def, hinv_x]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
    |>.comp_hasDerivAt t hd_final).deriv

/-- **Row-wise directional vector surface gradient commutation law on an evolving `C²` patch**:
`tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (w s) y) t x =
  dirVecSurfaceGrad n w_dot x - dirVecSurfaceGrad n (w t) x * (surfaceDeformationTensor n V x)ᵀ`. -/
theorem tensorMaterialDeriv_dirVecSurfaceGrad_evolvingPatch {Φ : EvolvingSurfaceFlow}
    {σ₀ : ℝ² → ℝ³} {ξ : ℝ²} {t : ℝ} {nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {w : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w_dot : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hσ₀_mem : ∀ᶠ ζ in 𝓝 ξ, (σ₀ ζ).ofLp ∈ Φ.surface 0)
    (hσ_c2 : ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ Φ.toFun s (σ₀ (toLp 2 r)).ofLp) (t, ξ.ofLp))
    (hV_diff : DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (σ₀ ξ).ofLp))
    (hnc : ParametricSurface.normalCross (fun ζ ↦ toLp 2 (Φ.toFun t (σ₀ ζ).ofLp)) ξ ≠ 0)
    (hn_unit : ∀ᶠ s in 𝓝 t, IsUnitNormal (nField s (Φ.toFun s (σ₀ ξ).ofLp)))
    (hn_orth : ∀ᶠ s in 𝓝 t, ∀ c : Fin 2,
      dotProduct (ParametricSurface.paramTangent (fun ζ ↦ toLp 2 (Φ.toFun s (σ₀ ζ).ofLp)) ξ c).ofLp
        (nField s (Φ.toFun s (σ₀ ξ).ofLp)) = 0)
    (hw_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (w s) (Φ.toFun s (σ₀ ξ).ofLp))
    (hw_c2 : ∀ i : Fin 3, ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ w s (Φ.toFun s (σ₀ (toLp 2 r)).ofLp) i)
      (t, ξ.ofLp))
    (hw_dot_diff : DifferentiableAt ℝ w_dot (Φ.toFun t (σ₀ ξ).ofLp))
    (hw_dot_eq : ∀ᶠ ζ in 𝓝 ξ,
      w_dot (Φ.toFun t (σ₀ ζ).ofLp) = vecMaterialDeriv Φ w t (Φ.toFun t (σ₀ ζ).ofLp)) :
    let x := Φ.toFun t (σ₀ ξ).ofLp
    let n := nField t x
    tensorMaterialDeriv Φ (fun s y ↦ dirVecSurfaceGrad (nField s y) (w s) y) t x =
      dirVecSurfaceGrad n w_dot x -
        dirVecSurfaceGrad n (w t) x * (surfaceDeformationTensor n (Φ.vel t) x)ᵀ := by
  intro x n
  ext i j
  have hwi_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun y ↦ w s y i) (Φ.toFun s (σ₀ ξ).ofLp) :=
    hw_diff.mono fun s hs ↦ differentiableAt_pi.mp hs i
  have hwi_dot_diff : DifferentiableAt ℝ (fun y ↦ w_dot y i) (Φ.toFun t (σ₀ ξ).ofLp) :=
    differentiableAt_pi.mp hw_dot_diff i
  have hwi_dot_eq : ∀ᶠ ζ in 𝓝 ξ,
      w_dot (Φ.toFun t (σ₀ ζ).ofLp) i =
        scalarMaterialDeriv Φ (fun s y ↦ w s y i) t (Φ.toFun t (σ₀ ζ).ofLp) :=
    hw_dot_eq.mono fun ζ hζ ↦ by rw [hζ, vecMaterialDeriv_apply]
  have hrow := congrFun (vecMaterialDeriv_scalarTangentialGrad_evolvingPatch hσ₀_mem hσ_c2 hV_diff
    hnc hn_unit hn_orth hwi_diff (hw_c2 i) hwi_dot_diff hwi_dot_eq) j
  rw [tensorMaterialDeriv_apply, scalarMaterialDeriv_def]
  have hfn : (fun s ↦ dirVecSurfaceGrad (nField s (Φ.toFun s (Φ.invFun t x))) (w s)
      (Φ.toFun s (Φ.invFun t x)) i j) =
      fun s ↦ scalarTangentialGrad (nField s (Φ.toFun s (Φ.invFun t x))) (fun y ↦ w s y i)
        (Φ.toFun s (Φ.invFun t x)) j :=
    funext fun s ↦ dirVecSurfaceGrad_apply _ _ _ i j
  have hrow' : deriv (fun s ↦ scalarTangentialGrad (nField s (Φ.toFun s (Φ.invFun t x)))
      (fun y ↦ w s y i) (Φ.toFun s (Φ.invFun t x)) j) t =
      (scalarTangentialGrad n (fun y ↦ w_dot y i) x -
        surfaceDeformationTensor n (Φ.vel t) x *ᵥ
          scalarTangentialGrad n (fun y ↦ w t y i) x) j := by
    simpa [vecMaterialDeriv_apply, scalarMaterialDeriv_def] using hrow
  rw [hfn, hrow']
  simp [Matrix.sub_apply, Matrix.mul_apply, mulVec, dotProduct, dirVecSurfaceGrad_apply,
    Matrix.transpose_apply, mul_comm]

/-- **Reynolds surface transport theorem on an evolving `C²` parametric patch**:
`(d/ds)|_{s=t} ∫_{σ_s(Q)} f(s, x) dσ = ∫_{σ_t(Q)} (∂^∘ f + div_Γ(Φ.vel t) * f(t, ·)) dσ`. -/
theorem reynoldsTransport_evolvingPatch {Φ : EvolvingSurfaceFlow}
    {σ₀ : ℝ² → ℝ³} {U : Set ℝ²} {u_t : Set ℝ} {a b : Fin 2 → ℝ} {t : ℝ}
    {nField : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {f : ℝ → (Fin 3 → ℝ) → ℝ}
    (hle : a ≤ b) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hu_t : IsOpen u_t) (ht : t ∈ u_t)
    (hσ₀_mem : ∀ ζ ∈ U, (σ₀ ζ).ofLp ∈ Φ.surface 0)
    (hσ_c2 : ContDiffOn ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ Φ.toFun s (σ₀ (toLp 2 r)).ofLp)
      (u_t ×ˢ (WithLp.ofLp '' U)))
    (hV_diff : ∀ ζ ∈ openParamBox a b, DifferentiableAt ℝ (Φ.vel t) (Φ.toFun t (σ₀ ζ).ofLp))
    (hnc : ∀ s ∈ u_t, ∀ ζ ∈ U,
      ParametricSurface.normalCross (fun z ↦ toLp 2 (Φ.toFun s (σ₀ z).ofLp)) ζ ≠ 0)
    (hinj : ∀ s ∈ u_t, InjOn (fun z ↦ toLp 2 (Φ.toFun s (σ₀ z).ofLp)) (openParamBox a b))
    (hn_unit : ∀ ζ ∈ openParamBox a b, IsUnitNormal (nField t (Φ.toFun t (σ₀ ζ).ofLp)))
    (hn_orth : ∀ ζ ∈ openParamBox a b, ∀ c : Fin 2,
      dotProduct (ParametricSurface.paramTangent
        (fun z ↦ toLp 2 (Φ.toFun t (σ₀ z).ofLp)) ζ c).ofLp
        (nField t (Φ.toFun t (σ₀ ζ).ofLp)) = 0)
    (hf_c1 : ContDiffOn ℝ 1
      (Function.uncurry fun s (ζ : ℝ²) ↦ f s (Φ.toFun s (σ₀ ζ).ofLp)) (u_t ×ˢ U)) :
    let σ : ℝ → ℝ² → ℝ³ := fun s ζ ↦ toLp 2 (Φ.toFun s (σ₀ ζ).ofLp)
    HasDerivAt
      (fun s ↦ ∫ x in WithLp.ofLp '' (σ s '' closedParamBox a b), f s x ∂euclideanSurfaceMeasure)
      (∫ x in WithLp.ofLp '' (σ t '' closedParamBox a b),
        (scalarMaterialDeriv Φ f t x +
          vecSurfaceDiv (nField t x) (Φ.vel t) x * f t x) ∂euclideanSurfaceMeasure) t := by
  intro σ
  let φ₀ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (σ₀ (toLp 2 r)).ofLp
  let toLp3 : (Fin 3 → ℝ) →L[ℝ] ℝ³ :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ofLp2 : ℝ² →L[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hU_ofLp_open : IsOpen (WithLp.ofLp '' U : Set (Fin 2 → ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toHomeomorph.isOpenMap U hU
  have hmem_ofLp : ∀ {ζ : ℝ²}, ζ ∈ U → ζ.ofLp ∈ (WithLp.ofLp '' U : Set (Fin 2 → ℝ)) :=
    fun {ζ} hζ ↦ ⟨ζ, hζ, rfl⟩
  have hσs_c2 : ∀ s ∈ u_t, ContDiffOn ℝ 2 (σ s) U := by
    intro s hs
    have hmap : ContDiffOn ℝ 2 (fun ζ : ℝ² ↦ (s, ζ.ofLp)) U :=
      contDiffOn_const.prodMk ofLp2.contDiff.contDiffOn
    exact toLp3.contDiff.comp_contDiffOn
      (hσ_c2.comp hmap fun ζ hζ ↦ ⟨hs, hmem_ofLp hζ⟩)
  have hpull_eq : ∀ s ∈ u_t, ∀ (g : (Fin 3 → ℝ) → ℝ),
      (∫ x in WithLp.ofLp '' (σ s '' closedParamBox a b), g x ∂euclideanSurfaceMeasure) =
        ∫ ζ in openParamBox a b, g (σ s ζ).ofLp * ParametricSurface.surfaceAreaElement (σ s) ζ := by
    intro s hs g
    have hσ1 : ContDiffOn ℝ 1 (σ s) U := (hσs_c2 s hs).of_le (by norm_num)
    have hae := image_openParamBox_ae_eq_closedParamBox hU hsub hσ1 hle
    have hdiff_open : ∀ ζ ∈ openParamBox a b, DifferentiableAt ℝ (σ s) ζ := fun ζ hζ ↦
      (hσ1.contDiffAt (hU.mem_nhds
        (hsub (openParamBox_subset_closedParamBox a b hζ)))).differentiableAt one_ne_zero
    have hreg_open : ∀ ζ ∈ openParamBox a b, ParametricSurface.surfaceAreaElement (σ s) ζ ≠ 0 :=
      fun ζ hζ ↦ (ParametricSurface.surfaceAreaElement_ne_zero_iff (σ s) ζ).mpr
        (hnc s hs ζ (hsub (openParamBox_subset_closedParamBox a b hζ)))
    rw [setIntegral_euclideanSurfaceMeasure, preimage_image_eq _ (WithLp.ofLp_injective 2),
      ← setIntegral_congr_set hae,
      ParametricSurface.integral_image_eq_integral_mul_surfaceAreaElement
        (measurableSet_openParamBox a b) hdiff_open hreg_open (hinj s hs)]
  let F : ℝ → ℝ² → ℝ := fun s ζ ↦
    f s (Φ.toFun s (σ₀ ζ).ofLp) * ParametricSurface.surfaceAreaElement (σ s) ζ
  have hΨ_open : IsOpen (u_t ×ˢ (WithLp.ofLp '' U : Set (Fin 2 → ℝ))) := hu_t.prod hU_ofLp_open
  have hF_c1 : ContDiffOn ℝ 1 F.uncurry (u_t ×ˢ closedParamBox a b) := by
    have harea_c1 : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ² ↦ ParametricSurface.surfaceAreaElement (σ p.1) p.2) (u_t ×ˢ U) := by
      let Ψ : ℝ × (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun q ↦ Φ.toFun q.1 (φ₀ q.2)
      have hΨ_fd_w := hσ_c2.fderivWithin hΨ_open.uniqueDiffOn
        (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hΨ_fderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) (u_t ×ˢ (WithLp.ofLp '' U)) :=
        hΨ_fd_w.congr fun q hq ↦ (fderivWithin_of_isOpen hΨ_open hq).symm
      let map2 : ℝ × ℝ² → ℝ × (Fin 2 → ℝ) := fun p ↦ (p.1, ofLp2 p.2)
      have hmap2_c1 : ContDiff ℝ 1 map2 :=
        contDiff_fst.prodMk (ofLp2.contDiff.comp contDiff_snd)
      have hJ_entry_c1 : ∀ (i : Fin 3) (c : Fin 2), ContDiffOn ℝ 1
          (fun p : ℝ × ℝ² ↦ fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single c 1) i) (u_t ×ˢ U) := by
        intro i c
        let ev : ((ℝ × (Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
            (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) ((0 : ℝ), Pi.single c (1 : ℝ)))
        exact ev.contDiff.comp_contDiffOn
          (hΨ_fderiv_c1.comp hmap2_c1.contDiffOn fun p hp ↦ ⟨hp.1, hmem_ofLp hp.2⟩)
      have hJ_eq_on : ∀ p ∈ u_t ×ˢ U, ∀ (i : Fin 3) (c : Fin 2),
          (ParametricSurface.paramTangent (σ p.1) p.2 c).ofLp i =
            fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single c 1) i := by
        rintro ⟨s, ζ⟩ ⟨hs, hζ⟩ i c
        have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ (s, ζ.ofLp)) (s, ζ.ofLp) :=
          ((hσ_c2.contDiffAt (hΨ_open.mem_nhds ⟨hs, hmem_ofLp hζ⟩)).differentiableAt
            (by norm_num)).hasFDerivAt
        have hφs_at : HasFDerivAt (fun r ↦ Φ.toFun s (φ₀ r))
            ((fderiv ℝ Ψ (s, ζ.ofLp)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) ζ.ofLp :=
          hΨ_at.comp ζ.ofLp (hasFDerivAt_prodMk_right s ζ.ofLp)
        rw [← paramJacobian_col_eq_paramTangent_of_diff hφs_at.differentiableAt c]
        dsimp only
        rw [paramJacobian_apply]
        have hi_at : HasFDerivAt (fun r ↦ Φ.toFun s (φ₀ r) i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
              ((fderiv ℝ Ψ (s, ζ.ofLp)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))))
            ζ.ofLp :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
            |>.comp ζ.ofLp hφs_at
        change fderiv ℝ (fun r ↦ Φ.toFun s (φ₀ r) i) ζ.ofLp (Pi.single c 1) = _
        rw [hi_at.fderiv]
        rfl
      let detFn : ℝ × ℝ² → ℝ := fun p ↦
        (∑ i : Fin 3, fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 0 1) i *
            fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 0 1) i) *
          (∑ i : Fin 3, fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 1 1) i *
            fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 1 1) i) -
        (∑ i : Fin 3, fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 0 1) i *
            fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 1 1) i) *
          (∑ i : Fin 3, fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 1 1) i *
            fderiv ℝ Ψ (p.1, p.2.ofLp) (0, Pi.single 0 1) i)
      have hdet_c1 : ContDiffOn ℝ 1 detFn (u_t ×ˢ U) := by
        refine ((ContDiffOn.sum fun i _ ↦ (hJ_entry_c1 i 0).mul (hJ_entry_c1 i 0)).mul
          (ContDiffOn.sum fun i _ ↦ (hJ_entry_c1 i 1).mul (hJ_entry_c1 i 1))).sub
          ((ContDiffOn.sum fun i _ ↦ (hJ_entry_c1 i 0).mul (hJ_entry_c1 i 1)).mul
          (ContDiffOn.sum fun i _ ↦ (hJ_entry_c1 i 1).mul (hJ_entry_c1 i 0)))
      have hdet_eq : ∀ p ∈ u_t ×ˢ U, detFn p = (ParametricSurface.firstFundForm (σ p.1) p.2).det :=
        by
          rintro ⟨s, ζ⟩ hp
          rw [Matrix.det_fin_two]
          simp only [detFn, ParametricSurface.firstFundForm_apply,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          simp_rw [hJ_eq_on (s, ζ) hp]
          ring
      have hsqrt_c1 : ContDiffOn ℝ 1 (fun p ↦ Real.sqrt (detFn p)) (u_t ×ˢ U) := by
        intro p hp
        have hpos : detFn p ≠ 0 := by
          rw [hdet_eq p hp]
          exact ((ParametricSurface.firstFundForm_det_pos_iff (σ p.1) p.2).mpr
            (hnc p.1 hp.1 p.2 hp.2)).ne'
        exact ((Real.contDiffAt_sqrt hpos).of_le
          (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞))).comp_contDiffWithinAt p
          (hdet_c1 p hp)
      refine hsqrt_c1.congr fun p hp ↦ ?_
      rw [ParametricSurface.surfaceAreaElement_eq_sqrt_det_firstFundForm, hdet_eq p hp]
    exact (hf_c1.mul harea_c1).mono (prod_mono_right hsub)
  have hvol_lt : volume (openParamBox a b) ≠ ⊤ :=
    ((measure_mono (openParamBox_subset_closedParamBox a b)).trans_lt
      (isCompact_closedParamBox a b).measure_lt_top).ne
  have hfd_int := hasFDerivAt_integral_of_contDiffOn (hu_t.mem_nhds ht)
    (isCompact_closedParamBox a b) hvol_lt (openParamBox_subset_closedParamBox a b) hF_c1
  have hclm_int : IntegrableOn (fun ζ ↦ fderiv ℝ (fun s ↦ F s ζ) t) (openParamBox a b) := by
    have hcont_d : ContinuousOn (fun ζ : ℝ² ↦ fderiv ℝ (fun s ↦ F s ζ) t)
        (closedParamBox a b) := by
      have h1 := (hF_c1.fderiv_left hu_t (n := 0)).continuousOn
      exact h1.comp (Continuous.prodMk_right t).continuousOn fun ζ hζ ↦ ⟨ht, hζ⟩
    exact hcont_d.integrableOn_of_subset_isCompact (isCompact_closedParamBox a b)
      (measurableSet_openParamBox a b) (openParamBox_subset_closedParamBox a b) hvol_lt
  have hd_int : HasDerivAt (fun s ↦ ∫ ζ in openParamBox a b, F s ζ)
      (∫ ζ in openParamBox a b, (fderiv ℝ (fun s ↦ F s ζ) t) 1) t := by
    have h1 := hfd_int.hasDerivAt
    rw [ContinuousLinearMap.integral_apply hclm_int] at h1
    exact h1
  have hlhs_ev : (fun s ↦ ∫ x in WithLp.ofLp '' (σ s '' closedParamBox a b),
      f s x ∂euclideanSurfaceMeasure) =ᶠ[𝓝 t] fun s ↦ ∫ ζ in openParamBox a b, F s ζ := by
    filter_upwards [hu_t.mem_nhds ht] with s hs using hpull_eq s hs (f s)
  refine (hd_int.congr_of_eventuallyEq hlhs_ev).congr_deriv ?_
  rw [hpull_eq t ht]
  refine setIntegral_congr_fun (measurableSet_openParamBox a b) fun ζ hζ ↦ ?_
  have hζ_U : ζ ∈ U := hsub (openParamBox_subset_closedParamBox a b hζ)
  have hσ₀_nhds : ∀ᶠ z in 𝓝 ζ, (σ₀ z).ofLp ∈ Φ.surface 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hζ_U) fun z hz ↦ hσ₀_mem z hz
  have hσ_c2_at : ContDiffAt ℝ 2
      (Function.uncurry fun s (r : Fin 2 → ℝ) ↦ Φ.toFun s (σ₀ (toLp 2 r)).ofLp) (t, ζ.ofLp) :=
    hσ_c2.contDiffAt (hΨ_open.mem_nhds ⟨ht, hmem_ofLp hζ_U⟩)
  have hd_area := hasDerivAt_surfaceAreaElement_evolvingPatch (hn_unit ζ hζ) hσ₀_nhds hσ_c2_at
    (hV_diff ζ hζ) (hnc t ht ζ hζ_U) (hn_orth ζ hζ)
  have hf_diff_s : DifferentiableAt ℝ (fun s ↦ f s (Φ.toFun s (σ₀ ζ).ofLp)) t := by
    have hd_p := (hf_c1.contDiffAt ((hu_t.prod hU).mem_nhds (x := (t, ζ)) ⟨ht, hζ_U⟩))
      |>.differentiableAt one_ne_zero
    exact (hd_p.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_left_const t ζ)).differentiableAt
  have hd_f : HasDerivAt (fun s ↦ f s (Φ.toFun s (σ₀ ζ).ofLp))
      (scalarMaterialDeriv Φ f t (σ t ζ).ofLp) t := by
    have hinv_z : Φ.invFun t (σ t ζ).ofLp = (σ₀ ζ).ofLp := Φ.left_inv t (hσ₀_mem ζ hζ_U)
    simpa [scalarMaterialDeriv_def, hinv_z] using hf_diff_s.hasDerivAt
  have hd_F : HasDerivAt (fun s ↦ F s ζ)
      (scalarMaterialDeriv Φ f t (σ t ζ).ofLp * ParametricSurface.surfaceAreaElement (σ t) ζ +
        f t (Φ.toFun t (σ₀ ζ).ofLp) *
          (vecSurfaceDiv (nField t (Φ.toFun t (σ₀ ζ).ofLp)) (Φ.vel t) (Φ.toFun t (σ₀ ζ).ofLp) *
            ParametricSurface.surfaceAreaElement (σ t) ζ)) t := hd_f.mul hd_area
  rw [hd_F.hasFDerivAt.fderiv]
  change (1 : ℝ) • _ = (scalarMaterialDeriv Φ f t (σ t ζ).ofLp +
    vecSurfaceDiv (nField t (Φ.toFun t (σ₀ ζ).ofLp)) (Φ.vel t) (Φ.toFun t (σ₀ ζ).ofLp) *
      f t (Φ.toFun t (σ₀ ζ).ofLp)) * ParametricSurface.surfaceAreaElement (σ t) ζ
  rw [one_smul]
  ring

end EvolvingPatchTransport

end FiniteElement.SurfaceLift

end
