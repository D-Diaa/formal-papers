/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.TangentialCalculus.Divergence

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Surface Rate-of-Strain Tensor, Advection Operators, and Closed-Surface Green Identities

This module develops tangential-normal vector splittings, first-order surface vector-calculus
identities, the Boussinesq–Scriven surface rate-of-strain (deformation) tensor, directional and
covariant surface advection operators, closed-surface integration-by-parts formulas, and a
doubly-periodic `C2SurfaceAtlas` constructor instantiated on embedded tori of revolution in `ℝ³`:

1. **Tangential-normal decomposition**: `tangentialPart`, `normalComponent`, `normalPart`, exact
   orthogonal splitting `v = tangentialPart n v + normalPart n v`, and Pythagorean norm identity.
2. **Surface vector-gradient identities**: dot-product tangential gradient rule
   `∇_Γ(w ⬝ᵥ v) = (∇_Γ^{dir} w)ᵀ v + (∇_Γ^{dir} v)ᵀ w`, covariant gradient normal splitting
   `∇_Γ^{cov} v = ∇_Γ^{cov}(P v) + (v ⬝ᵥ n) H`, directional-to-covariant decomposition
   `∇_Γ^{dir} v = ∇_Γ^{cov} v + n ⊗ ∇_Γ(v ⬝ᵥ n) - n ⊗ (H v)` under Weingarten symmetry, and
   surface divergence tangential-normal splitting `div_Γ v = div_Γ(P v) + (v ⬝ᵥ n) κ`.
3. **Boussinesq–Scriven rate-of-strain tensor & surface advection**: symmetric in-plane tensor
   `surfaceRateOfStrain n v x = 2⁻¹ • (∇_Γ^{cov} v + (∇_Γ^{cov} v)ᵀ)`, Frobenius contraction
   identities against `covVecSurfaceGrad` and `dirVecSurfaceGrad`, directional and covariant
   advection `dirSurfaceAdvect` and `covSurfaceAdvect`, and their normal-curvature relation.
4. **Closed-surface Green identities & doubly-periodic torus model**: scalar-vector surface
   integration by parts, Boussinesq–Scriven viscous Green formula, skew-symmetric advection
   identities on closed `IsCompactOrientedC2Surface Γ ∅ nField nBdry`, and the doubly-periodic
   `C2SurfaceAtlas.doublyPeriodicPatch` constructor applied to `torusChart R r` (`0 < r < R`).

## Main declarations

* `TangentialCalculus.tangentialPart`, `TangentialCalculus.normalComponent`,
  `TangentialCalculus.normalPart`: orthogonal decomposition relative to a unit normal `n`.
* `TangentialCalculus.surfaceRateOfStrain`: Boussinesq–Scriven deformation tensor `E_Γ(v)`.
* `TangentialCalculus.dirSurfaceAdvect`, `TangentialCalculus.covSurfaceAdvect`: directional and
  covariant surface advection `(z ⬝ ∇_Γ) w` and `(z ⬝ ∇_Γ^{cov}) w`.
* `TangentialCalculus.scalarTangentialGrad_dotProduct`,
  `TangentialCalculus.covVecSurfaceGrad_eq_tangential_add_normal_weingarten`,
  `TangentialCalculus.dirVecSurfaceGrad_eq_covVecSurfaceGrad_add`,
  `TangentialCalculus.vecSurfaceDiv_eq_tangential_add_meanCurvature`: vector-calculus identities.
* `TangentialCalculus.closedSurface_integral_dotProduct_scalarTangentialGrad`,
  `TangentialCalculus.closedSurface_integral_tensorSurfaceDiv_surfaceRateOfStrain`: closed-surface
  integration-by-parts and Boussinesq–Scriven Green formulas.
* `TangentialCalculus.C2SurfaceAtlas.doublyPeriodicPatch`, `TangentialCalculus.torusChart`,
  `TangentialCalculus.isCompactOrientedC2Surface_torus`: closed doubly-periodic surface atlas and
  embedded torus constructor.
-/

public section

open Function Matrix MeasureTheory Measure Set WithLp
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace TangentialCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Tangential-normal decomposition of ambient vectors -/

section TangentialNormalSplit

/-- Tangential projection `v_T = P(n) v` of an ambient vector `v : Fin 3 → ℝ`. -/
def tangentialPart (n v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  tangentProj n *ᵥ v

theorem tangentialPart_def (n v : Fin 3 → ℝ) :
    tangentialPart n v = tangentProj n *ᵥ v := by rfl

@[simp, grind =]
theorem tangentialPart_apply (n v : Fin 3 → ℝ) (i : Fin 3) :
    tangentialPart n v i = (tangentProj n *ᵥ v) i := by rfl

/-- Scalar normal component `v_N = v ⬝ᵥ n` of `v : Fin 3 → ℝ` along `n`. -/
def normalComponent (n v : Fin 3 → ℝ) : ℝ :=
  dotProduct v n

theorem normalComponent_def (n v : Fin 3 → ℝ) :
    normalComponent n v = dotProduct v n := by rfl

@[simp, grind =]
theorem normalComponent_zero (n : Fin 3 → ℝ) : normalComponent n 0 = 0 := by
  simp [normalComponent_def]

/-- Normal vector part `v_n = Q(n) v = (v ⬝ᵥ n) • n` of `v : Fin 3 → ℝ`. -/
def normalPart (n v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  normalProj n *ᵥ v

theorem normalPart_def (n v : Fin 3 → ℝ) :
    normalPart n v = normalProj n *ᵥ v := by rfl

/-- Explicit scalar-multiple form `normalPart n v = normalComponent n v • n`. -/
theorem normalPart_eq_smul (n v : Fin 3 → ℝ) :
    normalPart n v = normalComponent n v • n := by
  rw [normalPart_def, normalProj_mulVec, dotProduct_comm, ← normalComponent_def]

@[simp, grind =]
theorem tangentialPart_zero (n : Fin 3 → ℝ) : tangentialPart n 0 = 0 := by
  simp [tangentialPart_def]

@[simp, grind =]
theorem normalPart_zero (n : Fin 3 → ℝ) : normalPart n 0 = 0 := by
  simp [normalPart_def]

/-- Orthogonal tangential-normal decomposition `tangentialPart n v + normalPart n v = v`. -/
@[simp]
theorem tangentialPart_add_normalPart (n v : Fin 3 → ℝ) :
    tangentialPart n v + normalPart n v = v := by
  rw [tangentialPart_def, normalPart_def, ← add_mulVec, tangentProj_add_normalProj, one_mulVec]

/-- When `n` is a unit normal, `tangentialPart n v` is orthogonal to `n`. -/
theorem dotProduct_tangentialPart_normal {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (v : Fin 3 → ℝ) :
    dotProduct (tangentialPart n v) n = 0 := by
  rw [tangentialPart_def, dotProduct_comm, dotProduct_self_tangentProj_mulVec hn]

/-- When `n` is a unit normal, `IsTangentialVec n (tangentialPart n v)`. -/
theorem isTangentialVec_tangentialPart {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (v : Fin 3 → ℝ) :
    IsTangentialVec n (tangentialPart n v) := by
  rw [tangentialPart_def]
  exact isTangentialVec_tangentProj_mulVec hn v

/-- Idempotence `tangentialPart n (tangentialPart n v) = tangentialPart n v` for unit `n`. -/
theorem tangentialPart_idem {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (v : Fin 3 → ℝ) :
    tangentialPart n (tangentialPart n v) = tangentialPart n v := by
  rw [tangentialPart_def, tangentialPart_def, mulVec_mulVec, tangentProj_mul_tangentProj hn]

/-- Vanishing of `tangentialPart n n` for a unit normal `n`. -/
theorem tangentialPart_self_eq_zero {n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    tangentialPart n n = 0 := by
  rw [tangentialPart_def, tangentProj_mulVec_self hn]

/-- Pythagorean decomposition `v ⬝ᵥ v = (tangentialPart n v ⬝ᵥ tangentialPart n v) + (v ⬝ᵥ n)²`. -/
theorem dotProduct_self_eq_tangentialPart_add_normalComponent_sq
    {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (v : Fin 3 → ℝ) :
    dotProduct v v =
      dotProduct (tangentialPart n v) (tangentialPart n v) + (normalComponent n v) ^ 2 := by
  conv_lhs => rw [← tangentialPart_add_normalPart n v]
  have horth : dotProduct (tangentialPart n v) (normalPart n v) = 0 := by
    rw [normalPart_eq_smul, dotProduct_smul, dotProduct_tangentialPart_normal hn, smul_zero]
  have hnorm_sq : dotProduct (normalPart n v) (normalPart n v) = (normalComponent n v) ^ 2 := by
    rw [normalPart_eq_smul, smul_dotProduct, dotProduct_smul, hn.dotProduct_self]
    simp [smul_eq_mul, sq]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
    dotProduct_comm (normalPart n v) (tangentialPart n v), horth, hnorm_sq]
  ring

end TangentialNormalSplit

/-! ### 2. First-order surface vector-gradient and divergence identities -/

section VectorIdentities

/-- **Tangential gradient of a dot product**: for ambient vector fields `w, v` differentiable at
`x`, `∇_Γ(w ⬝ᵥ v)(x) = (∇_Γ^{dir} w(x))ᵀ *ᵥ v(x) + (∇_Γ^{dir} v(x))ᵀ *ᵥ w(x)`. -/
theorem scalarTangentialGrad_dotProduct {n : Fin 3 → ℝ} {w v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hw : DifferentiableAt ℝ w x) (hv : DifferentiableAt ℝ v x) :
    scalarTangentialGrad n (fun y ↦ dotProduct (w y) (v y)) x =
      (dirVecSurfaceGrad n w x)ᵀ *ᵥ v x + (dirVecSurfaceGrad n v x)ᵀ *ᵥ w x := by
  have hw_i (k : Fin 3) : DifferentiableAt ℝ (fun y ↦ w y k) x := differentiableAt_pi.mp hw k
  have hv_i (k : Fin 3) : DifferentiableAt ℝ (fun y ↦ v y k) x := differentiableAt_pi.mp hv k
  have hdot : (fun y ↦ dotProduct (w y) (v y)) =
      fun y ↦ ∑ k ∈ Finset.univ, ((fun y ↦ w y k) * fun y ↦ v y k) y := rfl
  have hgrad_sum :
      ambientGrad (fun y ↦ ∑ k ∈ Finset.univ, ((fun y ↦ w y k) * fun y ↦ v y k) y) x =
        ∑ k : Fin 3, (w x k • ambientGrad (fun y ↦ v y k) x +
          v x k • ambientGrad (fun y ↦ w y k) x) := by
    rw [ambientGrad_sum Finset.univ (fun k _ ↦ (hw_i k).mul (hv_i k))]
    exact Finset.sum_congr rfl fun k _ ↦ ambientGrad_mul (hw_i k) (hv_i k)
  ext i
  rw [scalarTangentialGrad_def, hdot, hgrad_sum]
  simp only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply, dirVecSurfaceGrad_apply,
    scalarTangentialGrad_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Covariant surface gradient of a normal vector field**: for a scalar field `f` and unit normal
field `nField` differentiable at `x`, `∇_Γ^{cov}(f • n)(x) = f(x) • H(x)`. -/
theorem covVecSurfaceGrad_normal_smul {f : (Fin 3 → ℝ) → ℝ} {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hn : ∀ᶠ y in 𝓝 x, IsUnitNormal (nField y))
    (hf : DifferentiableAt ℝ f x) (hd : DifferentiableAt ℝ nField x) :
    covVecSurfaceGrad (nField x) (fun y ↦ f y • nField y) x =
      f x • weingartenMap nField x := by
  rw [covVecSurfaceGrad_def, dirVecSurfaceGrad_scalar_mul (nField x) hf hd, Matrix.mul_add,
    Matrix.mul_smul, ← covVecSurfaceGrad_def, covVecSurfaceGrad_normal_eq_weingartenMap hn hd]
  have hzero : tangentProj (nField x) *
      Matrix.vecMulVec (nField x) (scalarTangentialGrad (nField x) f x) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hmul : ∑ k : Fin 3, tangentProj (nField x) i k * (nField x k *
        scalarTangentialGrad (nField x) f x j) =
        (tangentProj (nField x) *ᵥ nField x) i * scalarTangentialGrad (nField x) f x j := by
      simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [hmul, tangentProj_mulVec_self hn.self_of_nhds, Pi.zero_apply, zero_mul]
  rw [hzero, add_zero]

/-- **Covariant surface gradient tangential-normal splitting**:
`∇_Γ^{cov} v = ∇_Γ^{cov}(P v) + (v ⬝ᵥ n) • H`. -/
theorem covVecSurfaceGrad_eq_tangential_add_normal_weingarten
    {v nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hn : ∀ᶠ y in 𝓝 x, IsUnitNormal (nField y))
    (hv : DifferentiableAt ℝ v x) (hd : DifferentiableAt ℝ nField x) :
    covVecSurfaceGrad (nField x) v x =
      covVecSurfaceGrad (nField x) (fun y ↦ tangentialPart (nField y) (v y)) x +
        normalComponent (nField x) (v x) • weingartenMap nField x := by
  have hvn_diff : DifferentiableAt ℝ (fun y ↦ normalComponent (nField y) (v y)) x := by
    change DifferentiableAt ℝ (fun y ↦ ∑ i : Fin 3, v y i * nField y i) x
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.mp hv i).mul (differentiableAt_pi.mp hd i)
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ normalPart (nField y) (v y)) x := by
    have hfn : (fun y ↦ normalPart (nField y) (v y)) =
        fun y ↦ normalComponent (nField y) (v y) • nField y :=
      funext fun y ↦ normalPart_eq_smul (nField y) (v y)
    rw [hfn]
    exact hvn_diff.smul hd
  have htan_diff : DifferentiableAt ℝ (fun y ↦ tangentialPart (nField y) (v y)) x := by
    have hfn : (fun y ↦ tangentialPart (nField y) (v y)) =
        fun y ↦ v y - normalPart (nField y) (v y) := by
      funext y; exact eq_sub_of_add_eq (tangentialPart_add_normalPart (nField y) (v y))
    rw [hfn]
    exact hv.sub hnorm_diff
  have hvn_smul : DifferentiableAt ℝ
      (fun y ↦ normalComponent (nField y) (v y) • nField y) x := hvn_diff.smul hd
  have hsplit : v =
      fun y ↦ tangentialPart (nField y) (v y) +
        normalComponent (nField y) (v y) • nField y := by
    funext y
    rw [← normalPart_eq_smul, tangentialPart_add_normalPart]
  conv_lhs => rw [hsplit]
  rw [covVecSurfaceGrad_def, dirVecSurfaceGrad_add (nField x) htan_diff hvn_smul,
    Matrix.mul_add, ← covVecSurfaceGrad_def, ← covVecSurfaceGrad_def,
    covVecSurfaceGrad_normal_smul hn hvn_diff hd]

/-- **Directional-to-covariant vector gradient relation**: when `H(x)` is symmetric
(`(weingartenMap nField x)ᵀ = weingartenMap nField x`),
`∇_Γ^{dir} v = ∇_Γ^{cov} v + n ⊗ ∇_Γ(v ⬝ᵥ n) - n ⊗ (H v)`. -/
theorem dirVecSurfaceGrad_eq_covVecSurfaceGrad_add
    {v nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hsymm : (weingartenMap nField x)ᵀ = weingartenMap nField x)
    (hv : DifferentiableAt ℝ v x) (hd : DifferentiableAt ℝ nField x) :
    dirVecSurfaceGrad (nField x) v x =
      covVecSurfaceGrad (nField x) v x +
        Matrix.vecMulVec (nField x)
          (scalarTangentialGrad (nField x) (fun y ↦ dotProduct (v y) (nField y)) x) -
        Matrix.vecMulVec (nField x) (weingartenMap nField x *ᵥ v x) := by
  have hprod := scalarTangentialGrad_dotProduct (n := nField x) hv hd
  have hH : (dirVecSurfaceGrad (nField x) nField x)ᵀ *ᵥ v x = weingartenMap nField x *ᵥ v x := by
    rw [← weingartenMap_def, hsymm]
  have hDTn : (dirVecSurfaceGrad (nField x) v x)ᵀ *ᵥ nField x =
      scalarTangentialGrad (nField x) (fun y ↦ dotProduct (v y) (nField y)) x -
        weingartenMap nField x *ᵥ v x := by
    rw [hprod, hH, add_sub_cancel_right]
  have hQ : normalProj (nField x) * dirVecSurfaceGrad (nField x) v x =
      Matrix.vecMulVec (nField x) ((dirVecSurfaceGrad (nField x) v x)ᵀ *ᵥ nField x) := by
    ext i j
    simp only [normalProj_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  calc dirVecSurfaceGrad (nField x) v x
      = (tangentProj (nField x) + normalProj (nField x)) * dirVecSurfaceGrad (nField x) v x := by
          rw [tangentProj_add_normalProj, Matrix.one_mul]
    _ = covVecSurfaceGrad (nField x) v x +
          normalProj (nField x) * dirVecSurfaceGrad (nField x) v x := by
          rw [Matrix.add_mul, covVecSurfaceGrad_def]
    _ = covVecSurfaceGrad (nField x) v x +
          Matrix.vecMulVec (nField x)
            (scalarTangentialGrad (nField x) (fun y ↦ dotProduct (v y) (nField y)) x) -
          Matrix.vecMulVec (nField x) (weingartenMap nField x *ᵥ v x) := by
          rw [hQ, hDTn]
          ext i j
          simp [Matrix.vecMulVec_apply, mul_sub, add_sub_assoc]

/-- **Surface divergence tangential-normal splitting**:
`div_Γ v = div_Γ(P v) + (v ⬝ᵥ n) * κ`. -/
theorem vecSurfaceDiv_eq_tangential_add_meanCurvature
    {v nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hn : IsUnitNormal (nField x))
    (hv : DifferentiableAt ℝ v x) (hd : DifferentiableAt ℝ nField x) :
    vecSurfaceDiv (nField x) v x =
      vecSurfaceDiv (nField x) (fun y ↦ tangentialPart (nField y) (v y)) x +
        normalComponent (nField x) (v x) * meanCurvature nField x := by
  have hvn_diff : DifferentiableAt ℝ (fun y ↦ normalComponent (nField y) (v y)) x := by
    change DifferentiableAt ℝ (fun y ↦ ∑ i : Fin 3, v y i * nField y i) x
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.mp hv i).mul (differentiableAt_pi.mp hd i)
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ normalPart (nField y) (v y)) x := by
    have hfn : (fun y ↦ normalPart (nField y) (v y)) =
        fun y ↦ normalComponent (nField y) (v y) • nField y :=
      funext fun y ↦ normalPart_eq_smul (nField y) (v y)
    rw [hfn]
    exact hvn_diff.smul hd
  have htan_diff : DifferentiableAt ℝ (fun y ↦ tangentialPart (nField y) (v y)) x := by
    have hfn : (fun y ↦ tangentialPart (nField y) (v y)) =
        fun y ↦ v y - normalPart (nField y) (v y) := by
      funext y; exact eq_sub_of_add_eq (tangentialPart_add_normalPart (nField y) (v y))
    rw [hfn]
    exact hv.sub hnorm_diff
  have hvn_smul : DifferentiableAt ℝ
      (fun y ↦ normalComponent (nField y) (v y) • nField y) x := hvn_diff.smul hd
  have hsplit : v =
      fun y ↦ tangentialPart (nField y) (v y) +
        normalComponent (nField y) (v y) • nField y := by
    funext y
    rw [← normalPart_eq_smul, tangentialPart_add_normalPart]
  conv_lhs => rw [hsplit]
  have hgrad_orth : dotProduct
      (scalarTangentialGrad (nField x) (fun y ↦ normalComponent (nField y) (v y)) x)
      (nField x) = 0 := by
    rw [dotProduct_comm]
    exact isTangentialVec_scalarTangentialGrad hn _ x
  rw [vecSurfaceDiv_add (nField x) htan_diff hvn_smul,
    vecSurfaceDiv_scalar_mul (nField x) hvn_diff hd, hgrad_orth, zero_add,
    ← meanCurvature_eq_vecSurfaceDiv]

end VectorIdentities

/-! ### 3. Boussinesq–Scriven surface rate-of-strain tensor and surface advection -/

section StrainAndAdvection

/-- **Boussinesq–Scriven surface rate-of-strain (deformation) tensor**:
`E_Γ(v)(x) = 2⁻¹ • (∇_Γ^{cov} v(x) + (∇_Γ^{cov} v(x))ᵀ)`. -/
def surfaceRateOfStrain (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ)⁻¹ • (covVecSurfaceGrad n v x + (covVecSurfaceGrad n v x)ᵀ)

theorem surfaceRateOfStrain_def (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    surfaceRateOfStrain n v x =
      (2 : ℝ)⁻¹ • (covVecSurfaceGrad n v x + (covVecSurfaceGrad n v x)ᵀ) := by rfl

@[simp, grind =]
theorem surfaceRateOfStrain_apply (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    surfaceRateOfStrain n v x i j =
      (2 : ℝ)⁻¹ * (covVecSurfaceGrad n v x i j + covVecSurfaceGrad n v x j i) := by
  simp [surfaceRateOfStrain_def]

/-- `surfaceRateOfStrain` is symmetric everywhere. -/
@[simp]
theorem transpose_surfaceRateOfStrain (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    (surfaceRateOfStrain n v x)ᵀ = surfaceRateOfStrain n v x := by
  rw [surfaceRateOfStrain_def, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- For a unit normal `n`, `surfaceRateOfStrain n v x` is an in-plane tensor. -/
theorem isInPlaneTensor_surfaceRateOfStrain {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    IsInPlaneTensor n (surfaceRateOfStrain n v x) := by
  have hcov := isInPlaneTensor_covVecSurfaceGrad hn v x
  refine ⟨?_, ?_⟩
  · rw [surfaceRateOfStrain_def, smul_mulVec, add_mulVec, hcov.1, hcov.2, add_zero, smul_zero]
  · rw [transpose_surfaceRateOfStrain, surfaceRateOfStrain_def, smul_mulVec, add_mulVec,
      hcov.1, hcov.2, add_zero, smul_zero]

@[simp]
theorem surfaceRateOfStrain_const (n c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    surfaceRateOfStrain n (fun _ ↦ c) x = 0 := by
  simp [surfaceRateOfStrain_def, covVecSurfaceGrad_def]

theorem surfaceRateOfStrain_add (n : Fin 3 → ℝ) {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    surfaceRateOfStrain n (fun y ↦ u y + v y) x =
      surfaceRateOfStrain n u x + surfaceRateOfStrain n v x := by
  rw [surfaceRateOfStrain_def, covVecSurfaceGrad_def, dirVecSurfaceGrad_add n hu hv,
    Matrix.mul_add, ← covVecSurfaceGrad_def, ← covVecSurfaceGrad_def, transpose_add]
  ext i j; simp [surfaceRateOfStrain_apply]; ring

theorem surfaceRateOfStrain_sub (n : Fin 3 → ℝ) {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    surfaceRateOfStrain n (fun y ↦ u y - v y) x =
      surfaceRateOfStrain n u x - surfaceRateOfStrain n v x := by
  rw [surfaceRateOfStrain_def, covVecSurfaceGrad_def, dirVecSurfaceGrad_sub n hu hv,
    Matrix.mul_sub, ← covVecSurfaceGrad_def, ← covVecSurfaceGrad_def, transpose_sub]
  ext i j; simp [surfaceRateOfStrain_apply]; ring

theorem surfaceRateOfStrain_smul (n : Fin 3 → ℝ) (c : ℝ) {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hv : DifferentiableAt ℝ v x) :
    surfaceRateOfStrain n (fun y ↦ c • v y) x = c • surfaceRateOfStrain n v x := by
  rw [surfaceRateOfStrain_def, covVecSurfaceGrad_def, dirVecSurfaceGrad_smul n c hv,
    Matrix.mul_smul, ← covVecSurfaceGrad_def, transpose_smul]
  ext i j; simp [surfaceRateOfStrain_apply]; ring

/-- Trace of `surfaceRateOfStrain n v x` equals `vecSurfaceDiv n v x` for unit normal `n`. -/
theorem trace_surfaceRateOfStrain {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    (surfaceRateOfStrain n v x).trace = vecSurfaceDiv n v x := by
  rw [surfaceRateOfStrain_def, trace_smul, trace_add, trace_transpose,
    ← vecSurfaceDiv_eq_trace_covVecSurfaceGrad hn, smul_eq_mul]
  ring

/-- Frobenius inner product of `surfaceRateOfStrain` with `covVecSurfaceGrad` equals the
symmetric strain inner product `⟪E_Γ(w), E_Γ(v)⟫_ℝ`. -/
theorem frobenius_inner_surfaceRateOfStrain_covVecSurfaceGrad (n : Fin 3 → ℝ)
    (w v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪surfaceRateOfStrain n w x, covVecSurfaceGrad n v x⟫_ℝ =
      ⟪surfaceRateOfStrain n w x, surfaceRateOfStrain n v x⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  have hsymm : ∀ i j : Fin 3, surfaceRateOfStrain n w x j i = surfaceRateOfStrain n w x i j :=
    fun i j ↦ congrFun (congrFun (transpose_surfaceRateOfStrain n w x) i) j
  have hswap :
      (∑ i : Fin 3, ∑ j : Fin 3, surfaceRateOfStrain n w x i j * covVecSurfaceGrad n v x j i) =
        ∑ i : Fin 3, ∑ j : Fin 3, surfaceRateOfStrain n w x i j * covVecSurfaceGrad n v x i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j]
  simp only [surfaceRateOfStrain_apply (n := n) (v := v)]
  have hexpand :
      (∑ i : Fin 3, ∑ j : Fin 3,
          surfaceRateOfStrain n w x i j *
            (2⁻¹ * (covVecSurfaceGrad n v x i j + covVecSurfaceGrad n v x j i))) =
        2⁻¹ * ((∑ i : Fin 3, ∑ j : Fin 3,
            surfaceRateOfStrain n w x i j * covVecSurfaceGrad n v x i j) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            surfaceRateOfStrain n w x i j * covVecSurfaceGrad n v x j i) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, hswap]
  ring

/-- Frobenius inner product of `surfaceRateOfStrain` with `dirVecSurfaceGrad` equals
`⟪E_Γ(w), E_Γ(v)⟫_ℝ` for unit normal `n`. -/
theorem frobenius_inner_surfaceRateOfStrain_dirVecSurfaceGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (w v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪surfaceRateOfStrain n w x, dirVecSurfaceGrad n v x⟫_ℝ =
      ⟪surfaceRateOfStrain n w x, surfaceRateOfStrain n v x⟫_ℝ := by
  rw [← frobenius_inner_covVecSurfaceGrad_eq (isInPlaneTensor_surfaceRateOfStrain hn w x),
    frobenius_inner_surfaceRateOfStrain_covVecSurfaceGrad]

/-- On a neighborhood where `nField` is unit normal with symmetric Weingarten map, the surface
rate-of-strain of `nField` equals `weingartenMap nField`. -/
theorem surfaceRateOfStrain_normal_eq_weingartenMap {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : Fin 3 → ℝ} (hn : ∀ᶠ y in 𝓝 x, IsUnitNormal (nField y))
    (hd : DifferentiableAt ℝ nField x)
    (hsymm : (weingartenMap nField x)ᵀ = weingartenMap nField x) :
    surfaceRateOfStrain (nField x) nField x = weingartenMap nField x := by
  rw [surfaceRateOfStrain_def, covVecSurfaceGrad_normal_eq_weingartenMap hn hd, hsymm]
  ext i j; simp; ring

/-- **Directional surface advection** `(z ⬝ ∇_Γ^{dir}) w(x) = (∇_Γ^{dir} w(x)) *ᵥ z(x)`. -/
def dirSurfaceAdvect (n : Fin 3 → ℝ) (z w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  dirVecSurfaceGrad n w x *ᵥ z x

theorem dirSurfaceAdvect_def (n : Fin 3 → ℝ) (z w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    dirSurfaceAdvect n z w x = dirVecSurfaceGrad n w x *ᵥ z x := by rfl

/-- **Covariant surface advection** `(z ⬝ ∇_Γ^{cov}) w(x) = (∇_Γ^{cov} w(x)) *ᵥ z(x)`. -/
def covSurfaceAdvect (n : Fin 3 → ℝ) (z w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  covVecSurfaceGrad n w x *ᵥ z x

theorem covSurfaceAdvect_def (n : Fin 3 → ℝ) (z w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    covSurfaceAdvect n z w x = covVecSurfaceGrad n w x *ᵥ z x := by rfl

/-- `covSurfaceAdvect` is the tangential projection of `dirSurfaceAdvect`. -/
@[simp]
theorem covSurfaceAdvect_eq_tangentialPart (n : Fin 3 → ℝ) (z w : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    covSurfaceAdvect n z w x = tangentialPart n (dirSurfaceAdvect n z w x) := by
  rw [covSurfaceAdvect_def, covVecSurfaceGrad_def, ← mulVec_mulVec, ← dirSurfaceAdvect_def,
    ← tangentialPart_def]

/-- `dirSurfaceAdvect` depends only on `tangentialPart n (z x)` when `IsUnitNormal n`. -/
theorem dirSurfaceAdvect_tangentialPart_left {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (z w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    dirSurfaceAdvect n (fun y ↦ tangentialPart n (z y)) w x = dirSurfaceAdvect n z w x := by
  rw [dirSurfaceAdvect_def, dirSurfaceAdvect_def, dirVecSurfaceGrad_def, tangentialPart_def,
    mulVec_mulVec, Matrix.mul_assoc, tangentProj_mul_tangentProj hn]

/-- **Normal-component relation between directional and covariant surface advection**:
`(z ⬝ ∇_Γ^{dir}) w = (z ⬝ ∇_Γ^{cov}) w + (∇_Γ(w ⬝ᵥ n) ⬝ᵥ z_T - (H w) ⬝ᵥ z_T) • n`. -/
theorem dirSurfaceAdvect_eq_covSurfaceAdvect_add
    {z w nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hn : IsUnitNormal (nField x))
    (hsymm : (weingartenMap nField x)ᵀ = weingartenMap nField x)
    (hw : DifferentiableAt ℝ w x) (hd : DifferentiableAt ℝ nField x) :
    dirSurfaceAdvect (nField x) z w x =
      covSurfaceAdvect (nField x) z w x +
        (dotProduct
            (scalarTangentialGrad (nField x) (fun y ↦ dotProduct (w y) (nField y)) x)
            (tangentialPart (nField x) (z x)) -
          dotProduct (weingartenMap nField x *ᵥ w x) (tangentialPart (nField x) (z x))) •
          nField x := by
  have htan_grad : dotProduct
      (scalarTangentialGrad (nField x) (fun y ↦ dotProduct (w y) (nField y)) x)
      (tangentialPart (nField x) (z x)) =
      dotProduct
        (scalarTangentialGrad (nField x) (fun y ↦ dotProduct (w y) (nField y)) x) (z x) := by
    have h0 : dotProduct
        (scalarTangentialGrad (nField x) (fun y ↦ dotProduct (w y) (nField y)) x)
        (nField x) = 0 := by
      rw [dotProduct_comm]
      exact isTangentialVec_scalarTangentialGrad hn _ x
    conv_rhs => rw [← tangentialPart_add_normalPart (nField x) (z x)]
    rw [dotProduct_add, normalPart_eq_smul, dotProduct_smul, h0, smul_zero, add_zero]
  have htan_H : dotProduct (weingartenMap nField x *ᵥ w x) (tangentialPart (nField x) (z x)) =
      dotProduct (weingartenMap nField x *ᵥ w x) (z x) := by
    have hHw_orth : dotProduct (weingartenMap nField x *ᵥ w x) (nField x) = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm,
        weingartenMap_mulVec_normal hn, zero_dotProduct]
    conv_rhs => rw [← tangentialPart_add_normalPart (nField x) (z x)]
    rw [dotProduct_add, normalPart_eq_smul, dotProduct_smul, hHw_orth, smul_zero, add_zero]
  rw [htan_grad, htan_H, dirSurfaceAdvect_def, covSurfaceAdvect_def,
    dirVecSurfaceGrad_eq_covVecSurfaceGrad_add hsymm hw hd, sub_mulVec, add_mulVec,
    vecMulVec_mulVec_real, vecMulVec_mulVec_real, sub_smul, add_sub_assoc]

end StrainAndAdvection

/-! ### 4. Closed-surface Green formulas and skew-symmetric advection -/

section ClosedSurfaceGreen

private lemma continuousOn_sum_fin3_aux {X M : Type*}
    [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : Fin 3 → X → M} {U : Set X} (hf : ∀ i : Fin 3, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, f i x) U := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma contDiffAt_sum_fin3_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : Fin 3 → E → F} {x : E} (hf : ∀ i : Fin 3, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i : Fin 3, f i y) x := by
  simp_rw [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

/-- **Closed-surface scalar-vector integration by parts**: on a closed `IsCompactOrientedC2Surface`
(`dΓ = ∅`), `∫_Γ v ⬝ᵥ ∇_Γ ξ = - ∫_Γ ξ * div_Γ v + ∫_Γ κ * ξ * (v ⬝ᵥ n)`. -/
theorem closedSurface_integral_dotProduct_scalarTangentialGrad
    {Γ : Set (Fin 3 → ℝ)} {nField nBdry v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ξ : (Fin 3 → ℝ) → ℝ}
    [hS : IsCompactOrientedC2Surface Γ ∅ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hv : ContDiffOn ℝ 1 v Ω) (hξ : ContDiffOn ℝ 1 ξ Ω) :
    (∫ x in Γ, dotProduct (v x) (scalarTangentialGrad (nField x) ξ x) ∂euclideanSurfaceMeasure) =
      -(∫ x in Γ, ξ x * vecSurfaceDiv (nField x) v x ∂euclideanSurfaceMeasure) +
        ∫ x in Γ, meanCurvature nField x * ξ x * dotProduct (v x) (nField x)
          ∂euclideanSurfaceMeasure := by
  have hdiv := surfaceDivTheorem_vec_of_contDiffOn (Γ := Γ) (dΓ := ∅)
    (nField := nField) (nBdry := nBdry) (q := fun x ↦ ξ x • v x) hΩ hΓΩ hn (hξ.smul hv)
  rw [setIntegral_empty, add_zero] at hdiv
  have hv_cont : ContinuousOn v Γ := hv.continuousOn.mono hΓΩ
  have hξ_cont : ContinuousOn ξ Γ := hξ.continuousOn.mono hΓΩ
  have hleib : ∀ x ∈ Γ, vecSurfaceDiv (nField x) (fun y ↦ ξ y • v y) x =
      dotProduct (v x) (scalarTangentialGrad (nField x) ξ x) +
        ξ x * vecSurfaceDiv (nField x) v x := by
    intro x hx
    have hξ_d := (hξ.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
    have hv_d := (hv.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
    rw [vecSurfaceDiv_scalar_mul (nField x) hξ_d hv_d, dotProduct_comm]
  have hgrad_cont : ContinuousOn (fun x ↦ scalarTangentialGrad (nField x) ξ x) Γ := by
    have hdir_cont :=
      (continuousOn_dirVecSurfaceGrad_of_contDiffOn hΩ hn.continuousOn
        (contDiffOn_pi.mpr fun _ ↦ hξ)).mono hΓΩ
    have hfn : (fun x ↦ scalarTangentialGrad (nField x) ξ x) =
        fun x ↦ fun i ↦ dirVecSurfaceGrad (nField x) (fun y _ ↦ ξ y) x 0 i := by
      funext x; ext i; rw [dirVecSurfaceGrad_apply]
    rw [hfn]
    refine continuousOn_pi.mpr fun i ↦ ?_
    let entry0i : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M 0 i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M 0 i)
    exact entry0i.continuous.comp_continuousOn hdir_cont
  have hint1 : IntegrableOn
      (fun x ↦ dotProduct (v x) (scalarTangentialGrad (nField x) ξ x)) Γ
      euclideanSurfaceMeasure := by
    refine hS.integrableOn_surface_of_continuousOn ?_
    have hfn : (fun x ↦ dotProduct (v x) (scalarTangentialGrad (nField x) ξ x)) =
        fun x ↦ ∑ i : Fin 3, v x i * scalarTangentialGrad (nField x) ξ x i := rfl
    rw [hfn]
    exact continuousOn_sum_fin3_aux fun i ↦
      (continuousOn_pi.mp hv_cont i).mul (continuousOn_pi.mp hgrad_cont i)
  have hint2 : IntegrableOn (fun x ↦ ξ x * vecSurfaceDiv (nField x) v x) Γ
      euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn
      (hξ_cont.mul ((continuousOn_vecSurfaceDiv_of_contDiffOn hΩ hn.continuousOn hv).mono hΓΩ))
  have hlhs_eq :
      (∫ x in Γ, vecSurfaceDiv (nField x) (fun y ↦ ξ y • v y) x ∂euclideanSurfaceMeasure) =
        (∫ x in Γ, dotProduct (v x) (scalarTangentialGrad (nField x) ξ x)
          ∂euclideanSurfaceMeasure) +
          ∫ x in Γ, ξ x * vecSurfaceDiv (nField x) v x ∂euclideanSurfaceMeasure := by
    rw [setIntegral_congr_fun hS.measurableSet_surface hleib, integral_add hint1 hint2]
  have hrhs_eq :
      (∫ x in Γ, meanCurvature nField x * dotProduct (ξ x • v x) (nField x)
          ∂euclideanSurfaceMeasure) =
        ∫ x in Γ, meanCurvature nField x * ξ x * dotProduct (v x) (nField x)
          ∂euclideanSurfaceMeasure := by
    refine setIntegral_congr_fun hS.measurableSet_surface fun x _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
    ring
  linarith [hdiv, hlhs_eq, hrhs_eq]

/-- `C¹` ambient regularity of `surfaceRateOfStrain (nField x) w x` from `C¹` `nField` and `C²`
`w` on an open set `Ω`. -/
private lemma contDiffOn_surfaceRateOfStrain_of_contDiffOn
    {nField w : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hw : ContDiffOn ℝ 2 w Ω) :
    ContDiffOn ℝ 1 (fun x ↦ surfaceRateOfStrain (nField x) w x) Ω := by
  intro x hx
  have hn_at : ContDiffAt ℝ 1 nField x := hn.contDiffAt (hΩ.mem_nhds hx)
  have hw_at : ContDiffAt ℝ 2 w x := hw.contDiffAt (hΩ.mem_nhds hx)
  have hP_entry : ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun y ↦ tangentProj (nField y) a b) x := by
    intro a b
    have hfn : (fun y ↦ tangentProj (nField y) a b) =
        fun y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) a b - nField y a * nField y b :=
      funext fun y ↦ tangentProj_apply (nField y) a b
    rw [hfn]
    exact contDiffAt_const.sub
      (((contDiffAt_pi.mp hn_at a)).mul ((contDiffAt_pi.mp hn_at b)))
  have hJ_entry : ∀ a b : Fin 3, ContDiffAt ℝ 1 (fun y ↦ ambientJacobian w y a b) x := by
    intro a b
    have hwa : ContDiffAt ℝ 2 (fun y ↦ w y a) x := contDiffAt_pi.mp hw_at a
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ w y a)) x :=
      hwa.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact hfd.clm_apply contDiffAt_const
  have hcov_entry : ∀ i j : Fin 3,
      ContDiffAt ℝ 1 (fun y ↦ covVecSurfaceGrad (nField y) w y i j) x := by
    intro i j
    have hfn : (fun y ↦ covVecSurfaceGrad (nField y) w y i j) =
        fun y ↦ ∑ a : Fin 3, ∑ b : Fin 3,
          tangentProj (nField y) i a * ambientJacobian w y a b * tangentProj (nField y) b j := by
      funext y
      simp [covVecSurfaceGrad_def, dirVecSurfaceGrad_def, Matrix.mul_apply, Finset.mul_sum,
        mul_assoc]
    rw [hfn]
    exact contDiffAt_sum_fin3_aux fun a ↦ contDiffAt_sum_fin3_aux fun b ↦
      ((hP_entry i a).mul (hJ_entry a b)).mul (hP_entry b j)
  have hE_entry : ∀ i j : Fin 3,
      ContDiffAt ℝ 1 (fun y ↦ surfaceRateOfStrain (nField y) w y i j) x := by
    intro i j
    have hfn : (fun y ↦ surfaceRateOfStrain (nField y) w y i j) =
        fun y ↦ (2 : ℝ)⁻¹ * (covVecSurfaceGrad (nField y) w y i j +
          covVecSurfaceGrad (nField y) w y j i) :=
      funext fun y ↦ surfaceRateOfStrain_apply (nField y) w y i j
    rw [hfn]
    exact contDiffAt_const.mul ((hcov_entry i j).add (hcov_entry j i))
  have hmat : (fun y ↦ surfaceRateOfStrain (nField y) w y) =
      fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        surfaceRateOfStrain (nField y) w y i j • Matrix.single i j (1 : ℝ) := by
    funext y; ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hmat]
  exact (contDiffAt_sum_fin3_aux fun i ↦ contDiffAt_sum_fin3_aux fun j ↦
    (hE_entry i j).smul contDiffAt_const).contDiffWithinAt

/-- **Closed-surface Boussinesq–Scriven viscous Green formula**: on a closed
`IsCompactOrientedC2Surface` (`dΓ = ∅`),
`∫_Γ (div_Γ E_Γ(w)) ⬝ᵥ v = - ∫_Γ ⟪E_Γ(w), E_Γ(v)⟫_ℝ` with zero mean-curvature boundary residual. -/
theorem closedSurface_integral_tensorSurfaceDiv_surfaceRateOfStrain
    {Γ : Set (Fin 3 → ℝ)} {nField nBdry w v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ ∅ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hw : ContDiffOn ℝ 2 w Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    (∫ x in Γ,
        dotProduct (tensorSurfaceDiv (nField x) (fun y ↦ surfaceRateOfStrain (nField y) w y) x)
          (v x) ∂euclideanSurfaceMeasure) =
      -∫ x in Γ, ⟪surfaceRateOfStrain (nField x) w x, surfaceRateOfStrain (nField x) v x⟫_ℝ
          ∂euclideanSurfaceMeasure := by
  have hA := contDiffOn_surfaceRateOfStrain_of_contDiffOn hΩ hn hw
  have hinPlane : ∀ x ∈ Γ, IsInPlaneTensor (nField x) (surfaceRateOfStrain (nField x) w x) :=
    fun x hx ↦ isInPlaneTensor_surfaceRateOfStrain (hS.isUnitNormal_on_surface x hx) w x
  have hdiv := surfaceDivTheorem_inPlaneTensor_of_contDiffOn (Γ := Γ) (dΓ := ∅)
    (nField := nField) (nBdry := nBdry) (A := fun y ↦ surfaceRateOfStrain (nField y) w y)
    hΩ hΓΩ hA hv hinPlane
  rw [setIntegral_empty] at hdiv
  have hinner_eq :
      (∫ x in Γ, ⟪surfaceRateOfStrain (nField x) w x, covVecSurfaceGrad (nField x) v x⟫_ℝ
          ∂euclideanSurfaceMeasure) =
        ∫ x in Γ, ⟪surfaceRateOfStrain (nField x) w x, surfaceRateOfStrain (nField x) v x⟫_ℝ
          ∂euclideanSurfaceMeasure :=
    setIntegral_congr_fun hS.measurableSet_surface fun x _ ↦
      frobenius_inner_surfaceRateOfStrain_covVecSurfaceGrad (nField x) w v x
  linarith [hdiv, hinner_eq]

/-- **Closed-surface advection integration by parts**: on a closed `IsCompactOrientedC2Surface`
(`dΓ = ∅`),
`∫_Γ ((z ⬝ ∇_Γ^{dir}) w) ⬝ᵥ v + ∫_Γ ((z ⬝ ∇_Γ^{dir}) v) ⬝ᵥ w = - ∫_Γ div_Γ(z_T) * (w ⬝ᵥ v)`. -/
theorem closedSurface_dirSurfaceAdvect_skew
    {Γ : Set (Fin 3 → ℝ)} {nField nBdry z w v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Γ ∅ nField nBdry]
    {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΓΩ : Γ ⊆ Ω)
    (hn : ContDiffOn ℝ 1 nField Ω) (hz : ContDiffOn ℝ 1 z Ω)
    (hw : ContDiffOn ℝ 1 w Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    (∫ x in Γ, dotProduct (dirSurfaceAdvect (nField x) z w x) (v x) ∂euclideanSurfaceMeasure) +
      (∫ x in Γ, dotProduct (dirSurfaceAdvect (nField x) z v x) (w x) ∂euclideanSurfaceMeasure) =
      -∫ x in Γ,
          vecSurfaceDiv (nField x) (fun y ↦ tangentialPart (nField y) (z y)) x *
            dotProduct (w x) (v x) ∂euclideanSurfaceMeasure := by
  let zT : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ tangentialPart (nField y) (z y)
  have hzT_c1 : ContDiffOn ℝ 1 zT Ω := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    have hfn : (fun y ↦ zT y i) =
        fun y ↦ ∑ j : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - nField y i * nField y j) *
          z y j := by
      funext y
      rw [show zT y i = (tangentProj (nField y) *ᵥ z y) i from rfl]
      simp [mulVec, dotProduct, tangentProj_apply]
    rw [hfn]
    intro x hx
    exact (contDiffAt_sum_fin3_aux fun j ↦
      (contDiffAt_const.sub (((contDiffOn_pi.mp hn i).contDiffAt (hΩ.mem_nhds hx)).mul
        ((contDiffOn_pi.mp hn j).contDiffAt (hΩ.mem_nhds hx)))).mul
          ((contDiffOn_pi.mp hz j).contDiffAt (hΩ.mem_nhds hx))).contDiffWithinAt
  let wv : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (w y) (v y)
  have hwv_c1 : ContDiffOn ℝ 1 wv Ω := by
    intro x hx
    exact (contDiffAt_sum_fin3_aux fun i ↦
      ((contDiffOn_pi.mp hw i).contDiffAt (hΩ.mem_nhds hx)).mul
        ((contDiffOn_pi.mp hv i).contDiffAt (hΩ.mem_nhds hx))).contDiffWithinAt
  have hdiv := surfaceDivTheorem_vec_of_contDiffOn (Γ := Γ) (dΓ := ∅)
    (nField := nField) (nBdry := nBdry) (q := fun y ↦ wv y • zT y) hΩ hΓΩ hn (hwv_c1.smul hzT_c1)
  rw [setIntegral_empty, add_zero] at hdiv
  have hcurv_zero :
      (∫ x in Γ, meanCurvature nField x * dotProduct (wv x • zT x) (nField x)
          ∂euclideanSurfaceMeasure) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [smul_dotProduct,
      dotProduct_tangentialPart_normal (hS.isUnitNormal_on_surface x hx) (z x),
      smul_zero, mul_zero]
  rw [hcurv_zero] at hdiv
  have hpt : ∀ x ∈ Γ, vecSurfaceDiv (nField x) (fun y ↦ wv y • zT y) x =
      (dotProduct (dirSurfaceAdvect (nField x) z w x) (v x) +
        dotProduct (dirSurfaceAdvect (nField x) z v x) (w x)) +
      vecSurfaceDiv (nField x) zT x * wv x := by
    intro x hx
    have hn_unit := hS.isUnitNormal_on_surface x hx
    have hw_d := (hw.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
    have hv_d := (hv.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
    have hwv_d := (hwv_c1.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
    have hzT_d := (hzT_c1.contDiffAt (hΩ.mem_nhds (hΓΩ hx))).differentiableAt one_ne_zero
    rw [vecSurfaceDiv_scalar_mul (nField x) hwv_d hzT_d,
      scalarTangentialGrad_dotProduct (n := nField x) hw_d hv_d, add_dotProduct]
    have hdot1 : dotProduct ((dirVecSurfaceGrad (nField x) w x)ᵀ *ᵥ v x) (zT x) =
        dotProduct (dirSurfaceAdvect (nField x) z w x) (v x) := by
      have htr : dotProduct ((dirVecSurfaceGrad (nField x) w x)ᵀ *ᵥ v x) (zT x) =
          dotProduct (dirVecSurfaceGrad (nField x) w x *ᵥ zT x) (v x) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          dotProduct_comm]
      have hzTx : dirVecSurfaceGrad (nField x) w x *ᵥ zT x =
          dirSurfaceAdvect (nField x) z w x := by
        change dirVecSurfaceGrad (nField x) w x *ᵥ (tangentProj (nField x) *ᵥ z x) = _
        rw [dirSurfaceAdvect_def, dirVecSurfaceGrad_def, mulVec_mulVec, Matrix.mul_assoc,
          tangentProj_mul_tangentProj hn_unit]
      rw [htr, hzTx]
    have hdot2 : dotProduct ((dirVecSurfaceGrad (nField x) v x)ᵀ *ᵥ w x) (zT x) =
        dotProduct (dirSurfaceAdvect (nField x) z v x) (w x) := by
      have htr : dotProduct ((dirVecSurfaceGrad (nField x) v x)ᵀ *ᵥ w x) (zT x) =
          dotProduct (dirVecSurfaceGrad (nField x) v x *ᵥ zT x) (w x) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          dotProduct_comm]
      have hzTx : dirVecSurfaceGrad (nField x) v x *ᵥ zT x =
          dirSurfaceAdvect (nField x) z v x := by
        change dirVecSurfaceGrad (nField x) v x *ᵥ (tangentProj (nField x) *ᵥ z x) = _
        rw [dirSurfaceAdvect_def, dirVecSurfaceGrad_def, mulVec_mulVec, Matrix.mul_assoc,
          tangentProj_mul_tangentProj hn_unit]
      rw [htr, hzTx]
    rw [hdot1, hdot2, mul_comm (wv x)]
  have hadv_cont : ∀ u₁ u₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      ContDiffOn ℝ 1 u₁ Ω → ContinuousOn u₂ Γ →
      ContinuousOn (fun x ↦ dotProduct (dirSurfaceAdvect (nField x) z u₁ x) (u₂ x)) Γ := by
    intro u₁ u₂ hu₁ hu₂
    have hdir := (continuousOn_dirVecSurfaceGrad_of_contDiffOn hΩ hn.continuousOn hu₁).mono hΓΩ
    have hz_cont := hz.continuousOn.mono hΓΩ
    have hfn : (fun x ↦ dotProduct (dirSurfaceAdvect (nField x) z u₁ x) (u₂ x)) =
        fun x ↦ ∑ i : Fin 3,
          (∑ j : Fin 3, dirVecSurfaceGrad (nField x) u₁ x i j * z x j) * u₂ x i := by
      funext x; simp [dirSurfaceAdvect_def, dotProduct, mulVec]
    rw [hfn]
    refine continuousOn_sum_fin3_aux fun i ↦ ?_
    refine (continuousOn_sum_fin3_aux fun j ↦ ?_).mul (continuousOn_pi.mp hu₂ i)
    let entryij : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)
    exact (entryij.continuous.comp_continuousOn hdir).mul (continuousOn_pi.mp hz_cont j)
  have hintA : IntegrableOn
      (fun x ↦ dotProduct (dirSurfaceAdvect (nField x) z w x) (v x)) Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn (hadv_cont w v hw (hv.continuousOn.mono hΓΩ))
  have hintB : IntegrableOn
      (fun x ↦ dotProduct (dirSurfaceAdvect (nField x) z v x) (w x)) Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn (hadv_cont v w hv (hw.continuousOn.mono hΓΩ))
  have hintC : IntegrableOn
      (fun x ↦ vecSurfaceDiv (nField x) zT x * wv x) Γ euclideanSurfaceMeasure :=
    hS.integrableOn_surface_of_continuousOn
      (((continuousOn_vecSurfaceDiv_of_contDiffOn hΩ hn.continuousOn hzT_c1).mono hΓΩ).mul
        (hwv_c1.continuousOn.mono hΓΩ))
  have hintAB : IntegrableOn
      (fun x ↦ dotProduct (dirSurfaceAdvect (nField x) z w x) (v x) +
        dotProduct (dirSurfaceAdvect (nField x) z v x) (w x)) Γ euclideanSurfaceMeasure :=
    hintA.add hintB
  rw [setIntegral_congr_fun hS.measurableSet_surface hpt, integral_add hintAB hintC,
    integral_add hintA hintB] at hdiv
  linarith [hdiv]

end ClosedSurfaceGreen

/-! ### 5. Doubly-periodic closed `C2SurfaceAtlas` and embedded torus model -/

section DoublyPeriodicAndTorus

private lemma ofLp3_continuous : Continuous (WithLp.ofLp : ℝ³ → (Fin 3 → ℝ)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.continuous

private lemma doublyPeriodicPatch_seam_conormal_cancel {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hseam0_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam0_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (hseam1_tan0 : ∀ t ∈ Ioo (a 0) (b 0),
      ParametricSurface.paramTangent σ (toLp 2 ![t, b 1]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![t, a 1]) 0)
    (hseam1_tan1 : ∀ t ∈ Ioo (a 0) (b 0),
      ParametricSurface.paramTangent σ (toLp 2 ![t, b 1]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![t, a 1]) 1)
    (p : Unit × Fin 4) {t : ℝ} (ht : t ∈ Ioo (boxSideLower a p.2) (boxSideUpper b p.2)) :
    let q := match p.2 with | 0 => ((), (1 : Fin 4)) | 1 => ((), 0) | 2 => ((), 3) | 3 => ((), 2)
    ‖deriv (fun τ ↦ σ (boxSideParam a b q.2 τ)) t‖ •
        boxSideConormal σ q.2 (boxSideParam a b q.2 t) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b p.2 τ)) t‖ •
        boxSideConormal σ p.2 (boxSideParam a b p.2 t)) := by
  have hσ1 : ContDiffOn ℝ 1 σ U := hσ.of_le (by norm_num)
  rcases p with ⟨⟨⟩, s⟩
  fin_cases s
  · have ht1 : t ∈ Ioo (a 1) (b 1) := ht
    have hU0 : toLp 2 ![b 0, t] ∈ U :=
      hsub ⟨⟨(hlt 0).le, le_rfl⟩, by simpa using Ioo_subset_Icc_self ht1⟩
    have hU1 : toLp 2 ![a 0, t] ∈ U :=
      hsub ⟨⟨le_rfl, (hlt 0).le⟩, by simpa using Ioo_subset_Icc_self ht1⟩
    have hd0 : DifferentiableAt ℝ σ (boxSideParam a b 0 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU0)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ σ (boxSideParam a b 1 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU1)).differentiableAt one_ne_zero
    have hder0 := deriv_comp_boxSideParam 0 hd0
    have hder1 := deriv_comp_boxSideParam 1 hd1
    have hN_eq : ParametricSurface.unitNormal σ (toLp 2 ![b 0, t]) =
        ParametricSurface.unitNormal σ (toLp 2 ![a 0, t]) := by
      simp only [ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
        hseam0_tan0 t ht1, hseam0_tan1 t ht1]
    have hco : boxSideConormal σ 0 (toLp 2 ![b 0, t]) =
        -boxSideConormal σ 1 (toLp 2 ![a 0, t]) := by
      rw [boxSideConormal_zero, boxSideConormal_one, hN_eq, hseam0_tan1 t ht1, conormal_neg_right]
    change ‖deriv (fun τ ↦ σ (boxSideParam a b 1 τ)) t‖ • boxSideConormal σ 1 (toLp 2 ![a 0, t]) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b 0 τ)) t‖ • boxSideConormal σ 0 (toLp 2 ![b 0, t]))
    rw [hder0, hder1]; dsimp only [boxSideParam_zero, boxSideParam_one]
    rw [hseam0_tan1 t ht1, hco, smul_neg, neg_neg]
  · have ht1 : t ∈ Ioo (a 1) (b 1) := ht
    have hU0 : toLp 2 ![b 0, t] ∈ U :=
      hsub ⟨⟨(hlt 0).le, le_rfl⟩, by simpa using Ioo_subset_Icc_self ht1⟩
    have hU1 : toLp 2 ![a 0, t] ∈ U :=
      hsub ⟨⟨le_rfl, (hlt 0).le⟩, by simpa using Ioo_subset_Icc_self ht1⟩
    have hd0 : DifferentiableAt ℝ σ (boxSideParam a b 0 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU0)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ σ (boxSideParam a b 1 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU1)).differentiableAt one_ne_zero
    have hder0 := deriv_comp_boxSideParam 0 hd0
    have hder1 := deriv_comp_boxSideParam 1 hd1
    have hN_eq : ParametricSurface.unitNormal σ (toLp 2 ![b 0, t]) =
        ParametricSurface.unitNormal σ (toLp 2 ![a 0, t]) := by
      simp only [ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
        hseam0_tan0 t ht1, hseam0_tan1 t ht1]
    have hco : boxSideConormal σ 0 (toLp 2 ![b 0, t]) =
        -boxSideConormal σ 1 (toLp 2 ![a 0, t]) := by
      rw [boxSideConormal_zero, boxSideConormal_one, hN_eq, hseam0_tan1 t ht1, conormal_neg_right]
    change ‖deriv (fun τ ↦ σ (boxSideParam a b 0 τ)) t‖ • boxSideConormal σ 0 (toLp 2 ![b 0, t]) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b 1 τ)) t‖ • boxSideConormal σ 1 (toLp 2 ![a 0, t]))
    rw [hder0, hder1]; dsimp only [boxSideParam_zero, boxSideParam_one]
    rw [hseam0_tan1 t ht1, hco, smul_neg]
  · have ht0 : t ∈ Ioo (a 0) (b 0) := ht
    have hU2 : toLp 2 ![t, b 1] ∈ U :=
      hsub ⟨by simpa using Ioo_subset_Icc_self ht0, ⟨(hlt 1).le, le_rfl⟩⟩
    have hU3 : toLp 2 ![t, a 1] ∈ U :=
      hsub ⟨by simpa using Ioo_subset_Icc_self ht0, ⟨le_rfl, (hlt 1).le⟩⟩
    have hd2 : DifferentiableAt ℝ σ (boxSideParam a b 2 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU2)).differentiableAt one_ne_zero
    have hd3 : DifferentiableAt ℝ σ (boxSideParam a b 3 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU3)).differentiableAt one_ne_zero
    have hder2 := deriv_comp_boxSideParam 2 hd2
    have hder3 := deriv_comp_boxSideParam 3 hd3
    have hN_eq : ParametricSurface.unitNormal σ (toLp 2 ![t, b 1]) =
        ParametricSurface.unitNormal σ (toLp 2 ![t, a 1]) := by
      simp only [ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
        hseam1_tan0 t ht0, hseam1_tan1 t ht0]
    have hco : boxSideConormal σ 3 (toLp 2 ![t, a 1]) =
        -boxSideConormal σ 2 (toLp 2 ![t, b 1]) := by
      rw [boxSideConormal_three, boxSideConormal_two, hN_eq, hseam1_tan0 t ht0, conormal_neg_right]
    change ‖deriv (fun τ ↦ σ (boxSideParam a b 3 τ)) t‖ • boxSideConormal σ 3 (toLp 2 ![t, a 1]) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b 2 τ)) t‖ • boxSideConormal σ 2 (toLp 2 ![t, b 1]))
    rw [hder2, hder3]; dsimp only [boxSideParam_two, boxSideParam_three]
    rw [hseam1_tan0 t ht0, hco, smul_neg]
  · have ht0 : t ∈ Ioo (a 0) (b 0) := ht
    have hU2 : toLp 2 ![t, b 1] ∈ U :=
      hsub ⟨by simpa using Ioo_subset_Icc_self ht0, ⟨(hlt 1).le, le_rfl⟩⟩
    have hU3 : toLp 2 ![t, a 1] ∈ U :=
      hsub ⟨by simpa using Ioo_subset_Icc_self ht0, ⟨le_rfl, (hlt 1).le⟩⟩
    have hd2 : DifferentiableAt ℝ σ (boxSideParam a b 2 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU2)).differentiableAt one_ne_zero
    have hd3 : DifferentiableAt ℝ σ (boxSideParam a b 3 t) :=
      (hσ1.contDiffAt (hU.mem_nhds hU3)).differentiableAt one_ne_zero
    have hder2 := deriv_comp_boxSideParam 2 hd2
    have hder3 := deriv_comp_boxSideParam 3 hd3
    have hN_eq : ParametricSurface.unitNormal σ (toLp 2 ![t, b 1]) =
        ParametricSurface.unitNormal σ (toLp 2 ![t, a 1]) := by
      simp only [ParametricSurface.unitNormal_def, ParametricSurface.normalCross_def,
        hseam1_tan0 t ht0, hseam1_tan1 t ht0]
    have hco : boxSideConormal σ 3 (toLp 2 ![t, a 1]) =
        -boxSideConormal σ 2 (toLp 2 ![t, b 1]) := by
      rw [boxSideConormal_three, boxSideConormal_two, hN_eq, hseam1_tan0 t ht0, conormal_neg_right]
    change ‖deriv (fun τ ↦ σ (boxSideParam a b 2 τ)) t‖ • boxSideConormal σ 2 (toLp 2 ![t, b 1]) =
      -(‖deriv (fun τ ↦ σ (boxSideParam a b 3 τ)) t‖ • boxSideConormal σ 3 (toLp 2 ![t, a 1]))
    rw [hder2, hder3]; dsimp only [boxSideParam_two, boxSideParam_three]
    rw [hseam1_tan0 t ht0, hco, smul_neg, neg_neg]

/-- **Doubly-periodic closed `C²` surface atlas** (`dΓ = ∅`): sides `(0, 1)` (`ξ₀ = b 0, a 0`) and
`(2, 3)` (`ξ₁ = b 1, a 1`) form two paired internal seams with canceling outward conormals, so the
resulting compact oriented `C²` surface has empty boundary. -/
def C2SurfaceAtlas.doublyPeriodicPatch {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj_open : InjOn σ (openParamBox a b))
    (hseam0_pt : ∀ t ∈ Ioo (a 1) (b 1), σ (toLp 2 ![b 0, t]) = σ (toLp 2 ![a 0, t]))
    (hseam0_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam0_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (hseam1_pt : ∀ t ∈ Ioo (a 0) (b 0), σ (toLp 2 ![t, b 1]) = σ (toLp 2 ![t, a 1]))
    (hseam1_tan0 : ∀ t ∈ Ioo (a 0) (b 0),
      ParametricSurface.paramTangent σ (toLp 2 ![t, b 1]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![t, a 1]) 0)
    (hseam1_tan1 : ∀ t ∈ Ioo (a 0) (b 0),
      ParametricSurface.paramTangent σ (toLp 2 ![t, b 1]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![t, a 1]) 1)
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp) :
    C2SurfaceAtlas (WithLp.ofLp '' (σ '' closedParamBox a b)) ∅ nField nBdry where
  ι := Unit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  nonempty_ι := inferInstance
  lower _ := a
  upper _ := b
  openDom _ := U
  chart _ := σ
  lower_lt_upper _ := hlt
  isOpen_openDom _ := hU
  closedBox_subset _ := hsub
  contDiffOn_chart _ := hσ
  normalCross_ne_zero _ := hnc
  injOn_openBox _ := hinj_open
  pairwise_disjoint_openImage i j hij := absurd (Subsingleton.elim i j) hij
  cover_surface := by rw [iUnion_const]
  nField_eq_unitNormal _ := hn_eq
  differentiableAt_nField _ := hn_diff
  isBdry _ := false
  injOn_bdrySide _ hp := by simp at hp
  pairwise_disjoint_bdrySide _ _ _ hp _ := by simp at hp
  bdry_subset := by simp
  bdry_subset_surface := empty_subset _
  measurableSet_bdry := MeasurableSet.empty
  bdry_diff_null := by simp
  nBdry_eq_conormal _ hp := by simp at hp
  seamInv p := match p.2 with | 0 => ((), 1) | 1 => ((), 0) | 2 => ((), 3) | 3 => ((), 2)
  seamInv_involutive p _ := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> rfl
  seamInv_isBdry _ _ := rfl
  seamInv_ne_self p _ := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> decide
  seam_lower_eq p _ := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> rfl
  seam_upper_eq p _ := by rcases p with ⟨⟨⟩, s⟩; fin_cases s <;> rfl
  seam_point_eq p _ t ht := by
    rcases p with ⟨⟨⟩, s⟩; fin_cases s
    · exact (hseam0_pt t ht).symm
    · exact hseam0_pt t ht
    · exact (hseam1_pt t ht).symm
    · exact hseam1_pt t ht
  seam_conormal_cancel p _ _ ht :=
    doublyPeriodicPatch_seam_conormal_cancel hlt hU hsub hσ hseam0_tan0 hseam0_tan1
      hseam1_tan0 hseam1_tan1 p ht

/-- Instance constructor of `IsCompactOrientedC2Surface` (`dΓ = ∅`) for a doubly-periodic `C²`
patch. -/
theorem isCompactOrientedC2Surface_doublyPeriodicPatch
    {σ : ℝ² → ℝ³} {U : Set ℝ²} {a b : Fin 2 → ℝ}
    {nField nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hlt : ∀ α, a α < b α) (hU : IsOpen U) (hsub : closedParamBox a b ⊆ U)
    (hσ : ContDiffOn ℝ 2 σ U)
    (hnc : ∀ ξ ∈ U, ParametricSurface.normalCross σ ξ ≠ 0)
    (hinj_open : InjOn σ (openParamBox a b))
    (hseam0_pt : ∀ t ∈ Ioo (a 1) (b 1), σ (toLp 2 ![b 0, t]) = σ (toLp 2 ![a 0, t]))
    (hseam0_tan0 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 0)
    (hseam0_tan1 : ∀ t ∈ Ioo (a 1) (b 1),
      ParametricSurface.paramTangent σ (toLp 2 ![b 0, t]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![a 0, t]) 1)
    (hseam1_pt : ∀ t ∈ Ioo (a 0) (b 0), σ (toLp 2 ![t, b 1]) = σ (toLp 2 ![t, a 1]))
    (hseam1_tan0 : ∀ t ∈ Ioo (a 0) (b 0),
      ParametricSurface.paramTangent σ (toLp 2 ![t, b 1]) 0 =
        ParametricSurface.paramTangent σ (toLp 2 ![t, a 1]) 0)
    (hseam1_tan1 : ∀ t ∈ Ioo (a 0) (b 0),
      ParametricSurface.paramTangent σ (toLp 2 ![t, b 1]) 1 =
        ParametricSurface.paramTangent σ (toLp 2 ![t, a 1]) 1)
    (hn_eq : ∀ ξ ∈ U, nField (σ ξ).ofLp = (ParametricSurface.unitNormal σ ξ).ofLp)
    (hn_diff : ∀ ξ ∈ openParamBox a b, DifferentiableAt ℝ nField (σ ξ).ofLp) :
    IsCompactOrientedC2Surface (WithLp.ofLp '' (σ '' closedParamBox a b)) ∅ nField nBdry :=
  .of_atlas (C2SurfaceAtlas.doublyPeriodicPatch hlt hU hsub hσ hnc hinj_open hseam0_pt
    hseam0_tan0 hseam0_tan1 hseam1_pt hseam1_tan0 hseam1_tan1 hn_eq hn_diff)

private abbrev proj2_aux (α : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α

private lemma toLp3_coord_decomp_aux (f₀ f₁ f₂ : ℝ² → ℝ) :
    (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) =
      fun q ↦ f₀ q • (EuclideanSpace.single 0 1 : ℝ³) +
        f₁ q • (EuclideanSpace.single 1 1 : ℝ³) +
        f₂ q • (EuclideanSpace.single 2 1 : ℝ³) := by
  funext q; ext k; fin_cases k <;> simp

private lemma contDiffOn_toLp3_coords_aux {f₀ f₁ f₂ : ℝ² → ℝ} {U : Set ℝ²} {n : WithTop ℕ∞}
    (h₀ : ContDiffOn ℝ n f₀ U) (h₁ : ContDiffOn ℝ n f₁ U) (h₂ : ContDiffOn ℝ n f₂ U) :
    ContDiffOn ℝ n (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q]) U := by
  rw [toLp3_coord_decomp_aux]
  exact ((h₀.smul contDiffOn_const).add (h₁.smul contDiffOn_const)).add (h₂.smul contDiffOn_const)

private lemma hasFDerivAt_toLp3_coords_aux {f₀ f₁ f₂ : ℝ² → ℝ} {L₀ L₁ L₂ : ℝ² →L[ℝ] ℝ} {ξ : ℝ²}
    (h₀ : HasFDerivAt f₀ L₀ ξ) (h₁ : HasFDerivAt f₁ L₁ ξ) (h₂ : HasFDerivAt f₂ L₂ ξ) :
    HasFDerivAt (fun q : ℝ² ↦ toLp 2 ![f₀ q, f₁ q, f₂ q])
      ((L₀.smulRight (EuclideanSpace.single 0 1 : ℝ³) +
        L₁.smulRight (EuclideanSpace.single 1 1 : ℝ³)) +
        L₂.smulRight (EuclideanSpace.single 2 1 : ℝ³)) ξ := by
  rw [toLp3_coord_decomp_aux]
  exact ((h₀.smul_const _).fun_add (h₁.smul_const _)).fun_add (h₂.smul_const _)

/-- Embedded torus of revolution chart
`torusChart R r (θ, φ) = ((R + r cos φ) cos θ, (R + r cos φ) sin θ, r sin φ)` for `0 < r < R`. -/
def torusChart (R r : ℝ) (ξ : ℝ²) : ℝ³ :=
  toLp 2 ![(R + r * Real.cos (ξ 1)) * Real.cos (ξ 0),
    (R + r * Real.cos (ξ 1)) * Real.sin (ξ 0), r * Real.sin (ξ 1)]

theorem torusChart_def (R r : ℝ) (ξ : ℝ²) :
    torusChart R r ξ =
      toLp 2 ![(R + r * Real.cos (ξ 1)) * Real.cos (ξ 0),
        (R + r * Real.cos (ξ 1)) * Real.sin (ξ 0), r * Real.sin (ξ 1)] := by rfl

@[simp]
theorem torusChart_apply_zero (R r : ℝ) (ξ : ℝ²) :
    (torusChart R r ξ).ofLp 0 = (R + r * Real.cos (ξ 1)) * Real.cos (ξ 0) := by rfl

@[simp]
theorem torusChart_apply_one (R r : ℝ) (ξ : ℝ²) :
    (torusChart R r ξ).ofLp 1 = (R + r * Real.cos (ξ 1)) * Real.sin (ξ 0) := by rfl

@[simp]
theorem torusChart_apply_two (R r : ℝ) (ξ : ℝ²) :
    (torusChart R r ξ).ofLp 2 = r * Real.sin (ξ 1) := by rfl

/-- Ambient outward unit normal field of a torus of major radius `R` centered on the core circle
`{x₀² + x₁² = R², x₂ = 0}`. -/
def torusNormalField (R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  implicitUnitNormal
    ![(1 - R * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹) * x 0,
      (1 - R * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹) * x 1, x 2]

theorem torusNormalField_def (R : ℝ) (x : Fin 3 → ℝ) :
    torusNormalField R x =
      implicitUnitNormal
        ![(1 - R * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹) * x 0,
          (1 - R * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹) * x 1, x 2] := by rfl

/-- Open tubular-complement neighborhood of the `z`-axis and core circle on which
`torusNormalField R` is smooth (`C^∞`). -/
def torusOpenNhds (R : ℝ) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | 0 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2}

theorem torusOpenNhds_def (R : ℝ) :
    torusOpenNhds R =
      {x : Fin 3 → ℝ |
        0 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2} := by
  rfl

/-- `torusOpenNhds R` is an open subset of `Fin 3 → ℝ`. -/
theorem isOpen_torusOpenNhds (R : ℝ) : IsOpen (torusOpenNhds R) := by
  have hc0 : Continuous fun x : Fin 3 → ℝ ↦ x 0 := continuous_apply 0
  have hc1 : Continuous fun x : Fin 3 → ℝ ↦ x 1 := continuous_apply 1
  have hc2 : Continuous fun x : Fin 3 → ℝ ↦ x 2 := continuous_apply 2
  have hrad : Continuous fun x : Fin 3 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 := (hc0.pow 2).add (hc1.pow 2)
  have htube : Continuous fun x : Fin 3 → ℝ ↦
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 :=
    (((Real.continuous_sqrt.comp hrad).sub continuous_const).pow 2).add (hc2.pow 2)
  exact (isOpen_lt continuous_const hrad).inter (isOpen_lt continuous_const htube)

/-- Every point of the torus `0 < r < R` lies in `torusOpenNhds R`. -/
theorem torusSurface_subset_torusOpenNhds {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    WithLp.ofLp '' (torusChart R r '' closedParamBox ![0, 0] ![2 * Real.pi, 2 * Real.pi]) ⊆
      torusOpenNhds R := by
  rintro x ⟨_, ⟨ξ, -, rfl⟩, rfl⟩
  have hMaj : 0 < R + r * Real.cos (ξ 1) := by
    have hcos := Real.neg_one_le_cos (ξ 1)
    nlinarith
  have hxy : ((torusChart R r ξ).ofLp 0) ^ 2 + ((torusChart R r ξ).ofLp 1) ^ 2 =
      (R + r * Real.cos (ξ 1)) ^ 2 := by
    simp only [torusChart_apply_zero, torusChart_apply_one]
    nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
  refine ⟨?_, ?_⟩
  · rw [hxy]; positivity
  · rw [hxy, Real.sqrt_sq hMaj.le, torusChart_apply_two]
    have htube : (R + r * Real.cos (ξ 1) - R) ^ 2 + (r * Real.sin (ξ 1)) ^ 2 = r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq (ξ 1)]
    rw [htube]; positivity

/-- `torusNormalField R` is `C²` on `torusOpenNhds R`. -/
theorem contDiffOn_torusNormalField (R : ℝ) :
    ContDiffOn ℝ 2 (torusNormalField R) (torusOpenNhds R) := by
  intro x hx
  rcases hx with ⟨hxy_pos, htube_pos⟩
  let gVec : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦
    ![(1 - R * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹) * y 0,
      (1 - R * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹) * y 1, y 2]
  have hp0 : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  have hrad : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) x :=
    (hp0.pow 2).add (hp1.pow 2)
  have hsqrt : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) x :=
    hrad.sqrt hxy_pos.ne'
  have hfac : ContDiffAt ℝ 2
      (fun y : Fin 3 → ℝ ↦ 1 - R * (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹) x :=
    contDiffAt_const.sub
      (contDiffAt_const.mul (hsqrt.inv (Real.sqrt_pos.mpr hxy_pos).ne'))
  have hg_at : ContDiffAt ℝ 2 gVec x := by
    rw [contDiffAt_pi]
    refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ ?_))
    · exact hfac.mul hp0
    · exact hfac.mul hp1
    · rw [Subsingleton.elim j 0]; exact hp2
  have hg_sq : dotProduct (gVec x) (gVec x) =
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 := by
    set ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    have hρ_ne : ρ ≠ 0 := (Real.sqrt_pos.mpr hxy_pos).ne'
    have hρ_sq : x 0 ^ 2 + x 1 ^ 2 = ρ ^ 2 := (Real.sq_sqrt hxy_pos.le).symm
    simp only [gVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hring : (1 - R * ρ⁻¹) * x 0 * ((1 - R * ρ⁻¹) * x 0) +
        (1 - R * ρ⁻¹) * x 1 * ((1 - R * ρ⁻¹) * x 1) = (1 - R * ρ⁻¹) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      ring
    rw [hring, hρ_sq]
    have hmul : (1 - R * ρ⁻¹) ^ 2 * ρ ^ 2 = ((1 - R * ρ⁻¹) * ρ) ^ 2 := by ring
    have hsimp : (1 - R * ρ⁻¹) * ρ = ρ - R := by
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hρ_ne, mul_one]
    rw [hmul, hsimp]
    ring
  have hg_pos : 0 < dotProduct (gVec x) (gVec x) := hg_sq ▸ htube_pos
  have hdot_at : ContDiffAt ℝ 2 (fun y ↦ dotProduct (gVec y) (gVec y)) x :=
    contDiffAt_sum_fin3_aux fun i ↦ (contDiffAt_pi.mp hg_at i).mul (contDiffAt_pi.mp hg_at i)
  have hfn : torusNormalField R =
      fun y ↦ (Real.sqrt (dotProduct (gVec y) (gVec y)))⁻¹ • gVec y := rfl
  rw [hfn]
  exact (((hdot_at.sqrt hg_pos.ne').inv
    (Real.sqrt_pos.mpr hg_pos).ne').smul hg_at).contDiffWithinAt

private lemma paramTangent_torusChart (R r : ℝ) (ξ : ℝ²) (α : Fin 2) :
    ParametricSurface.paramTangent (torusChart R r) ξ α =
      if α = 0 then
        toLp 2 ![-(R + r * Real.cos (ξ 1)) * Real.sin (ξ 0),
          (R + r * Real.cos (ξ 1)) * Real.cos (ξ 0), 0]
      else
        toLp 2 ![(-r * Real.sin (ξ 1)) * Real.cos (ξ 0),
          (-r * Real.sin (ξ 1)) * Real.sin (ξ 0), r * Real.cos (ξ 1)] := by
  have hcos0 : HasFDerivAt (fun q : ℝ² ↦ Real.cos (proj2_aux 0 q))
      ((-Real.sin (ξ 0)) • proj2_aux 0) ξ :=
    (Real.hasDerivAt_cos (proj2_aux 0 ξ)).comp_hasFDerivAt ξ ((proj2_aux 0).hasFDerivAt (x := ξ))
  have hsin0 : HasFDerivAt (fun q : ℝ² ↦ Real.sin (proj2_aux 0 q))
      ((Real.cos (ξ 0)) • proj2_aux 0) ξ :=
    (Real.hasDerivAt_sin (proj2_aux 0 ξ)).comp_hasFDerivAt ξ ((proj2_aux 0).hasFDerivAt (x := ξ))
  have hMaj : HasFDerivAt (fun q : ℝ² ↦ R + r * Real.cos (proj2_aux 1 q))
      ((-r * Real.sin (ξ 1)) • proj2_aux 1) ξ := by
    refine (((((Real.hasDerivAt_cos (proj2_aux 1 ξ)).const_mul r).const_add R)).comp_hasFDerivAt ξ
      ((proj2_aux 1).hasFDerivAt (x := ξ))).congr_fderiv ?_
    ext v; simp [proj2_aux]
  have hf0 : HasFDerivAt
      (fun q : ℝ² ↦ (R + r * Real.cos (proj2_aux 1 q)) * Real.cos (proj2_aux 0 q)) _ ξ :=
    hMaj.mul hcos0
  have hf1 : HasFDerivAt
      (fun q : ℝ² ↦ (R + r * Real.cos (proj2_aux 1 q)) * Real.sin (proj2_aux 0 q)) _ ξ :=
    hMaj.mul hsin0
  have hf2 : HasFDerivAt (fun q : ℝ² ↦ r * Real.sin (proj2_aux 1 q))
      ((r * Real.cos (ξ 1)) • proj2_aux 1) ξ :=
    (((Real.hasDerivAt_sin (proj2_aux 1 ξ)).const_mul r).comp_hasFDerivAt ξ
      ((proj2_aux 1).hasFDerivAt (x := ξ)))
  have hd := hasFDerivAt_toLp3_coords_aux hf0 hf1 hf2
  have hfn : torusChart R r =
      fun q ↦ toLp 2 ![(R + r * Real.cos (proj2_aux 1 q)) * Real.cos (proj2_aux 0 q),
        (R + r * Real.cos (proj2_aux 1 q)) * Real.sin (proj2_aux 0 q),
        r * Real.sin (proj2_aux 1 q)] := rfl
  rw [ParametricSurface.paramTangent_def, hfn, hd.fderiv]
  fin_cases α <;> ext k <;> fin_cases k <;> simp [proj2_aux] <;> ring

private lemma normalCross_torusChart (R r : ℝ) (ξ : ℝ²) :
    ParametricSurface.normalCross (torusChart R r) ξ =
      (r * (R + r * Real.cos (ξ 1))) •
        toLp 2 ![Real.cos (ξ 1) * Real.cos (ξ 0), Real.cos (ξ 1) * Real.sin (ξ 0),
          Real.sin (ξ 1)] := by
  rw [ParametricSurface.normalCross_def, paramTangent_torusChart R r ξ 0,
    paramTangent_torusChart R r ξ 1]
  ext k; fin_cases k
  · simp [cross_apply]; ring
  · simp [cross_apply]; ring
  · simp only [↓reduceIte, Fin.isValue, one_ne_zero, PiLp.smul_apply, smul_eq_mul]
    change (-(R + r * Real.cos (ξ 1)) * Real.sin (ξ 0)) * ((-r * Real.sin (ξ 1)) * Real.sin (ξ 0)) -
        ((R + r * Real.cos (ξ 1)) * Real.cos (ξ 0)) * ((-r * Real.sin (ξ 1)) * Real.cos (ξ 0)) =
      r * (R + r * Real.cos (ξ 1)) * Real.sin (ξ 1)
    have hsc := Real.cos_sq_add_sin_sq (ξ 0)
    calc (-(R + r * Real.cos (ξ 1)) * Real.sin (ξ 0)) * ((-r * Real.sin (ξ 1)) * Real.sin (ξ 0)) -
          ((R + r * Real.cos (ξ 1)) * Real.cos (ξ 0)) * ((-r * Real.sin (ξ 1)) * Real.cos (ξ 0))
        = r * (R + r * Real.cos (ξ 1)) * Real.sin (ξ 1) *
            (Real.cos (ξ 0) ^ 2 + Real.sin (ξ 0) ^ 2) := by ring
      _ = r * (R + r * Real.cos (ξ 1)) * Real.sin (ξ 1) := by rw [hsc, mul_one]

private lemma norm_normalCross_torusChart {R r : ℝ} (hr : 0 < r) (hrR : r < R) (ξ : ℝ²) :
    ‖ParametricSurface.normalCross (torusChart R r) ξ‖ = r * (R + r * Real.cos (ξ 1)) := by
  have hMaj : 0 < R + r * Real.cos (ξ 1) := by
    have hcos := Real.neg_one_le_cos (ξ 1)
    nlinarith
  have hfac : 0 < r * (R + r * Real.cos (ξ 1)) := mul_pos hr hMaj
  rw [normalCross_torusChart, norm_smul, Real.norm_of_nonneg hfac.le]
  have hun : ‖(toLp 2 ![Real.cos (ξ 1) * Real.cos (ξ 0), Real.cos (ξ 1) * Real.sin (ξ 0),
      Real.sin (ξ 1)] : ℝ³)‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (Real.cos (ξ 1) * Real.cos (ξ 0)) ^ 2 + (Real.cos (ξ 1) * Real.sin (ξ 0)) ^ 2 +
        Real.sin (ξ 1) ^ 2 = 1 ^ 2
    have h0 := Real.cos_sq_add_sin_sq (ξ 0)
    have h1 := Real.cos_sq_add_sin_sq (ξ 1)
    calc (Real.cos (ξ 1) * Real.cos (ξ 0)) ^ 2 + (Real.cos (ξ 1) * Real.sin (ξ 0)) ^ 2 +
          Real.sin (ξ 1) ^ 2
        = Real.cos (ξ 1) ^ 2 * (Real.cos (ξ 0) ^ 2 + Real.sin (ξ 0) ^ 2) +
            Real.sin (ξ 1) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h0, mul_one, h1, one_pow]
  rw [hun, mul_one]

/-- **Closed embedded torus `IsCompactOrientedC2Surface` constructor** (`dΓ = ∅`): for `0 < r < R`,
the torus of major radius `R` and minor radius `r` parametrized over `[0, 2π] × [0, 2π]` is a
closed compact oriented `C²` surface in `ℝ³`. -/
theorem isCompactOrientedC2Surface_torus {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (nBdry : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ 0) :
    IsCompactOrientedC2Surface
      (WithLp.ofLp '' (torusChart R r '' closedParamBox ![0, 0] ![2 * Real.pi, 2 * Real.pi]))
      ∅ (torusNormalField R) nBdry := by
  have hlt : ∀ α : Fin 2, (![0, 0] : Fin 2 → ℝ) α < (![2 * Real.pi, 2 * Real.pi] : Fin 2 → ℝ) α :=
    fun α ↦ by fin_cases α <;> simp [Real.pi_pos]
  have hMaj_c : ContDiff ℝ 2 fun q : ℝ² ↦ R + r * Real.cos (proj2_aux 1 q) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (proj2_aux 1).contDiff))
  have hσ : ContDiffOn ℝ 2 (torusChart R r) univ :=
    contDiffOn_toLp3_coords_aux
      (hMaj_c.mul (Real.contDiff_cos.comp (proj2_aux 0).contDiff)).contDiffOn
      (hMaj_c.mul (Real.contDiff_sin.comp (proj2_aux 0).contDiff)).contDiffOn
      (contDiff_const.mul (Real.contDiff_sin.comp (proj2_aux 1).contDiff)).contDiffOn
  have hnc : ∀ ξ ∈ (univ : Set ℝ²),
      ParametricSurface.normalCross (torusChart R r) ξ ≠ 0 := fun ξ _ ↦ by
    rw [← norm_ne_zero_iff, norm_normalCross_torusChart hr hrR]
    have hcos := Real.neg_one_le_cos (ξ 1)
    exact (mul_pos hr (by nlinarith)).ne'
  have hinj : InjOn (torusChart R r) (openParamBox ![0, 0] ![2 * Real.pi, 2 * Real.pi]) := by
    rintro ξ₁ ⟨⟨hθ₁_0, hθ₁_2pi⟩, ⟨hφ₁_0, hφ₁_2pi⟩⟩ ξ₂ ⟨⟨hθ₂_0, hθ₂_2pi⟩, ⟨hφ₂_0, hφ₂_2pi⟩⟩ heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      at hθ₁_0 hθ₁_2pi hφ₁_0 hφ₁_2pi hθ₂_0 hθ₂_2pi hφ₂_0 hφ₂_2pi
    have hc0 : (R + r * Real.cos (ξ₁ 1)) * Real.cos (ξ₁ 0) =
        (R + r * Real.cos (ξ₂ 1)) * Real.cos (ξ₂ 0) := congrArg (fun v : ℝ³ ↦ v 0) heq
    have hc1 : (R + r * Real.cos (ξ₁ 1)) * Real.sin (ξ₁ 0) =
        (R + r * Real.cos (ξ₂ 1)) * Real.sin (ξ₂ 0) := congrArg (fun v : ℝ³ ↦ v 1) heq
    have hc2 : r * Real.sin (ξ₁ 1) = r * Real.sin (ξ₂ 1) := congrArg (fun v : ℝ³ ↦ v 2) heq
    have hsinφ : Real.sin (ξ₁ 1) = Real.sin (ξ₂ 1) := mul_left_cancel₀ hr.ne' hc2
    have hM1 : 0 < R + r * Real.cos (ξ₁ 1) := by have := Real.neg_one_le_cos (ξ₁ 1); nlinarith
    have hM2 : 0 < R + r * Real.cos (ξ₂ 1) := by have := Real.neg_one_le_cos (ξ₂ 1); nlinarith
    have hM_sq : (R + r * Real.cos (ξ₁ 1)) ^ 2 = (R + r * Real.cos (ξ₂ 1)) ^ 2 := by
      calc (R + r * Real.cos (ξ₁ 1)) ^ 2
          = ((R + r * Real.cos (ξ₁ 1)) * Real.cos (ξ₁ 0)) ^ 2 +
              ((R + r * Real.cos (ξ₁ 1)) * Real.sin (ξ₁ 0)) ^ 2 := by
                nlinarith [Real.cos_sq_add_sin_sq (ξ₁ 0)]
        _ = ((R + r * Real.cos (ξ₂ 1)) * Real.cos (ξ₂ 0)) ^ 2 +
              ((R + r * Real.cos (ξ₂ 1)) * Real.sin (ξ₂ 0)) ^ 2 := by rw [hc0, hc1]
        _ = (R + r * Real.cos (ξ₂ 1)) ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq (ξ₂ 0)]
    have hM_eq : R + r * Real.cos (ξ₁ 1) = R + r * Real.cos (ξ₂ 1) :=
      sq_eq_sq₀ hM1.le hM2.le |>.mp hM_sq
    have hcosφ : Real.cos (ξ₁ 1) = Real.cos (ξ₂ 1) :=
      mul_left_cancel₀ hr.ne' (add_left_cancel hM_eq)
    have hcos_subφ : Real.cos (ξ₁ 1 - ξ₂ 1) = 1 := by
      rw [Real.cos_sub, hcosφ, hsinφ]; nlinarith [Real.cos_sq_add_sin_sq (ξ₂ 1)]
    have hφ_eq : ξ₁ 1 = ξ₂ 1 :=
      sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos_subφ)
    rw [hM_eq] at hc0 hc1
    have hcosθ : Real.cos (ξ₁ 0) = Real.cos (ξ₂ 0) := mul_left_cancel₀ hM2.ne' hc0
    have hsinθ : Real.sin (ξ₁ 0) = Real.sin (ξ₂ 0) := mul_left_cancel₀ hM2.ne' hc1
    have hcos_subθ : Real.cos (ξ₁ 0 - ξ₂ 0) = 1 := by
      rw [Real.cos_sub, hcosθ, hsinθ]; nlinarith [Real.cos_sq_add_sin_sq (ξ₂ 0)]
    have hθ_eq : ξ₁ 0 = ξ₂ 0 :=
      sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos_subθ)
    ext α; fin_cases α
    · exact hθ_eq
    · exact hφ_eq
  have hseam0_pt : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      torusChart R r (toLp 2 ![2 * Real.pi, t]) = torusChart R r (toLp 2 ![0, t]) := by
    intro t _; ext k; fin_cases k <;> simp [torusChart, Real.cos_two_pi, Real.sin_two_pi]
  have hseam0_tan0 : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![2 * Real.pi, t]) 0 =
        ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![0, t]) 0 := by
    intro t _; rw [paramTangent_torusChart, paramTangent_torusChart]
    ext k; fin_cases k <;> simp [Real.cos_two_pi, Real.sin_two_pi]
  have hseam0_tan1 : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![2 * Real.pi, t]) 1 =
        ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![0, t]) 1 := by
    intro t _; rw [paramTangent_torusChart, paramTangent_torusChart]
    ext k; fin_cases k <;> simp [Real.cos_two_pi, Real.sin_two_pi]
  have hseam1_pt : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      torusChart R r (toLp 2 ![t, 2 * Real.pi]) = torusChart R r (toLp 2 ![t, 0]) := by
    intro t _; ext k; fin_cases k <;> simp [torusChart, Real.cos_two_pi, Real.sin_two_pi]
  have hseam1_tan0 : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![t, 2 * Real.pi]) 0 =
        ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![t, 0]) 0 := by
    intro t _; rw [paramTangent_torusChart, paramTangent_torusChart]
    ext k; fin_cases k <;> simp [Real.cos_two_pi]
  have hseam1_tan1 : ∀ t ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![t, 2 * Real.pi]) 1 =
        ParametricSurface.paramTangent (torusChart R r) (toLp 2 ![t, 0]) 1 := by
    intro t _; rw [paramTangent_torusChart, paramTangent_torusChart]
    ext k; fin_cases k <;> simp [Real.cos_two_pi, Real.sin_two_pi]
  have hn_eq : ∀ ξ ∈ (univ : Set ℝ²),
      torusNormalField R (torusChart R r ξ).ofLp =
        (ParametricSurface.unitNormal (torusChart R r) ξ).ofLp := by
    intro ξ _
    have hMaj : 0 < R + r * Real.cos (ξ 1) := by
      have := Real.neg_one_le_cos (ξ 1); nlinarith
    have hfac : 0 < r * (R + r * Real.cos (ξ 1)) := mul_pos hr hMaj
    have hxy : ((torusChart R r ξ).ofLp 0) ^ 2 + ((torusChart R r ξ).ofLp 1) ^ 2 =
        (R + r * Real.cos (ξ 1)) ^ 2 := by
      simp only [torusChart_apply_zero, torusChart_apply_one]
      nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
    have h1 : (1 - R * (Real.sqrt (((torusChart R r ξ).ofLp 0) ^ 2 +
        ((torusChart R r ξ).ofLp 1) ^ 2))⁻¹) * (torusChart R r ξ).ofLp 0 =
        r * Real.cos (ξ 1) * Real.cos (ξ 0) := by
      rw [hxy, Real.sqrt_sq hMaj.le, torusChart_apply_zero]
      field_simp [hMaj.ne']; ring
    have h2 : (1 - R * (Real.sqrt (((torusChart R r ξ).ofLp 0) ^ 2 +
        ((torusChart R r ξ).ofLp 1) ^ 2))⁻¹) * (torusChart R r ξ).ofLp 1 =
        r * Real.cos (ξ 1) * Real.sin (ξ 0) := by
      rw [hxy, Real.sqrt_sq hMaj.le, torusChart_apply_one]
      field_simp [hMaj.ne']; ring
    rw [torusNormalField_def, implicitUnitNormal_def, h1, h2, torusChart_apply_two,
      ParametricSurface.unitNormal_def, norm_normalCross_torusChart hr hrR,
      normalCross_torusChart]
    have hgsq : dotProduct ![r * Real.cos (ξ 1) * Real.cos (ξ 0),
        r * Real.cos (ξ 1) * Real.sin (ξ 0), r * Real.sin (ξ 1)]
        ![r * Real.cos (ξ 1) * Real.cos (ξ 0),
        r * Real.cos (ξ 1) * Real.sin (ξ 0), r * Real.sin (ξ 1)] = r ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h0 := Real.cos_sq_add_sin_sq (ξ 0)
      have h1' := Real.cos_sq_add_sin_sq (ξ 1)
      calc r * Real.cos (ξ 1) * Real.cos (ξ 0) * (r * Real.cos (ξ 1) * Real.cos (ξ 0)) +
            r * Real.cos (ξ 1) * Real.sin (ξ 0) * (r * Real.cos (ξ 1) * Real.sin (ξ 0)) +
            r * Real.sin (ξ 1) * (r * Real.sin (ξ 1))
          = r ^ 2 * (Real.cos (ξ 1) ^ 2 * (Real.cos (ξ 0) ^ 2 + Real.sin (ξ 0) ^ 2) +
              Real.sin (ξ 1) ^ 2) := by ring
        _ = r ^ 2 := by rw [h0, mul_one, h1', mul_one]
    rw [hgsq, Real.sqrt_sq hr.le]
    ext k; fin_cases k <;> simp <;> field_simp [hr.ne', hfac.ne']
  have hn_diff : ∀ ξ ∈ openParamBox ![0, 0] ![2 * Real.pi, 2 * Real.pi],
      DifferentiableAt ℝ (torusNormalField R) (torusChart R r ξ).ofLp := by
    intro ξ hξ
    have hx_mem : (torusChart R r ξ).ofLp ∈ torusOpenNhds R :=
      torusSurface_subset_torusOpenNhds hr hrR
        ⟨_, ⟨ξ, openParamBox_subset_closedParamBox _ _ hξ, rfl⟩, rfl⟩
    exact ((contDiffOn_torusNormalField R).contDiffAt
      ((isOpen_torusOpenNhds R).mem_nhds hx_mem)).differentiableAt (by norm_num)
  exact isCompactOrientedC2Surface_doublyPeriodicPatch hlt isOpen_univ (subset_univ _) hσ hnc hinj
    hseam0_pt hseam0_tan0 hseam0_tan1 hseam1_pt hseam1_tan0 hseam1_tan1 hn_eq hn_diff

end DoublyPeriodicAndTorus

end TangentialCalculus

end
