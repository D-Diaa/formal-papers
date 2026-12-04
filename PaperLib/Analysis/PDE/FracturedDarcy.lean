module

public import PaperLib.Analysis.PDE.Biharmonic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Extrinsic Tangential Calculus and Fractured Density-Driven Darcy–Salt Transport

Reusable Euclidean PDE infrastructure on `EuclideanSpace ℝ (Fin d)` for codimension-1 fractured
porous media and variable-density Darcy flow coupled with advective–diffusive salt transport:

1. **Extrinsic tangential calculus on hypersurfaces**:
   - `TauCeti.PDE.tangentialProj`: orthogonal projection `(I - n ⊗ n)` onto the tangent hyperplane
     with `tangentialProj_apply`, `tangentialProj_inner_normal`, `tangentialProj_idem`, and the
     `Submodule.starProjection` bridge `tangentialProj_eq_starProjection`.
   - `TauCeti.PDE.tangentialGrad`, `TauCeti.PDE.tangentialDiv`: extrinsic tangential gradient
     `∇_τ f = P_τ(∇f)` and tangential divergence `div_τ v = div v - ⟪(Dv)n, n⟫`, with product rules
     `tangentialGrad_mul`, `tangentialGrad_const_smul`, `tangentialDiv_smul`, trace bridge
     `tangentialDiv_eq_trace_fderiv_comp_starProjection`, surface-locality on affine hyperplanes
     `{y | ⟪y - x₀, n₀⟫_ℝ = 0}`, and `d = 2` specializations along an orthogonal unit frame
     `(n, τ)`.

2. **Codimension-1 fractured domains and constitutive laws**:
   - `TauCeti.PDE.FracturedDomain`, `TauCeti.PDE.IsWellFracturedDomain`,
     `TauCeti.PDE.planarHorizontalFracturedSlab`, `TauCeti.PDE.linearBrineDensity`, and
     `TauCeti.PDE.kozenyCarmanPerm` with positivity and monotonicity on `(0, 1)`.

3. **Bulk–fracture density-driven Darcy and salt transport PDEs**:
   - `TauCeti.PDE.bulkDarcyVelocity`, `TauCeti.PDE.SatisfiesBulkDensityDarcyOn`,
     `TauCeti.PDE.fractureDarcyVelocity`, `TauCeti.PDE.fractureNormalVelocity`,
     `TauCeti.PDE.fractureNormalFluidFlux`, `TauCeti.PDE.fractureNormalSaltFlux`,
     `TauCeti.PDE.SatisfiesFractureDensityDarcyOn`, `TauCeti.PDE.HasFractureSideLimits`,
     `TauCeti.PDE.SatisfiesFractureInterfaceCoupling`, and
     `TauCeti.PDE.SatisfiesFracturePrintedPlusCoupling`.

4. **Sign compatibility and analytical witnesses**:
   - `TauCeti.PDE.satisfiesFractureInterfaceCoupling_salt_sign_compatibility`: proves strict sign
     incompatibility of the `+` diffusive flux sign under outward fracture-to-matrix normals while
     confirming `-` sign compatibility.
   - `TauCeti.PDE.planarFracturedDiffusion_witness`: explicit time-dependent analytical solution on
     `planarHorizontalFracturedSlab 0 2 H` over `Ioo 0 T ⊆ Ici 0` taking values in `[0, 1]` and
     satisfying all bulk, fracture, trace, and `-` coupling equations while refuting
     `SatisfiesFracturePrintedPlusCoupling`.
   - `TauCeti.PDE.planarFracturedHydrostatic_witness`: genuine variable-density (`ρ₁ > ρ₀`)
     hydrostatic equilibrium witness (`c = 1`, `p = -ρ₁ g₀ x₁`).

## Main declarations

- `TauCeti.PDE.tangentialProj`, `TauCeti.PDE.tangentialGrad`, `TauCeti.PDE.tangentialDiv`,
  `TauCeti.PDE.tangentialProj_eq_starProjection`, `TauCeti.PDE.tangentialGrad_mul`,
  `TauCeti.PDE.tangentialGrad_const_smul`, `TauCeti.PDE.tangentialDiv_smul`,
  `TauCeti.PDE.tangentialGrad_eq_of_eqOn_hyperplane`,
  `TauCeti.PDE.tangentialDiv_eq_of_eqOn_hyperplane`,
  `TauCeti.PDE.tangentialGrad_finTwo`, `TauCeti.PDE.tangentialDiv_finTwo`.
- `TauCeti.PDE.FracturedDomain`, `TauCeti.PDE.IsWellFracturedDomain`,
  `TauCeti.PDE.planarHorizontalFracturedSlab`,
  `TauCeti.PDE.isWellFracturedDomain_planarHorizontalFracturedSlab`,
  `TauCeti.PDE.linearBrineDensity`, `TauCeti.PDE.kozenyCarmanPerm`.
- `TauCeti.PDE.bulkDarcyVelocity`, `TauCeti.PDE.SatisfiesBulkDensityDarcyOn`,
  `TauCeti.PDE.fractureDarcyVelocity`, `TauCeti.PDE.fractureNormalVelocity`,
  `TauCeti.PDE.fractureNormalFluidFlux`, `TauCeti.PDE.fractureNormalSaltFlux`,
  `TauCeti.PDE.SatisfiesFractureDensityDarcyOn`, `TauCeti.PDE.HasFractureSideLimits`,
  `TauCeti.PDE.SatisfiesFractureInterfaceCoupling`,
  `TauCeti.PDE.SatisfiesFracturePrintedPlusCoupling`.
- `TauCeti.PDE.satisfiesFractureInterfaceCoupling_salt_sign_compatibility`,
  `TauCeti.PDE.planarFracturedDiffusion_witness`,
  `TauCeti.PDE.planarFracturedHydrostatic_witness`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Matrix PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace Topology

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Vec" => EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "Sca" => EuclideanSpace ℝ (Fin d) → ℝ
local notation "VecT" => ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "ScaT" => ℝ → EuclideanSpace ℝ (Fin d) → ℝ

/-! ### Extrinsic Tangential Calculus on Hypersurfaces -/

section TangentialCalculus

/-- Orthogonal tangential projection `(I - n ⊗ n) v = v - ⟪n, v⟫_ℝ • n` of `v` onto the
hyperplane orthogonal to a normal vector `n`. -/
def tangentialProj (n v : Euc) : Euc := v - ⟪n, v⟫_ℝ • n
theorem tangentialProj_def (n v : Euc) : tangentialProj n v = v - ⟪n, v⟫_ℝ • n := rfl
@[simp, grind =] theorem tangentialProj_apply (n v : Euc) (i : Fin d) :
    tangentialProj n v i = v i - ⟪n, v⟫_ℝ * n i := rfl
@[simp] theorem tangentialProj_zero_left (v : Euc) : tangentialProj 0 v = v := by
  simp [tangentialProj_def]
@[simp] theorem tangentialProj_zero_right (n : Euc) : tangentialProj n 0 = 0 := by
  simp [tangentialProj_def]
theorem tangentialProj_neg_left (n v : Euc) : tangentialProj (-n) v = tangentialProj n v := by
  simp [tangentialProj_def]
theorem tangentialProj_neg_right (n v : Euc) : tangentialProj n (-v) = -tangentialProj n v := by
  simp only [tangentialProj_def, inner_neg_right, neg_smul]; abel
theorem tangentialProj_add_right (n u v : Euc) :
    tangentialProj n (u + v) = tangentialProj n u + tangentialProj n v := by
  simp only [tangentialProj_def, inner_add_right, add_smul]; abel
theorem tangentialProj_sub_right (n u v : Euc) :
    tangentialProj n (u - v) = tangentialProj n u - tangentialProj n v := by
  simp only [tangentialProj_def, inner_sub_right, sub_smul]; abel
theorem tangentialProj_smul_right (n : Euc) (c : ℝ) (v : Euc) :
    tangentialProj n (c • v) = c • tangentialProj n v := by
  simp only [tangentialProj_def, real_inner_smul_right, smul_sub, smul_smul]

/-- For a unit normal `n` (`‖n‖ = 1`), `tangentialProj n v` is orthogonal to `n`. -/
theorem tangentialProj_inner_normal {n : Euc} (hn : ‖n‖ = 1) (v : Euc) :
    ⟪tangentialProj n v, n⟫_ℝ = 0 := by
  rw [tangentialProj_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, real_inner_comm, sub_self]

theorem inner_normal_tangentialProj {n : Euc} (hn : ‖n‖ = 1) (v : Euc) :
    ⟪n, tangentialProj n v⟫_ℝ = 0 := by rw [real_inner_comm, tangentialProj_inner_normal hn]

theorem tangentialProj_self {n : Euc} (hn : ‖n‖ = 1) : tangentialProj n n = 0 := by
  rw [tangentialProj_def, real_inner_self_eq_norm_sq, hn, one_pow, one_smul, sub_self]

/-- Idempotence of `tangentialProj n` whenever `‖n‖ = 1`. -/
theorem tangentialProj_idem {n : Euc} (hn : ‖n‖ = 1) (v : Euc) :
    tangentialProj n (tangentialProj n v) = tangentialProj n v := by
  rw [tangentialProj_def, inner_normal_tangentialProj hn, zero_smul, sub_zero]

theorem tangentialProj_eq_self_iff {n : Euc} (hn : ‖n‖ = 1) {v : Euc} :
    tangentialProj n v = v ↔ ⟪n, v⟫_ℝ = 0 := by
  rw [tangentialProj_def, sub_eq_self, smul_eq_zero]
  have hne : n ≠ 0 := fun h0 ↦ by simp [h0] at hn
  simp [hne]

theorem inner_tangentialProj_left (n u v : Euc) :
    ⟪tangentialProj n u, v⟫_ℝ = ⟪u, tangentialProj n v⟫_ℝ := by
  simp only [tangentialProj_def, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm n u]; ring

theorem inner_tangentialProj_right {n : Euc} (hn : ‖n‖ = 1) (u v : Euc) :
    ⟪tangentialProj n u, tangentialProj n v⟫_ℝ = ⟪u, tangentialProj n v⟫_ℝ := by
  rw [inner_tangentialProj_left, tangentialProj_idem hn]

/-- Bridge between `tangentialProj n` and `Submodule.starProjection (ℝ ∙ n)ᗮ`. -/
theorem tangentialProj_eq_starProjection {n : Euc} (hn : ‖n‖ = 1) (v : Euc) :
    tangentialProj n v = (ℝ ∙ n)ᗮ.starProjection v := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hn v,
    tangentialProj_def]

/-- Extrinsic tangential gradient
`tangentialGrad n f x = tangentialProj (n x) (spatialGrad f x)`. -/
def tangentialGrad (n : Euc → Euc) (f : Sca) (x : Euc) : Euc :=
  tangentialProj (n x) (spatialGrad f x)
theorem tangentialGrad_def (n : Euc → Euc) (f : Sca) (x : Euc) :
    tangentialGrad n f x = tangentialProj (n x) (spatialGrad f x) := rfl
@[simp, grind =] theorem tangentialGrad_apply (n : Euc → Euc) (f : Sca) (x : Euc) (i : Fin d) :
    tangentialGrad n f x i = partialDeriv i f x - ⟪n x, spatialGrad f x⟫_ℝ * n x i := rfl

private lemma spatialGrad_zero (x : Euc) : spatialGrad (0 : Sca) x = 0 := by
  ext i; simp [spatialGrad_apply]
private lemma spatialGrad_const (c : ℝ) (x : Euc) : spatialGrad (fun _ ↦ c) x = 0 := by
  ext i; simp [spatialGrad_apply]
private lemma spatialGrad_add {f g : Sca} {x : Euc}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y + g y) x = spatialGrad f x + spatialGrad g x := by
  ext i; simp [spatialGrad_apply, partialDeriv_add i hf hg]
private lemma spatialGrad_sub {f g : Sca} {x : Euc}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y - g y) x = spatialGrad f x - spatialGrad g x := by
  ext i; simp [spatialGrad_apply, partialDeriv_sub i hf hg]
private lemma spatialGrad_const_smul {f : Sca} {x : Euc} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    spatialGrad (fun y ↦ c • f y) x = c • spatialGrad f x := by
  ext i; simpa [spatialGrad_apply, smul_eq_mul] using partialDeriv_const_smul i c hf
private lemma spatialGrad_mul {f g : Sca} {x : Euc}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialGrad (fun y ↦ f y * g y) x = g x • spatialGrad f x + f x • spatialGrad g x := by
  ext i
  rw [spatialGrad_apply, partialDeriv_fun_mul i hf hg, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, spatialGrad_apply, spatialGrad_apply]
  ring

@[simp] theorem tangentialGrad_zero (n : Euc → Euc) (x : Euc) :
    tangentialGrad n (0 : Sca) x = 0 := by
  rw [tangentialGrad_def, spatialGrad_zero, tangentialProj_zero_right]
@[simp] theorem tangentialGrad_const (n : Euc → Euc) (c : ℝ) (x : Euc) :
    tangentialGrad n (fun _ ↦ c) x = 0 := by
  rw [tangentialGrad_def, spatialGrad_const, tangentialProj_zero_right]
theorem tangentialGrad_neg_normal (n : Euc → Euc) (f : Sca) (x : Euc) :
    tangentialGrad (fun y ↦ -n y) f x = tangentialGrad n f x :=
  tangentialProj_neg_left (n x) (spatialGrad f x)
theorem tangentialGrad_inner_normal {n : Euc → Euc} {x : Euc} (hn : ‖n x‖ = 1) (f : Sca) :
    ⟪tangentialGrad n f x, n x⟫_ℝ = 0 :=
  tangentialProj_inner_normal hn (spatialGrad f x)
theorem tangentialGrad_add {n : Euc → Euc} {f g : Sca} {x : Euc}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialGrad n (fun y ↦ f y + g y) x = tangentialGrad n f x + tangentialGrad n g x := by
  rw [tangentialGrad_def, spatialGrad_add hf hg, tangentialProj_add_right]; rfl
theorem tangentialGrad_sub {n : Euc → Euc} {f g : Sca} {x : Euc}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialGrad n (fun y ↦ f y - g y) x = tangentialGrad n f x - tangentialGrad n g x := by
  rw [tangentialGrad_def, spatialGrad_sub hf hg, tangentialProj_sub_right]; rfl
theorem tangentialGrad_neg (n : Euc → Euc) (f : Sca) (x : Euc) :
    tangentialGrad n (fun y ↦ -f y) x = -tangentialGrad n f x := by
  have hneg : spatialGrad (fun y ↦ -f y) x = -spatialGrad f x := by
    ext i; simp [spatialGrad_apply, partialDeriv_neg]
  rw [tangentialGrad_def, hneg, tangentialProj_neg_right]; rfl

/-- Scalar-homogeneity of the extrinsic tangential gradient at a differentiability point. -/
theorem tangentialGrad_const_smul {n : Euc → Euc} {f : Sca} {x : Euc} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    tangentialGrad n (fun y ↦ c • f y) x = c • tangentialGrad n f x := by
  rw [tangentialGrad_def, spatialGrad_const_smul c hf, tangentialProj_smul_right]; rfl

/-- Leibniz product rule for the extrinsic tangential gradient. -/
theorem tangentialGrad_mul {n : Euc → Euc} {f g : Sca} {x : Euc}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tangentialGrad n (fun y ↦ f y * g y) x =
      g x • tangentialGrad n f x + f x • tangentialGrad n g x := by
  rw [tangentialGrad_def, spatialGrad_mul hf hg, tangentialProj_add_right,
    tangentialProj_smul_right, tangentialProj_smul_right]; rfl

/-- Pairing `tangentialGrad n f x` with `z` equals `fderiv ℝ f x (tangentialProj (n x) z)`. -/
theorem inner_tangentialGrad_eq_fderiv (n : Euc → Euc) (f : Sca) (x z : Euc) :
    ⟪tangentialGrad n f x, z⟫_ℝ = fderiv ℝ f x (tangentialProj (n x) z) := by
  rw [tangentialGrad_def, inner_tangentialProj_left, spatialGrad_eq_gradient, inner_gradient_left]

/-- Extrinsic tangential divergence
`tangentialDiv n v x = spatialDiv v x - ⟪fderiv ℝ v x (n x), n x⟫_ℝ`. -/
def tangentialDiv (n : Euc → Euc) (v : Vec) (x : Euc) : ℝ :=
  spatialDiv v x - ⟪fderiv ℝ v x (n x), n x⟫_ℝ
theorem tangentialDiv_def (n : Euc → Euc) (v : Vec) (x : Euc) :
    tangentialDiv n v x = spatialDiv v x - ⟪fderiv ℝ v x (n x), n x⟫_ℝ := rfl
@[grind =] theorem tangentialDiv_apply (n : Euc → Euc) (v : Vec) (x : Euc) :
    tangentialDiv n v x = spatialDiv v x - ⟪fderiv ℝ v x (n x), n x⟫_ℝ := rfl
@[simp] theorem tangentialDiv_zero (n : Euc → Euc) (x : Euc) :
    tangentialDiv n (0 : Vec) x = 0 := by simp [tangentialDiv_apply, spatialDiv_apply]
@[simp] theorem tangentialDiv_const (n : Euc → Euc) (c : Euc) (x : Euc) :
    tangentialDiv n (fun _ ↦ c) x = 0 := by simp [tangentialDiv_apply, spatialDiv_apply]
theorem tangentialDiv_neg_normal (n : Euc → Euc) (v : Vec) (x : Euc) :
    tangentialDiv (fun y ↦ -n y) v x = tangentialDiv n v x := by simp [tangentialDiv_apply]

theorem tangentialDiv_add {n : Euc → Euc} {u v : Vec} {x : Euc}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    tangentialDiv n (fun y ↦ u y + v y) x = tangentialDiv n u x + tangentialDiv n v x := by
  have hdiv : spatialDiv (fun y ↦ u y + v y) x = spatialDiv u x + spatialDiv v x := by
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_add i
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv)
  simp only [tangentialDiv_apply, hdiv, fderiv_fun_add hu hv, add_apply, inner_add_left]; ring

theorem tangentialDiv_sub {n : Euc → Euc} {u v : Vec} {x : Euc}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    tangentialDiv n (fun y ↦ u y - v y) x = tangentialDiv n u x - tangentialDiv n v x := by
  have hdiv : spatialDiv (fun y ↦ u y - v y) x = spatialDiv u x - spatialDiv v x := by
    rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_sub i
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv)
  simp only [tangentialDiv_apply, hdiv, fderiv_fun_sub hu hv, sub_apply, inner_sub_left]; ring

theorem tangentialDiv_const_smul {n : Euc → Euc} {v : Vec} {x : Euc} (c : ℝ)
    (hv : DifferentiableAt ℝ v x) :
    tangentialDiv n (fun y ↦ c • v y) x = c * tangentialDiv n v x := by
  have hdiv : spatialDiv (fun y ↦ c • v y) x = c * spatialDiv v x := by
    rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hproj : DifferentiableAt ℝ (fun y ↦ v y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
    simpa only [PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i c hproj
  have hfd : fderiv ℝ (fun y ↦ c • v y) x = c • fderiv ℝ v x :=
    (hv.hasFDerivAt.const_smul c).fderiv
  rw [tangentialDiv_apply, tangentialDiv_apply, hdiv, hfd, smul_apply, real_inner_smul_left]; ring

/-- Product rule for the extrinsic tangential divergence:
`div_τ (φ • v) = ⟪∇_τ φ, v⟫ + φ * div_τ v`. -/
theorem tangentialDiv_smul {n : Euc → Euc} {φ : Sca} {v : Vec} {x : Euc}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    tangentialDiv n (fun y ↦ φ y • v y) x =
      ⟪tangentialGrad n φ x, v x⟫_ℝ + φ x * tangentialDiv n v x := by
  rw [tangentialDiv_apply, spatialDiv_smul hφ hv, fderiv_fun_smul hφ hv, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, ← inner_gradient_left, ← spatialGrad_eq_gradient, tangentialGrad_def,
    tangentialProj_def, inner_sub_left, real_inner_smul_left,
    real_inner_comm (n x) (spatialGrad φ x), real_inner_comm (n x) (v x), tangentialDiv_apply]
  ring

/-- Coordinate-free trace characterization of `tangentialDiv`: whenever `‖n x‖ = 1` and `v` is
differentiable at `x`, `tangentialDiv n v x = tr(D v(x) ∘ P_{(ℝ ∙ n x)ᗮ})`. -/
theorem tangentialDiv_eq_trace_fderiv_comp_starProjection {n : Euc → Euc} {v : Vec} {x : Euc}
    (hn : ‖n x‖ = 1) (hv : DifferentiableAt ℝ v x) :
    tangentialDiv n v x = LinearMap.trace ℝ Euc
      ((fderiv ℝ v x : Euc →ₗ[ℝ] Euc).comp ((ℝ ∙ n x)ᗮ.starProjection : Euc →ₗ[ℝ] Euc)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let L : Euc →ₗ[ℝ] Euc := fderiv ℝ v x
  let Q : Euc →ₗ[ℝ] Euc := (ℝ ∙ n x).starProjection
  let P : Euc →ₗ[ℝ] Euc := (ℝ ∙ n x)ᗮ.starProjection
  have hid : L = L.comp Q + L.comp P := by
    ext y
    have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ n x) y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Q, P, ContinuousLinearMap.coe_coe]
    rw [← map_add, hsplit]
  have htraceQ : LinearMap.trace ℝ Euc (L.comp Q) = ⟪fderiv ℝ v x (n x), n x⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace,
      EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply]
    have hQi : Q (b i) = n x i • n x := by
      change (ℝ ∙ n x).starProjection (b i) = n x i • n x
      rw [Submodule.starProjection_unit_singleton ℝ hn (b i)]
      congr 1
      simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial]
    simp only [LinearMap.comp_apply, hQi, map_smul, star_trivial]; rfl
  rw [tangentialDiv_apply, spatialDiv_eq_trace_fderiv hv]
  have htr : LinearMap.trace ℝ Euc L =
      LinearMap.trace ℝ Euc (L.comp Q) + LinearMap.trace ℝ Euc (L.comp P) := by
    conv_lhs => rw [hid]
    exact map_add (LinearMap.trace ℝ Euc) (L.comp Q) (L.comp P)
  rw [htr, htraceQ]; ring

private lemma fderiv_eq_on_orth_of_eventuallyEq_hyperplane {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ n₀ x : Euc} (hx : ⟪x - x₀, n₀⟫_ℝ = 0)
    {f g : Euc → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfg : f =ᶠ[𝓝[{y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0}] x] g) {w : Euc} (hw : ⟪n₀, w⟫_ℝ = 0) :
    fderiv ℝ f x w = fderiv ℝ g x w := by
  let γ : ℝ → Euc := fun t ↦ x + t • w
  have hwn : ⟪w, n₀⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hγ_mem : ∀ t : ℝ, γ t ∈ {y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0} := fun t ↦ by
    change ⟪x + t • w - x₀, n₀⟫_ℝ = 0
    rw [show x + t • w - x₀ = (x - x₀) + t • w by abel, inner_add_left,
      real_inner_smul_left, hx, hwn, mul_zero, add_zero]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[{y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0}] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [γ] using hγ_cont.tendsto 0) (Eventually.of_forall hγ_mem)
  have hcomp_eq : f ∘ γ =ᶠ[𝓝 (0 : ℝ)] g ∘ γ := hfg.comp_tendsto hγ_tend
  have hγ_deriv : HasDerivAt γ w 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hfd_f : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by rw [hγ0]; exact hf.hasFDerivAt
  have hfd_g : HasFDerivAt g (fderiv ℝ g x) (γ 0) := by rw [hγ0]; exact hg.hasFDerivAt
  rw [← (hfd_f.comp_hasDerivAt 0 hγ_deriv).deriv, ← (hfd_g.comp_hasDerivAt 0 hγ_deriv).deriv]
  exact hcomp_eq.deriv_eq

/-- **Surface-locality of `tangentialGrad` on affine hyperplanes**: if `f` and `g` are
differentiable at `x ∈ H := {y | ⟪y - x₀, n₀⟫_ℝ = 0}` and agree along `𝓝[H] x`, then their
tangential gradients coincide at `x`. -/
theorem tangentialGrad_eq_of_eventuallyEq_hyperplane {n : Euc → Euc} {x₀ n₀ x : Euc}
    (hx : ⟪x - x₀, n₀⟫_ℝ = 0) (hnx : n x = n₀) (hn₀ : ‖n₀‖ = 1)
    {f g : Euc → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfg : f =ᶠ[𝓝[{y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0}] x] g) :
    tangentialGrad n f x = tangentialGrad n g x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_tangentialGrad_eq_fderiv, inner_tangentialGrad_eq_fderiv, hnx]
  exact fderiv_eq_on_orth_of_eventuallyEq_hyperplane hx hf hg hfg
    (inner_normal_tangentialProj hn₀ z)

/-- Global agreement variant of `tangentialGrad_eq_of_eventuallyEq_hyperplane`. -/
theorem tangentialGrad_eq_of_eqOn_hyperplane {n : Euc → Euc} {x₀ n₀ x : Euc}
    (hx : ⟪x - x₀, n₀⟫_ℝ = 0) (hnx : n x = n₀) (hn₀ : ‖n₀‖ = 1)
    {f g : Euc → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfg : Set.EqOn f g {y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0}) :
    tangentialGrad n f x = tangentialGrad n g x :=
  tangentialGrad_eq_of_eventuallyEq_hyperplane hx hnx hn₀ hf hg hfg.eventuallyEq_nhdsWithin

/-- **Surface-locality of `tangentialDiv` on affine hyperplanes**: if `u` and `v` are
differentiable at `x ∈ H := {y | ⟪y - x₀, n₀⟫_ℝ = 0}` and agree along `𝓝[H] x`, then their
tangential divergences coincide at `x`. -/
theorem tangentialDiv_eq_of_eventuallyEq_hyperplane {n : Euc → Euc} {x₀ n₀ x : Euc}
    (hx : ⟪x - x₀, n₀⟫_ℝ = 0) (hnx : n x = n₀) (hn₀ : ‖n₀‖ = 1)
    {u v : Vec} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (huv : u =ᶠ[𝓝[{y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0}] x] v) :
    tangentialDiv n u x = tangentialDiv n v x := by
  have hnx_norm : ‖n x‖ = 1 := hnx ▸ hn₀
  rw [tangentialDiv_eq_trace_fderiv_comp_starProjection hnx_norm hu,
    tangentialDiv_eq_trace_fderiv_comp_starProjection hnx_norm hv, hnx]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  have hw : ⟪n₀, (ℝ ∙ n₀)ᗮ.starProjection z⟫_ℝ = 0 := by
    rw [← tangentialProj_eq_starProjection hn₀ z]; exact inner_normal_tangentialProj hn₀ z
  exact fderiv_eq_on_orth_of_eventuallyEq_hyperplane hx hu hv huv hw

/-- Global agreement variant of `tangentialDiv_eq_of_eventuallyEq_hyperplane`. -/
theorem tangentialDiv_eq_of_eqOn_hyperplane {n : Euc → Euc} {x₀ n₀ x : Euc}
    (hx : ⟪x - x₀, n₀⟫_ℝ = 0) (hnx : n x = n₀) (hn₀ : ‖n₀‖ = 1)
    {u v : Vec} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (huv : Set.EqOn u v {y : Euc | ⟪y - x₀, n₀⟫_ℝ = 0}) :
    tangentialDiv n u x = tangentialDiv n v x :=
  tangentialDiv_eq_of_eventuallyEq_hyperplane hx hnx hn₀ hu hv huv.eventuallyEq_nhdsWithin

private noncomputable def finTwoOrthonormalBasis {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  have hon : Orthonormal ℝ ![n, τ] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · simp [hn]
    · simpa using horth
    · simpa [real_inner_comm] using horth
    · simp [hτ]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![n, τ]) := by
    let B := basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp)
    simpa [B] using B.span_eq.ge
  OrthonormalBasis.mk hon hsp

private lemma finTwoOrthonormalBasis_zero {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) :
    finTwoOrthonormalBasis hn hτ horth 0 = n := by simp [finTwoOrthonormalBasis]
private lemma finTwoOrthonormalBasis_one {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) :
    finTwoOrthonormalBasis hn hτ horth 1 = τ := by simp [finTwoOrthonormalBasis]

/-- Two-dimensional tangential projection onto the line orthogonal to unit `n` along orthogonal
unit `τ`: `tangentialProj n v = ⟪v, τ⟫_ℝ • τ`. -/
theorem tangentialProj_finTwo {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    tangentialProj n v = ⟪v, τ⟫_ℝ • τ := by
  let b := finTwoOrthonormalBasis hn hτ horth
  have hsum := b.sum_repr' v
  rw [Fin.sum_univ_two, finTwoOrthonormalBasis_zero, finTwoOrthonormalBasis_one] at hsum
  rw [tangentialProj_def]; nth_rw 1 [← hsum]; rw [add_sub_cancel_left, real_inner_comm]

/-- Two-dimensional specialization of `tangentialGrad` along orthogonal unit vectors `(n, τ)`. -/
theorem tangentialGrad_finTwo {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentialGrad (fun _ ↦ n) f x = ⟪spatialGrad f x, τ⟫_ℝ • τ :=
  tangentialProj_finTwo hn hτ horth (spatialGrad f x)

/-- Two-dimensional specialization of `tangentialDiv` along orthogonal unit vectors `(n, τ)`. -/
theorem tangentialDiv_finTwo {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v x) :
    tangentialDiv (fun _ ↦ n) v x = ⟪fderiv ℝ v x τ, τ⟫_ℝ := by
  let b := finTwoOrthonormalBasis hn hτ horth
  have hdiv : spatialDiv v x = ⟪fderiv ℝ v x n, n⟫_ℝ + ⟪fderiv ℝ v x τ, τ⟫_ℝ := by
    rw [spatialDiv_eq_trace_fderiv hv, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace,
      Fin.sum_univ_two]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    change ⟪b 0, fderiv ℝ v x (b 0)⟫_ℝ + ⟪b 1, fderiv ℝ v x (b 1)⟫_ℝ = _
    rw [finTwoOrthonormalBasis_zero, finTwoOrthonormalBasis_one, real_inner_comm n,
      real_inner_comm τ]
  rw [tangentialDiv_apply, hdiv, add_sub_cancel_left]

end TangentialCalculus

/-! ### Codimension-1 Fractured Domains and Constitutive Laws -/

section DomainsAndConstitutive

/-- Codimension-1 fractured porous-medium domain decomposition in `EuclideanSpace ℝ (Fin d)`. -/
@[ext] structure FracturedDomain (d : ℕ) where
  /-- Ambient domain $\Omega \subseteq \mathbb{R}^d$. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  /-- Open bulk matrix region $\Omega_m \subseteq \Omega$. -/
  bulk : Set (EuclideanSpace ℝ (Fin d))
  /-- Codimension-1 fracture hypersurface $\gamma \subseteq \Omega$. -/
  fracture : Set (EuclideanSpace ℝ (Fin d))
  /-- Two-sided bulk subregions $\Omega_m^{(0)}, \Omega_m^{(1)} \subseteq \Omega_m$. -/
  sideBulk : Fin 2 → Set (EuclideanSpace ℝ (Fin d))
  /-- Unit normal fields $n^{(k)}$ directed outward from $\gamma$ into $\Omega_m^{(k)}$. -/
  unitNormal : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- Geometric well-fracturing predicate for a codimension-1 fractured porous-medium domain. -/
structure IsWellFracturedDomain (Ω : FracturedDomain d) : Prop where
  isOpen_bulk : IsOpen Ω.bulk
  bulk_subset_domain : Ω.bulk ⊆ Ω.domain
  fracture_subset_domain : Ω.fracture ⊆ Ω.domain
  disjoint_bulk_fracture : Disjoint Ω.bulk Ω.fracture
  closure_union_eq : closure Ω.bulk ∪ closure Ω.fracture = closure Ω.domain
  sideBulk_subset_bulk : ∀ k : Fin 2, Ω.sideBulk k ⊆ Ω.bulk
  disjoint_sideBulk : Disjoint (Ω.sideBulk 0) (Ω.sideBulk 1)
  nonempty_fracture : Ω.fracture.Nonempty
  norm_unitNormal : ∀ k : Fin 2, ∀ ⦃x : Euc⦄, x ∈ Ω.fracture → ‖Ω.unitNormal k x‖ = 1
  unitNormal_opposite : ∀ ⦃x : Euc⦄, x ∈ Ω.fracture → Ω.unitNormal 1 x = -Ω.unitNormal 0 x
  neBot_nhdsWithin_sideBulk : ∀ k : Fin 2, ∀ ⦃x : Euc⦄, x ∈ Ω.fracture → (𝓝[Ω.sideBulk k] x).NeBot

theorem isWellFracturedDomain_iff {Ω : FracturedDomain d} :
    IsWellFracturedDomain Ω ↔
      IsOpen Ω.bulk ∧ Ω.bulk ⊆ Ω.domain ∧ Ω.fracture ⊆ Ω.domain ∧
      Disjoint Ω.bulk Ω.fracture ∧ closure Ω.bulk ∪ closure Ω.fracture = closure Ω.domain ∧
      (∀ k : Fin 2, Ω.sideBulk k ⊆ Ω.bulk) ∧ Disjoint (Ω.sideBulk 0) (Ω.sideBulk 1) ∧
      Ω.fracture.Nonempty ∧ (∀ k : Fin 2, ∀ x ∈ Ω.fracture, ‖Ω.unitNormal k x‖ = 1) ∧
      (∀ x ∈ Ω.fracture, Ω.unitNormal 1 x = -Ω.unitNormal 0 x) ∧
      (∀ k : Fin 2, ∀ x ∈ Ω.fracture, (𝓝[Ω.sideBulk k] x).NeBot) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, fun k _ hx ↦ h.9 k hx, fun _ hx ↦ h.10 hx,
      fun k _ hx ↦ h.11 k hx⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun k _ hx ↦ h9 k _ hx, fun _ hx ↦ h10 _ hx,
       fun k _ hx ↦ h11 k _ hx⟩⟩

theorem IsWellFracturedDomain.fracture_subset_closure_sideBulk {Ω : FracturedDomain d}
    (h : IsWellFracturedDomain Ω) (k : Fin 2) : Ω.fracture ⊆ closure (Ω.sideBulk k) :=
  fun _ hx ↦ mem_closure_iff_nhdsWithin_neBot.mpr (h.neBot_nhdsWithin_sideBulk k hx)

theorem IsWellFracturedDomain.fracture_subset_closure_bulk {Ω : FracturedDomain d}
    (h : IsWellFracturedDomain Ω) : Ω.fracture ⊆ closure Ω.bulk :=
  (h.fracture_subset_closure_sideBulk 0).trans (closure_mono (h.sideBulk_subset_bulk 0))

/-- Planar `d = 2` fractured slab `(a, b) × (-H, H)` split by `(a, b) × {0}`, with upper bulk
`sideBulk 0 = (a, b) × (0, H)` (`n^{(0)} = e₁`) and lower bulk `sideBulk 1 = (a, b) × (-H, 0)`
(`n^{(1)} = -e₁`). -/
def planarHorizontalFracturedSlab (a b H : ℝ) : FracturedDomain 2 :=
  ⟨{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) H},
   {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) H ∧ x 1 ≠ 0},
   {x | x 0 ∈ Ioo a b ∧ x 1 = 0},
   fun k ↦ if k = 0 then {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo 0 H}
     else {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) 0},
   fun k _ ↦ if k = 0 then EuclideanSpace.single (1 : Fin 2) 1
     else -EuclideanSpace.single (1 : Fin 2) 1⟩

section PlanarSlabAPI
variable {a b H : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem mem_planarHorizontalFracturedSlab_domain :
    x ∈ (planarHorizontalFracturedSlab a b H).domain ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) H := .rfl
@[simp, grind =] theorem mem_planarHorizontalFracturedSlab_bulk :
    x ∈ (planarHorizontalFracturedSlab a b H).bulk ↔
      x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) H ∧ x 1 ≠ 0 := .rfl
@[simp, grind =] theorem mem_planarHorizontalFracturedSlab_fracture :
    x ∈ (planarHorizontalFracturedSlab a b H).fracture ↔ x 0 ∈ Ioo a b ∧ x 1 = 0 := .rfl
@[simp, grind =] theorem mem_planarHorizontalFracturedSlab_sideBulk_zero :
    x ∈ (planarHorizontalFracturedSlab a b H).sideBulk 0 ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo 0 H := .rfl
@[simp, grind =] theorem mem_planarHorizontalFracturedSlab_sideBulk_one :
    x ∈ (planarHorizontalFracturedSlab a b H).sideBulk 1 ↔
      x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) 0 := .rfl
@[simp, grind =] theorem planarHorizontalFracturedSlab_unitNormal_zero
    (a b H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (planarHorizontalFracturedSlab a b H).unitNormal 0 x =
      EuclideanSpace.single (1 : Fin 2) 1 := rfl
@[simp, grind =] theorem planarHorizontalFracturedSlab_unitNormal_one
    (a b H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (planarHorizontalFracturedSlab a b H).unitNormal 1 x =
      -EuclideanSpace.single (1 : Fin 2) 1 := rfl
end PlanarSlabAPI

private lemma isOpen_and_closure_planarBox {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioo a₁ b₁ ∧ x 1 ∈ Ioo a₂ b₂}
    IsOpen S ∧ closure S = {x | x 0 ∈ Icc a₁ b₁ ∧ x 1 ∈ Icc a₂ b₂} := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toHomeomorph
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo a₁ b₁ ∧ x 1 ∈ Ioo a₂ b₂} =
      e ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Ioo a₁ b₁ else Ioo a₂ b₂) := by
    ext x; simp [e, Set.mem_pi, Fin.forall_fin_two]
  refine ⟨hpre ▸ (isOpen_set_pi Set.finite_univ fun i _ ↦ ?_).preimage e.continuous, ?_⟩
  · split_ifs <;> exact isOpen_Ioo
  · rw [hpre, ← e.preimage_closure, closure_pi_set]; ext x
    simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, Fin.forall_fin_two]
    simp [closure_Ioo h₁.ne, closure_Ioo h₂.ne]

/-- Every planar horizontal fractured slab with `a < b` and `0 < H` is well-fractured. -/
theorem isWellFracturedDomain_planarHorizontalFracturedSlab {a b H : ℝ} (hab : a < b)
    (hH : 0 < H) : IsWellFracturedDomain (planarHorizontalFracturedSlab a b H) := by
  have hbox0 := isOpen_and_closure_planarBox hab hH
  have hbox1 := isOpen_and_closure_planarBox hab (neg_lt_zero.mpr hH)
  have hdom := isOpen_and_closure_planarBox hab (by linarith : -H < H)
  have hside0 : (planarHorizontalFracturedSlab a b H).sideBulk 0 =
      {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo 0 H} := rfl
  have hside1 : (planarHorizontalFracturedSlab a b H).sideBulk 1 =
      {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) 0} := rfl
  have hbulk_eq : (planarHorizontalFracturedSlab a b H).bulk =
      (planarHorizontalFracturedSlab a b H).sideBulk 0 ∪
        (planarHorizontalFracturedSlab a b H).sideBulk 1 := by
    ext x
    simp only [mem_planarHorizontalFracturedSlab_bulk, mem_union,
      mem_planarHorizontalFracturedSlab_sideBulk_zero,
      mem_planarHorizontalFracturedSlab_sideBulk_one, mem_Ioo]
    exact ⟨fun ⟨hx0, ⟨hlo, hhi⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).elim
        (fun h ↦ Or.inr ⟨hx0, hlo, h⟩) (fun h ↦ Or.inl ⟨hx0, h, hhi⟩),
      fun h ↦ h.elim (fun ⟨hx0, h0, hhi⟩ ↦ ⟨hx0, ⟨by linarith, hhi⟩, h0.ne'⟩)
        (fun ⟨hx0, hlo, h0⟩ ↦ ⟨hx0, ⟨hlo, by linarith⟩, h0.ne⟩)⟩
  have hcl_bulk : closure (planarHorizontalFracturedSlab a b H).bulk =
      closure (planarHorizontalFracturedSlab a b H).domain := by
    rw [hbulk_eq, closure_union, hside0, hside1, hbox0.2, hbox1.2, show
      (planarHorizontalFracturedSlab a b H).domain =
        {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo (-H) H} from rfl, hdom.2]
    ext x; simp only [mem_union, mem_ofPred_eq, mem_Icc]
    exact ⟨fun h ↦ h.elim (fun ⟨hx0, h0, hhi⟩ ↦ ⟨hx0, by linarith, hhi⟩)
        (fun ⟨hx0, hlo, h0⟩ ↦ ⟨hx0, hlo, by linarith⟩),
      fun ⟨hx0, hlo, hhi⟩ ↦ (le_total 0 (x 1)).elim
        (fun h ↦ Or.inl ⟨hx0, h, hhi⟩) (fun h ↦ Or.inr ⟨hx0, hlo, h⟩)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbulk_eq, hside0, hside1]; exact hbox0.1.union hbox1.1
  · exact fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  · intro _ hx; rw [mem_planarHorizontalFracturedSlab_domain, hx.2]
    exact ⟨hx.1, neg_lt_zero.mpr hH, hH⟩
  · rw [Set.disjoint_left]; exact fun _ hxb hxf ↦ hxb.2.2 hxf.2
  · rw [hcl_bulk, union_eq_left.mpr (closure_mono fun _ hx ↦ by
      rw [mem_planarHorizontalFracturedSlab_domain, hx.2]
      exact ⟨hx.1, neg_lt_zero.mpr hH, hH⟩)]
  · intro k x hx; rw [hbulk_eq]; fin_cases k
    · exact Or.inl hx
    · exact Or.inr hx
  · rw [Set.disjoint_left]; intro x hx0 hx1
    simp only [mem_planarHorizontalFracturedSlab_sideBulk_zero, mem_Ioo] at hx0
    simp only [mem_planarHorizontalFracturedSlab_sideBulk_one, mem_Ioo] at hx1
    linarith [hx0.2.1, hx1.2.2]
  · refine ⟨EuclideanSpace.single (0 : Fin 2) ((a + b) / 2), ?_⟩
    simp only [mem_planarHorizontalFracturedSlab_fracture, mem_Ioo]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp⟩
  · intro k x _; fin_cases k <;> simp [PiLp.norm_single]
  · intro x _; rfl
  · intro k x hx; rw [← mem_closure_iff_nhdsWithin_neBot]; fin_cases k
    · change x ∈ closure ((planarHorizontalFracturedSlab a b H).sideBulk 0)
      rw [hside0, hbox0.2]; exact ⟨Ioo_subset_Icc_self hx.1, by simp [hx.2, hH.le]⟩
    · change x ∈ closure ((planarHorizontalFracturedSlab a b H).sideBulk 1)
      rw [hside1, hbox1.2]; exact ⟨Ioo_subset_Icc_self hx.1, by simp [hx.2, hH.le]⟩

/-- Pathological degenerate fractured domain (`bulk = fracture = univ`) failing well-fracturing. -/
def degenerateFracturedDomain (d : ℕ) : FracturedDomain d :=
  ⟨univ, univ, univ, fun _ ↦ univ, fun _ _ ↦ 0⟩
/-- The overlapping degenerate fractured domain fails `IsWellFracturedDomain`. -/
theorem not_isWellFracturedDomain_degenerate (d : ℕ) :
    ¬ IsWellFracturedDomain (degenerateFracturedDomain d) := fun h ↦
  (Set.disjoint_left.mp h.disjoint_bulk_fracture)
    (mem_univ (0 : EuclideanSpace ℝ (Fin d))) (mem_univ _)

/-- Linear brine density equation of state `ρ(c) = ρ₀ + (ρ₁ - ρ₀) * c`. -/
def linearBrineDensity (ρ₀ ρ₁ c : ℝ) : ℝ := ρ₀ + (ρ₁ - ρ₀) * c
theorem linearBrineDensity_def (ρ₀ ρ₁ c : ℝ) :
    linearBrineDensity ρ₀ ρ₁ c = ρ₀ + (ρ₁ - ρ₀) * c := rfl
@[simp, grind =] theorem linearBrineDensity_zero (ρ₀ ρ₁ : ℝ) :
    linearBrineDensity ρ₀ ρ₁ 0 = ρ₀ := by simp [linearBrineDensity_def]
@[simp, grind =] theorem linearBrineDensity_one (ρ₀ ρ₁ : ℝ) :
    linearBrineDensity ρ₀ ρ₁ 1 = ρ₁ := by simp [linearBrineDensity_def]
@[simp] theorem linearBrineDensity_const (ρ₀ c : ℝ) :
    linearBrineDensity ρ₀ ρ₀ c = ρ₀ := by simp [linearBrineDensity_def]

/-- Positivity of linear brine density on `[0, 1]` when endpoint densities are positive. -/
theorem linearBrineDensity_pos {ρ₀ ρ₁ c : ℝ} (h0 : 0 < ρ₀) (h1 : 0 < ρ₁)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 < linearBrineDensity ρ₀ ρ₁ c := by
  rw [linearBrineDensity_def, show ρ₀ + (ρ₁ - ρ₀) * c = (1 - c) * ρ₀ + c * ρ₁ by ring]
  rcases eq_or_lt_of_le hc0 with rfl | hpos
  · simp [h0]
  · linarith [mul_nonneg (sub_nonneg.mpr hc1) h0.le, mul_pos hpos h1]

/-- Monotonicity of linear brine density whenever `ρ₀ ≤ ρ₁`. -/
theorem linearBrineDensity_mono {ρ₀ ρ₁ : ℝ} (h : ρ₀ ≤ ρ₁) :
    Monotone (linearBrineDensity ρ₀ ρ₁) := fun _ _ hxy ↦ by
  rw [linearBrineDensity_def, linearBrineDensity_def]; nlinarith
/-- Strict monotonicity of linear brine density whenever `ρ₀ < ρ₁`. -/
theorem linearBrineDensity_strictMono {ρ₀ ρ₁ : ℝ} (h : ρ₀ < ρ₁) :
    StrictMono (linearBrineDensity ρ₀ ρ₁) := fun _ _ hxy ↦ by
  rw [linearBrineDensity_def, linearBrineDensity_def]; nlinarith

/-- Kozeny–Carman porosity–permeability relation `κ * (ϕ³ / (1 - ϕ²))`. -/
def kozenyCarmanPerm (κ ϕ : ℝ) : ℝ := κ * (ϕ ^ 3 / (1 - ϕ ^ 2))
theorem kozenyCarmanPerm_def (κ ϕ : ℝ) :
    kozenyCarmanPerm κ ϕ = κ * (ϕ ^ 3 / (1 - ϕ ^ 2)) := rfl
@[simp] theorem kozenyCarmanPerm_zero (κ : ℝ) : kozenyCarmanPerm κ 0 = 0 := by
  simp [kozenyCarmanPerm_def]

/-- Positivity of Kozeny–Carman permeability for `κ > 0` and `ϕ ∈ (0, 1)`. -/
theorem kozenyCarmanPerm_pos {κ ϕ : ℝ} (hκ : 0 < κ) (h0 : 0 < ϕ) (h1 : ϕ < 1) :
    0 < kozenyCarmanPerm κ ϕ := by
  rw [kozenyCarmanPerm_def]; exact mul_pos hκ (div_pos (pow_pos h0 3) (by nlinarith))

/-- Monotonicity of Kozeny–Carman permeability on `[0, 1)` for `κ ≥ 0`. -/
theorem kozenyCarmanPerm_monotoneOn {κ : ℝ} (hκ : 0 ≤ κ) :
    MonotoneOn (kozenyCarmanPerm κ) (Ico 0 1) := fun x hx y hy hxy ↦ by
  rw [kozenyCarmanPerm_def, kozenyCarmanPerm_def]
  have hxden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hyden : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  rw [div_le_div_iff₀ hxden hyden]
  have h1 : x ^ 3 * (1 - y ^ 2) ≤ y ^ 3 * (1 - y ^ 2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy 3) hyden.le
  have h2 : y ^ 3 * (1 - y ^ 2) ≤ y ^ 3 * (1 - x ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hy.1, hxy]) (pow_nonneg hy.1 3)
  linarith

/-- Strict monotonicity of Kozeny–Carman permeability on `(0, 1)` for `κ > 0`. -/
theorem kozenyCarmanPerm_strictMonoOn {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (kozenyCarmanPerm κ) (Ioo 0 1) := fun x hx y hy hxy ↦ by
  rw [kozenyCarmanPerm_def, kozenyCarmanPerm_def]
  have hxden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hyden : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  refine mul_lt_mul_of_pos_left ?_ hκ
  rw [div_lt_div_iff₀ hxden hyden]
  have h1 : x ^ 3 * (1 - y ^ 2) < y ^ 3 * (1 - y ^ 2) :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxy hx.1.le (by norm_num)) hyden
  have h2 : y ^ 3 * (1 - y ^ 2) < y ^ 3 * (1 - x ^ 2) :=
    mul_lt_mul_of_pos_left (by nlinarith [hx.1, hy.1, hxy]) (pow_pos hy.1 3)
  linarith

end DomainsAndConstitutive

/-! ### Bulk–Fracture Density-Driven Darcy & Salt Transport PDE Predicates -/

section BulkFracturePDEs

/-- Variable-density bulk Darcy velocity
`q_m(t, x) = -μ_m(t, x)⁻¹ • K_m(x) (∇p_m(t, x) - ρ(c_m(t, x)) • g)`. -/
def bulkDarcyVelocity (K_m : Euc → Mat) (μ_m : ScaT) (ρ : ℝ → ℝ) (g : Euc)
    (c_m p_m : ScaT) (t : ℝ) (x : Euc) : Euc :=
  -(μ_m t x)⁻¹ • ((K_m x).toEuclideanLin (spatialGrad (p_m t) x - ρ (c_m t x) • g))
theorem bulkDarcyVelocity_def (K_m : Euc → Mat) (μ_m : ScaT) (ρ : ℝ → ℝ) (g : Euc)
    (c_m p_m : ScaT) (t : ℝ) (x : Euc) :
    bulkDarcyVelocity K_m μ_m ρ g c_m p_m t x =
      -(μ_m t x)⁻¹ • ((K_m x).toEuclideanLin (spatialGrad (p_m t) x - ρ (c_m t x) • g)) := rfl
theorem bulkDarcyVelocity_eq_zero_of_spatialGrad_eq {K_m : Euc → Mat} {μ_m : ScaT} {ρ : ℝ → ℝ}
    {g : Euc} {c_m p_m : ScaT} {t : ℝ} {x : Euc}
    (h : spatialGrad (p_m t) x = ρ (c_m t x) • g) :
    bulkDarcyVelocity K_m μ_m ρ g c_m p_m t x = 0 := by simp [bulkDarcyVelocity_def, h]

/-- Classical bulk variable-density Darcy fluid and salt mass conservation equations on
`I × Ω_m`, including time and spatial differentiability guards. -/
def SatisfiesBulkDensityDarcyOn (ϕ_m : Euc → ℝ) (D_m : Euc → Mat) (ρ : ℝ → ℝ)
    (I : Set ℝ) (Ω_m : Set Euc) (c_m : ScaT) (q_m : VecT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω_m,
    DifferentiableAt ℝ (fun s ↦ ϕ_m x * ρ (c_m s x)) t ∧
    DifferentiableAt ℝ (fun s ↦ ϕ_m x * ρ (c_m s x) * c_m s x) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (c_m t y) • q_m t y) x ∧
    DifferentiableAt ℝ (c_m t) x ∧
    DifferentiableAt ℝ (fun y ↦ (ρ (c_m t y) * c_m t y) • q_m t y -
      ρ (c_m t y) • ((D_m y).toEuclideanLin (spatialGrad (c_m t) y))) x ∧
    deriv (fun s ↦ ϕ_m x * ρ (c_m s x)) t +
      spatialDiv (fun y ↦ ρ (c_m t y) • q_m t y) x = 0 ∧
    deriv (fun s ↦ ϕ_m x * ρ (c_m s x) * c_m s x) t +
      spatialDiv (fun y ↦ (ρ (c_m t y) * c_m t y) • q_m t y -
        ρ (c_m t y) • ((D_m y).toEuclideanLin (spatialGrad (c_m t) y))) x = 0
@[simp, grind =] theorem satisfiesBulkDensityDarcyOn_iff {ϕ_m : Euc → ℝ} {D_m : Euc → Mat}
    {ρ : ℝ → ℝ} {I : Set ℝ} {Ω_m : Set Euc} {c_m : ScaT} {q_m : VecT} :
    SatisfiesBulkDensityDarcyOn ϕ_m D_m ρ I Ω_m c_m q_m ↔
      ∀ t ∈ I, ∀ x ∈ Ω_m,
        DifferentiableAt ℝ (fun s ↦ ϕ_m x * ρ (c_m s x)) t ∧
        DifferentiableAt ℝ (fun s ↦ ϕ_m x * ρ (c_m s x) * c_m s x) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ (c_m t y) • q_m t y) x ∧
        DifferentiableAt ℝ (c_m t) x ∧
        DifferentiableAt ℝ (fun y ↦ (ρ (c_m t y) * c_m t y) • q_m t y -
          ρ (c_m t y) • ((D_m y).toEuclideanLin (spatialGrad (c_m t) y))) x ∧
        deriv (fun s ↦ ϕ_m x * ρ (c_m s x)) t +
          spatialDiv (fun y ↦ ρ (c_m t y) • q_m t y) x = 0 ∧
        deriv (fun s ↦ ϕ_m x * ρ (c_m s x) * c_m s x) t +
          spatialDiv (fun y ↦ (ρ (c_m t y) * c_m t y) • q_m t y -
            ρ (c_m t y) • ((D_m y).toEuclideanLin (spatialGrad (c_m t) y))) x = 0 := .rfl

/-- Variable-density tangential Darcy velocity on a fracture hypersurface with normal field `n`. -/
def fractureDarcyVelocity (n : Euc → Euc) (K_f : Euc → ℝ) (μ_f : ScaT) (ρ : ℝ → ℝ) (g : Euc)
    (c_f p_f : ScaT) (t : ℝ) (x : Euc) : Euc :=
  -(K_f x / μ_f t x) • (tangentialGrad n (p_f t) x - ρ (c_f t x) • tangentialProj (n x) g)
theorem fractureDarcyVelocity_def (n : Euc → Euc) (K_f : Euc → ℝ) (μ_f : ScaT) (ρ : ℝ → ℝ)
    (g : Euc) (c_f p_f : ScaT) (t : ℝ) (x : Euc) :
    fractureDarcyVelocity n K_f μ_f ρ g c_f p_f t x =
      -(K_f x / μ_f t x) •
        (tangentialGrad n (p_f t) x - ρ (c_f t x) • tangentialProj (n x) g) := rfl
theorem fractureDarcyVelocity_inner_normal {n : Euc → Euc} {K_f : Euc → ℝ} {μ_f : ScaT}
    {ρ : ℝ → ℝ} {g : Euc} {c_f p_f : ScaT} {t : ℝ} {x : Euc} (hn : ‖n x‖ = 1) :
    ⟪fractureDarcyVelocity n K_f μ_f ρ g c_f p_f t x, n x⟫_ℝ = 0 := by
  rw [fractureDarcyVelocity_def, real_inner_smul_left, inner_sub_left,
    tangentialGrad_inner_normal hn, real_inner_smul_left, tangentialProj_inner_normal hn]; simp

/-- Fracture-to-matrix normal Darcy velocity across half-aperture `ε / 2` along `n` with
viscosity `μ(c_iface)` and buoyancy `-(ρ(c_iface) - ρ(c_f)) * ⟪g, n⟫_ℝ`. -/
def fractureNormalVelocity (K_fn : ℝ) (μ ρ : ℝ → ℝ) (ε p_m p_f c_iface c_f : ℝ)
    (g n : Euc) : ℝ :=
  -(K_fn / μ c_iface) * ((p_m - p_f) / (ε / 2) - (ρ c_iface - ρ c_f) * ⟪g, n⟫_ℝ)
theorem fractureNormalVelocity_def (K_fn : ℝ) (μ ρ : ℝ → ℝ) (ε p_m p_f c_iface c_f : ℝ)
    (g n : Euc) :
    fractureNormalVelocity K_fn μ ρ ε p_m p_f c_iface c_f g n =
      -(K_fn / μ c_iface) * ((p_m - p_f) / (ε / 2) - (ρ c_iface - ρ c_f) * ⟪g, n⟫_ℝ) := rfl
@[simp] theorem fractureNormalVelocity_eq_zero_of_eq (K_fn : ℝ) (μ ρ : ℝ → ℝ)
    (ε p c : ℝ) (g n : Euc) :
    fractureNormalVelocity K_fn μ ρ ε p p c c g n = 0 := by simp [fractureNormalVelocity_def]
theorem fractureNormalVelocity_eq_buoyancy_of_eq_pressure (K_fn : ℝ) (μ ρ : ℝ → ℝ)
    (ε p c_iface c_f : ℝ) (g n : Euc) :
    fractureNormalVelocity K_fn μ ρ ε p p c_iface c_f g n =
      (K_fn / μ c_iface) * ((ρ c_iface - ρ c_f) * ⟪g, n⟫_ℝ) := by
  simp [fractureNormalVelocity_def]

/-- Fracture-to-matrix normal fluid mass flux `Q_fn = ρ(c_m_k) * q_fn`. -/
def fractureNormalFluidFlux (ρ : ℝ → ℝ) (c_m q_fn : ℝ) : ℝ := ρ c_m * q_fn
theorem fractureNormalFluidFlux_def (ρ : ℝ → ℝ) (c_m q_fn : ℝ) :
    fractureNormalFluidFlux ρ c_m q_fn = ρ c_m * q_fn := rfl
@[simp] theorem fractureNormalFluidFlux_zero (ρ : ℝ → ℝ) (c_m : ℝ) :
    fractureNormalFluidFlux ρ c_m 0 = 0 := by simp [fractureNormalFluidFlux_def]

/-- Fracture-to-matrix normal salt mass flux `P_fn` with exact upwind salt concentration advection
`ρ(c_m_k) * c_upwind * q_fn` and diffusive exchange `-ρ(c_m_k) D_fn_k (c_m_k - c_f) / (ε / 2)`. -/
def fractureNormalSaltFlux (ρ : ℝ → ℝ) (c_m c_f q_fn D_fn ε : ℝ) : ℝ :=
  ρ c_m * (if q_fn < 0 then c_m else c_f) * q_fn -
    ρ c_m * D_fn * (c_m - c_f) / (ε / 2)
theorem fractureNormalSaltFlux_def (ρ : ℝ → ℝ) (c_m c_f q_fn D_fn ε : ℝ) :
    fractureNormalSaltFlux ρ c_m c_f q_fn D_fn ε =
      ρ c_m * (if q_fn < 0 then c_m else c_f) * q_fn -
        ρ c_m * D_fn * (c_m - c_f) / (ε / 2) := rfl
@[simp] theorem fractureNormalSaltFlux_zero (ρ : ℝ → ℝ) (c_m c_f D_fn ε : ℝ) :
    fractureNormalSaltFlux ρ c_m c_f 0 D_fn ε = -(ρ c_m * D_fn * (c_m - c_f) / (ε / 2)) := by
  simp [fractureNormalSaltFlux_def]
theorem fractureNormalSaltFlux_eq_fluidFlux_mul_sub (ρ : ℝ → ℝ) (c_m c_f q_fn D_fn ε : ℝ) :
    fractureNormalSaltFlux ρ c_m c_f q_fn D_fn ε =
      fractureNormalFluidFlux ρ c_m q_fn * (if q_fn < 0 then c_m else c_f) -
        ρ c_m * D_fn * (c_m - c_f) / (ε / 2) := by
  rw [fractureNormalSaltFlux_def, fractureNormalFluidFlux_def]; ring
theorem fractureNormalSaltFlux_of_neg {ρ : ℝ → ℝ} {c_m c_f q_fn : ℝ} (D_fn ε : ℝ)
    (hq : q_fn < 0) :
    fractureNormalSaltFlux ρ c_m c_f q_fn D_fn ε =
      ρ c_m * c_m * q_fn - ρ c_m * D_fn * (c_m - c_f) / (ε / 2) := by
  simp [fractureNormalSaltFlux_def, hq]
theorem fractureNormalSaltFlux_of_nonneg {ρ : ℝ → ℝ} {c_m c_f q_fn : ℝ} (D_fn ε : ℝ)
    (hq : 0 ≤ q_fn) :
    fractureNormalSaltFlux ρ c_m c_f q_fn D_fn ε =
      ρ c_m * c_f * q_fn - ρ c_m * D_fn * (c_m - c_f) / (ε / 2) := by
  simp [fractureNormalSaltFlux_def, not_lt.mpr hq]

/-- Classical tangential fluid and salt conservation equations along `I × γ` with positive
aperture `0 < ε`, fracture porosity `ϕ_f`, tangential dispersion `D_f`, two-sided normal exchange
fluxes `Q_fn`, `P_fn`, and time/spatial differentiability guards. -/
def SatisfiesFractureDensityDarcyOn (n : Euc → Euc) (ε : ℝ) (ϕ_f D_f : Euc → ℝ) (ρ : ℝ → ℝ)
    (I : Set ℝ) (γ : Set Euc) (c_f : ScaT) (q_f : VecT) (Q_fn P_fn : Fin 2 → ScaT) : Prop :=
  0 < ε ∧
  ∀ t ∈ I, ∀ x ∈ γ,
    DifferentiableAt ℝ (fun s ↦ ε * ϕ_f x * ρ (c_f s x)) t ∧
    DifferentiableAt ℝ (fun s ↦ ε * ϕ_f x * ρ (c_f s x) * c_f s x) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (c_f t y) • q_f t y) x ∧
    DifferentiableAt ℝ (c_f t) x ∧
    DifferentiableAt ℝ (fun y ↦ (ρ (c_f t y) * c_f t y) • q_f t y -
      (ρ (c_f t y) * D_f y) • tangentialGrad n (c_f t) y) x ∧
    deriv (fun s ↦ ε * ϕ_f x * ρ (c_f s x)) t +
      ε * tangentialDiv n (fun y ↦ ρ (c_f t y) • q_f t y) x +
      Q_fn 0 t x + Q_fn 1 t x = 0 ∧
    deriv (fun s ↦ ε * ϕ_f x * ρ (c_f s x) * c_f s x) t +
      ε * tangentialDiv n (fun y ↦ (ρ (c_f t y) * c_f t y) • q_f t y -
        (ρ (c_f t y) * D_f y) • tangentialGrad n (c_f t) y) x +
      P_fn 0 t x + P_fn 1 t x = 0
@[simp, grind =] theorem satisfiesFractureDensityDarcyOn_iff {n : Euc → Euc} {ε : ℝ}
    {ϕ_f D_f : Euc → ℝ} {ρ : ℝ → ℝ} {I : Set ℝ} {γ : Set Euc} {c_f : ScaT} {q_f : VecT}
    {Q_fn P_fn : Fin 2 → ScaT} :
    SatisfiesFractureDensityDarcyOn n ε ϕ_f D_f ρ I γ c_f q_f Q_fn P_fn ↔
      0 < ε ∧
      ∀ t ∈ I, ∀ x ∈ γ,
        DifferentiableAt ℝ (fun s ↦ ε * ϕ_f x * ρ (c_f s x)) t ∧
        DifferentiableAt ℝ (fun s ↦ ε * ϕ_f x * ρ (c_f s x) * c_f s x) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ (c_f t y) • q_f t y) x ∧
        DifferentiableAt ℝ (c_f t) x ∧
        DifferentiableAt ℝ (fun y ↦ (ρ (c_f t y) * c_f t y) • q_f t y -
          (ρ (c_f t y) * D_f y) • tangentialGrad n (c_f t) y) x ∧
        deriv (fun s ↦ ε * ϕ_f x * ρ (c_f s x)) t +
          ε * tangentialDiv n (fun y ↦ ρ (c_f t y) • q_f t y) x +
          Q_fn 0 t x + Q_fn 1 t x = 0 ∧
        deriv (fun s ↦ ε * ϕ_f x * ρ (c_f s x) * c_f s x) t +
          ε * tangentialDiv n (fun y ↦ (ρ (c_f t y) * c_f t y) • q_f t y -
            (ρ (c_f t y) * D_f y) • tangentialGrad n (c_f t) y) x +
          P_fn 0 t x + P_fn 1 t x = 0 := .rfl

/-- Two-sided trace limits of bulk concentration, pressure, Darcy velocity, and concentration
gradient along `𝓝[Ω.sideBulk k] x` for every `t ∈ I`, `x ∈ Ω.fracture`, and side `k : Fin 2`. -/
def HasFractureSideLimits (Ω : FracturedDomain d) (I : Set ℝ) (c_m p_m : ScaT) (q_m : VecT)
    (c_side p_side : Fin 2 → ScaT) (q_side gradc_side : Fin 2 → VecT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω.fracture, ∀ k : Fin 2,
    Tendsto (c_m t) (𝓝[Ω.sideBulk k] x) (𝓝 (c_side k t x)) ∧
    Tendsto (p_m t) (𝓝[Ω.sideBulk k] x) (𝓝 (p_side k t x)) ∧
    Tendsto (q_m t) (𝓝[Ω.sideBulk k] x) (𝓝 (q_side k t x)) ∧
    Tendsto (spatialGrad (c_m t)) (𝓝[Ω.sideBulk k] x) (𝓝 (gradc_side k t x))
@[simp, grind =] theorem hasFractureSideLimits_iff {Ω : FracturedDomain d} {I : Set ℝ}
    {c_m p_m : ScaT} {q_m : VecT} {c_side p_side : Fin 2 → ScaT}
    {q_side gradc_side : Fin 2 → VecT} :
    HasFractureSideLimits Ω I c_m p_m q_m c_side p_side q_side gradc_side ↔
      ∀ t ∈ I, ∀ x ∈ Ω.fracture, ∀ k : Fin 2,
        Tendsto (c_m t) (𝓝[Ω.sideBulk k] x) (𝓝 (c_side k t x)) ∧
        Tendsto (p_m t) (𝓝[Ω.sideBulk k] x) (𝓝 (p_side k t x)) ∧
        Tendsto (q_m t) (𝓝[Ω.sideBulk k] x) (𝓝 (q_side k t x)) ∧
        Tendsto (spatialGrad (c_m t)) (𝓝[Ω.sideBulk k] x) (𝓝 (gradc_side k t x)) := .rfl

/-- Uniqueness of two-sided fracture trace limits on a well-fractured domain. -/
theorem HasFractureSideLimits.eq_of_tendsto {Ω : FracturedDomain d}
    (hΩ : IsWellFracturedDomain Ω) {I : Set ℝ} {c_m p_m : ScaT} {q_m : VecT}
    {c_side c_side' p_side p_side' : Fin 2 → ScaT}
    {q_side q_side' gradc_side gradc_side' : Fin 2 → VecT}
    (h1 : HasFractureSideLimits Ω I c_m p_m q_m c_side p_side q_side gradc_side)
    (h2 : HasFractureSideLimits Ω I c_m p_m q_m c_side' p_side' q_side' gradc_side')
    {t : ℝ} (ht : t ∈ I) {x : Euc} (hx : x ∈ Ω.fracture) (k : Fin 2) :
    c_side k t x = c_side' k t x ∧ p_side k t x = p_side' k t x ∧
      q_side k t x = q_side' k t x ∧ gradc_side k t x = gradc_side' k t x := by
  have : (𝓝[Ω.sideBulk k] x).NeBot := hΩ.neBot_nhdsWithin_sideBulk k hx
  exact ⟨tendsto_nhds_unique (h1 t ht x hx k).1 (h2 t ht x hx k).1,
    tendsto_nhds_unique (h1 t ht x hx k).2.1 (h2 t ht x hx k).2.1,
    tendsto_nhds_unique (h1 t ht x hx k).2.2.1 (h2 t ht x hx k).2.2.1,
    tendsto_nhds_unique (h1 t ht x hx k).2.2.2 (h2 t ht x hx k).2.2.2⟩

/-- Physically consistent bulk–fracture interface coupling on `I × Ω.fracture`:
`ρ(c_m_k) ⟪q_m_k, n_k⟫ = Q_fn_k` and
`ρ(c_m_k) c_m_k ⟪q_m_k, n_k⟫ - ρ(c_m_k) ⟪D_m_k ∇c_m_k, n_k⟫ = P_fn_k`. -/
def SatisfiesFractureInterfaceCoupling (Ω : FracturedDomain d) (I : Set ℝ) (ρ : ℝ → ℝ)
    (D_m_side : Fin 2 → Euc → Mat) (c_side : Fin 2 → ScaT) (q_side gradc_side : Fin 2 → VecT)
    (Q_fn P_fn : Fin 2 → ScaT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω.fracture, ∀ k : Fin 2,
    ρ (c_side k t x) * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ = Q_fn k t x ∧
    ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ -
      ρ (c_side k t x) * ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ =
      P_fn k t x
@[simp, grind =] theorem satisfiesFractureInterfaceCoupling_iff {Ω : FracturedDomain d}
    {I : Set ℝ} {ρ : ℝ → ℝ} {D_m_side : Fin 2 → Euc → Mat} {c_side : Fin 2 → ScaT}
    {q_side gradc_side : Fin 2 → VecT} {Q_fn P_fn : Fin 2 → ScaT} :
    SatisfiesFractureInterfaceCoupling Ω I ρ D_m_side c_side q_side gradc_side Q_fn P_fn ↔
      ∀ t ∈ I, ∀ x ∈ Ω.fracture, ∀ k : Fin 2,
        ρ (c_side k t x) * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ = Q_fn k t x ∧
        ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ -
          ρ (c_side k t x) *
            ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ =
          P_fn k t x := .rfl

/-- Printed `+`-sign variant of the salt interface coupling condition, recording the sign-flipped
diffusive term `+ ρ(c_m_k) ⟪D_m_k ∇c_m_k, n_k⟫` for sign-compatibility comparison. -/
def SatisfiesFracturePrintedPlusCoupling (Ω : FracturedDomain d) (I : Set ℝ) (ρ : ℝ → ℝ)
    (D_m_side : Fin 2 → Euc → Mat) (c_side : Fin 2 → ScaT) (q_side gradc_side : Fin 2 → VecT)
    (Q_fn P_fn : Fin 2 → ScaT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω.fracture, ∀ k : Fin 2,
    ρ (c_side k t x) * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ = Q_fn k t x ∧
    ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ +
      ρ (c_side k t x) * ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ =
      P_fn k t x
@[simp, grind =] theorem satisfiesFracturePrintedPlusCoupling_iff {Ω : FracturedDomain d}
    {I : Set ℝ} {ρ : ℝ → ℝ} {D_m_side : Fin 2 → Euc → Mat} {c_side : Fin 2 → ScaT}
    {q_side gradc_side : Fin 2 → VecT} {Q_fn P_fn : Fin 2 → ScaT} :
    SatisfiesFracturePrintedPlusCoupling Ω I ρ D_m_side c_side q_side gradc_side Q_fn P_fn ↔
      ∀ t ∈ I, ∀ x ∈ Ω.fracture, ∀ k : Fin 2,
        ρ (c_side k t x) * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ = Q_fn k t x ∧
        ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ +
          ρ (c_side k t x) *
            ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ =
          P_fn k t x := .rfl

end BulkFracturePDEs

/-! ### Sign Compatibility Theorems and Analytical Non-Vacuity Witnesses -/

section SignAndWitnesses

/-- **Salt-flux sign compatibility under pure diffusion**: when `q_m_side = 0`, `q_fn = 0`,
`D_m = d_m • 1` (`d_m > 0`), `D_fn > 0`, `ρ > 0`, `ε > 0`, `c_f > c_m_k`, and `⟪∇c_m_k, n_k⟫ < 0`,
the `+` diffusive flux LHS is strictly negative while `P_fn > 0`, refuting
`SatisfiesFracturePrintedPlusCoupling`, whereas the `-` diffusive flux LHS is strictly positive. -/
theorem satisfiesFractureInterfaceCoupling_salt_sign_compatibility {Ω : FracturedDomain d}
    {I : Set ℝ} {ρ : ℝ → ℝ} {D_m_side : Fin 2 → Euc → Mat} {c_side : Fin 2 → ScaT}
    {q_side gradc_side : Fin 2 → VecT} {c_f : ScaT} {Q_fn P_fn : Fin 2 → ScaT}
    {t : ℝ} (ht : t ∈ I) {x : Euc} (hx : x ∈ Ω.fracture) (k : Fin 2)
    {d_m D_fn ε : ℝ} (hd_m : 0 < d_m) (hD_fn : 0 < D_fn) (hε : 0 < ε)
    (hρ : 0 < ρ (c_side k t x)) (hq : q_side k t x = 0) (hDm : D_m_side k x = d_m • (1 : Mat))
    (hconc : c_side k t x < c_f t x) (hgrad : ⟪gradc_side k t x, Ω.unitNormal k x⟫_ℝ < 0)
    (hP : P_fn k t x = fractureNormalSaltFlux ρ (c_side k t x) (c_f t x) 0 D_fn ε) :
    (ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ +
        ρ (c_side k t x) *
          ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ < 0 ∧
      0 < P_fn k t x) ∧
    (0 < ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ -
        ρ (c_side k t x) *
          ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ ∧
      0 < P_fn k t x) ∧
    ¬ SatisfiesFracturePrintedPlusCoupling Ω I ρ D_m_side c_side q_side gradc_side Q_fn P_fn := by
  have hDm_eval : (D_m_side k x).toEuclideanLin (gradc_side k t x) = d_m • gradc_side k t x := by
    rw [hDm, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]; simp
  have hinner_neg : ρ (c_side k t x) *
      ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ < 0 := by
    rw [hDm_eval, real_inner_smul_left]
    exact mul_neg_of_pos_of_neg hρ (mul_neg_of_pos_of_neg hd_m hgrad)
  have hP_pos : 0 < P_fn k t x := by
    rw [hP, fractureNormalSaltFlux_zero, show
      -(ρ (c_side k t x) * D_fn * (c_side k t x - c_f t x) / (ε / 2)) =
      ρ (c_side k t x) * D_fn * (c_f t x - c_side k t x) / (ε / 2) by ring]
    exact div_pos (mul_pos (mul_pos hρ hD_fn) (sub_pos.mpr hconc)) (half_pos hε)
  have hplus_neg : ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ +
      ρ (c_side k t x) *
        ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ < 0 := by
    simpa [hq] using hinner_neg
  have hminus_pos : 0 < ρ (c_side k t x) * c_side k t x * ⟪q_side k t x, Ω.unitNormal k x⟫_ℝ -
      ρ (c_side k t x) *
        ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ := by
    simpa [hq] using neg_pos.mpr hinner_neg
  refine ⟨⟨hplus_neg, hP_pos⟩, ⟨hminus_pos, hP_pos⟩, fun hplus ↦ ?_⟩
  have heq := (hplus t ht x hx k).2; linarith

section AnalyticWitnesses

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma norm_e1 : ‖e1‖ = 1 := by rw [PiLp.norm_single]; norm_num

private lemma spatialGrad_coord_one_affine (α β : ℝ) (x : E2) :
    spatialGrad (fun y : E2 ↦ α + β * y 1) x = β • e1 := by
  let L : E2 →L[ℝ] ℝ := β • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  ext i
  rw [spatialGrad_apply, show (fun y : E2 ↦ α + β * y 1) = fun y ↦ α + L y from
    funext fun y ↦ by simp [L], partialDeriv_add i (differentiableAt_const α) L.differentiableAt,
    partialDeriv_const, zero_add, partialDeriv_clm L i x]
  fin_cases i <;> simp [L]

private lemma spatialGrad_coord_one_quad (α β γ : ℝ) (x : E2) :
    spatialGrad (fun y : E2 ↦ α + β * y 1 + γ * (y 1) ^ 2) x = (β + 2 * γ * x 1) • e1 := by
  have hp : DifferentiableAt ℝ (fun y : E2 ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : E2 ↦ α + β * y 1) x :=
    (differentiableAt_const α).fun_add (hp.const_mul β)
  have h2 : DifferentiableAt ℝ (fun y : E2 ↦ γ * (y 1) ^ 2) x :=
    ((hp.fun_mul hp).const_mul γ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [sq])
  ext i
  rw [spatialGrad_apply, partialDeriv_add i h1 h2,
    show partialDeriv i (fun y : E2 ↦ α + β * y 1) x =
      spatialGrad (fun y : E2 ↦ α + β * y 1) x i from rfl,
    spatialGrad_coord_one_affine α β x,
    show (fun y : E2 ↦ γ * (y 1) ^ 2) = fun y ↦ γ • (y 1 * y 1) from
      funext fun y ↦ by simp [sq, smul_eq_mul],
    partialDeriv_const_smul i γ (hp.fun_mul hp), partialDeriv_fun_mul i hp hp,
    show partialDeriv i (fun y : E2 ↦ y 1) x =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (EuclideanSpace.single i 1) from
      partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) i x]
  fin_cases i <;> simp; ring

private lemma spatialDiv_coord_one_smul_e1 (f : E2 → ℝ) (x : E2) :
    spatialDiv (fun y : E2 ↦ f y • e1) x = partialDeriv 1 f x := by
  rw [spatialDiv_apply, Fin.sum_univ_two]
  have h0 : (fun y : E2 ↦ (f y • e1) 0) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp
  have h1 : (fun y : E2 ↦ (f y • e1) 1) = f := funext fun y ↦ by simp
  rw [h0, h1, partialDeriv_const, zero_add]

private lemma witnessCm_diff_and_grad (c₀ lam a D₀ t : ℝ) {y : E2} (hy : y 1 ≠ 0) :
    DifferentiableAt ℝ (fun z : E2 ↦ c₀ - lam * |z 1| + a / (2 * D₀) * (z 1) ^ 2 + a * t) y ∧
    spatialGrad (fun z : E2 ↦ c₀ - lam * |z 1| + a / (2 * D₀) * (z 1) ^ 2 + a * t) y =
      ((if 0 < y 1 then -lam else lam) + a / D₀ * y 1) • e1 := by
  have hcont1 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hp : DifferentiableAt ℝ (fun z : E2 ↦ z 1) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hquad : ∀ α β γ : ℝ,
      DifferentiableAt ℝ (fun z : E2 ↦ α + β * z 1 + γ * (z 1) ^ 2) y := fun α β γ ↦
    ((differentiableAt_const α).fun_add (hp.const_mul β)).fun_add
      (((hp.fun_mul hp).const_mul γ).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [sq]))
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : (fun z : E2 ↦ c₀ - lam * |z 1| + a / (2 * D₀) * (z 1) ^ 2 + a * t) =ᶠ[𝓝 y]
        fun z : E2 ↦ (c₀ + a * t) + lam * z 1 + a / (2 * D₀) * (z 1) ^ 2 := by
      filter_upwards [hcont1.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with z hz
      change z 1 < 0 at hz; rw [abs_of_neg hz]; ring
    refine ⟨(hquad (c₀ + a * t) lam (a / (2 * D₀))).congr_of_eventuallyEq hev, ?_⟩
    rw [spatialGrad_eq_gradient, hev.gradient_eq, ← spatialGrad_eq_gradient,
      spatialGrad_coord_one_quad]
    congr 1; split_ifs <;> [linarith; ring]
  · have hev : (fun z : E2 ↦ c₀ - lam * |z 1| + a / (2 * D₀) * (z 1) ^ 2 + a * t) =ᶠ[𝓝 y]
        fun z : E2 ↦ (c₀ + a * t) + (-lam) * z 1 + a / (2 * D₀) * (z 1) ^ 2 := by
      filter_upwards [hcont1.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with z hz
      change 0 < z 1 at hz; rw [abs_of_pos hz]; ring
    refine ⟨(hquad (c₀ + a * t) (-lam) (a / (2 * D₀))).congr_of_eventuallyEq hev, ?_⟩
    rw [spatialGrad_eq_gradient, hev.gradient_eq, ← spatialGrad_eq_gradient,
      spatialGrad_coord_one_quad]
    congr 1; split_ifs <;> [ring; contradiction]

private lemma planarWitness_diff_bulk {H c₀ D₀ D_fn ε ϕ_m ϕ_f ρ₀ g₀ κ μ₀ T : ℝ}
    (hD₀ : 0 < D₀) (hϕm : ϕ_m ≠ 0) :
    let lam := D_fn / (2 * ε * ϕ_m * D₀)
    let a := -(D_fn / (ε ^ 2 * ϕ_f))
    let c_m : ℝ → E2 → ℝ := fun t x ↦ c₀ - lam * |x 1| + a / (2 * D₀) * (x 1) ^ 2 + a * t
    let q_m := bulkDarcyVelocity (fun _ ↦ kozenyCarmanPerm κ ϕ_m • (1 : _)) (fun _ _ ↦ μ₀)
      (linearBrineDensity ρ₀ ρ₀) ((-g₀) • e1) c_m (fun _ x ↦ -ρ₀ * g₀ * x 1)
    (∀ t x, q_m t x = 0) ∧
    SatisfiesBulkDensityDarcyOn (fun _ ↦ ϕ_m) (fun _ ↦ (ϕ_m * D₀) • (1 : _))
      (linearBrineDensity ρ₀ ρ₀) (Ioo 0 T) (planarHorizontalFracturedSlab 0 2 H).bulk
      c_m q_m := by
  intro lam a c_m q_m
  have hqm : ∀ t x, q_m t x = 0 := fun t x ↦ by
    refine bulkDarcyVelocity_eq_zero_of_spatialGrad_eq ?_
    rw [show (fun y : E2 ↦ -ρ₀ * g₀ * y 1) = fun y ↦ 0 + (-ρ₀ * g₀) * y 1 from
      funext fun y ↦ by ring, spatialGrad_coord_one_affine, linearBrineDensity_const, smul_smul]
    congr 1; ring
  refine ⟨hqm, fun t _ x hx ↦ ?_⟩
  have hdt1_fun : (fun s ↦ ϕ_m * linearBrineDensity ρ₀ ρ₀ (c_m s x)) = fun _ ↦ ϕ_m * ρ₀ :=
    funext fun _ ↦ by simp
  have hdt2_fun : (fun s ↦ ϕ_m * linearBrineDensity ρ₀ ρ₀ (c_m s x) * c_m s x) = fun s ↦
      ϕ_m * ρ₀ * (c₀ - lam * |x 1| + a / (2 * D₀) * (x 1) ^ 2) + (ϕ_m * ρ₀ * a) * s :=
    funext fun s ↦ by simp [c_m]; ring
  have hcont1 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hDm_lin : ∀ w : E2, ((ϕ_m * D₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin w =
      (ϕ_m * D₀) • w := fun w ↦ by
    simp [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hfun_eq : ∀ᶠ y in 𝓝 x, (linearBrineDensity ρ₀ ρ₀ (c_m t y) * c_m t y) • q_m t y -
      linearBrineDensity ρ₀ ρ₀ (c_m t y) •
        (((ϕ_m * D₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (spatialGrad (c_m t) y)) =
      (-(ρ₀ * (ϕ_m * D₀)) * (a / D₀ * y 1 + (if 0 < x 1 then -lam else lam))) • e1 := by
    have hnb : ∀ᶠ y in 𝓝 x, (0 < y 1 ↔ 0 < x 1) ∧ y 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hx.2.2 with hlt | hgt
      · filter_upwards [hcont1.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)] with y hy
        change y 1 < 0 at hy
        exact ⟨by simp [not_lt.mpr hy.le, not_lt.mpr hlt.le], hy.ne⟩
      · filter_upwards [hcont1.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with y hy
        change 0 < y 1 at hy
        exact ⟨by simp [hy, hgt], hy.ne'⟩
    filter_upwards [hnb] with y ⟨hiff, hy_ne⟩
    rw [hqm, smul_zero, zero_sub, linearBrineDensity_const, hDm_lin,
      (witnessCm_diff_and_grad c₀ lam a D₀ t hy_ne).2, smul_smul, smul_smul, ← neg_smul]
    simp_rw [hiff]; congr 1; ring
  have hlin_diff : DifferentiableAt ℝ (fun y : E2 ↦
      (-(ρ₀ * (ϕ_m * D₀)) * (a / D₀ * y 1 + (if 0 < x 1 then -lam else lam))) • e1) x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul _).add_const
      _).const_mul _ |>.smul_const e1
  have hdiv2 : spatialDiv (fun y ↦ (linearBrineDensity ρ₀ ρ₀ (c_m t y) * c_m t y) • q_m t y -
      linearBrineDensity ρ₀ ρ₀ (c_m t y) •
        (((ϕ_m * D₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
          (spatialGrad (c_m t) y))) x = -(ϕ_m * ρ₀ * a) := by
    have hcongr : spatialDiv (fun y ↦ (linearBrineDensity ρ₀ ρ₀ (c_m t y) * c_m t y) • q_m t y -
          linearBrineDensity ρ₀ ρ₀ (c_m t y) •
            (((ϕ_m * D₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
              (spatialGrad (c_m t) y))) x =
        spatialDiv (fun y : E2 ↦ (-(ρ₀ * (ϕ_m * D₀)) *
          (a / D₀ * y 1 + (if 0 < x 1 then -lam else lam))) • e1) x := by
      rw [spatialDiv_apply, spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ partialDeriv_congr_nhds i ?_
      filter_upwards [hfun_eq] with y hy; exact congrArg (fun v : E2 ↦ v i) hy
    rw [hcongr, spatialDiv_coord_one_smul_e1]
    have hgrad_f := congrArg (fun v : E2 ↦ v 1)
      (spatialGrad_coord_one_affine (-(ρ₀ * (ϕ_m * D₀)) * (if 0 < x 1 then -lam else lam))
        (-(ρ₀ * (ϕ_m * D₀)) * (a / D₀)) x)
    rw [spatialGrad_apply] at hgrad_f
    rw [show (fun y : E2 ↦ -(ρ₀ * (ϕ_m * D₀)) * (a / D₀ * y 1 +
        (if 0 < x 1 then -lam else lam))) = fun y ↦ -(ρ₀ * (ϕ_m * D₀)) *
        (if 0 < x 1 then -lam else lam) + (-(ρ₀ * (ϕ_m * D₀)) * (a / D₀)) * y 1 from
      funext fun y ↦ by ring, hgrad_f]
    simp; field_simp [hD₀.ne', hϕm]
  refine ⟨hdt1_fun ▸ differentiableAt_const _, hdt2_fun ▸ (differentiableAt_const _).fun_add
      (differentiableAt_id.const_mul _), ?_, (witnessCm_diff_and_grad c₀ lam a D₀ t hx.2.2).1,
    hlin_diff.congr_of_eventuallyEq hfun_eq, ?_, ?_⟩
  · simp_rw [hqm, smul_zero]; exact differentiableAt_const 0
  · simp [spatialDiv_apply, hqm]
  · rw [hdt2_fun, hdiv2]; simp

private lemma planarWitness_diff_sideLimits {H c₀ D₀ D_fn ε ϕ_m ϕ_f ρ₀ g₀ κ μ₀ T : ℝ}
    (hqm : ∀ t x, bulkDarcyVelocity (fun _ ↦ kozenyCarmanPerm κ ϕ_m • (1 : _)) (fun _ _ ↦ μ₀)
      (linearBrineDensity ρ₀ ρ₀) ((-g₀) • e1)
      (fun t x ↦ c₀ - D_fn / (2 * ε * ϕ_m * D₀) * |x 1| +
        (-(D_fn / (ε ^ 2 * ϕ_f))) / (2 * D₀) * (x 1) ^ 2 + (-(D_fn / (ε ^ 2 * ϕ_f))) * t)
      (fun _ x ↦ -ρ₀ * g₀ * x 1) t x = 0) :
    let lam := D_fn / (2 * ε * ϕ_m * D₀)
    let a := -(D_fn / (ε ^ 2 * ϕ_f))
    let c_m : ℝ → E2 → ℝ := fun t x ↦ c₀ - lam * |x 1| + a / (2 * D₀) * (x 1) ^ 2 + a * t
    HasFractureSideLimits (planarHorizontalFracturedSlab 0 2 H) (Ioo 0 T)
      c_m (fun _ x ↦ -ρ₀ * g₀ * x 1)
      (bulkDarcyVelocity (fun _ ↦ kozenyCarmanPerm κ ϕ_m • (1 : _)) (fun _ _ ↦ μ₀)
        (linearBrineDensity ρ₀ ρ₀) ((-g₀) • e1) c_m (fun _ x ↦ -ρ₀ * g₀ * x 1))
      (fun _ t _ ↦ c₀ + a * t) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (fun k _ _ ↦ if k = 0 then (-lam) • e1 else lam • e1) := by
  intro lam a c_m t _ x hx k
  have hproj1 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hcm_tend : Tendsto (c_m t) (𝓝[(planarHorizontalFracturedSlab 0 2 H).sideBulk k] x)
      (𝓝 (c₀ + a * t)) := by
    have hcont : Continuous (c_m t) :=
      ((continuous_const.sub (continuous_const.mul hproj1.abs)).add
        (continuous_const.mul (hproj1.pow 2))).add continuous_const
    have hval : c_m t x = c₀ + a * t := by simp [c_m, hx.2]
    exact hval ▸ hcont.continuousAt.continuousWithinAt.tendsto
  have hpm_tend : Tendsto (fun y : E2 ↦ -ρ₀ * g₀ * y 1)
      (𝓝[(planarHorizontalFracturedSlab 0 2 H).sideBulk k] x) (𝓝 0) := by
    have hval : -ρ₀ * g₀ * x 1 = 0 := by simp [hx.2]
    exact hval ▸ (continuous_const.mul hproj1).continuousAt.continuousWithinAt.tendsto
  have hqm_tend : Tendsto (bulkDarcyVelocity (fun _ ↦ kozenyCarmanPerm κ ϕ_m • (1 : _))
      (fun _ _ ↦ μ₀) (linearBrineDensity ρ₀ ρ₀) ((-g₀) • e1) c_m (fun _ x ↦ -ρ₀ * g₀ * x 1) t)
      (𝓝[(planarHorizontalFracturedSlab 0 2 H).sideBulk k] x) (𝓝 0) := by
    rw [show (bulkDarcyVelocity (fun _ ↦ kozenyCarmanPerm κ ϕ_m • (1 : _)) (fun _ _ ↦ μ₀)
      (linearBrineDensity ρ₀ ρ₀) ((-g₀) • e1) c_m (fun _ x ↦ -ρ₀ * g₀ * x 1) t) = 0 from
      funext (hqm t)]
    exact tendsto_const_nhds
  have hgrad_tend : Tendsto (spatialGrad (c_m t))
      (𝓝[(planarHorizontalFracturedSlab 0 2 H).sideBulk k] x)
      (𝓝 (if k = 0 then (-lam) • e1 else lam • e1)) := by
    fin_cases k
    · have hev : spatialGrad (c_m t) =ᶠ[𝓝[(planarHorizontalFracturedSlab 0 2 H).sideBulk 0] x]
          fun y : E2 ↦ (-lam + a / D₀ * y 1) • e1 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [(witnessCm_diff_and_grad c₀ lam a D₀ t hy.2.1.ne').2]; simp [hy.2.1]
      have hcont : Continuous (fun y : E2 ↦ (-lam + a / D₀ * y 1) • e1) :=
        (continuous_const.add (continuous_const.mul hproj1)).smul continuous_const
      have hval : (-lam + a / D₀ * x 1) • e1 = (-lam) • e1 := by simp [hx.2]
      exact (hval ▸ hcont.continuousAt.continuousWithinAt.tendsto).congr' hev.symm
    · have hev : spatialGrad (c_m t) =ᶠ[𝓝[(planarHorizontalFracturedSlab 0 2 H).sideBulk 1] x]
          fun y : E2 ↦ (lam + a / D₀ * y 1) • e1 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [(witnessCm_diff_and_grad c₀ lam a D₀ t hy.2.2.ne).2]; simp [hy.2.2.le]
      have hcont : Continuous (fun y : E2 ↦ (lam + a / D₀ * y 1) • e1) :=
        (continuous_const.add (continuous_const.mul hproj1)).smul continuous_const
      have hval : (lam + a / D₀ * x 1) • e1 = lam • e1 := by simp [hx.2]
      exact (hval ▸ hcont.continuousAt.continuousWithinAt.tendsto).congr' hev.symm
  exact ⟨hcm_tend, hpm_tend, hqm_tend, hgrad_tend⟩

/-- **Bounded positive-time bulk–fracture diffusion witness** on
`planarHorizontalFracturedSlab 0 2 H` over `Ioo 0 T ⊆ Ici 0`:
`c_m(t, x) = c₀ - λ |x₁| + (a / (2 D₀)) x₁² + a t`, `c_f(t, x) = c₀ + 1/4 + a t`, hydrostatic
`p_m = -ρ₀ g₀ x₁`, `p_f = 0`, `ρ = ρ₀`, `λ = D_fn / (2 ε ϕ_m D₀)`, `a = -D_fn / (ε² ϕ_f)`.
Under `hcm_lo` and `hcf_hi`, both `c_m` and `c_f` remain inside `[0, 1]` on `I × Ω.bulk` and
`I × Ω.fracture`, and the solution satisfies `IsWellFracturedDomain`,
`SatisfiesBulkDensityDarcyOn`, `SatisfiesFractureDensityDarcyOn`, `HasFractureSideLimits`, and
`SatisfiesFractureInterfaceCoupling`, while refuting `SatisfiesFracturePrintedPlusCoupling`. -/
theorem planarFracturedDiffusion_witness {H c₀ D₀ D_fn ε ϕ_m ϕ_f ρ₀ g₀ κ μ₀ K_f₀ D_f₀ T : ℝ}
    (hH : 0 < H) (hD₀ : 0 < D₀) (hDfn : 0 < D_fn) (hε : 0 < ε) (hϕm0 : 0 < ϕ_m)
    (hϕm1 : ϕ_m < 1) (hϕf : 0 < ϕ_f) (hρ₀ : 0 < ρ₀) (hκ : 0 < κ) (hT : 0 < T)
    (hcm_lo : D_fn / (2 * ε * ϕ_m * D₀) * H + D_fn / (ε ^ 2 * ϕ_f) / (2 * D₀) * H ^ 2 +
      D_fn / (ε ^ 2 * ϕ_f) * T ≤ c₀)
    (hcf_hi : c₀ + 1 / 4 ≤ 1) :
    let Ω := planarHorizontalFracturedSlab 0 2 H; let I := Ioo 0 T
    let lam := D_fn / (2 * ε * ϕ_m * D₀); let a := -(D_fn / (ε ^ 2 * ϕ_f))
    let ρ := linearBrineDensity ρ₀ ρ₀; let g_vec : E2 := (-g₀) • e1
    let K_fn := kozenyCarmanPerm κ ϕ_m
    let K_m : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ K_fn • (1 : _)
    let D_m : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (ϕ_m * D₀) • (1 : _)
    let D_m_side : Fin 2 → E2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ D_m
    let c_m : ℝ → E2 → ℝ := fun t x ↦ c₀ - lam * |x 1| + a / (2 * D₀) * (x 1) ^ 2 + a * t
    let c_f : ℝ → E2 → ℝ := fun t _ ↦ c₀ + 1 / 4 + a * t
    let p_m : ℝ → E2 → ℝ := fun _ x ↦ -ρ₀ * g₀ * x 1; let p_f : ℝ → E2 → ℝ := fun _ _ ↦ 0
    let q_m := bulkDarcyVelocity K_m (fun _ _ ↦ μ₀) ρ g_vec c_m p_m
    let q_f := fractureDarcyVelocity (Ω.unitNormal 0) (fun _ ↦ K_f₀) (fun _ _ ↦ μ₀) ρ g_vec
      c_f p_f
    let c_side : Fin 2 → ℝ → E2 → ℝ := fun _ t _ ↦ c₀ + a * t
    let p_side : Fin 2 → ℝ → E2 → ℝ := fun _ _ _ ↦ 0
    let q_side : Fin 2 → ℝ → E2 → E2 := fun _ _ _ ↦ 0
    let gradc_side : Fin 2 → ℝ → E2 → E2 := fun k _ _ ↦
      if k = 0 then (-lam) • e1 else lam • e1
    let q_fn : Fin 2 → ℝ → E2 → ℝ := fun k t x ↦
      fractureNormalVelocity K_fn (fun _ ↦ μ₀) ρ ε (p_side k t x) (p_f t x)
        (c_side k t x) (c_f t x) g_vec (Ω.unitNormal k x)
    let Q_fn : Fin 2 → ℝ → E2 → ℝ := fun k t x ↦
      fractureNormalFluidFlux ρ (c_side k t x) (q_fn k t x)
    let P_fn : Fin 2 → ℝ → E2 → ℝ := fun k t x ↦
      fractureNormalSaltFlux ρ (c_side k t x) (c_f t x) (q_fn k t x) D_fn ε
    IsWellFracturedDomain Ω ∧ 0 < K_fn ∧ I ⊆ Ici 0 ∧
    (∀ t ∈ I, ∀ x ∈ Ω.bulk, c_m t x ∈ Icc 0 1) ∧
    (∀ t ∈ I, ∀ x ∈ Ω.fracture, c_f t x ∈ Icc 0 1) ∧
    SatisfiesBulkDensityDarcyOn (fun _ ↦ ϕ_m) D_m ρ I Ω.bulk c_m q_m ∧
    SatisfiesFractureDensityDarcyOn (Ω.unitNormal 0) ε (fun _ ↦ ϕ_f) (fun _ ↦ D_f₀) ρ I
      Ω.fracture c_f q_f Q_fn P_fn ∧
    HasFractureSideLimits Ω I c_m p_m q_m c_side p_side q_side gradc_side ∧
    SatisfiesFractureInterfaceCoupling Ω I ρ D_m_side c_side q_side gradc_side Q_fn P_fn ∧
    ¬ SatisfiesFracturePrintedPlusCoupling Ω I ρ D_m_side c_side q_side gradc_side Q_fn P_fn := by
  intro Ω I lam a ρ g_vec K_fn K_m D_m D_m_side c_m c_f p_m p_f q_m q_f c_side p_side
    q_side gradc_side q_fn Q_fn P_fn
  have hΩ := isWellFracturedDomain_planarHorizontalFracturedSlab (a := 0) (b := 2) (H := H)
    (by norm_num) hH
  have hperm : 0 < K_fn := kozenyCarmanPerm_pos hκ hϕm0 hϕm1
  have hI : I ⊆ Ici 0 := fun _ ht ↦ ht.1.le
  have hlam_pos : 0 < lam := by positivity
  have hk_pos : 0 < D_fn / (ε ^ 2 * ϕ_f) := by positivity
  have hcm_mem : ∀ t ∈ I, ∀ x ∈ Ω.bulk, c_m t x ∈ Icc 0 1 := fun t ht x hx ↦ by
    have hxabs : |x 1| ≤ H := abs_le.mpr ⟨hx.2.1.1.le, hx.2.1.2.le⟩
    have hxsq : (x 1) ^ 2 ≤ H ^ 2 := by nlinarith [abs_nonneg (x 1), sq_abs (x 1), hxabs, hH]
    have h1 : lam * |x 1| ≤ lam * H := mul_le_mul_of_nonneg_left hxabs hlam_pos.le
    have h2 : D_fn / (ε ^ 2 * ϕ_f) / (2 * D₀) * (x 1) ^ 2 ≤
        D_fn / (ε ^ 2 * ϕ_f) / (2 * D₀) * H ^ 2 := mul_le_mul_of_nonneg_left hxsq (by positivity)
    have h3 : D_fn / (ε ^ 2 * ϕ_f) * t ≤ D_fn / (ε ^ 2 * ϕ_f) * T :=
      mul_le_mul_of_nonneg_left ht.2.le hk_pos.le
    have h4 : 0 ≤ lam * |x 1| := mul_nonneg hlam_pos.le (abs_nonneg _)
    have h5 : 0 ≤ D_fn / (ε ^ 2 * ϕ_f) / (2 * D₀) * (x 1) ^ 2 := by positivity
    have h6 : 0 ≤ D_fn / (ε ^ 2 * ϕ_f) * t := mul_nonneg hk_pos.le ht.1.le
    have hcm_eq : c_m t x = c₀ - lam * |x 1| -
        D_fn / (ε ^ 2 * ϕ_f) / (2 * D₀) * (x 1) ^ 2 - D_fn / (ε ^ 2 * ϕ_f) * t := by
      dsimp only [c_m, a]; ring
    rw [mem_Icc, hcm_eq]; exact ⟨by linarith, by linarith⟩
  have hcf_mem : ∀ t ∈ I, ∀ x ∈ Ω.fracture, c_f t x ∈ Icc 0 1 := fun t ht x _ ↦ by
    have h1 : lam * H ≥ 0 := by positivity
    have h2 : D_fn / (ε ^ 2 * ϕ_f) / (2 * D₀) * H ^ 2 ≥ 0 := by positivity
    have h3 : D_fn / (ε ^ 2 * ϕ_f) * t ≤ D_fn / (ε ^ 2 * ϕ_f) * T :=
      mul_le_mul_of_nonneg_left ht.2.le hk_pos.le
    have h4 : 0 ≤ D_fn / (ε ^ 2 * ϕ_f) * t := mul_nonneg hk_pos.le ht.1.le
    have hcf_eq : c_f t x = c₀ + 1 / 4 - D_fn / (ε ^ 2 * ϕ_f) * t := by
      dsimp only [c_f, a]; ring
    rw [mem_Icc, hcf_eq]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hqm, hbulk⟩ := planarWitness_diff_bulk (H := H) (c₀ := c₀) (D₀ := D₀) (D_fn := D_fn)
    (ε := ε) (ϕ_m := ϕ_m) (ϕ_f := ϕ_f) (ρ₀ := ρ₀) (g₀ := g₀) (κ := κ) (μ₀ := μ₀) (T := T)
    hD₀ hϕm0.ne'
  have hqf : ∀ t x, q_f t x = 0 := fun t x ↦ by
    dsimp only [q_f, Ω]
    rw [fractureDarcyVelocity_def, planarHorizontalFracturedSlab_unitNormal_zero,
      tangentialGrad_const, zero_sub, neg_smul, tangentialProj_smul_right,
      tangentialProj_self norm_e1]
    simp
  have hqfn_zero : ∀ k t x, q_fn k t x = 0 := fun k t x ↦ by
    dsimp only [q_fn, p_side, p_f, ρ]
    simp [fractureNormalVelocity_def]
  have hPfn_val : ∀ k t x, P_fn k t x = ρ₀ * D_fn / (2 * ε) := fun k t x ↦ by
    dsimp only [P_fn, c_side, c_f, ρ]
    simp only [hqfn_zero, fractureNormalSaltFlux_zero, linearBrineDensity_const]
    field_simp; ring
  have hfrac : SatisfiesFractureDensityDarcyOn (Ω.unitNormal 0) ε (fun _ ↦ ϕ_f) (fun _ ↦ D_f₀) ρ
      I Ω.fracture c_f q_f Q_fn P_fn := by
    refine ⟨hε, fun t _ x _ ↦ ?_⟩
    have hdt1_fun : (fun s ↦ ε * ϕ_f * ρ (c_f s x)) = fun _ ↦ ε * ϕ_f * ρ₀ :=
      funext fun _ ↦ by simp [ρ]
    have hdt2_fun : (fun s ↦ ε * ϕ_f * ρ (c_f s x) * c_f s x) =
        fun s ↦ ε * ϕ_f * ρ₀ * (c₀ + 1 / 4) + (ε * ϕ_f * ρ₀ * a) * s :=
      funext fun s ↦ by simp [ρ, c_f]; ring
    have hfx1 : (fun y ↦ ρ (c_f t y) • q_f t y) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [hqf]
    have hfx2 : (fun y ↦ (ρ (c_f t y) * c_f t y) • q_f t y -
        (ρ (c_f t y) * D_f₀) • tangentialGrad (Ω.unitNormal 0) (c_f t) y) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [hqf, c_f, tangentialGrad_const]
    refine ⟨hdt1_fun ▸ differentiableAt_const _, hdt2_fun ▸ (differentiableAt_const _).fun_add
        (differentiableAt_id.const_mul _), hfx1 ▸ differentiableAt_const _,
      differentiableAt_const _, hfx2 ▸ differentiableAt_const _, ?_, ?_⟩
    · rw [hdt1_fun, hfx1]; dsimp only [Q_fn]; simp [hqfn_zero]
    · rw [hdt2_fun, hfx2, hPfn_val 0 t x, hPfn_val 1 t x]
      simp; dsimp only [a]; field_simp; ring
  have hlim := planarWitness_diff_sideLimits (H := H) (c₀ := c₀) (D₀ := D₀) (D_fn := D_fn)
    (ε := ε) (ϕ_m := ϕ_m) (ϕ_f := ϕ_f) (ρ₀ := ρ₀) (g₀ := g₀) (κ := κ) (μ₀ := μ₀) (T := T) hqm
  have hcoup : SatisfiesFractureInterfaceCoupling Ω I ρ D_m_side c_side q_side gradc_side Q_fn
      P_fn := fun t _ x _ k ↦ by
    refine ⟨by dsimp only [Q_fn, q_side]; simp [hqfn_zero], ?_⟩
    rw [hPfn_val k t x]
    have hgin : ⟪(D_m_side k x).toEuclideanLin (gradc_side k t x), Ω.unitNormal k x⟫_ℝ =
        -(ϕ_m * D₀ * lam) := by
      dsimp only [D_m_side, D_m, gradc_side, Ω]
      simp only [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        toLin_one, LinearMap.id_apply, real_inner_smul_left]
      fin_cases k <;> simp [real_inner_smul_left]
    rw [hgin]; dsimp only [ρ, q_side, lam]
    simp only [linearBrineDensity_const, inner_zero_left, mul_zero, zero_sub]
    field_simp
  have hnot_plus : ¬ SatisfiesFracturePrintedPlusCoupling Ω I ρ D_m_side c_side q_side gradc_side
      Q_fn P_fn := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty_fracture
    have ht0 : T / 2 ∈ I := ⟨half_pos hT, half_lt_self hT⟩
    have hgrad0 : ⟪gradc_side 0 (T / 2) x₀, Ω.unitNormal 0 x₀⟫_ℝ < 0 := by
      dsimp only [gradc_side, Ω]
      simp [planarHorizontalFracturedSlab_unitNormal_zero, real_inner_smul_left, hlam_pos]
    exact (satisfiesFractureInterfaceCoupling_salt_sign_compatibility
      (c_f := c_f) ht0 hx₀ 0 (mul_pos hϕm0 hD₀) hDfn hε (by simp [ρ, hρ₀]) (by rfl) (by rfl)
      (by dsimp only [c_side, c_f]; linarith) hgrad0
      (by dsimp only [P_fn]; rw [hqfn_zero])).2.2
  exact ⟨hΩ, hperm, hI, hcm_mem, hcf_mem, hbulk, hfrac, hlim, hcoup, hnot_plus⟩

/-- **Variable-density (`ρ₁ > ρ₀`) hydrostatic equilibrium witness** on
`planarHorizontalFracturedSlab a b H` (`a < b`, `0 < H`):
with `c_m = c_f ≡ 1`, `ρ = linearBrineDensity ρ₀ ρ₁`, and `p(t, x) = -ρ₁ * g₀ * x₁`, all Darcy
velocities and fluxes vanish while differing from the freshwater pressure `-ρ₀ * g₀ * x₁`. -/
theorem planarFracturedHydrostatic_witness {a b H ρ₀ ρ₁ g₀ κ ϕ_m ϕ_f μ₀ : ℝ}
    (hab : a < b) (hH : 0 < H) (hρ : ρ₀ < ρ₁) (hg₀ : 0 < g₀)
    (hκ : 0 < κ) (hϕm0 : 0 < ϕ_m) (hϕm1 : ϕ_m < 1) (hμ₀ : 0 < μ₀) :
    let Ω := planarHorizontalFracturedSlab a b H; let ρ := linearBrineDensity ρ₀ ρ₁
    let g_vec : E2 := (-g₀) • e1
    let K_m : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ kozenyCarmanPerm κ ϕ_m • (1 : _)
    let D_m : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : _)
    let D_m_side : Fin 2 → E2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ D_m
    let c_m : ℝ → E2 → ℝ := fun _ _ ↦ 1; let c_f : ℝ → E2 → ℝ := fun _ _ ↦ 1
    let p_m : ℝ → E2 → ℝ := fun _ x ↦ -ρ₁ * g₀ * x 1
    let p_f : ℝ → E2 → ℝ := fun _ x ↦ -ρ₁ * g₀ * x 1
    let p_fresh : ℝ → E2 → ℝ := fun _ x ↦ -ρ₀ * g₀ * x 1
    let q_m := bulkDarcyVelocity K_m (fun _ _ ↦ μ₀) ρ g_vec c_m p_m
    let q_f := fractureDarcyVelocity (Ω.unitNormal 0) (fun _ ↦ 1) (fun _ _ ↦ μ₀) ρ g_vec c_f p_f
    let c_side : Fin 2 → ℝ → E2 → ℝ := fun _ _ _ ↦ 1
    let p_side : Fin 2 → ℝ → E2 → ℝ := fun _ _ _ ↦ 0
    let q_side : Fin 2 → ℝ → E2 → E2 := fun _ _ _ ↦ 0
    let gradc_side : Fin 2 → ℝ → E2 → E2 := fun _ _ _ ↦ 0
    let q_fn : Fin 2 → ℝ → E2 → ℝ := fun k t x ↦
      fractureNormalVelocity 1 (fun _ ↦ μ₀) ρ 1 (p_side k t x) (p_f t x)
        (c_side k t x) (c_f t x) g_vec (Ω.unitNormal k x)
    let Q_fn : Fin 2 → ℝ → E2 → ℝ := fun k t x ↦
      fractureNormalFluidFlux ρ (c_side k t x) (q_fn k t x)
    let P_fn : Fin 2 → ℝ → E2 → ℝ := fun k t x ↦
      fractureNormalSaltFlux ρ (c_side k t x) (c_f t x) (q_fn k t x) 1 1
    IsWellFracturedDomain Ω ∧ ρ₀ < ρ 1 ∧
    (∀ t x, q_m t x = 0) ∧ (∀ t, ∀ x ∈ Ω.fracture, q_f t x = 0) ∧
    SatisfiesBulkDensityDarcyOn (fun _ ↦ ϕ_m) D_m ρ univ Ω.bulk c_m q_m ∧
    SatisfiesFractureDensityDarcyOn (Ω.unitNormal 0) 1 (fun _ ↦ ϕ_f) (fun _ ↦ 1) ρ univ Ω.fracture
      c_f q_f Q_fn P_fn ∧
    HasFractureSideLimits Ω univ c_m p_m q_m c_side p_side q_side gradc_side ∧
    SatisfiesFractureInterfaceCoupling Ω univ ρ D_m_side c_side q_side gradc_side Q_fn P_fn ∧
    (∀ t x, bulkDarcyVelocity K_m (fun _ _ ↦ μ₀) ρ g_vec c_m p_fresh t x ≠ 0) := by
  intro Ω ρ g_vec K_m D_m D_m_side c_m c_f p_m p_f p_fresh q_m q_f c_side p_side q_side
    gradc_side q_fn Q_fn P_fn
  have hΩ := isWellFracturedDomain_planarHorizontalFracturedSlab hab hH
  have hρ1 : ρ 1 = ρ₁ := linearBrineDensity_one ρ₀ ρ₁
  have hqm_zero : ∀ t x, q_m t x = 0 := fun t x ↦ by
    refine bulkDarcyVelocity_eq_zero_of_spatialGrad_eq ?_
    dsimp only [p_m, c_m, g_vec]
    rw [show (fun y : E2 ↦ -ρ₁ * g₀ * y 1) = fun y ↦ 0 + (-ρ₁ * g₀) * y 1 from
      funext fun y ↦ by ring, spatialGrad_coord_one_affine, hρ1, smul_smul]
    congr 1; ring
  have hqf_zero_all : ∀ t x, q_f t x = 0 := fun t x ↦ by
    dsimp only [q_f, Ω, p_f, c_f, g_vec]
    rw [fractureDarcyVelocity_def, tangentialGrad_def,
      show (fun y : E2 ↦ -ρ₁ * g₀ * y 1) = fun y ↦ 0 + (-ρ₁ * g₀) * y 1 from
        funext fun y ↦ by ring,
      spatialGrad_coord_one_affine, planarHorizontalFracturedSlab_unitNormal_zero,
      tangentialProj_smul_right, tangentialProj_smul_right, tangentialProj_self norm_e1]
    simp
  have hgradc : ∀ y, spatialGrad (fun _ : E2 ↦ (1 : ℝ)) y = 0 := fun y ↦ by
    ext i; simp [spatialGrad_apply]
  have hbulk : SatisfiesBulkDensityDarcyOn (fun _ ↦ ϕ_m) D_m ρ univ Ω.bulk c_m q_m :=
    fun t _ x _ ↦ by
      have h1 : (fun y ↦ ρ (c_m t y) • q_m t y) = fun _ ↦ 0 := funext fun y ↦ by simp [hqm_zero]
      have h2 : (fun y ↦ (ρ (c_m t y) * c_m t y) • q_m t y -
          ρ (c_m t y) • ((D_m y).toEuclideanLin (spatialGrad (c_m t) y))) = fun _ ↦ 0 :=
        funext fun y ↦ by dsimp only [c_m]; simp [hqm_zero, hgradc]
      dsimp only [c_m]
      refine ⟨differentiableAt_const _, differentiableAt_const _, h1 ▸ differentiableAt_const _,
        differentiableAt_const _, h2 ▸ differentiableAt_const _, ?_, ?_⟩
      · rw [h1]; simp [spatialDiv_apply]
      · rw [h2]; simp [spatialDiv_apply]
  have hfrac : SatisfiesFractureDensityDarcyOn (Ω.unitNormal 0) 1 (fun _ ↦ ϕ_f) (fun _ ↦ 1) ρ univ
      Ω.fracture c_f q_f Q_fn P_fn := by
    refine ⟨one_pos, fun t _ x hx ↦ ?_⟩
    have h1 : (fun y ↦ ρ (c_f t y) • q_f t y) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [hqf_zero_all]
    have h2 : (fun y ↦ (ρ (c_f t y) * c_f t y) • q_f t y -
        (ρ (c_f t y) * 1) • tangentialGrad (Ω.unitNormal 0) (c_f t) y) = fun _ ↦ 0 :=
      funext fun y ↦ by dsimp only [c_f]; simp [hqf_zero_all, tangentialGrad_const]
    dsimp only [c_f]
    refine ⟨differentiableAt_const _, differentiableAt_const _, h1 ▸ differentiableAt_const _,
      differentiableAt_const _, h2 ▸ differentiableAt_const _, ?_, ?_⟩
    · rw [h1]; dsimp only [Q_fn, q_fn, p_side, p_f, c_side, c_f]; simp [hx.2]
    · rw [h2]; dsimp only [P_fn, q_fn, p_side, p_f, c_side, c_f]; simp [hx.2]
  have hlim : HasFractureSideLimits Ω univ c_m p_m q_m c_side p_side q_side gradc_side :=
    fun t _ x hx k ↦ by
      have hpm_tend : Tendsto (p_m t) (𝓝[Ω.sideBulk k] x) (𝓝 0) := by
        have hcont : Continuous (p_m t) :=
          continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        have hval : p_m t x = 0 := by simp [p_m, hx.2]
        exact hval ▸ hcont.continuousAt.continuousWithinAt.tendsto
      refine ⟨tendsto_const_nhds, hpm_tend, ?_, ?_⟩
      · rw [show q_m t = 0 from funext (hqm_zero t)]; exact tendsto_const_nhds
      · rw [show spatialGrad (c_m t) = 0 from funext hgradc]; exact tendsto_const_nhds
  have hcoup : SatisfiesFractureInterfaceCoupling Ω univ ρ D_m_side c_side q_side gradc_side
      Q_fn P_fn := fun t _ x hx k ↦ by
    dsimp only [Q_fn, P_fn, q_fn, p_side, p_f, q_side, gradc_side, c_side, c_f]; simp [hx.2]
  have hfresh_ne : ∀ t x, bulkDarcyVelocity K_m (fun _ _ ↦ μ₀) ρ g_vec c_m p_fresh t x ≠ 0 :=
    fun t x h0 ↦ by
      have hperm := kozenyCarmanPerm_pos hκ hϕm0 hϕm1
      have hgrad_f : spatialGrad (p_fresh t) x = (-ρ₀ * g₀) • e1 := by
        rw [show p_fresh t = fun y ↦ 0 + (-ρ₀ * g₀) * y 1 from
          funext fun y ↦ by dsimp [p_fresh]; ring, spatialGrad_coord_one_affine]
      rw [bulkDarcyVelocity_def, hgrad_f, hρ1] at h0
      have hlin : (K_m x).toEuclideanLin ((-ρ₀ * g₀) • e1 - ρ₁ • g_vec) =
          (kozenyCarmanPerm κ ϕ_m * ((ρ₁ - ρ₀) * g₀)) • e1 := by
        rw [show (-ρ₀ * g₀) • e1 - ρ₁ • g_vec = ((ρ₁ - ρ₀) * g₀) • e1 by
          dsimp only [g_vec]; module]
        simp only [K_m, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
          toLin_one, LinearMap.id_apply, smul_smul, mul_comm (kozenyCarmanPerm κ ϕ_m)]
      rw [hlin, smul_smul] at h0
      have hcoord := congrArg (fun v : E2 ↦ v 1) h0
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
        PiLp.zero_apply] at hcoord
      have hpos : 0 < μ₀⁻¹ * (kozenyCarmanPerm κ ϕ_m * ((ρ₁ - ρ₀) * g₀)) :=
        mul_pos (inv_pos.mpr hμ₀) (mul_pos hperm (mul_pos (sub_pos.mpr hρ) hg₀))
      linarith
  exact ⟨hΩ, hρ1.symm ▸ hρ, hqm_zero, fun t x _ ↦ hqf_zero_all t x,
    hbulk, hfrac, hlim, hcoup, hfresh_ne⟩

end AnalyticWitnesses

end SignAndWitnesses

end TauCeti.PDE
