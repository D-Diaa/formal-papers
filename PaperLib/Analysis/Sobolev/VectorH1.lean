module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector-Valued Hilbert Sobolev Spaces `H¹(Ω)^d` and `H¹₀(Ω)^d`

This module constructs the vector-valued first-order Hilbert Sobolev space
`VectorSobolev.VecH1 Ω = WithLp 2 (Fin d → W1p volume Ω 2)` on an open set
`Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`, together with its continuous linear
differential operators into `L²(Ω)` (value, weak Jacobian matrix, weak symmetric gradient /
infinitesimal strain, and weak divergence), the weak Fréchet derivative and distributional
divergence identities, the closed zero-boundary subspace `H¹₀(Ω)^d`, and smooth/compactly
contained constructors.

The matrix-valued differential operators `VectorSobolev.VecH1.weakJacobianL` and
`VectorSobolev.VecH1.symmGradL` target
`Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict Ω)` equipped with the scoped Frobenius norm
and inner product `Matrix.Norms.Frobenius`, matching `Matrix.infinitesimalStrain` and
fourth-order elasticity tensors directly.

## Main declarations

* `VectorSobolev.VecH1`: the Hilbert space `H¹(Ω)^d := WithLp 2 (Fin d → W1p volume Ω 2)`.
* `VectorSobolev.VecH1.coordL`, `VectorSobolev.VecH1.coord`, `VectorSobolev.VecH1.mk`,
  `VectorSobolev.VecH1.ext`: continuous coordinate projections, constructor, and extensionality.
* `VectorSobolev.VecH1.valueL`, `VectorSobolev.VecH1.value`, `VectorSobolev.VecH1.value_apply_ae`,
  `VectorSobolev.VecH1.norm_value_sq`: the `L²(Ω; ℝ^d)` value operator and squared-norm identity.
* `VectorSobolev.VecH1.weakJacobianL`, `VectorSobolev.VecH1.weakJacobian`,
  `VectorSobolev.VecH1.weakJacobian_apply_ae`, `VectorSobolev.VecH1.norm_weakJacobian_sq`: the
  `L²` weak Jacobian matrix operator under `Matrix.Norms.Frobenius`.
* `VectorSobolev.VecH1.symmGradL`, `VectorSobolev.VecH1.symmGrad`,
  `VectorSobolev.VecH1.symmGrad_apply_ae`, `VectorSobolev.VecH1.symmGrad_entry_ae`,
  `VectorSobolev.VecH1.isSymm_symmGrad_ae`: the weak symmetric gradient (infinitesimal strain)
  operator.
* `VectorSobolev.VecH1.weakDivL`, `VectorSobolev.VecH1.weakDiv`,
  `VectorSobolev.VecH1.weakDiv_apply_ae`, `VectorSobolev.VecH1.trace_weakJacobian_ae`,
  `VectorSobolev.VecH1.trace_symmGrad_ae`: the weak divergence operator and trace identities.
* `VectorSobolev.VecH1.hasWeakFDerivOn_value`,
  `VectorSobolev.VecH1.integral_inner_gradient_eq_neg_integral_mul_weakDiv`: weak Fréchet
  derivative and distributional divergence identities on `H¹(Ω)^d`.
* `VectorSobolev.vecH1ZeroSubmodule`, `VectorSobolev.VecH10`: the closed zero-boundary subspace
  `H¹₀(Ω)^d`.
* `VectorSobolev.VecH1.ofTestFunction`,
  `VectorSobolev.VecH1.ofTestFunction_mem_vecH1ZeroSubmodule`,
  `VectorSobolev.VecH1.exists_of_contDiffOn_of_isCompact`: test-function and smooth `C¹`
  constructors.
-/

public section

noncomputable section

namespace VectorSobolev

open TauCeti MeasureTheory TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix.Norms.Frobenius

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-! ### Carrier, Hilbert structure, and coordinate API -/

/-- The vector-valued first-order Hilbert Sobolev space `H¹(Ω)^d` on an open subset `Ω` of
`EuclideanSpace ℝ (Fin d)`, equipped with the `ℓ²` product inner product of `d` copies of
`W^{1,2}(Ω)`. -/
abbrev VecH1 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  WithLp 2 (Fin d → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2)

/-- Construct an element of `VecH1 Ω` from its `d` scalar `H¹(Ω)` components. -/
def VecH1.mk (f : Fin d → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) : VecH1 Ω :=
  WithLp.toLp 2 f

/-- Defining formula for `VecH1.mk`. -/
theorem VecH1.mk_def (f : Fin d → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) :
    VecH1.mk f = WithLp.toLp 2 f := by rfl

/-- The continuous linear projection from `VecH1 Ω` onto its `i`-th scalar `H¹(Ω)` component. -/
def VecH1.coordL (i : Fin d) :
    VecH1 Ω →L[ℝ] W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 :=
  PiLp.proj (p := 2) (𝕜 := ℝ)
    (β := fun _ : Fin d ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) i

/-- Defining formula for `VecH1.coordL`. -/
theorem VecH1.coordL_def (i : Fin d) :
    VecH1.coordL (Ω := Ω) i =
      PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin d ↦ W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) i := by rfl

/-- The `i`-th scalar `H¹(Ω)` component of `u : VecH1 Ω`. -/
def VecH1.coord (u : VecH1 Ω) (i : Fin d) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 :=
  VecH1.coordL i u

/-- Defining formula for `VecH1.coord`. -/
theorem VecH1.coord_def (u : VecH1 Ω) (i : Fin d) : VecH1.coord u i = VecH1.coordL i u := by rfl

@[simp, grind =]
theorem VecH1.coordL_apply (u : VecH1 Ω) (i : Fin d) : VecH1.coordL i u = u.coord i := by rfl

@[simp, grind =]
theorem VecH1.coord_mk (f : Fin d → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2)
    (i : Fin d) : (VecH1.mk f).coord i = f i := by rfl

@[simp, grind =]
theorem VecH1.coord_zero (i : Fin d) : (0 : VecH1 Ω).coord i = 0 := by rfl

@[simp, grind =]
theorem VecH1.coord_add (u v : VecH1 Ω) (i : Fin d) :
    (u + v).coord i = u.coord i + v.coord i := by rfl

@[simp, grind =]
theorem VecH1.coord_neg (u : VecH1 Ω) (i : Fin d) : (-u).coord i = -(u.coord i) := by rfl

@[simp, grind =]
theorem VecH1.coord_sub (u v : VecH1 Ω) (i : Fin d) :
    (u - v).coord i = u.coord i - v.coord i := by rfl

@[simp, grind =]
theorem VecH1.coord_smul (c : ℝ) (u : VecH1 Ω) (i : Fin d) :
    (c • u).coord i = c • u.coord i := by rfl

/-- Two elements of `VecH1 Ω` are equal iff all their scalar `H¹(Ω)` coordinates agree. -/
@[ext]
theorem VecH1.ext {u v : VecH1 Ω} (h : ∀ i : Fin d, u.coord i = v.coord i) : u = v :=
  PiLp.ext h

@[simp, grind =]
theorem VecH1.mk_coord (u : VecH1 Ω) : VecH1.mk (fun i ↦ u.coord i) = u :=
  VecH1.ext fun i ↦ VecH1.coord_mk _ i

/-- The squared `H¹(Ω)^d` norm is the sum of the squared scalar `H¹(Ω)` norms. -/
theorem VecH1.norm_sq_eq_sum (u : VecH1 Ω) :
    ‖u‖ ^ 2 = ∑ i : Fin d, ‖u.coord i‖ ^ 2 := by
  simpa [VecH1.coord_def, VecH1.coordL_def] using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin d ↦
    W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) u

/-- The `H¹(Ω)^d` inner product is the sum of the scalar `H¹(Ω)` inner products. -/
theorem VecH1.inner_eq_sum (u v : VecH1 Ω) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, ⟪u.coord i, v.coord i⟫_ℝ := by
  rw [PiLp.inner_apply]; rfl

/-! ### Continuous linear differential operators into `L²(Ω)` -/

/-- The continuous linear embedding placing a scalar into the `i`-th slot of `ℝ^d`. -/
private def singleVecCLM (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))

private theorem singleVecCLM_apply (i : Fin d) (a : ℝ) (k : Fin d) :
    singleVecCLM i a k = if k = i then a else 0 := by
  simp [singleVecCLM, PiLp.single_apply]

/-- The continuous linear map sending a gradient vector `g : ℝ^d` to the matrix whose `i`-th row
is `g` and all other rows vanish. -/
private def singleRowCLM (i : Fin d) :=
  LinearMap.mkContinuous
    ({ toFun := fun g ↦ Matrix.of fun k j ↦ if k = i then g j else 0
       map_add' := fun g₁ g₂ ↦ by
         ext k j
         by_cases h : k = i <;> simp [h]
       map_smul' := fun c g ↦ by
         ext k j
         by_cases h : k = i <;> simp [h] } :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    1 fun g ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        EuclideanSpace.norm_sq_eq]
      simp [sq]

private theorem singleRowCLM_apply (i : Fin d) (g : EuclideanSpace ℝ (Fin d)) (k j : Fin d) :
    singleRowCLM i g k j = if k = i then g j else 0 := by rfl

/-- The continuous linear map `H ↦ infinitesimalStrain H = (1 / 2) • (H + Hᵀ)` on matrices. -/
private def infinitesimalStrainCLM (d : ℕ) :=
  LinearMap.mkContinuous
    ({ toFun := Matrix.infinitesimalStrain
       map_add' := Matrix.infinitesimalStrain_add
       map_smul' := fun c H ↦ by
         ext i j
         simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul,
           RingHom.id_apply]
         ring } :
      Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    1 fun H ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖Matrix.infinitesimalStrain H‖ ^ 2 ≤ ‖H‖ ^ 2
      have hpyth := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation H
      have hrot : 0 ≤ ‖Matrix.infinitesimalRotation H‖ ^ 2 := sq_nonneg _
      linarith

private theorem infinitesimalStrainCLM_apply (H : Matrix (Fin d) (Fin d) ℝ) :
    infinitesimalStrainCLM d H = Matrix.infinitesimalStrain H := by rfl

/-- The continuous linear value operator `VecH1 Ω →L[ℝ] L²(Ω; ℝ^d)` assembling the scalar
`L²(Ω)` values of the `d` components of `u ∈ H¹(Ω)^d`. -/
def VecH1.valueL :
    VecH1 Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d,
    ((singleVecCLM i).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
      (W1p.valueL.comp (VecH1.coordL i))

/-- The `L²(Ω; ℝ^d)` value of `u : VecH1 Ω`. -/
def VecH1.value (u : VecH1 Ω) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  VecH1.valueL u

/-- Defining formula for `VecH1.value`. -/
theorem VecH1.value_def (u : VecH1 Ω) : VecH1.value u = VecH1.valueL u := by rfl

@[simp, grind =]
theorem VecH1.valueL_apply (u : VecH1 Ω) : VecH1.valueL u = VecH1.value u := by rfl

@[simp, grind =]
theorem VecH1.value_zero : VecH1.value (0 : VecH1 Ω) = 0 := map_zero VecH1.valueL

@[simp, grind =]
theorem VecH1.value_add (u v : VecH1 Ω) :
    VecH1.value (u + v) = VecH1.value u + VecH1.value v := map_add VecH1.valueL u v

@[simp, grind =]
theorem VecH1.value_neg (u : VecH1 Ω) : VecH1.value (-u) = -VecH1.value u :=
  map_neg VecH1.valueL u

@[simp, grind =]
theorem VecH1.value_sub (u v : VecH1 Ω) :
    VecH1.value (u - v) = VecH1.value u - VecH1.value v := map_sub VecH1.valueL u v

@[simp, grind =]
theorem VecH1.value_smul (c : ℝ) (u : VecH1 Ω) :
    VecH1.value (c • u) = c • VecH1.value u := map_smul VecH1.valueL c u

/-- Almost everywhere on `Ω`, the `i`-th coordinate of `VecH1.value u` agrees with the scalar
Sobolev value `W1p.value (u.coord i)`. -/
theorem VecH1.value_apply_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, VecH1.value u x i = W1p.value (u.coord i) x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hsum :
      VecH1.value u = ∑ i : Fin d, (singleVecCLM i).compLpL 2 μ (W1p.value (u.coord i)) := by
    rw [VecH1.value_def, VecH1.valueL, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, VecH1.coordL_apply, W1p.valueL_apply]
    rfl
  have hterm_all :
      ∀ᵐ x ∂μ, ∀ i : Fin d,
        ((singleVecCLM i).compLpL 2 μ (W1p.value (u.coord i))) x =
          singleVecCLM i (W1p.value (u.coord i) x) :=
    ae_all_iff.2 fun i ↦ (singleVecCLM i).coeFn_compLpL (W1p.value (u.coord i))
  have hfn := Lp.coeFn_fun_finsetSum (μ := μ) (Finset.univ : Finset (Fin d))
    (fun i ↦ (singleVecCLM i).compLpL 2 μ (W1p.value (u.coord i)))
  filter_upwards [hfn, hterm_all] with x hx htx i
  rw [hsum, hx]
  have hcoord :
      (∑ j : Fin d, ((singleVecCLM j).compLpL 2 μ (W1p.value (u.coord j))) x) i =
        ∑ j : Fin d, ((singleVecCLM j).compLpL 2 μ (W1p.value (u.coord j))) x i := by
    change (EuclideanSpace.proj i) (∑ j : Fin d, _) = _; rw [map_sum]; rfl
  rw [hcoord]
  simp only [htx, singleVecCLM_apply]
  simp

/-- The squared `L²(Ω; ℝ^d)` norm of `VecH1.value u` is the sum of the squared `L²(Ω)` norms of
its scalar component values. -/
theorem VecH1.norm_value_sq (u : VecH1 Ω) :
    ‖VecH1.value u‖ ^ 2 = ∑ i : Fin d, ‖W1p.value (u.coord i)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (VecH1.value u)]
  have hint : ∀ i : Fin d,
      Integrable (fun x ↦ ‖W1p.value (u.coord i) x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun i ↦ (Lp.memLp (W1p.value (u.coord i))).norm.integrable_sq
  have hsum :
      ∑ i : Fin d, ‖W1p.value (u.coord i)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, ‖W1p.value (u.coord i) x‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Lp.integral_norm_sq_eq_norm_sq (W1p.value (u.coord i))).symm
  rw [hsum]
  refine integral_congr_ae ?_
  filter_upwards [VecH1.value_apply_ae u] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i]

/-- The continuous linear weak Jacobian operator
`VecH1 Ω →L[ℝ] L²(Ω; Matrix (Fin d) (Fin d) ℝ)` (with Frobenius norm on matrices), placing
`W1p.gradient (u.coord i)` in the `i`-th row. -/
def VecH1.weakJacobianL :
    VecH1 Ω →L[ℝ]
      Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d,
    ((singleRowCLM i).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
      (W1p.gradientL.comp (VecH1.coordL i))

/-- The `L²(Ω; Matrix (Fin d) (Fin d) ℝ)` weak Jacobian matrix of `u : VecH1 Ω`. -/
def VecH1.weakJacobian (u : VecH1 Ω) :
    Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  VecH1.weakJacobianL u

/-- Defining formula for `VecH1.weakJacobian`. -/
theorem VecH1.weakJacobian_def (u : VecH1 Ω) :
    VecH1.weakJacobian u = VecH1.weakJacobianL u := by rfl

@[simp, grind =]
theorem VecH1.weakJacobianL_apply (u : VecH1 Ω) :
    VecH1.weakJacobianL u = VecH1.weakJacobian u := by rfl

@[simp, grind =]
theorem VecH1.weakJacobian_zero : VecH1.weakJacobian (0 : VecH1 Ω) = 0 :=
  map_zero VecH1.weakJacobianL

@[simp, grind =]
theorem VecH1.weakJacobian_add (u v : VecH1 Ω) :
    VecH1.weakJacobian (u + v) = VecH1.weakJacobian u + VecH1.weakJacobian v :=
  map_add VecH1.weakJacobianL u v

@[simp, grind =]
theorem VecH1.weakJacobian_neg (u : VecH1 Ω) :
    VecH1.weakJacobian (-u) = -VecH1.weakJacobian u :=
  map_neg VecH1.weakJacobianL u

@[simp, grind =]
theorem VecH1.weakJacobian_sub (u v : VecH1 Ω) :
    VecH1.weakJacobian (u - v) = VecH1.weakJacobian u - VecH1.weakJacobian v :=
  map_sub VecH1.weakJacobianL u v

@[simp, grind =]
theorem VecH1.weakJacobian_smul (c : ℝ) (u : VecH1 Ω) :
    VecH1.weakJacobian (c • u) = c • VecH1.weakJacobian u :=
  map_smul VecH1.weakJacobianL c u

/-- Almost everywhere on `Ω`, the `(i, j)`-th entry of `VecH1.weakJacobian u` is the `j`-th
partial derivative `W1p.gradient (u.coord i) x j`. -/
theorem VecH1.weakJacobian_apply_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin d, VecH1.weakJacobian u x i j = W1p.gradient (u.coord i) x j := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hsum :
      VecH1.weakJacobian u =
        ∑ i : Fin d, (singleRowCLM i).compLpL 2 μ (W1p.gradient (u.coord i)) := by
    rw [VecH1.weakJacobian_def, VecH1.weakJacobianL, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, VecH1.coordL_apply, W1p.gradientL_apply]
    rfl
  have hterm_all :
      ∀ᵐ x ∂μ, ∀ i : Fin d,
        ((singleRowCLM i).compLpL 2 μ (W1p.gradient (u.coord i))) x =
          singleRowCLM i (W1p.gradient (u.coord i) x) :=
    ae_all_iff.2 fun i ↦ (singleRowCLM i).coeFn_compLpL (W1p.gradient (u.coord i))
  have hfn := Lp.coeFn_fun_finsetSum (μ := μ) (Finset.univ : Finset (Fin d))
    (fun i ↦ (singleRowCLM i).compLpL 2 μ (W1p.gradient (u.coord i)))
  filter_upwards [hfn, hterm_all] with x hx htx i j
  rw [hsum, hx, Matrix.sum_apply]
  simp only [htx, singleRowCLM_apply]
  simp

/-- The squared Frobenius `L²(Ω)` norm of `VecH1.weakJacobian u` is the sum of the squared
`L²(Ω; ℝ^d)` norms of the component weak gradients. -/
theorem VecH1.norm_weakJacobian_sq (u : VecH1 Ω) :
    ‖VecH1.weakJacobian u‖ ^ 2 = ∑ i : Fin d, ‖W1p.gradient (u.coord i)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (VecH1.weakJacobian u)]
  have hint : ∀ i : Fin d,
      Integrable (fun x ↦ ‖W1p.gradient (u.coord i) x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun i ↦ (Lp.memLp (W1p.gradient (u.coord i))).norm.integrable_sq
  have hsum :
      ∑ i : Fin d, ‖W1p.gradient (u.coord i)‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ∑ i : Fin d, ‖W1p.gradient (u.coord i) x‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Lp.integral_norm_sq_eq_norm_sq (W1p.gradient (u.coord i))).symm
  rw [hsum]
  refine integral_congr_ae ?_
  filter_upwards [VecH1.weakJacobian_apply_ae u] with x hx
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx i j, Real.norm_eq_abs, sq_abs, sq]

/-- The squared `H¹(Ω)^d` norm splits as `‖u‖_{L²}^2 + ‖∇u‖_{L²}^2`. -/
theorem VecH1.norm_sq_eq_norm_value_sq_add_norm_weakJacobian_sq (u : VecH1 Ω) :
    ‖u‖ ^ 2 = ‖VecH1.value u‖ ^ 2 + ‖VecH1.weakJacobian u‖ ^ 2 := by
  rw [VecH1.norm_sq_eq_sum, VecH1.norm_value_sq, VecH1.norm_weakJacobian_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u.coord i)

/-- The continuous linear weak symmetric gradient (infinitesimal strain) operator
`ε(u) = (1 / 2) • (Du + (Du)ᵀ)` into `L²(Ω; Matrix (Fin d) (Fin d) ℝ)`. -/
def VecH1.symmGradL :
    VecH1 Ω →L[ℝ]
      Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((infinitesimalStrainCLM d).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
    VecH1.weakJacobianL

/-- The `L²(Ω; Matrix (Fin d) (Fin d) ℝ)` weak symmetric gradient of `u : VecH1 Ω`. -/
def VecH1.symmGrad (u : VecH1 Ω) :
    Lp (Matrix (Fin d) (Fin d) ℝ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  VecH1.symmGradL u

/-- Defining formula for `VecH1.symmGrad`. -/
theorem VecH1.symmGrad_def (u : VecH1 Ω) : VecH1.symmGrad u = VecH1.symmGradL u := by rfl

@[simp, grind =]
theorem VecH1.symmGradL_apply (u : VecH1 Ω) : VecH1.symmGradL u = VecH1.symmGrad u := by rfl

@[simp, grind =]
theorem VecH1.symmGrad_zero : VecH1.symmGrad (0 : VecH1 Ω) = 0 := map_zero VecH1.symmGradL

@[simp, grind =]
theorem VecH1.symmGrad_add (u v : VecH1 Ω) :
    VecH1.symmGrad (u + v) = VecH1.symmGrad u + VecH1.symmGrad v := map_add VecH1.symmGradL u v

@[simp, grind =]
theorem VecH1.symmGrad_neg (u : VecH1 Ω) : VecH1.symmGrad (-u) = -VecH1.symmGrad u :=
  map_neg VecH1.symmGradL u

@[simp, grind =]
theorem VecH1.symmGrad_sub (u v : VecH1 Ω) :
    VecH1.symmGrad (u - v) = VecH1.symmGrad u - VecH1.symmGrad v := map_sub VecH1.symmGradL u v

@[simp, grind =]
theorem VecH1.symmGrad_smul (c : ℝ) (u : VecH1 Ω) :
    VecH1.symmGrad (c • u) = c • VecH1.symmGrad u := map_smul VecH1.symmGradL c u

/-- Almost everywhere on `Ω`, `VecH1.symmGrad u` is `Matrix.infinitesimalStrain` of the weak
Jacobian `VecH1.weakJacobian u`. -/
theorem VecH1.symmGrad_apply_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      VecH1.symmGrad u x = Matrix.infinitesimalStrain (VecH1.weakJacobian u x) := by
  rw [VecH1.symmGrad_def, VecH1.symmGradL, ContinuousLinearMap.comp_apply,
    VecH1.weakJacobianL_apply]
  filter_upwards [(infinitesimalStrainCLM d).coeFn_compLpL (VecH1.weakJacobian u)] with x hx
  rw [hx, infinitesimalStrainCLM_apply]

/-- Entrywise almost-everywhere formula for `VecH1.symmGrad u`. -/
theorem VecH1.symmGrad_entry_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin d,
        VecH1.symmGrad u x i j =
          (1 / 2 : ℝ) * (W1p.gradient (u.coord i) x j + W1p.gradient (u.coord j) x i) := by
  filter_upwards [VecH1.symmGrad_apply_ae u, VecH1.weakJacobian_apply_ae u] with x hsym hjac i j
  rw [hsym, Matrix.infinitesimalStrain_apply, hjac i j, hjac j i]

/-- Almost everywhere on `Ω`, the weak symmetric gradient `VecH1.symmGrad u x` is symmetric. -/
theorem VecH1.isSymm_symmGrad_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (VecH1.symmGrad u x).IsSymm := by
  filter_upwards [VecH1.symmGrad_apply_ae u] with x hx
  rw [hx]
  exact Matrix.isSymm_infinitesimalStrain _

/-- The continuous linear weak divergence operator `VecH1 Ω →L[ℝ] L²(Ω; ℝ)` summing the diagonal
partial derivatives `∑ i, ∂ᵢ uᵢ`. -/
def VecH1.weakDivL :
    VecH1 Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d,
    ((EuclideanSpace.proj i).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
      (W1p.gradientL.comp (VecH1.coordL i))

/-- Defining formula for `VecH1.weakDivL`. -/
theorem VecH1.weakDivL_def :
    VecH1.weakDivL (Ω := Ω) =
      ∑ i : Fin d,
        ((EuclideanSpace.proj i).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
          (W1p.gradientL.comp (VecH1.coordL i)) := by rfl

/-- The `L²(Ω; ℝ)` weak divergence of `u : VecH1 Ω`. -/
def VecH1.weakDiv (u : VecH1 Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  VecH1.weakDivL u

/-- Defining formula for `VecH1.weakDiv`. -/
theorem VecH1.weakDiv_def (u : VecH1 Ω) : VecH1.weakDiv u = VecH1.weakDivL u := by rfl

@[simp, grind =]
theorem VecH1.weakDivL_apply (u : VecH1 Ω) : VecH1.weakDivL u = VecH1.weakDiv u := by rfl

@[simp, grind =]
theorem VecH1.weakDiv_zero : VecH1.weakDiv (0 : VecH1 Ω) = 0 := map_zero VecH1.weakDivL

@[simp, grind =]
theorem VecH1.weakDiv_add (u v : VecH1 Ω) :
    VecH1.weakDiv (u + v) = VecH1.weakDiv u + VecH1.weakDiv v := map_add VecH1.weakDivL u v

@[simp, grind =]
theorem VecH1.weakDiv_neg (u : VecH1 Ω) : VecH1.weakDiv (-u) = -VecH1.weakDiv u :=
  map_neg VecH1.weakDivL u

@[simp, grind =]
theorem VecH1.weakDiv_sub (u v : VecH1 Ω) :
    VecH1.weakDiv (u - v) = VecH1.weakDiv u - VecH1.weakDiv v := map_sub VecH1.weakDivL u v

@[simp, grind =]
theorem VecH1.weakDiv_smul (c : ℝ) (u : VecH1 Ω) :
    VecH1.weakDiv (c • u) = c • VecH1.weakDiv u := map_smul VecH1.weakDivL c u

/-- Almost everywhere on `Ω`, `VecH1.weakDiv u` equals the sum of diagonal weak partial
derivatives `∑ i, W1p.gradient (u.coord i) x i`. -/
theorem VecH1.weakDiv_apply_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      VecH1.weakDiv u x = ∑ i : Fin d, W1p.gradient (u.coord i) x i := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hsum :
      VecH1.weakDiv u =
        ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ (W1p.gradient (u.coord i)) := by
    rw [VecH1.weakDiv_def, VecH1.weakDivL_def, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, VecH1.coordL_apply, W1p.gradientL_apply]
    rfl
  have hterm_all :
      ∀ᵐ x ∂μ, ∀ i : Fin d,
        ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ (W1p.gradient (u.coord i))) x =
          W1p.gradient (u.coord i) x i :=
    ae_all_iff.2 fun i ↦ by
      filter_upwards
        [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL (W1p.gradient (u.coord i))] with x hx
      simpa using hx
  have hfn := Lp.coeFn_fun_finsetSum (μ := μ) (Finset.univ : Finset (Fin d))
    (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ (W1p.gradient (u.coord i)))
  filter_upwards [hfn, hterm_all] with x hx htx
  rw [hsum, hx]
  exact Finset.sum_congr rfl fun i _ ↦ htx i

/-- Almost everywhere on `Ω`, the trace of `VecH1.weakJacobian u` equals `VecH1.weakDiv u`. -/
theorem VecH1.trace_weakJacobian_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (VecH1.weakJacobian u x).trace = VecH1.weakDiv u x := by
  filter_upwards [VecH1.weakJacobian_apply_ae u, VecH1.weakDiv_apply_ae u] with x hjac hdiv
  rw [hdiv, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact hjac i i

/-- Almost everywhere on `Ω`, the trace of `VecH1.symmGrad u` equals `VecH1.weakDiv u`. -/
theorem VecH1.trace_symmGrad_ae (u : VecH1 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (VecH1.symmGrad u x).trace = VecH1.weakDiv u x := by
  filter_upwards [VecH1.symmGrad_apply_ae u, VecH1.trace_weakJacobian_ae u] with x hsym htr
  rw [hsym, Matrix.trace_infinitesimalStrain, htr]

/-! ### Weak Fréchet derivative and distributional divergence identities -/

/-- Entrywise evaluation of `Matrix.toEuclideanLin A v` on `EuclideanSpace ℝ (Fin d)`. -/
private theorem toEuclideanLin_apply_coord (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (A.toEuclideanLin v) i = ∑ j : Fin d, A i j * v j := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The `L²` value `VecH1.value u` has weak Fréchet derivative on `Ω` given by the linear map
represented by `VecH1.weakJacobian u`. -/
theorem VecH1.hasWeakFDerivOn_value (u : VecH1 Ω) :
    HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω (VecH1.value u)
      (fun x ↦ (VecH1.weakJacobian u x).toEuclideanLin.toContinuousLinearMap) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [hasWeakFDerivOn_iff_coordinates b]
  intro i
  have hval :
      (fun x ↦ b.coord i (VecH1.value u x)) =ᵐ[volume.restrict (Ω : Set _)]
        W1p.value (u.coord i) := by
    filter_upwards [VecH1.value_apply_ae u] with x hx
    simpa [b] using hx i
  have hder :
      (fun x ↦
          (b.coord i).toContinuousLinearMap.comp
            (VecH1.weakJacobian u x).toEuclideanLin.toContinuousLinearMap)
        =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ innerSL ℝ (W1p.gradient (u.coord i) x) := by
    filter_upwards [VecH1.weakJacobian_apply_ae u] with x hx
    ext v
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      b, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rw [toEuclideanLin_apply_coord]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx i j, mul_comm]
  exact ((W1p.hasWeakFDerivOn (u.coord i)).congr_ae hval.symm).congr_ae_deriv hder.symm

/-- **Distributional divergence identity on `H¹(Ω)^d`**: for every scalar test function
`φ ∈ 𝓓(Ω, ℝ)` and every `u ∈ H¹(Ω)^d`,
`∫ ⟪∇φ, u⟫ = -∫ φ * div u`. -/
theorem VecH1.integral_inner_gradient_eq_neg_integral_mul_weakDiv (u : VecH1 Ω)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x, VecH1.value u x⟫_ℝ =
      -∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * VecH1.weakDiv u x := by
  rw [(VecH1.hasWeakFDerivOn_value u).integral_inner_gradient_eq_neg_integral_smul_trace φ]
  congr 1
  have hsupp₁ :
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            ((VecH1.weakJacobian u x).toEuclideanLin.toContinuousLinearMap :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              ((VecH1.weakJacobian u x).toEuclideanLin.toContinuousLinearMap :
                EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (setIntegral_smul_eq_integral_smul (μ := volume) (w := fun x ↦
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((VecH1.weakJacobian u x).toEuclideanLin.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) φ).symm
  have hsupp₂ :
      ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * VecH1.weakDiv u x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * VecH1.weakDiv u x := by
    simpa only [smul_eq_mul] using
      (setIntegral_smul_eq_integral_smul (μ := volume) (w := (VecH1.weakDiv u : _ → ℝ)) φ).symm
  rw [hsupp₁, hsupp₂]
  refine integral_congr_ae ?_
  filter_upwards [VecH1.trace_weakJacobian_ae u] with x hx
  have htr :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((VecH1.weakJacobian u x).toEuclideanLin.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (VecH1.weakJacobian u x).trace := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (VecH1.weakJacobian u x).toEuclideanLin = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.trace_toLin_eq (VecH1.weakJacobian u x)
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [smul_eq_mul, htr, hx]

/-! ### Zero-boundary subspace `H¹₀(Ω)^d` and constructors -/

/-- The closed zero-boundary subspace `H¹₀(Ω)^d ⊆ H¹(Ω)^d` consisting of vector Sobolev functions
whose every scalar coordinate belongs to `W^{1,2}_0(Ω)`. -/
def vecH1ZeroSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) : ClosedSubmodule ℝ (VecH1 Ω) :=
  ⨅ i : Fin d,
    (w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2).comap (VecH1.coordL i)

/-- Defining formula for `vecH1ZeroSubmodule`. -/
theorem vecH1ZeroSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    vecH1ZeroSubmodule Ω =
      ⨅ i : Fin d,
        (w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2).comap
          (VecH1.coordL i) := by rfl

/-- Membership in `vecH1ZeroSubmodule Ω` is equivalent to membership of every coordinate in
`w1p0Submodule volume Ω 2`. -/
@[simp, grind =]
theorem mem_vecH1ZeroSubmodule_iff {u : VecH1 Ω} :
    u ∈ vecH1ZeroSubmodule Ω ↔
      ∀ i : Fin d, u.coord i ∈ w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 := by
  rw [vecH1ZeroSubmodule_def, ClosedSubmodule.mem_iInf]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- The vector-valued zero-boundary Hilbert Sobolev space `H¹₀(Ω)^d`. -/
abbrev VecH10 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  (vecH1ZeroSubmodule Ω).toSubmodule

/-- `H¹₀(Ω)^d` is complete as a closed subspace of `H¹(Ω)^d`. -/
instance instCompleteSpaceVecH10 : CompleteSpace (VecH10 Ω) :=
  (vecH1ZeroSubmodule Ω).isClosed.completeSpace_coe

/-- Embed a scalar test function `φ ∈ 𝓓(Ω, ℝ)` into the `i`-th coordinate of `H¹(Ω)^d`, with
all other coordinates equal to `0`. -/
def VecH1.ofTestFunction (i : Fin d) (φ : 𝓓(Ω, ℝ)) : VecH1 Ω :=
  VecH1.mk fun j ↦
    if j = i then W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 φ
    else 0

/-- Defining formula for `VecH1.ofTestFunction`. -/
theorem VecH1.ofTestFunction_def (i : Fin d) (φ : 𝓓(Ω, ℝ)) :
    VecH1.ofTestFunction i φ =
      VecH1.mk fun j ↦
        if j = i then W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 φ
        else 0 := by rfl

@[simp, grind =]
theorem VecH1.coord_ofTestFunction (i j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    (VecH1.ofTestFunction i φ).coord j =
      if j = i then W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 φ
      else 0 := by rfl

/-- Every coordinate-embedded test function belongs to the zero-boundary subspace `H¹₀(Ω)^d`. -/
theorem VecH1.ofTestFunction_mem_vecH1ZeroSubmodule (i : Fin d) (φ : 𝓓(Ω, ℝ)) :
    VecH1.ofTestFunction i φ ∈ vecH1ZeroSubmodule Ω := by
  rw [mem_vecH1ZeroSubmodule_iff]
  intro j
  rw [VecH1.coord_ofTestFunction]
  split_ifs
  · exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  · exact zero_mem _

/-- **Smooth `C¹` vector fields on compactly contained subdomains belong to `H¹(Ω)^d`.**
If `f : ℝ^d → ℝ^d` is `C¹` on an open set `U` and `Ω ⊆ K ⊆ U` with `K` compact, then there exists
`u ∈ H¹(Ω)^d` whose value, weak Jacobian, weak symmetric gradient, and weak divergence agree
almost everywhere on `Ω` with `f`, `Matrix.deformationMatrix f`,
`Matrix.infinitesimalStrain (Matrix.deformationMatrix f)`, and
`(Matrix.deformationMatrix f).trace`, respectively. -/
theorem VecH1.exists_of_contDiffOn_of_isCompact
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U K : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hK : IsCompact K)
    (hΩK : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hKU : K ⊆ U) :
    ∃ u : VecH1 Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), VecH1.value u x = f x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        VecH1.weakJacobian u x = Matrix.deformationMatrix f x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        VecH1.symmGrad u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix f x)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        VecH1.weakDiv u x = (Matrix.deformationMatrix f x).trace) := by
  have hcomp : ∀ i : Fin d,
      ∃ v : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2,
        W1p.value v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ f x i) ∧
        W1p.gradient v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          ∇ (fun x ↦ f x i) := by
    intro i
    have hfi : ContDiffOn ℝ 1 (fun x ↦ f x i) U := by
      change ContDiffOn ℝ 1 ((EuclideanSpace.proj i) ∘ f) U
      exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn hf
    exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact hU hfi hK hΩK hKU
  choose v hv hg using hcomp
  let u : VecH1 Ω := VecH1.mk v
  have hv_all :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ i : Fin d, W1p.value (v i) x = f x i :=
    ae_all_iff.2 hv
  have hg_all :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∀ i : Fin d, W1p.gradient (v i) x = ∇ (fun y ↦ f y i) x :=
    ae_all_iff.2 hg
  have hval :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), VecH1.value u x = f x := by
    filter_upwards [VecH1.value_apply_ae u, hv_all] with x hx hvx
    ext i
    rw [hx i, VecH1.coord_mk, hvx i]
  have hjac :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        VecH1.weakJacobian u x = Matrix.deformationMatrix f x := by
    filter_upwards [VecH1.weakJacobian_apply_ae u, hg_all,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hxj hgx hxΩ
    have hxU : x ∈ U := hKU (hΩK hxΩ)
    have hdiff : DifferentiableAt ℝ f x :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    ext i j
    rw [hxj i j, VecH1.coord_mk, hgx i]
    have hgrad_inner :
        (∇ (fun y ↦ f y i) x) j =
          ⟪∇ (fun y ↦ f y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hgrad_inner, real_inner_comm]
    have hdiff_i : DifferentiableAt ℝ (fun y ↦ f y i) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt).differentiableAt
    have hhasGrad :
        HasGradientAt (fun y ↦ f y i) (∇ (fun y ↦ f y i) x) x :=
      hdiff_i.hasGradientAt
    have hfderiv_i :
        fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single j (1 : ℝ)) =
          (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) i := by
      have hfd :
          fderiv ℝ (fun y ↦ f y i) x =
            (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ f x) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      simpa using DFunLike.congr_fun hfd (EuclideanSpace.single j (1 : ℝ))
    have hlin :
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (fun y ↦ f y i) x⟫_ℝ =
          fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single j (1 : ℝ)) := by
      rw [real_inner_comm]
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp hhasGrad).fderiv
      have hfd' := DFunLike.congr_fun hfd (EuclideanSpace.single j (1 : ℝ))
      simpa only [InnerProductSpace.toDual_apply_apply] using hfd'.symm
    rw [hlin, hfderiv_i, ← Matrix.deformationMatrix_mulVec, toEuclideanLin_apply_coord]
    simp [PiLp.single_apply]
  have hsym :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        VecH1.symmGrad u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix f x) := by
    filter_upwards [VecH1.symmGrad_apply_ae u, hjac] with x hxs hxj
    rw [hxs, hxj]
  have hdiv :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        VecH1.weakDiv u x = (Matrix.deformationMatrix f x).trace := by
    filter_upwards [VecH1.trace_weakJacobian_ae u, hjac] with x hxt hxj
    rw [← hxt, hxj]
  exact ⟨u, hval, hjac, hsym, hdiv⟩

end VectorSobolev
