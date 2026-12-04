module

public import PaperLib.Analysis.Calculus.JacobianHessian.Matrices
public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelStructure
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Jacobian Matrix Calculus, Gradient Chain Rule, and Parameter Packing

This module extends `CalculusMatrix.euclideanJacobianMat` from
`PaperLib.Analysis.Calculus.JacobianHessian.Matrices` with coordinate embeddings into
`EuclideanSpace ℝ (Fin n)`, linearity and explicit-derivative characterizations of the Euclidean
Jacobian matrix, Euclidean gradient-Jacobian transpose identities and chain rules, and
column-major weight-bias parameter packing built on `Matrix.vecFin` and `Matrix.unvecFin`.

All results are proved under standard Lean axioms.

## Main declarations

- `CalculusMatrix.euclidOfFun`, `CalculusMatrix.scalarEmbed`, `CalculusMatrix.scalarEmbedCLM`:
  coordinate lifts and `1`-dimensional scalar embedding on `EuclideanSpace ℝ (Fin n)`.
- `CalculusMatrix.hasFDerivAt_euclideanJacobianMat_eq`,
  `CalculusMatrix.euclideanJacobianMat_const`, `CalculusMatrix.euclideanJacobianMat_add`,
  `CalculusMatrix.euclideanJacobianMat_smul`: explicit-derivative and linearity rules for
  `CalculusMatrix.euclideanJacobianMat`.
- `CalculusMatrix.gradient_apply_eq_fderiv`,
  `CalculusMatrix.euclideanJacobianMat_row_eq_gradient`,
  `CalculusMatrix.euclideanJacobianMat_scalarEmbed_comp_apply`,
  `CalculusMatrix.gradient_eq_euclideanJacobianMat_transpose`,
  `CalculusMatrix.gradient_comp_eq_euclideanJacobianMat_transpose_mulVec`,
  `CalculusMatrix.gradient_loss_act_preAct_eq`: Euclidean gradient identities and transpose
  Jacobian chain rules.
- `CalculusMatrix.packWeightBias`, `CalculusMatrix.unpackWeight`, `CalculusMatrix.unpackBias`:
  bijective column-major packing of weight-bias pairs `(W, b)` into Euclidean parameter space.
- `CalculusMatrix.exists_euclideanJacobianMat_chain_witness`: unconditional non-degenerate
  witness for the Euclidean Jacobian matrix and gradient-transpose chain rule.
-/

public section

namespace CalculusMatrix

open scoped Gradient Matrix

/-! ### Coordinate Embeddings into `EuclideanSpace ℝ (Fin n)` -/

section Embeddings

/-- Lift a coordinate vector `v : Fin n → ℝ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def euclidOfFun {n : ℕ} (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 v

lemma euclidOfFun_def {n : ℕ} (v : Fin n → ℝ) :
    euclidOfFun v = WithLp.toLp 2 v := rfl

@[simp]
lemma euclidOfFun_ofLp {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (euclidOfFun v).ofLp i = v i := rfl

@[simp]
lemma euclidOfFun_injective {n : ℕ} {u v : Fin n → ℝ} :
    euclidOfFun u = euclidOfFun v ↔ u = v := by
  constructor
  · intro h
    ext i
    exact congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) h
  · rintro rfl
    rfl

/-- Embed a scalar `r : ℝ` into the `1`-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def scalarEmbed (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  euclidOfFun fun _ : Fin 1 ↦ r

lemma scalarEmbed_def (r : ℝ) :
    scalarEmbed r = euclidOfFun fun _ : Fin 1 ↦ r := rfl

@[simp]
lemma scalarEmbed_ofLp (r : ℝ) (i : Fin 1) :
    (scalarEmbed r).ofLp i = r := rfl

/-- `scalarEmbed` bundled as a continuous linear map `ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarEmbedCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

@[simp]
lemma scalarEmbedCLM_apply (r : ℝ) : scalarEmbedCLM r = scalarEmbed r := by
  unfold scalarEmbedCLM
  rfl

/-- `scalarEmbed` has Fréchet derivative `scalarEmbedCLM` everywhere. -/
lemma hasFDerivAt_scalarEmbed (r : ℝ) :
    HasFDerivAt scalarEmbed scalarEmbedCLM r := by
  have h : (⇑scalarEmbedCLM : ℝ → EuclideanSpace ℝ (Fin 1)) = scalarEmbed :=
    funext scalarEmbedCLM_apply
  exact h ▸ scalarEmbedCLM.hasFDerivAt

/-- `scalarEmbed` is everywhere differentiable on `ℝ`. -/
lemma differentiable_scalarEmbed : Differentiable ℝ scalarEmbed :=
  fun r ↦ (hasFDerivAt_scalarEmbed r).differentiableAt

end Embeddings

/-! ### Linearity and Explicit-Derivative Rules for `euclideanJacobianMat` -/

section JacobianAlgebra

/-- Characterizing `euclideanJacobianMat f x` via an explicit `HasFDerivAt` witness `df`. -/
theorem hasFDerivAt_euclideanJacobianMat_eq {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {df : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι} (hf : HasFDerivAt f df x) :
    euclideanJacobianMat f x = Matrix.of fun i j ↦ df (EuclideanSpace.single j 1) i := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  ext i j
  rw [euclideanJacobianMat_apply, hf.fderiv, Matrix.of_apply]

/-- The Euclidean Jacobian matrix of a constant map is zero. -/
@[simp]
theorem euclideanJacobianMat_const {ι κ : Type*} [DecidableEq ι]
    (c : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianMat (fun _ : EuclideanSpace ℝ ι ↦ c) x = 0 := by
  ext i j
  simp [euclideanJacobianMat_apply]

/-- Additivity of `euclideanJacobianMat` for differentiable maps between Euclidean spaces. -/
theorem euclideanJacobianMat_add {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    euclideanJacobianMat (fun u ↦ f u + g u) x =
      euclideanJacobianMat f x + euclideanJacobianMat g x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  ext i j
  rw [euclideanJacobianMat_apply, Matrix.add_apply, euclideanJacobianMat_apply,
    euclideanJacobianMat_apply]
  change (fderiv ℝ (f + g) x (EuclideanSpace.single j 1)).ofLp i = _
  rw [fderiv_add hf hg]
  rfl

/-- Scalar-multiplication linearity of `euclideanJacobianMat`. -/
theorem euclideanJacobianMat_smul {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    (c : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianMat (fun u ↦ c • f u) x = c • euclideanJacobianMat f x := by
  rw [euclideanJacobianMat_eq_jacobianMat, euclideanJacobianMat_eq_jacobianMat]
  exact jacobianMat_smul c (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) x.ofLp

end JacobianAlgebra

/-! ### Euclidean Gradient and Jacobian-Transpose Chain Rule -/

section GradientChainRule

/-- Coordinate `j` of the Euclidean gradient `gradient f x` equals the directional Fréchet
derivative `fderiv ℝ f x (EuclideanSpace.single j 1)`. -/
theorem gradient_apply_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (j : ι) :
    (gradient f x).ofLp j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  have hinner :
      inner ℝ (gradient f x) (EuclideanSpace.single j (1 : ℝ)) = (gradient f x).ofLp j := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← hinner, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

/-- Row `i` of `euclideanJacobianMat f x` equals the Euclidean gradient of the `i`-th coordinate
function `u ↦ (f u).ofLp i`. -/
theorem euclideanJacobianMat_row_eq_gradient {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) (i : κ) (j : ι) :
    euclideanJacobianMat f x i j = (gradient (fun u ↦ (f u).ofLp i) x).ofLp j := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [euclideanJacobianMat_apply, gradient_apply_eq_fderiv]
  have hcoord : (fun u ↦ (f u).ofLp i) = EuclideanSpace.proj (𝕜 := ℝ) i ∘ f := rfl
  rw [hcoord, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hf,
    ContinuousLinearMap.comp_apply, (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv]
  rfl

/-- For a scalar function `f : EuclideanSpace ℝ (Fin n) → ℝ` differentiable at `x`, entry `(0, j)`
of the `1 × n` Jacobian matrix `euclideanJacobianMat (scalarEmbed ∘ f) x` equals the `j`-th
coordinate of `gradient f x`. -/
theorem euclideanJacobianMat_scalarEmbed_comp_apply {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    euclideanJacobianMat (scalarEmbed ∘ f) x 0 j = (gradient f x).ofLp j := by
  rw [euclideanJacobianMat_apply, fderiv_comp x (differentiable_scalarEmbed (f x)) hf,
    ContinuousLinearMap.comp_apply, (hasFDerivAt_scalarEmbed (f x)).fderiv,
    scalarEmbedCLM_apply, scalarEmbed_ofLp, gradient_apply_eq_fderiv]

/-- Column-vector transpose identity: the Euclidean gradient of a differentiable scalar function
`f : EuclideanSpace ℝ (Fin n) → ℝ` equals the transpose of its `1 × n` Jacobian matrix applied to
the constant-one vector on `Fin 1`. -/
theorem gradient_eq_euclideanJacobianMat_transpose {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    (gradient f x).ofLp =
      (euclideanJacobianMat (scalarEmbed ∘ f) x)ᵀ.mulVec (fun _ : Fin 1 ↦ 1) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.transpose_apply, mul_one]
  exact (euclideanJacobianMat_scalarEmbed_comp_apply hf j).symm

/-- Gradient-Jacobian transpose chain rule: for `z : EuclideanSpace ℝ (Fin p) →
EuclideanSpace ℝ (Fin m)` differentiable at `θ` and `loss : EuclideanSpace ℝ (Fin m) → ℝ`
differentiable at `z θ`, the gradient of `loss ∘ z` at `θ` equals
`(euclideanJacobianMat z θ)ᵀ *ᵥ (gradient loss (z θ)).ofLp`. -/
theorem gradient_comp_eq_euclideanJacobianMat_transpose_mulVec {p m : ℕ}
    {loss : EuclideanSpace ℝ (Fin m) → ℝ}
    {z : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin p)}
    (hloss : DifferentiableAt ℝ loss (z θ)) (hz : DifferentiableAt ℝ z θ) :
    (gradient (fun t ↦ loss (z t)) θ).ofLp =
      (euclideanJacobianMat z θ)ᵀ.mulVec (gradient loss (z θ)).ofLp := by
  have hcomp :
      (scalarEmbed ∘ fun t ↦ loss (z t)) = (scalarEmbed ∘ loss) ∘ z := rfl
  have hsl : DifferentiableAt ℝ (scalarEmbed ∘ loss) (z θ) :=
    (differentiable_scalarEmbed (loss (z θ))).comp (z θ) hloss
  calc
    (gradient (fun t ↦ loss (z t)) θ).ofLp
      = (euclideanJacobianMat (scalarEmbed ∘ fun t ↦ loss (z t)) θ)ᵀ.mulVec
          (fun _ : Fin 1 ↦ 1) :=
        gradient_eq_euclideanJacobianMat_transpose (hloss.comp θ hz)
    _ = (euclideanJacobianMat ((scalarEmbed ∘ loss) ∘ z) θ)ᵀ.mulVec (fun _ : Fin 1 ↦ 1) := by
        rw [hcomp]
    _ = (euclideanJacobianMat (scalarEmbed ∘ loss) (z θ) *
          euclideanJacobianMat z θ)ᵀ.mulVec (fun _ : Fin 1 ↦ 1) := by
        rw [euclideanJacobianMat_comp hsl hz]
    _ = ((euclideanJacobianMat z θ)ᵀ *
          (euclideanJacobianMat (scalarEmbed ∘ loss) (z θ))ᵀ).mulVec (fun _ : Fin 1 ↦ 1) := by
        rw [Matrix.transpose_mul]
    _ = (euclideanJacobianMat z θ)ᵀ.mulVec
          ((euclideanJacobianMat (scalarEmbed ∘ loss) (z θ))ᵀ.mulVec (fun _ : Fin 1 ↦ 1)) := by
        rw [Matrix.mulVec_mulVec]
    _ = (euclideanJacobianMat z θ)ᵀ.mulVec (gradient loss (z θ)).ofLp := by
        rw [← gradient_eq_euclideanJacobianMat_transpose hloss]

/-- Three-factor gradient-Jacobian transpose chain rule for a parametrized composition
`t ↦ ℓ y (fL (zL t))`. -/
theorem gradient_loss_act_preAct_eq {m k dL p : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)}
    {fL : EuclideanSpace ℝ (Fin dL) → EuclideanSpace ℝ (Fin k)}
    {zL : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin dL)}
    {θ : EuclideanSpace ℝ (Fin p)}
    (hℓ : DifferentiableAt ℝ (ℓ y) (fL (zL θ)))
    (hfL : DifferentiableAt ℝ fL (zL θ))
    (hzL : DifferentiableAt ℝ zL θ) :
    (gradient (fun t ↦ ℓ y (fL (zL t))) θ).ofLp =
      (euclideanJacobianMat zL θ)ᵀ.mulVec (gradient (fun u ↦ ℓ y (fL u)) (zL θ)).ofLp :=
  gradient_comp_eq_euclideanJacobianMat_transpose_mulVec (hℓ.comp (zL θ) hfL) hzL

end GradientChainRule

/-! ### Weight-Bias Column-Major Parameter Packing -/

section Vectorization

/-- Pack a weight matrix `W : Matrix (Fin dIn) (Fin dOut) ℝ` and bias vector `b : Fin dOut → ℝ`
into a single Euclidean parameter vector `EuclideanSpace ℝ (Fin (dOut * dIn + dOut))` using
column-major matrix vectorization `Matrix.vecFin`. -/
@[expose] def packWeightBias {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    EuclideanSpace ℝ (Fin (dOut * dIn + dOut)) :=
  euclidOfFun (Fin.append (Matrix.vecFin W) b)

lemma packWeightBias_def {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    packWeightBias W b = euclidOfFun (Fin.append (Matrix.vecFin W) b) := rfl

/-- Extract the weight matrix `W : Matrix (Fin dIn) (Fin dOut) ℝ` from a packed parameter vector
`θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))` via `Matrix.unvecFin`. -/
def unpackWeight (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    Matrix (Fin dIn) (Fin dOut) ℝ :=
  Matrix.unvecFin dIn dOut fun k : Fin (dOut * dIn) ↦ θ.ofLp (Fin.castAdd dOut k)

lemma unpackWeight_def (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    unpackWeight dIn dOut θ =
      Matrix.unvecFin dIn dOut fun k : Fin (dOut * dIn) ↦ θ.ofLp (Fin.castAdd dOut k) := by
  unfold unpackWeight
  rfl

/-- Extract the bias vector `b : Fin dOut → ℝ` from a packed parameter vector
`θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))`. -/
def unpackBias (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    Fin dOut → ℝ :=
  fun i : Fin dOut ↦ θ.ofLp (Fin.natAdd (dOut * dIn) i)

lemma unpackBias_def (dIn dOut : ℕ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    unpackBias dIn dOut θ = fun i : Fin dOut ↦ θ.ofLp (Fin.natAdd (dOut * dIn) i) := by
  unfold unpackBias
  rfl

@[simp]
lemma unpackWeight_packWeightBias {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    unpackWeight dIn dOut (packWeightBias W b) = W := by
  ext i j
  rw [unpackWeight_def, Matrix.unvecFin_apply, packWeightBias_def, euclidOfFun_ofLp,
    Fin.append_left, Matrix.vecFin_finProdFinEquiv]

@[simp]
lemma unpackBias_packWeightBias {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ) :
    unpackBias dIn dOut (packWeightBias W b) = b := by
  ext i
  rw [unpackBias_def, packWeightBias_def]
  dsimp only
  rw [euclidOfFun_ofLp, Fin.append_right]

@[simp]
lemma packWeightBias_unpack {dIn dOut : ℕ}
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    packWeightBias (unpackWeight dIn dOut θ) (unpackBias dIn dOut θ) = θ := by
  ext k
  refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
  · simp [packWeightBias_def, unpackWeight_def, Fin.append_left]
  · simp [packWeightBias_def, unpackBias_def, Fin.append_right]

end Vectorization

/-! ### Non-Degenerate Witness -/

section Witness

/-- Unconditional non-degenerate witness for `euclideanJacobianMat` and the gradient-transpose
chain rule `gradient_comp_eq_euclideanJacobianMat_transpose_mulVec` on `ℝ² → ℝ² → ℝ`. -/
theorem exists_euclideanJacobianMat_chain_witness :
    ∃ (loss : EuclideanSpace ℝ (Fin 2) → ℝ)
      (z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ : EuclideanSpace ℝ (Fin 2)),
      DifferentiableAt ℝ loss (z θ) ∧
      DifferentiableAt ℝ z θ ∧
      euclideanJacobianMat z θ ≠ 0 ∧
      (gradient loss (z θ)).ofLp ≠ 0 ∧
      (gradient (fun t ↦ loss (z t)) θ).ofLp ≠ 0 ∧
      (gradient (fun t ↦ loss (z t)) θ).ofLp =
        (euclideanJacobianMat z θ)ᵀ.mulVec (gradient loss (z θ)).ofLp := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ↦ (2 : ℝ) • t
  let θ : EuclideanSpace ℝ (Fin 2) := euclidOfFun ![1, 2]
  have hloss : DifferentiableAt ℝ (⇑L) (z θ) := L.differentiableAt
  have hz : DifferentiableAt ℝ z θ := (differentiableAt_id (𝕜 := ℝ)).const_smul (2 : ℝ)
  have hJ : euclideanJacobianMat z θ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hsmul :=
      euclideanJacobianMat_smul (2 : ℝ) (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) θ
    simpa [z] using hsmul
  have hJ_ne : euclideanJacobianMat z θ ≠ 0 := by
    intro h0
    have h00 : euclideanJacobianMat z θ 0 0 = 0 := by rw [h0]; rfl
    rw [hJ] at h00
    norm_num at h00
  have hgrad_loss_0 : (gradient (⇑L) (z θ)).ofLp 0 = 1 := by
    rw [gradient_apply_eq_fderiv, L.hasFDerivAt.fderiv]
    simp [L, EuclideanSpace.single]
  have hgrad_loss_ne : (gradient (⇑L) (z θ)).ofLp ≠ 0 := by
    intro h0
    have := congrFun h0 0
    rw [hgrad_loss_0] at this
    norm_num at this
  have hcomp_eq : (fun t ↦ L (z t)) = ⇑((2 : ℝ) • L) := by
    ext t
    simp [z]
  have hgrad_comp_0 : (gradient (fun t ↦ L (z t)) θ).ofLp 0 = 2 := by
    rw [hcomp_eq, gradient_apply_eq_fderiv, ((2 : ℝ) • L).hasFDerivAt.fderiv]
    simp [L, EuclideanSpace.single]
  have hgrad_comp_ne : (gradient (fun t ↦ L (z t)) θ).ofLp ≠ 0 := by
    intro h0
    have := congrFun h0 0
    rw [hgrad_comp_0] at this
    norm_num at this
  exact ⟨⇑L, z, θ, hloss, hz, hJ_ne, hgrad_loss_ne, hgrad_comp_ne,
    gradient_comp_eq_euclideanJacobianMat_transpose_mulVec hloss hz⟩

end Witness

end CalculusMatrix

end
