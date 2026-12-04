module

public import PaperLib.Analysis.PDE.MaxwellLorentzSoliton
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linearized 2D Maxwell--Lorentz System and Spectral Dispersion Matrix

Linearized operators, tangent space along the solitary manifold, canonical symplectic Gram
matrix, transversal subspace, weak linearized evolution equation, and Laplace-parameterized
spectral dispersion matrix for the 2D Maxwell--Lorentz system with a rotating extended particle.
-/

public section

noncomputable section

namespace MaxwellLorentz

open MeasureTheory Filter SchwartzMap
open scoped Topology InnerProductSpace BigOperators

/-! ### Fourier gradient of charge density and matrix-vector helpers -/

section Helpers

/-- Fourier-space gradient `∇ρ̂(k) ∈ ℝ²` of `d.fourierReal`. -/
def gradFourierReal (d : ChargeDensity) (k : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ fderiv ℝ d.fourierReal k (EuclideanSpace.single j (1 : ℝ)))
theorem gradFourierReal_def (d : ChargeDensity) (k : Vec2) : gradFourierReal d k =
    WithLp.toLp 2 (fun j : Fin 2 ↦ fderiv ℝ d.fourierReal k (EuclideanSpace.single j (1 : ℝ))) :=
  by rfl
@[simp] theorem gradFourierReal_apply (d : ChargeDensity) (k : Vec2) (j : Fin 2) :
    gradFourierReal d k j = fderiv ℝ d.fourierReal k (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Because `d.fourierReal` is even, `gradFourierReal d` is odd. -/
theorem gradFourierReal_neg (d : ChargeDensity) (k : Vec2) :
    gradFourierReal d (-k) = -gradFourierReal d k := by
  have hre : d.fourierReal = fun x ↦ Complex.reCLM (d.fourier x) :=
    funext (ChargeDensity.fourierReal_def d)
  have hdiff : Differentiable ℝ d.fourierReal :=
    hre ▸ Complex.reCLM.differentiable.comp (d.fourier.smooth 1 |>.differentiable one_ne_zero)
  have heven : (fun x : Vec2 ↦ d.fourierReal (-x)) = d.fourierReal := by
    ext x; simp [ChargeDensity.fourierReal_def, d.fourier_even x]
  have hchain : HasFDerivAt (fun x : Vec2 ↦ d.fourierReal (-x))
      ((fderiv ℝ d.fourierReal (-k)).comp (-ContinuousLinearMap.id ℝ Vec2)) k :=
    (hdiff (-k)).hasFDerivAt.comp k (hasFDerivAt_id k).neg
  rw [heven] at hchain
  have hfderiv : fderiv ℝ d.fourierReal k = -(fderiv ℝ d.fourierReal (-k)) := by
    rw [hchain.fderiv]; ext v; simp
  ext j; simp only [gradFourierReal_apply, PiLp.neg_apply, hfderiv, neg_apply, neg_neg]
@[simp] theorem gradFourierReal_zero (d : ChargeDensity) : gradFourierReal d 0 = 0 := by
  have h := gradFourierReal_neg d 0; rw [neg_zero] at h
  ext j
  have hj : gradFourierReal d 0 j = -gradFourierReal d 0 j := congrArg (fun v : Vec2 ↦ v j) h
  simp only [PiLp.zero_apply]; linarith

/-- Action of a `2 × 2` real matrix on `Vec2`. -/
def matMulVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (M.mulVec x.ofLp)
theorem matMulVec2_def (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Vec2) :
    matMulVec2 M x = WithLp.toLp 2 (M.mulVec x.ofLp) := by rfl
@[simp] theorem matMulVec2_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Vec2) (j : Fin 2) :
    matMulVec2 M x j = ∑ l : Fin 2, M j l * x l := by rfl
@[simp] theorem matMulVec2_zero (x : Vec2) : matMulVec2 0 x = 0 := by ext j; simp
@[simp] theorem matMulVec2_vec_zero (M : Matrix (Fin 2) (Fin 2) ℝ) : matMulVec2 M 0 = 0 := by
  ext j; simp
theorem matMulVec2_add (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : Vec2) :
    matMulVec2 M (x + y) = matMulVec2 M x + matMulVec2 M y := by
  ext j; simp [mul_add, Finset.sum_add_distrib]
theorem matMulVec2_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (x : Vec2) :
    matMulVec2 M (c • x) = c • matMulVec2 M x := by
  ext j; simp [Fin.sum_univ_two]; ring
@[simp] theorem matMulVec2_rotJMat (x : Vec2) : matMulVec2 rotJMat x = rotJ x := by
  ext j; fin_cases j <;> simp [rotJMat_def, Fin.sum_univ_two]
/-- Complex matrix representation `!![0, 1; -1, 0]` of `J`. -/
def rotJMatC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
theorem rotJMatC_def : rotJMatC = !![0, 1; -1, 0] := by rfl

end Helpers

/-! ### Static linearized coupling matrices and operators -/

section StaticOperators

/-- Static coupling matrix `P(v)`. -/
def staticMatP (P : SystemParams) (v : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j l ↦
    ∫ k : Vec2, k l * gradFourierReal P.charge k j * P.charge.fourierReal k /
      solitonSymbolDenom v k
theorem staticMatP_def (P : SystemParams) (v : Vec2) : staticMatP P v = Matrix.of fun j l ↦
    ∫ k : Vec2, k l * gradFourierReal P.charge k j * P.charge.fourierReal k /
      solitonSymbolDenom v k := by rfl
/-- Static coupling matrix `F(v)`. -/
def staticMatF (P : SystemParams) (v : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j l ↦
    ∫ k : Vec2, k j * k l * ‖gradFourierReal P.charge k‖ ^ 2 / solitonSymbolDenom v k
theorem staticMatF_def (P : SystemParams) (v : Vec2) : staticMatF P v = Matrix.of fun j l ↦
    ∫ k : Vec2, k j * k l * ‖gradFourierReal P.charge k‖ ^ 2 / solitonSymbolDenom v k := by rfl
/-- Static coupling matrix `Q(v)`. -/
def staticMatQ (P : SystemParams) (v : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j l ↦ ∫ k : Vec2,
    (‖v‖ ^ 2 * ‖k‖ ^ 2 - (inner ℝ v k) ^ 2) * k l * k j * (P.charge.fourierReal k) ^ 2 /
      (‖k‖ ^ 2 * solitonSymbolDenom v k)
theorem staticMatQ_def (P : SystemParams) (v : Vec2) : staticMatQ P v = Matrix.of fun j l ↦
    ∫ k : Vec2, (‖v‖ ^ 2 * ‖k‖ ^ 2 - (inner ℝ v k) ^ 2) * k l * k j *
      (P.charge.fourierReal k) ^ 2 / (‖k‖ ^ 2 * solitonSymbolDenom v k) := by rfl
theorem staticMatF_transpose (P : SystemParams) (v : Vec2) :
    (staticMatF P v).transpose = staticMatF P v := by
  ext j l; simp only [Matrix.transpose_apply, staticMatF_def, Matrix.of_apply]
  congr 1; ext k; ring
theorem staticMatQ_transpose (P : SystemParams) (v : Vec2) :
    (staticMatQ P v).transpose = staticMatQ P v := by
  ext j l; simp only [Matrix.transpose_apply, staticMatQ_def, Matrix.of_apply]
  congr 1; ext k; ring
@[simp] theorem staticMatQ_zero_vel (P : SystemParams) : staticMatQ P 0 = 0 := by
  ext j l; simp [staticMatQ_def]
/-- Linearized restoring matrix `G(v, ω) = (ω² / m) P(v)² + Q(v) + ω² F(v)`. -/
def linearizedG (P : SystemParams) (v : Vec2) (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (ω ^ 2 / P.mass) • (staticMatP P v * staticMatP P v) + staticMatQ P v +
    (ω ^ 2) • staticMatF P v
theorem linearizedG_def (P : SystemParams) (v : Vec2) (ω : ℝ) : linearizedG P v ω =
    (ω ^ 2 / P.mass) • (staticMatP P v * staticMatP P v) + staticMatQ P v +
      (ω ^ 2) • staticMatF P v := by rfl
@[simp] theorem linearizedG_zero_vel_zero_omega (P : SystemParams) : linearizedG P 0 0 = 0 := by
  simp [linearizedG_def]
/-- Physical-space Leray projection `𝒫 f` of a planar vector field `f : ℝ² → ℝ²`. -/
def lerayProjectVec2 (f : Vec2 → Vec2) (y : Vec2) : Vec2 :=
  realPartVec (MeasureTheory.unitaryAngularFourierInv (fun k : Vec2 ↦
    leraySymbol k (MeasureTheory.unitaryAngularFourier (fun x ↦ ofRealVec (f x)) k)) y)
theorem lerayProjectVec2_def (f : Vec2 → Vec2) (y : Vec2) : lerayProjectVec2 f y =
    realPartVec (MeasureTheory.unitaryAngularFourierInv (fun k : Vec2 ↦
      leraySymbol k (MeasureTheory.unitaryAngularFourier (fun x ↦ ofRealVec (f x)) k)) y) := by rfl

@[simp] theorem lerayProjectVec2_zero (y : Vec2) : lerayProjectVec2 0 y = 0 := by
  rw [lerayProjectVec2_def]
  have harg : (fun x : Vec2 ↦ ofRealVec ((0 : Vec2 → Vec2) x)) = 0 := by ext x j; simp
  have h0 : (fun k : Vec2 ↦ leraySymbol k (MeasureTheory.unitaryAngularFourier
      (fun x : Vec2 ↦ ofRealVec ((0 : Vec2 → Vec2) x)) k)) = 0 := by
    ext k i; rw [harg, MeasureTheory.unitaryAngularFourier_zero]; simp [leraySymbol_def]
  rw [h0, MeasureTheory.unitaryAngularFourierInv_zero, map_zero]

/-- Linearized field-position coupling operator `B(v, ω) r`. -/
def linearizedB (P : SystemParams) (v : Vec2) (ω : ℝ) (r : Vec2) (y : Vec2) : Vec2 :=
  lerayProjectVec2 (fun x ↦ (-(ω / P.mass)) • (P.charge.ρ x • rotJ (matMulVec2 (staticMatP P v) r))
    - (fderiv ℝ P.charge.ρ x r) • v) y + ω • rotJ (fderiv ℝ P.charge.momentField y r) +
    (P.inertia⁻¹ * inner ℝ r (matMulVec2 (staticMatP P v) (rotJ v))) • rotJ (P.charge.momentField y)
theorem linearizedB_def (P : SystemParams) (v : Vec2) (ω : ℝ) (r : Vec2) (y : Vec2) :
    linearizedB P v ω r y = lerayProjectVec2 (fun x ↦
        (-(ω / P.mass)) • (P.charge.ρ x • rotJ (matMulVec2 (staticMatP P v) r)) -
          (fderiv ℝ P.charge.ρ x r) • v) y + ω • rotJ (fderiv ℝ P.charge.momentField y r) +
      (P.inertia⁻¹ * inner ℝ r (matMulVec2 (staticMatP P v) (rotJ v))) •
        rotJ (P.charge.momentField y) := by rfl
@[simp] theorem linearizedB_zero (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) :
    linearizedB P v ω 0 y = 0 := by
  rw [linearizedB_def]
  have hf : (fun x : Vec2 ↦ (-(ω / P.mass)) • (P.charge.ρ x • rotJ (matMulVec2 (staticMatP P v) 0))
      - (fderiv ℝ P.charge.ρ x 0) • v) = 0 := by ext x i; simp
  rw [hf, lerayProjectVec2_zero]; simp

/-- Adjoint linearized coupling operator `B*(v, ω) Λ`. -/
def linearizedBStar (P : SystemParams) (v : Vec2) (ω : ℝ) (Λ : Vec2 → Vec2) : Vec2 :=
  let pJv := matMulVec2 (staticMatP P v) (rotJ v)
  (ω / P.mass) • matMulVec2 (staticMatP P v) (rotJ (∫ x : Vec2, P.charge.ρ x • Λ x)) -
    WithLp.toLp 2 (fun j : Fin 2 ↦
      ∫ x : Vec2, inner ℝ v (Λ x) * fderiv ℝ P.charge.ρ x (EuclideanSpace.single j (1 : ℝ))) +
    ω • WithLp.toLp 2 (fun j : Fin 2 ↦ ∫ x : Vec2, weakCurl2D Λ x * P.charge.momentField x j) +
    (P.inertia⁻¹ * ∫ x : Vec2, inner ℝ (Λ x) (rotJ (P.charge.momentField x))) • pJv
theorem linearizedBStar_def (P : SystemParams) (v : Vec2) (ω : ℝ) (Λ : Vec2 → Vec2) :
    linearizedBStar P v ω Λ =
      let pJv := matMulVec2 (staticMatP P v) (rotJ v)
      (ω / P.mass) • matMulVec2 (staticMatP P v) (rotJ (∫ x : Vec2, P.charge.ρ x • Λ x)) -
        WithLp.toLp 2 (fun j : Fin 2 ↦
          ∫ x : Vec2, inner ℝ v (Λ x) * fderiv ℝ P.charge.ρ x (EuclideanSpace.single j (1 : ℝ))) +
        ω • WithLp.toLp 2 (fun j : Fin 2 ↦ ∫ x : Vec2, weakCurl2D Λ x * P.charge.momentField x j) +
        (P.inertia⁻¹ * ∫ x : Vec2, inner ℝ (Λ x) (rotJ (P.charge.momentField x))) • pJv := by
  rfl
@[simp] theorem linearizedBStar_zero (P : SystemParams) (v : Vec2) (ω : ℝ) :
    linearizedBStar P v ω 0 = 0 := by
  rw [linearizedBStar_def]
  have hcurl : ∀ j : Fin 2,
      ∫ x : Vec2, weakCurl2D (0 : Vec2 → Vec2) x * P.charge.momentField x j = 0 := fun j ↦ by
    have hae : (fun x : Vec2 ↦ weakCurl2D (0 : Vec2 → Vec2) x * P.charge.momentField x j) =ᵐ[volume]
        0 := by filter_upwards [weakCurl2D_zero_ae] with x hx; simp [hx]
    rw [integral_congr_ae hae]; simp
  have hvec : WithLp.toLp 2 (fun j : Fin 2 ↦
      ∫ x : Vec2, weakCurl2D (0 : Vec2 → Vec2) x * P.charge.momentField x j) = 0 := by
    ext j; simp [hcurl j]
  rw [hvec]; simp only [Pi.zero_apply, smul_zero, integral_zero, map_zero, matMulVec2_vec_zero,
    inner_zero_right, zero_mul, add_zero]; ext j; simp

end StaticOperators

/-! ### Soliton tangent basis, symplectic Gram matrix, and transversal subspace -/

section SymplecticStructure

/-- Negative `j`-th spatial partial derivative `-∂_j A_{v, ω}(y)`. -/
def solitonNegSpatialDerivA (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2)
    (y : Vec2) : Vec2 := realPartVec (MeasureTheory.unitaryAngularFourierInv
  (fun k : Vec2 ↦ (Complex.I * (k j : ℂ)) • solitonFourierA P v ω k) y)

theorem solitonNegSpatialDerivA_def (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2)
    (y : Vec2) : solitonNegSpatialDerivA P v ω j y = realPartVec
      (MeasureTheory.unitaryAngularFourierInv
        (fun k : Vec2 ↦ (Complex.I * (k j : ℂ)) • solitonFourierA P v ω k) y) := by rfl

/-- Negative `j`-th spatial partial derivative `-∂_j Π_{v, ω}(y)`. -/
def solitonNegSpatialDerivPi (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2)
    (y : Vec2) : Vec2 := realPartVec (MeasureTheory.unitaryAngularFourierInv
  (fun k : Vec2 ↦ (Complex.I * (k j : ℂ)) • solitonFourierPi P v ω k) y)

theorem solitonNegSpatialDerivPi_def (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2)
    (y : Vec2) : solitonNegSpatialDerivPi P v ω j y = realPartVec
      (MeasureTheory.unitaryAngularFourierInv
        (fun k : Vec2 ↦ (Complex.I * (k j : ℂ)) • solitonFourierPi P v ω k) y) := by rfl

/-- Velocity partial derivative `∂_{v_j} A_{v, ω}(y)`. -/
def solitonVelDerivA (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) (y : Vec2) : Vec2 :=
  fderiv ℝ (fun w : Vec2 ↦ solitonFieldA P w ω y) v (EuclideanSpace.single j (1 : ℝ))

theorem solitonVelDerivA_def (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) (y : Vec2) :
    solitonVelDerivA P v ω j y =
      fderiv ℝ (fun w : Vec2 ↦ solitonFieldA P w ω y) v (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Velocity partial derivative `∂_{v_j} Π_{v, ω}(y)`. -/
def solitonVelDerivPi (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) (y : Vec2) : Vec2 :=
  fderiv ℝ (fun w : Vec2 ↦ solitonFieldPi P w ω y) v (EuclideanSpace.single j (1 : ℝ))

theorem solitonVelDerivPi_def (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) (y : Vec2) :
    solitonVelDerivPi P v ω j y =
      fderiv ℝ (fun w : Vec2 ↦ solitonFieldPi P w ω y) v (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Velocity partial derivative `∂_{v_j} p_{v, ω}`. -/
def solitonVelDerivP (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) : Vec2 :=
  fderiv ℝ (fun w : Vec2 ↦ solitonMomentum P w ω) v (EuclideanSpace.single j (1 : ℝ))

theorem solitonVelDerivP_def (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) :
    solitonVelDerivP P v ω j =
      fderiv ℝ (fun w : Vec2 ↦ solitonMomentum P w ω) v (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Velocity partial derivative `∂_{v_j} M_{v, ω}`. -/
def solitonVelDerivM (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) : ℝ :=
  fderiv ℝ (fun w : Vec2 ↦ solitonAngularMomentum P w ω) v (EuclideanSpace.single j (1 : ℝ))

theorem solitonVelDerivM_def (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 2) :
    solitonVelDerivM P v ω j = fderiv ℝ (fun w : Vec2 ↦ solitonAngularMomentum P w ω) v
      (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Angular-velocity partial derivative `∂_ω A_{v, ω}(y)`. -/
def solitonOmegaDerivA (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) : Vec2 :=
  deriv (fun s : ℝ ↦ solitonFieldA P v s y) ω

theorem solitonOmegaDerivA_def (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) :
    solitonOmegaDerivA P v ω y = deriv (fun s : ℝ ↦ solitonFieldA P v s y) ω := by rfl

/-- Angular-velocity partial derivative `∂_ω Π_{v, ω}(y)`. -/
def solitonOmegaDerivPi (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) : Vec2 :=
  deriv (fun s : ℝ ↦ solitonFieldPi P v s y) ω

theorem solitonOmegaDerivPi_def (P : SystemParams) (v : Vec2) (ω : ℝ) (y : Vec2) :
    solitonOmegaDerivPi P v ω y = deriv (fun s : ℝ ↦ solitonFieldPi P v s y) ω := by rfl

/-- Angular-velocity partial derivative `∂_ω M_{v, ω}`. -/
def solitonOmegaDerivM (P : SystemParams) (v : Vec2) (ω : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ solitonAngularMomentum P v s) ω

theorem solitonOmegaDerivM_def (P : SystemParams) (v : Vec2) (ω : ℝ) :
    solitonOmegaDerivM P v ω = deriv (fun s : ℝ ↦ solitonAngularMomentum P v s) ω := by rfl

/-- Six-dimensional tangent basis `τ₀(v, ω), …, τ₅(v, ω)` of `𝒯_{S(σ)} 𝒮`. -/
def tangentBasis (P : SystemParams) (v : Vec2) (ω : ℝ) : Fin 6 → PhaseState :=
  ![⟨solitonNegSpatialDerivA P v ω 0, solitonNegSpatialDerivPi P v ω 0,
      EuclideanSpace.single 0 (1 : ℝ), 0, 0, 0⟩,
    ⟨solitonNegSpatialDerivA P v ω 1, solitonNegSpatialDerivPi P v ω 1,
      EuclideanSpace.single 1 (1 : ℝ), 0, 0, 0⟩,
    ⟨solitonVelDerivA P v ω 0, solitonVelDerivPi P v ω 0,
      0, solitonVelDerivP P v ω 0, 0, solitonVelDerivM P v ω 0⟩,
    ⟨solitonVelDerivA P v ω 1, solitonVelDerivPi P v ω 1,
      0, solitonVelDerivP P v ω 1, 0, solitonVelDerivM P v ω 1⟩,
    ⟨0, 0, 0, 0, 1, 0⟩,
    ⟨solitonOmegaDerivA P v ω, solitonOmegaDerivPi P v ω, 0, 0, 0, solitonOmegaDerivM P v ω⟩]
theorem tangentBasis_def (P : SystemParams) (v : Vec2) (ω : ℝ) : tangentBasis P v ω =
    ![⟨solitonNegSpatialDerivA P v ω 0, solitonNegSpatialDerivPi P v ω 0,
        EuclideanSpace.single 0 (1 : ℝ), 0, 0, 0⟩,
      ⟨solitonNegSpatialDerivA P v ω 1, solitonNegSpatialDerivPi P v ω 1,
        EuclideanSpace.single 1 (1 : ℝ), 0, 0, 0⟩,
      ⟨solitonVelDerivA P v ω 0, solitonVelDerivPi P v ω 0,
        0, solitonVelDerivP P v ω 0, 0, solitonVelDerivM P v ω 0⟩,
      ⟨solitonVelDerivA P v ω 1, solitonVelDerivPi P v ω 1,
        0, solitonVelDerivP P v ω 1, 0, solitonVelDerivM P v ω 1⟩,
      ⟨0, 0, 0, 0, 1, 0⟩,
      ⟨solitonOmegaDerivA P v ω, solitonOmegaDerivPi P v ω, 0, 0, 0,
        solitonOmegaDerivM P v ω⟩] := by rfl
@[simp] theorem tangentBasis_zero (P : SystemParams) (v : Vec2) (ω : ℝ) : tangentBasis P v ω 0 =
    ⟨solitonNegSpatialDerivA P v ω 0, solitonNegSpatialDerivPi P v ω 0,
      EuclideanSpace.single 0 (1 : ℝ), 0, 0, 0⟩ := by rfl
@[simp] theorem tangentBasis_one (P : SystemParams) (v : Vec2) (ω : ℝ) : tangentBasis P v ω 1 =
    ⟨solitonNegSpatialDerivA P v ω 1, solitonNegSpatialDerivPi P v ω 1,
      EuclideanSpace.single 1 (1 : ℝ), 0, 0, 0⟩ := by rfl
@[simp] theorem tangentBasis_two (P : SystemParams) (v : Vec2) (ω : ℝ) : tangentBasis P v ω 2 =
    ⟨solitonVelDerivA P v ω 0, solitonVelDerivPi P v ω 0,
      0, solitonVelDerivP P v ω 0, 0, solitonVelDerivM P v ω 0⟩ := by rfl
@[simp] theorem tangentBasis_three (P : SystemParams) (v : Vec2) (ω : ℝ) : tangentBasis P v ω 3 =
    ⟨solitonVelDerivA P v ω 1, solitonVelDerivPi P v ω 1,
      0, solitonVelDerivP P v ω 1, 0, solitonVelDerivM P v ω 1⟩ := by rfl
@[simp] theorem tangentBasis_four (P : SystemParams) (v : Vec2) (ω : ℝ) :
    tangentBasis P v ω 4 = ⟨0, 0, 0, 0, 1, 0⟩ := by rfl
@[simp] theorem tangentBasis_five (P : SystemParams) (v : Vec2) (ω : ℝ) : tangentBasis P v ω 5 =
    ⟨solitonOmegaDerivA P v ω, solitonOmegaDerivPi P v ω, 0, 0, 0,
      solitonOmegaDerivM P v ω⟩ := by rfl

/-- Symplectic Gram matrix `Ω_{jl}(v, ω) = Ω(τ_j(v, ω), τ_l(v, ω))`. -/
def symplecticGramMatrix (P : SystemParams) (v : Vec2) (ω : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun j l ↦ symplecticForm (tangentBasis P v ω j) (tangentBasis P v ω l)
theorem symplecticGramMatrix_def (P : SystemParams) (v : Vec2) (ω : ℝ) :
    symplecticGramMatrix P v ω =
      Matrix.of fun j l ↦ symplecticForm (tangentBasis P v ω j) (tangentBasis P v ω l) := by rfl
@[simp] theorem symplecticGramMatrix_apply (P : SystemParams) (v : Vec2) (ω : ℝ)
    (j l : Fin 6) : symplecticGramMatrix P v ω j l =
    symplecticForm (tangentBasis P v ω j) (tangentBasis P v ω l) := by rfl
theorem symplecticGramMatrix_skew (P : SystemParams) (v : Vec2) (ω : ℝ) (j l : Fin 6) :
    symplecticGramMatrix P v ω l j = -symplecticGramMatrix P v ω j l := by
  rw [symplecticGramMatrix_apply, symplecticGramMatrix_apply, symplecticForm_skew]
theorem symplecticGramMatrix_diag (P : SystemParams) (v : Vec2) (ω : ℝ) (j : Fin 6) :
    symplecticGramMatrix P v ω j j = 0 := by
  rw [symplecticGramMatrix_apply, symplecticForm_self]
private theorem symplecticForm_zero_left (Y : PhaseState) : symplecticForm 0 Y = 0 := by
  rw [symplecticForm_def]; simp
private theorem symplecticForm_zero_right (Y : PhaseState) : symplecticForm Y 0 = 0 := by
  rw [symplecticForm_def]; simp

/-- Idempotent map on `PhaseState` whose zero fiber is symplectically orthogonal to its range. -/
def IsSympOrthProjection (Proj : PhaseState → PhaseState) : Prop :=
  (∀ Y : PhaseState, Proj (Proj Y) = Proj Y) ∧
    ∀ Y₁ Y₂ : PhaseState, Proj Y₁ = 0 → (∃ Z : PhaseState, Proj Z = Y₂) → IsSympOrth Y₁ Y₂
theorem isSympOrthProjection_iff (Proj : PhaseState → PhaseState) :
    IsSympOrthProjection Proj ↔ (∀ Y : PhaseState, Proj (Proj Y) = Proj Y) ∧
      ∀ Y₁ Y₂ : PhaseState, Proj Y₁ = 0 →
        (∃ Z : PhaseState, Proj Z = Y₂) → IsSympOrth Y₁ Y₂ := by rfl
theorem isSympOrthProjection_id : IsSympOrthProjection id := by
  refine ⟨fun _ ↦ rfl, fun Y₁ Y₂ h₁ _ ↦ ?_⟩
  change Y₁ = 0 at h₁; rw [isSympOrth_iff, h₁, symplecticForm_zero_left]
theorem isSympOrthProjection_zero : IsSympOrthProjection (fun _ ↦ (0 : PhaseState)) := by
  refine ⟨fun _ ↦ rfl, fun Y₁ Y₂ _ ⟨_, h₂⟩ ↦ ?_⟩
  rw [isSympOrth_iff, ← h₂, symplecticForm_zero_right]

/-- Membership of `Z` in the transversal subspace `𝒵_{v, ω}`. -/
def IsTransversal (P : SystemParams) (v : Vec2) (ω : ℝ) (Z : PhaseState) : Prop :=
  ∀ j : Fin 6, IsSympOrth Z (tangentBasis P v ω j)
theorem isTransversal_iff (P : SystemParams) (v : Vec2) (ω : ℝ) (Z : PhaseState) :
    IsTransversal P v ω Z ↔ ∀ j : Fin 6, IsSympOrth Z (tangentBasis P v ω j) := by rfl
theorem isTransversal_zero (P : SystemParams) (v : Vec2) (ω : ℝ) : IsTransversal P v ω 0 := by
  intro j; rw [isSympOrth_iff, symplecticForm_zero_left]
/-- Every state in `𝒵_{v, ω}` has vanishing angular momentum component `Z.M = 0`. -/
theorem IsTransversal.M_eq_zero {P : SystemParams} {v : Vec2} {ω : ℝ} {Z : PhaseState}
    (hZ : IsTransversal P v ω Z) : Z.M = 0 := by
  have h4 := hZ 4
  rw [isSympOrth_iff, tangentBasis_four, symplecticForm_def] at h4
  simp only [Pi.zero_apply, inner_zero_right, integral_zero, sub_self, add_zero, mul_zero,
    mul_one, zero_sub, neg_eq_zero] at h4
  exact h4
/-- Any phase state with `Z.M ≠ 0` does not lie in the transversal subspace `𝒵_{v, ω}`. -/
theorem not_isTransversal_of_M_ne_zero {P : SystemParams} {v : Vec2} {ω : ℝ} {Z : PhaseState}
    (hM : Z.M ≠ 0) : ¬ IsTransversal P v ω Z :=
  fun hZ ↦ hM hZ.M_eq_zero
private theorem continuous_unitaryAngularFourierInv {g : Vec2 → CVec2} (hg : Integrable g) :
    Continuous (MeasureTheory.unitaryAngularFourierInv g) := by
  have hF : Continuous fun y : Vec2 ↦
      ∫ k : Vec2, Complex.exp (-(Complex.I * (inner ℝ k y : ℂ))) • g k := by
    refine MeasureTheory.continuous_of_dominated (bound := fun k ↦ ‖g k‖)
      (fun y ↦ ((Complex.continuous_exp.comp ((continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))).neg)).aestronglyMeasurable.smul
        hg.aestronglyMeasurable))
      (fun y ↦ .of_forall fun k ↦ ?_) hg.norm (.of_forall fun k ↦ ?_)
    · rw [norm_smul, show -(Complex.I * (inner ℝ k y : ℂ)) =
        Complex.I * ((-inner ℝ k y : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
    · exact (Complex.continuous_exp.comp ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).neg)).smul
        continuous_const
  have hdef : (fun y : Vec2 ↦ MeasureTheory.unitaryAngularFourierInv g y) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2) : ℝ) •
        fun y : Vec2 ↦ ∫ k : Vec2, Complex.exp (-(Complex.I * (inner ℝ k y : ℂ))) • g k :=
    funext (MeasureTheory.unitaryAngularFourierInv_def g)
  change Continuous (fun y : Vec2 ↦ MeasureTheory.unitaryAngularFourierInv g y)
  rw [hdef]; exact continuous_const.smul hF
private theorem aestronglyMeasurable_of_continuousOn_compl_zero {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] {f : Vec2 → E}
    (hf : ContinuousOn f ({(0 : Vec2)}ᶜ)) : AEStronglyMeasurable f volume := by
  refine ((aestronglyMeasurable_indicator_iff₀
    (measurableSet_singleton (0 : Vec2)).compl.nullMeasurableSet).mpr
    (hf.aestronglyMeasurable (measurableSet_singleton (0 : Vec2)).compl)).congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun x hx ↦ by
    by_contra hx0; exact hx (Set.indicator_of_mem hx0 f)) (measure_singleton 0)
private theorem fourier_moment_zero (d : ChargeDensity) :
    SchwartzMap.unitaryAngularFourierCLM d.momentToSchwartz 0 = 0 := by
  ext j; rw [SchwartzMap.unitaryAngularFourierCLM_apply, MeasureTheory.unitaryAngularFourier_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    PiLp.zero_apply]
  let evalJ : CVec2 →L[ℂ] ℂ := EuclideanSpace.proj j
  change evalJ (((2 * Real.pi) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2) : ℝ) •
    ∫ x : Vec2, (d.momentToSchwartz : Vec2 → CVec2) x) = 0
  rw [evalJ.map_smul_of_tower, ← evalJ.integral_comp_comm d.momentToSchwartz.integrable]
  have hfun : (fun x : Vec2 ↦ evalJ (d.momentToSchwartz x)) =
      fun x : Vec2 ↦ (RCLike.ofReal (x j * d.ρ x) : ℂ) := by
    ext x; simp [evalJ, ChargeDensity.momentField_def, mul_comm]
  rw [hfun, integral_ofReal, d.zero_moment_1 j]; simp
private theorem fourier_charge_zero (d : ChargeDensity) : d.fourier 0 = 0 := by
  rw [ChargeDensity.fourier_def, SchwartzMap.unitaryAngularFourierCLM_apply,
    MeasureTheory.unitaryAngularFourier_def]
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    ChargeDensity.toSchwartz_apply]
  rw [show (∫ x : Vec2, (d.ρ x : ℂ)) = ((∫ x : Vec2, d.ρ x : ℝ) : ℂ) from integral_ofReal,
    d.zero_moment_0]; simp
private theorem integrable_inv_norm_mul_schwartz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : 𝓢(Vec2, F)) (hs0 : s 0 = 0) :
    Integrable (fun k : Vec2 ↦ ‖k‖⁻¹ * ‖s k‖) volume := by
  have hae : AEStronglyMeasurable (fun k : Vec2 ↦ ‖k‖⁻¹ * ‖s k‖) volume :=
    aestronglyMeasurable_of_continuousOn_compl_zero fun k hk ↦
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hk)).mul
        s.continuous.norm.continuousAt).continuousWithinAt
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : Vec2) 1)]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec2) 1).exists_bound_of_continuousOn
      ((s.smooth 1).continuous_fderiv (by simp)).continuousOn
    refine IntegrableOn.of_bound measure_closedBall_lt_top hae.restrict (max M 0)
      (ae_restrict_of_forall_mem measurableSet_closedBall fun k hk ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg k)) (norm_nonneg (s k)))]
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hlip : ‖s k - s 0‖ ≤ M * ‖k - 0‖ :=
        (convex_closedBall (0 : Vec2) 1).norm_image_sub_le_of_norm_fderiv_le
          (fun x _ ↦ (s.smooth 1 |>.differentiable one_ne_zero x).hasFDerivAt.differentiableAt)
          hM (Metric.mem_closedBall_self zero_le_one) hk
      rw [hs0, sub_zero, sub_zero] at hlip
      have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      calc ‖k‖⁻¹ * ‖s k‖ ≤ ‖k‖⁻¹ * (M * ‖k‖) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hkpos.le)
        _ = M := by field_simp [hkpos.ne']
        _ ≤ max M 0 := le_max_left M 0
  · refine s.integrable.norm.integrableOn.mono' hae.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with k hk
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hk
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg k)) (norm_nonneg (s k)))]
    exact mul_le_of_le_one_left (norm_nonneg (s k)) (inv_le_one_of_one_le₀ hk.le)
private theorem norm_realPartVec_le (z : CVec2) : ‖realPartVec z‖ ≤ ‖z‖ := by
  have hsq : ‖realPartVec z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [realPartVec_apply, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (z i).im]
  nlinarith [norm_nonneg (realPartVec z), norm_nonneg z]
private def solitonFourierPiDeriv (P : SystemParams) (ω : ℝ) (k w : Vec2) :
    Vec2 →L[ℝ] CVec2 :=
  let L₁ : Vec2 →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))
  let L₂ : Vec2 →L[ℝ] ℝ := innerSL ℝ k
  let L₄ : Vec2 →L[ℝ] CVec2 := ofRealVec.toContinuousLinearMap -
    ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) • (ContinuousLinearMap.smulRight
      (Complex.ofRealCLM.comp (innerSL ℝ k)) (ofRealVec k))
  let d : ℝ := (‖k‖ ^ 2 - (L₂ w) ^ 2)⁻¹
  let d' : Vec2 →L[ℝ] ℝ := -(d ^ 2) • (-(2 * L₂ w) • L₂)
  let g : ℂ := L₁ w * (d : ℂ)
  let g' : Vec2 →L[ℝ] ℂ := L₁ w • Complex.ofRealCLM.comp d' + (d : ℂ) • L₁
  let h : CVec2 := P.charge.fourier k • L₄ w -
    (ω : ℂ) • rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k)
  g • (P.charge.fourier k • L₄) + g'.smulRight h
private def solPiL1 (k : Vec2) : Vec2 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))
private def solPiL4 (k : Vec2) : Vec2 →L[ℝ] CVec2 :=
  ofRealVec.toContinuousLinearMap - ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) •
    (ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp (innerSL ℝ k)) (ofRealVec k))
private theorem continuous_smulRightC :
    Continuous (fun p : (Vec2 →L[ℝ] ℂ) × CVec2 ↦ p.1.smulRight p.2) := by
  have h : (fun p : (Vec2 →L[ℝ] ℂ) × CVec2 ↦ p.1.smulRight p.2) =
      fun p ↦ ContinuousLinearMap.compL ℝ Vec2 ℂ CVec2
        ((ContinuousLinearMap.lsmul ℝ ℂ (E := CVec2)).flip p.2) p.1 := by
    ext ⟨f, y⟩ x; rfl
  rw [h]
  exact (ContinuousLinearMap.compL ℝ Vec2 ℂ CVec2).continuous₂.comp
    (((ContinuousLinearMap.lsmul ℝ ℂ (E := CVec2)).flip.continuous.comp continuous_snd).prodMk
      continuous_fst)
private theorem continuous_solPiL1 : Continuous solPiL1 :=
  ((ContinuousLinearMap.compL ℝ Vec2 ℝ ℂ Complex.ofRealCLM).continuous.comp
    (innerSL ℝ : Vec2 →L[ℝ] (Vec2 →L[ℝ] ℝ)).continuous).const_smul Complex.I
private theorem continuousOn_solPiL4 : ContinuousOn solPiL4 ({(0 : Vec2)}ᶜ) := fun k hk ↦ by
  have hk0 : k ≠ 0 := by simpa using hk
  have h0 : ContinuousAt (fun k' : Vec2 ↦ ((‖k'‖ ^ 2 : ℝ) : ℂ)) k :=
    Complex.continuous_ofReal.continuousAt.comp (f := fun k' : Vec2 ↦ ‖k'‖ ^ 2)
      (continuous_norm.continuousAt.pow 2)
  have hinv : ContinuousAt (fun k' : Vec2 ↦ ((‖k'‖ ^ 2 : ℝ)⁻¹ : ℂ)) k :=
    h0.inv₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk0)))
  have hsr : ContinuousAt (fun k' : Vec2 ↦ ContinuousLinearMap.smulRight
      (Complex.ofRealCLM.comp (innerSL ℝ k')) (ofRealVec k')) k :=
    continuous_smulRightC.continuousAt.comp
      (f := fun k' : Vec2 ↦ (Complex.ofRealCLM.comp (innerSL ℝ k'), ofRealVec k'))
      (((ContinuousLinearMap.compL ℝ Vec2 ℝ ℂ Complex.ofRealCLM).continuous.continuousAt.comp
          (f := fun k' : Vec2 ↦ innerSL ℝ k')
          (innerSL ℝ : Vec2 →L[ℝ] (Vec2 →L[ℝ] ℝ)).continuous.continuousAt).prodMk
        ofRealVec.toContinuousLinearMap.continuous.continuousAt)
  exact (continuousAt_const.sub (hinv.smul hsr)).continuousWithinAt
private theorem continuousOn_solitonFourierPiDeriv (P : SystemParams) (ω : ℝ) {v : Vec2}
    (hv : IsSubluminal v) :
    ContinuousOn (fun k : Vec2 ↦ solitonFourierPiDeriv P ω k v) ({(0 : Vec2)}ᶜ) := by
  let dFn : Vec2 → ℝ := fun k ↦ (‖k‖ ^ 2 - ((innerSL ℝ k : Vec2 →L[ℝ] ℝ) v) ^ 2)⁻¹
  let d'Fn : Vec2 → (Vec2 →L[ℝ] ℝ) := fun k ↦ -(dFn k ^ 2) • (-(2 * (innerSL ℝ k) v) • innerSL ℝ k)
  let gFn : Vec2 → ℂ := fun k ↦ solPiL1 k v * (dFn k : ℂ)
  let g'Fn : Vec2 → (Vec2 →L[ℝ] ℂ) := fun k ↦
    solPiL1 k v • Complex.ofRealCLM.comp (d'Fn k) + (dFn k : ℂ) • solPiL1 k
  let hFn : Vec2 → CVec2 := fun k ↦
    P.charge.fourier k • solPiL4 k v -
      (ω : ℂ) • rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k)
  have hfn_eq : (fun k : Vec2 ↦ solitonFourierPiDeriv P ω k v) =
      fun k ↦ gFn k • (P.charge.fourier k • solPiL4 k) + (g'Fn k).smulRight (hFn k) := rfl
  rw [hfn_eq]
  have hinner : Continuous (innerSL ℝ : Vec2 →L[ℝ] (Vec2 →L[ℝ] ℝ)) :=
    (innerSL ℝ : Vec2 →L[ℝ] (Vec2 →L[ℝ] ℝ)).continuous
  have hcomp : Continuous (ContinuousLinearMap.compL ℝ Vec2 ℝ ℂ Complex.ofRealCLM) :=
    (ContinuousLinearMap.compL ℝ Vec2 ℝ ℂ Complex.ofRealCLM).continuous
  have hL₁v : Continuous (fun k ↦ solPiL1 k v) :=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp continuous_solPiL1
  have hL₂v : Continuous (fun k ↦ (innerSL ℝ k : Vec2 →L[ℝ] ℝ) v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hinner
  have hL₄v : ContinuousOn (fun k ↦ solPiL4 k v) ({(0 : Vec2)}ᶜ) :=
    (ContinuousLinearMap.apply ℝ CVec2 v).continuous.comp_continuousOn continuousOn_solPiL4
  have hd : ContinuousOn dFn ({(0 : Vec2)}ᶜ) := fun k hk ↦ by
    have hk0 : k ≠ 0 := by simpa using hk
    have hne : ‖k‖ ^ 2 - ((innerSL ℝ k : Vec2 →L[ℝ] ℝ) v) ^ 2 ≠ 0 := by
      have hpos : 0 < solitonSymbolDenom v k := solitonSymbolDenom_pos hv hk0
      rw [solitonSymbolDenom_def, real_inner_comm] at hpos
      simpa using hpos.ne'
    exact ((continuous_norm.pow 2).sub (hL₂v.pow 2)).continuousAt.inv₀ hne |>.continuousWithinAt
  have hd' : ContinuousOn d'Fn ({(0 : Vec2)}ᶜ) :=
    (hd.pow 2).neg.smul ((continuous_const.mul hL₂v).continuousOn.neg.smul hinner.continuousOn)
  have hdC : ContinuousOn (fun k ↦ (dFn k : ℂ)) ({(0 : Vec2)}ᶜ) :=
    ContinuousOn.comp (f := dFn) (g := Complex.ofReal)
      Complex.continuous_ofReal.continuousOn hd (Set.mapsTo_univ _ _)
  have hg : ContinuousOn gFn ({(0 : Vec2)}ᶜ) := hL₁v.continuousOn.mul hdC
  have hcomp_d' : ContinuousOn (fun k ↦ Complex.ofRealCLM.comp (d'Fn k)) ({(0 : Vec2)}ᶜ) :=
    ContinuousOn.comp (f := d'Fn)
      (g := ContinuousLinearMap.compL ℝ Vec2 ℝ ℂ Complex.ofRealCLM)
      hcomp.continuousOn hd' (Set.mapsTo_univ _ _)
  have hg' : ContinuousOn g'Fn ({(0 : Vec2)}ᶜ) :=
    (hL₁v.continuousOn.smul hcomp_d').add (hdC.smul continuous_solPiL1.continuousOn)
  have hh2 : Continuous (fun k : Vec2 ↦
      (ω : ℂ) • rotJC (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k)) :=
    (rotJC.toContinuousLinearMap.continuous.comp
      (SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz).continuous).const_smul
      (ω : ℂ)
  have hh : ContinuousOn hFn ({(0 : Vec2)}ᶜ) :=
    (P.charge.fourier.continuous.continuousOn.smul hL₄v).sub hh2.continuousOn
  have h1 : ContinuousOn (fun k ↦ gFn k • (P.charge.fourier k • solPiL4 k)) ({(0 : Vec2)}ᶜ) :=
    hg.smul (P.charge.fourier.continuous.continuousOn.smul continuousOn_solPiL4)
  have h2 : ContinuousOn (fun k ↦ (g'Fn k).smulRight (hFn k)) ({(0 : Vec2)}ᶜ) :=
    continuous_smulRightC.comp_continuousOn (hg'.prodMk hh)
  exact h1.add h2
private theorem hasFDerivAt_solitonFourierPi (P : SystemParams) {v : Vec2} (hv : IsSubluminal v)
    (ω : ℝ) :
    ∃ r₀ > 0, v ∈ Metric.ball (0 : Vec2) r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ w ∈ Metric.ball (0 : Vec2) r₀, IsSubluminal w) ∧
      (∀ k : Vec2, k ≠ 0 →
        (∀ w ∈ Metric.ball (0 : Vec2) r₀,
          HasFDerivAt (fun u ↦ solitonFourierPi P u ω k) (solitonFourierPiDeriv P ω k w) w) ∧
        (∀ w ∈ Metric.ball (0 : Vec2) r₀, ‖solitonFourierPiDeriv P ω k w‖ ≤
          C * (‖k‖⁻¹ * ‖P.charge.fourier k‖ +
            ‖k‖⁻¹ * ‖SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz k‖))) := by
  have hv1 : ‖v‖ < 1 := (isSubluminal_iff v).mp hv
  have hr₀_pos : 0 < (1 + ‖v‖) / 2 := by linarith [norm_nonneg v]
  have hr₀_lt : (1 + ‖v‖) / 2 < 1 := by linarith
  have hc₀_pos : 0 < 1 - ((1 + ‖v‖) / 2) ^ 2 := by nlinarith [norm_nonneg v]
  set r₀ := (1 + ‖v‖) / 2; set c₀ := 1 - r₀ ^ 2
  set s₁ := P.charge.fourier; set s₂ :=
    SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz
  have hv_mem : v ∈ Metric.ball (0 : Vec2) r₀ :=
    mem_ball_zero_iff.mpr (by dsimp only [r₀]; linarith)
  have hw_sub : ∀ w ∈ Metric.ball (0 : Vec2) r₀, IsSubluminal w := fun w hw ↦
    (isSubluminal_iff w).mpr (lt_of_lt_of_le (mem_ball_zero_iff.mp hw) hr₀_lt.le)
  have hdenom : ∀ w ∈ Metric.ball (0 : Vec2) r₀, ∀ k : Vec2, c₀ * ‖k‖ ^ 2 ≤
    solitonSymbolDenom w k :=
    fun w hw k ↦ by
      have hw_le : ‖w‖ ≤ r₀ := (mem_ball_zero_iff.mp hw).le
      have hle : c₀ ≤ 1 - ‖w‖ ^ 2 := by dsimp only [c₀]; nlinarith [norm_nonneg w]
      exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖k‖))
        (solitonSymbolDenom_ge_one_sub_norm_sq_mul w k)
  refine ⟨r₀, hr₀_pos, hv_mem, (2 * c₀⁻¹ + 2 / c₀ ^ 2) * max 1 |ω|, by positivity,
    hw_sub, fun k hk ↦ ?_⟩
  have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  let L₁ : Vec2 →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))
  let L₂ : Vec2 →L[ℝ] ℝ := innerSL ℝ k
  let L₄ : Vec2 →L[ℝ] CVec2 := ofRealVec.toContinuousLinearMap -
    ((‖k‖ ^ 2 : ℝ)⁻¹ : ℂ) • (ContinuousLinearMap.smulRight
      (Complex.ofRealCLM.comp (innerSL ℝ k)) (ofRealVec k))
  have hL₁_apply : ∀ u : Vec2, L₁ u = Complex.I * (inner ℝ u k : ℂ) := fun u ↦ by
    simp [L₁, real_inner_comm]
  have hL₁_norm : ‖L₁‖ ≤ ‖k‖ := ContinuousLinearMap.opNorm_le_bound _ hkpos.le fun u ↦ by
    rw [hL₁_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm u k).trans_eq (mul_comm _ _)
  have hL₂_apply : ∀ u : Vec2, L₂ u = inner ℝ u k := fun u ↦ by simp [L₂, real_inner_comm]
  have hL₂_norm : ‖L₂‖ ≤ ‖k‖ := ContinuousLinearMap.opNorm_le_bound _ hkpos.le fun u ↦ by
    rw [hL₂_apply, Real.norm_eq_abs]; exact (abs_real_inner_le_norm u k).trans_eq (mul_comm _ _)
  have hL₄_apply : ∀ u : Vec2, leraySymbol k (ofRealVec u) = L₄ u := fun u ↦ by
    rw [leraySymbol_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    ext i; simp [L₄, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]; ring
  have hL₄_norm : ‖L₄‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [← hL₄_apply,
      one_mul]; exact (norm_leraySymbol_le k (ofRealVec u)).trans_eq (norm_ofRealVec u)
  let d : Vec2 → ℝ := fun u ↦ (‖k‖ ^ 2 - (L₂ u) ^ 2)⁻¹
  let d' : Vec2 → Vec2 →L[ℝ] ℝ := fun u ↦ -(d u ^ 2) • (-(2 * L₂ u) • L₂)
  let g : Vec2 → ℂ := fun u ↦ L₁ u * (d u : ℂ)
  let g' : Vec2 → Vec2 →L[ℝ] ℂ := fun u ↦ L₁ u • Complex.ofRealCLM.comp (d' u) + (d u : ℂ) • L₁
  let h : Vec2 → CVec2 := fun u ↦ s₁ k • L₄ u - (ω : ℂ) • rotJC (s₂ k)
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hdpos : 0 < solitonSymbolDenom w k :=
      lt_of_lt_of_le (mul_pos hc₀_pos (pow_pos hkpos 2)) (hdenom w hw k)
    have hpow : HasFDerivAt (fun u : Vec2 ↦ (L₂ u) ^ 2) ((2 * L₂ w) • L₂) w := by
      simpa using (L₂.hasFDerivAt).pow 2
    have hsub : HasFDerivAt (fun u : Vec2 ↦ ‖k‖ ^ 2 - (L₂ u) ^ 2)
        (0 - (2 * L₂ w) • L₂) w := (hasFDerivAt_const (‖k‖ ^ 2) w).sub hpow
    have hd_deriv : HasFDerivAt d (d' w) w := by
      have hne : ‖k‖ ^ 2 - (L₂ w) ^ 2 ≠ 0 := by
        simpa [solitonSymbolDenom_def, hL₂_apply] using hdpos.ne'
      have hinv := (hasFDerivAt_inv hne).comp w hsub
      have hder : -(d w ^ 2) • (-(2 * L₂ w) • L₂) =
          ContinuousLinearMap.toSpanSingleton ℝ (-((‖k‖ ^ 2 - L₂ w ^ 2) ^ 2)⁻¹) ∘SL
            (0 - (2 * L₂ w) • L₂) := by
        ext u; simp [d]; ring
      rw [← hder] at hinv
      exact hinv
    have hg_deriv : HasFDerivAt g (g' w) w :=
      L₁.hasFDerivAt.mul (Complex.ofRealCLM.hasFDerivAt.comp w hd_deriv)
    have hh_deriv : HasFDerivAt h (s₁ k • L₄) w :=
      (L₄.hasFDerivAt.const_smul (s₁ k)).sub_const ((ω : ℂ) • rotJC (s₂ k))
    have heq_fn : (fun u : Vec2 ↦ solitonFourierPi P u ω k) = fun u ↦ g u • h u := by
      ext u i; simp only [solitonFourierPi_def, solitonFourierA_def, solitonSymbolDenom_def,
        g, h, d, hL₁_apply, hL₂_apply, ← hL₄_apply, Complex.ofReal_inv, smul_smul]; rfl
    rw [heq_fn]; exact hg_deriv.smul hh_deriv
  · have hdpos : 0 < solitonSymbolDenom w k :=
      lt_of_lt_of_le (mul_pos hc₀_pos (pow_pos hkpos 2)) (hdenom w hw k)
    have hw1 : ‖w‖ ≤ 1 := ((isSubluminal_iff w).mp (hw_sub w hw)).le
    have hden_val : ‖k‖ ^ 2 - (L₂ w) ^ 2 = solitonSymbolDenom w k := by
      simp [solitonSymbolDenom_def, hL₂_apply]
    have hd_le : |d w| ≤ c₀⁻¹ * (‖k‖ ^ 2)⁻¹ := by
      dsimp only [d]; rw [abs_of_pos (inv_pos.mpr (hden_val ▸ hdpos)), hden_val, ← mul_inv]
      exact inv_anti₀ (mul_pos hc₀_pos (pow_pos hkpos 2)) (hdenom w hw k)
    have hL₁w : ‖L₁ w‖ ≤ ‖k‖ := by
      calc ‖L₁ w‖ ≤ ‖L₁‖ * ‖w‖ := L₁.le_opNorm w
        _ ≤ ‖k‖ * 1 := by gcongr
        _ = ‖k‖ := mul_one _
    have hL₂w : |L₂ w| ≤ ‖k‖ := by
      rw [hL₂_apply]; exact le_trans (abs_real_inner_le_norm w k)
        (mul_le_of_le_one_left hkpos.le hw1)
    have hgw : ‖g w‖ ≤ c₀⁻¹ * ‖k‖⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖L₁ w‖ * |d w| ≤ ‖k‖ * (c₀⁻¹ * (‖k‖ ^ 2)⁻¹) := by gcongr
        _ = c₀⁻¹ * ‖k‖⁻¹ := by field_simp [hkpos.ne']
    have hd'w : ‖d' w‖ ≤ (2 / c₀ ^ 2) * (‖k‖ ^ 2)⁻¹ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
        abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos zero_lt_two]
      calc (d w) ^ 2 * (2 * |L₂ w| * ‖L₂‖) = |d w| ^ 2 * (2 * |L₂ w| * ‖L₂‖) := by rw [sq_abs]
        _ ≤ (c₀⁻¹ * (‖k‖ ^ 2)⁻¹) ^ 2 * (2 * ‖k‖ * ‖k‖) := by gcongr
        _ = (2 / c₀ ^ 2) * (‖k‖ ^ 2)⁻¹ := by rw [mul_pow, inv_pow]; field_simp [hkpos.ne']
    have hofRealCLM : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hg'w : ‖g' w‖ ≤ (2 / c₀ ^ 2 + c₀⁻¹) * ‖k‖⁻¹ := by
      calc ‖g' w‖ ≤ ‖L₁ w • Complex.ofRealCLM.comp (d' w)‖ + ‖(d w : ℂ) • L₁‖ := norm_add_le _ _
        _ ≤ ‖L₁ w‖ * (‖Complex.ofRealCLM‖ * ‖d' w‖) + |d w| * ‖L₁‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            gcongr
            exact Complex.ofRealCLM.opNorm_comp_le _
        _ ≤ ‖k‖ * (1 * ((2 / c₀ ^ 2) * (‖k‖ ^ 2)⁻¹)) + (c₀⁻¹ * (‖k‖ ^ 2)⁻¹) * ‖k‖ := by gcongr
        _ = (2 / c₀ ^ 2 + c₀⁻¹) * ‖k‖⁻¹ := by field_simp [hkpos.ne']
    have hhw : ‖h w‖ ≤ max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) := by
      have h1 : ‖s₁ k • L₄ w‖ ≤ ‖s₁ k‖ := calc
        ‖s₁ k • L₄ w‖ = ‖s₁ k‖ * ‖L₄ w‖ := norm_smul _ _
        _ ≤ ‖s₁ k‖ * (‖L₄‖ * ‖w‖) := mul_le_mul_of_nonneg_left (L₄.le_opNorm w) (norm_nonneg _)
        _ ≤ ‖s₁ k‖ * (1 * 1) := by gcongr
        _ = ‖s₁ k‖ := by ring
      have h2 : ‖(ω : ℂ) • rotJC (s₂ k)‖ ≤ max 1 |ω| * ‖s₂ k‖ := by
        rw [norm_smul, rotJC.norm_map, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 |ω|) (norm_nonneg _)
      calc ‖h w‖ ≤ ‖s₁ k • L₄ w‖ + ‖(ω : ℂ) • rotJC (s₂ k)‖ := norm_sub_le _ _
        _ ≤ ‖s₁ k‖ + max 1 |ω| * ‖s₂ k‖ := add_le_add h1 h2
        _ ≤ max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) := by nlinarith [le_max_left 1 |ω|, norm_nonneg (s₁ k)]
    have hs₁_le : ‖s₁ k‖ ≤ max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) := by
      nlinarith [le_max_left 1 |ω|, norm_nonneg (s₁ k), norm_nonneg (s₂ k)]
    have hsmulRight : ‖(g' w).smulRight (h w)‖ ≤ ‖g' w‖ * ‖h w‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖g' w u‖ * ‖h w‖ ≤ (‖g' w‖ * ‖u‖) * ‖h w‖ :=
            mul_le_mul_of_nonneg_right ((g' w).le_opNorm u) (norm_nonneg _)
          _ = ‖g' w‖ * ‖h w‖ * ‖u‖ := by ring
    change ‖g w • (s₁ k • L₄) + (g' w).smulRight (h w)‖ ≤ _
    calc ‖g w • (s₁ k • L₄) + (g' w).smulRight (h w)‖
        ≤ ‖g w • (s₁ k • L₄)‖ + ‖(g' w).smulRight (h w)‖ := norm_add_le _ _
      _ ≤ ‖g w‖ * (‖s₁ k‖ * ‖L₄‖) + ‖g' w‖ * ‖h w‖ := by
          rw [norm_smul, norm_smul]; exact add_le_add_right hsmulRight (‖g w‖ * (‖s₁ k‖ * ‖L₄‖))
      _ ≤ (c₀⁻¹ * ‖k‖⁻¹) * (max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) * 1) +
            ((2 / c₀ ^ 2 + c₀⁻¹) * ‖k‖⁻¹) * (max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖)) := by gcongr
      _ = (2 * c₀⁻¹ + 2 / c₀ ^ 2) * max 1 |ω| * (‖k‖⁻¹ * ‖s₁ k‖ + ‖k‖⁻¹ * ‖s₂ k‖) := by
          simp only [div_eq_mul_inv]; ring
private theorem aestronglyMeasurable_solitonFourierPi (P : SystemParams) {w : Vec2}
    (hw : IsSubluminal w) (ω : ℝ) : AEStronglyMeasurable (solitonFourierPi P w ω) volume := by
  set s₁ := P.charge.fourier; set s₂ :=
    SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz
  refine aestronglyMeasurable_of_continuousOn_compl_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by simpa using hk
  have hdpos : 0 < solitonSymbolDenom w k := solitonSymbolDenom_pos hw hk0
  have heq : ∀ k' ∈ ({(0 : Vec2)}ᶜ : Set Vec2),
      (Complex.I * (inner ℝ w k' : ℂ)) • (((‖k'‖ ^ 2 - (inner ℝ w k') ^ 2 : ℝ) : ℂ)⁻¹ •
        (s₁ k' • (ofRealVec w - (((inner ℝ w k' : ℝ) : ℂ) /
          ((‖k'‖ ^ 2 : ℝ) : ℂ)) • ofRealVec k') - (ω : ℂ) • rotJC (s₂ k'))) =
      solitonFourierPi P w ω k' := by
    intro k' hk'; have hk'0 : k' ≠ 0 := by simpa using hk'
    rw [solitonFourierPi_def, solitonFourierA_def, solitonSymbolDenom_def, leraySymbol_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk'0]
    have hsum : (∑ i : Fin 2, (k' i : ℂ) * (ofRealVec w i)) = ((inner ℝ w k' : ℝ) : ℂ) := by
      rw [real_inner_comm, PiLp.inner_apply,
        Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring
    rw [hsum]
  refine (ContinuousAt.congr ?_ (eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hk)
    heq)).continuousWithinAt
  have hofReal : Continuous (ofRealVec : Vec2 → CVec2) := ofRealVec.toContinuousLinearMap.continuous
  have hne_den : ((‖k‖ ^ 2 - (inner ℝ w k) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : ‖k‖ ^ 2 - (inner ℝ w k) ^ 2 ≠ 0 := by rw [← solitonSymbolDenom_def]; exact hdpos.ne'
    exact_mod_cast this
  have hterm2 : ContinuousAt (fun x : Vec2 ↦ (ω : ℂ) • rotJC (s₂ x)) k :=
    (rotJC.toContinuousLinearMap.continuous.continuousAt.comp s₂.continuous.continuousAt).const_smul
      (ω : ℂ)
  refine ((continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id))).continuousAt).smul ?_
  have hden_cont : ContinuousAt (fun x : Vec2 ↦ ((‖x‖ ^ 2 - (inner ℝ w x) ^ 2 : ℝ) : ℂ)) k :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuous_norm.pow 2).sub ((continuous_const.inner continuous_id).pow 2)).continuousAt
  refine (hden_cont.inv₀ hne_den).smul ?_
  have hkn2 : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hk0)
  have hnum_cont : ContinuousAt (fun x : Vec2 ↦ ((inner ℝ w x : ℝ) : ℂ)) k :=
    Complex.continuous_ofReal.continuousAt.comp (continuous_const.inner continuous_id).continuousAt
  have hden2_cont : ContinuousAt (fun x : Vec2 ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) k :=
    Complex.continuous_ofReal.continuousAt.comp (continuous_norm.pow 2).continuousAt
  exact (s₁.continuous.continuousAt.smul (continuousAt_const.sub
    ((hnum_cont.div hden2_cont hkn2).smul hofReal.continuousAt))).sub hterm2
private theorem integrable_solitonFourierPi_ball (P : SystemParams) {v : Vec2} (hv : IsSubluminal v)
    (ω : ℝ) :
    ∃ r₀ > 0, v ∈ Metric.ball (0 : Vec2) r₀ ∧
      (∀ w ∈ Metric.ball (0 : Vec2) r₀, Integrable (solitonFourierPi P w ω) volume) ∧
      (∀ i : Fin 2, AEStronglyMeasurable (fun y : Vec2 ↦ solitonVelDerivPi P v ω i y) volume ∧
        ∃ Ci : ℝ, ∀ y : Vec2, ‖solitonVelDerivPi P v ω i y‖ ≤ Ci) := by
  obtain ⟨r₀, hr₀_pos, hv_mem, C, hC0, hw_sub, hderiv⟩ := hasFDerivAt_solitonFourierPi P hv ω
  set s₁ := P.charge.fourier; set s₂ :=
    SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz
  let B : Vec2 → ℝ := fun k ↦ C * (‖k‖⁻¹ * ‖s₁ k‖ + ‖k‖⁻¹ * ‖s₂ k‖)
  have hB_nonneg : ∀ k : Vec2, 0 ≤ B k := fun k ↦ by dsimp only [B]; positivity
  have hB_int : Integrable B volume :=
    ((integrable_inv_norm_mul_schwartz s₁ (fourier_charge_zero P.charge)).add
      (integrable_inv_norm_mul_schwartz s₂ (fourier_moment_zero P.charge))).const_mul C
  have hae_ne : ∀ᵐ k : Vec2 ∂volume, k ≠ 0 :=
    ae_iff.mpr (by simp)
  have hint_pi : ∀ w ∈ Metric.ball (0 : Vec2) r₀, Integrable (solitonFourierPi P w ω) volume := by
    intro w hw
    refine (hB_int.const_mul r₀).mono' (aestronglyMeasurable_solitonFourierPi P (hw_sub w hw) ω) ?_
    filter_upwards [hae_ne] with k hk
    have hpi0 : solitonFourierPi P 0 ω k = 0 := by simp [solitonFourierPi_def]
    have hconv := (convex_ball (0 : Vec2) r₀).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ ((hderiv k hk).1 u hu).differentiableAt)
      (fun u hu ↦ ((hderiv k hk).1 u hu).fderiv ▸ (hderiv k hk).2 u hu)
      (Metric.mem_ball_self hr₀_pos) hw
    rw [hpi0, sub_zero, sub_zero] at hconv
    change ‖solitonFourierPi P w ω k‖ ≤ r₀ * B k
    calc ‖solitonFourierPi P w ω k‖ ≤ B k * ‖w‖ := hconv
      _ ≤ B k * r₀ := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le (hB_nonneg k)
      _ = r₀ * B k := mul_comm _ _
  let L_out : CVec2 →L[ℝ] Vec2 :=
    ((2 * Real.pi) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2) : ℝ) •
      realPartVec.toContinuousLinearMap
  have hdiff_y : ∀ y : Vec2, DifferentiableAt ℝ (fun w ↦ solitonFieldPi P w ω y) v ∧
      ‖fderiv ℝ (fun w ↦ solitonFieldPi P w ω y) v‖ ≤ ‖L_out‖ * ∫ k : Vec2, B k := by
    intro y
    let G : Vec2 → Vec2 → CVec2 := fun w k ↦
      Complex.exp (-(Complex.I * (inner ℝ k y : ℂ))) • solitonFourierPi P w ω k
    let G' : Vec2 → Vec2 → Vec2 →L[ℝ] CVec2 := fun w k ↦
      Complex.exp (-(Complex.I * (inner ℝ k y : ℂ))) • solitonFourierPiDeriv P ω k w
    have hexp_cont : Continuous (fun k : Vec2 ↦ Complex.exp (-(Complex.I * (inner ℝ k y : ℂ)))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg)
    have hG_meas : ∀ᶠ w in 𝓝 v, AEStronglyMeasurable (G w) volume := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv_mem] with w hw
      exact hexp_cont.aestronglyMeasurable.smul
        (aestronglyMeasurable_solitonFourierPi P (hw_sub w hw) ω)
    have hG_int : Integrable (G v) volume := by
      refine (hint_pi v hv_mem).norm.mono'
        (hexp_cont.aestronglyMeasurable.smul
          (aestronglyMeasurable_solitonFourierPi P (hw_sub v hv_mem) ω))
        (.of_forall fun k ↦ ?_)
      dsimp only [G]
      rw [norm_smul, show -(Complex.I * (inner ℝ k y : ℂ)) =
        Complex.I * ((-inner ℝ k y : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
    have hG'_meas : AEStronglyMeasurable (G' v) volume :=
      aestronglyMeasurable_of_continuousOn_compl_zero
        (hexp_cont.continuousOn.smul (continuousOn_solitonFourierPiDeriv P ω (hw_sub v hv_mem)))
    have hG_deriv : ∀ᵐ k ∂volume, ∀ w ∈ Metric.ball (0 : Vec2) r₀,
        HasFDerivAt (fun u ↦ G u k) (G' w k) w := by
      filter_upwards [hae_ne] with k hk w hw
      exact ((hderiv k hk).1 w hw).const_smul (Complex.exp (-(Complex.I * (inner ℝ k y : ℂ))))
    have hG'_norm : ∀ᵐ k ∂volume, ∀ w ∈ Metric.ball (0 : Vec2) r₀, ‖G' w k‖ ≤ B k := by
      filter_upwards [hae_ne] with k hk w hw
      dsimp only [G']
      rw [norm_smul, show -(Complex.I * (inner ℝ k y : ℂ)) =
        Complex.I * ((-inner ℝ k y : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
      exact (hderiv k hk).2 w hw
    have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds hv_mem) hG_meas hG_int hG'_meas hG'_norm hB_int hG_deriv
    have hfield_eq : (fun w : Vec2 ↦ solitonFieldPi P w ω y) =
        L_out ∘ (fun w ↦ ∫ k : Vec2, G w k) := by
      ext w j; simp [solitonFieldPi_def, MeasureTheory.unitaryAngularFourierInv_def, L_out, G]
    rw [hfield_eq]
    have hcomp := L_out.hasFDerivAt.comp v hint_deriv
    refine ⟨hcomp.differentiableAt, ?_⟩
    rw [hcomp.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L_out))
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun k ↦ norm_nonneg _) hB_int ?_)
    filter_upwards [hG'_norm] with k hk; exact hk v hv_mem
  refine ⟨r₀, hr₀_pos, hv_mem, hint_pi, fun i ↦ ⟨?_, ‖L_out‖ * ∫ k : Vec2, B k, fun y ↦ ?_⟩⟩
  · let ei : Vec2 := EuclideanSpace.single i (1 : ℝ)
    have hei_norm : ‖ei‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; fin_cases i <;> simp [ei]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith [mem_ball_zero_iff.mp hv_mem] :
      0 < r₀ - ‖v‖)
    have hball : ∀ n : ℕ, v + ((n + N + 1 : ℕ) : ℝ)⁻¹ • ei ∈ Metric.ball (0 : Vec2) r₀ := by
      intro n; rw [mem_ball_zero_iff]
      have hle : ((n + N + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
        rw [one_div]; refine inv_anti₀ (by positivity) ?_; push_cast; linarith
      calc ‖v + ((n + N + 1 : ℕ) : ℝ)⁻¹ • ei‖
          ≤ ‖v‖ + ‖((n + N + 1 : ℕ) : ℝ)⁻¹ • ei‖ := norm_add_le _ _
        _ = ‖v‖ + ((n + N + 1 : ℕ) : ℝ)⁻¹ := by
            rw [norm_smul, hei_norm, mul_one, Real.norm_of_nonneg (by positivity)]
        _ ≤ ‖v‖ + 1 / ((N : ℝ) + 1) := by linarith
        _ < r₀ := by linarith
    refine aestronglyMeasurable_of_tendsto_ae
      (f := fun (n : ℕ) (y : Vec2) ↦
        ((n + N + 1 : ℕ) : ℝ) •
          (realPartVec (MeasureTheory.unitaryAngularFourierInv
              (solitonFourierPi P (v + ((n + N + 1 : ℕ) : ℝ)⁻¹ • ei) ω) y) -
            realPartVec (MeasureTheory.unitaryAngularFourierInv (solitonFourierPi P v ω) y)))
      (atTop : Filter ℕ) (fun n ↦ ?_) (.of_forall fun y ↦ ?_)
    · exact ((realPartVec.toContinuousLinearMap.continuous.comp
        (continuous_unitaryAngularFourierInv (hint_pi _ (hball n)))).sub
        (realPartVec.toContinuousLinearMap.continuous.comp
          (continuous_unitaryAngularFourierInv (hint_pi v hv_mem)))).const_smul
        ((n + N + 1 : ℕ) : ℝ) |>.aestronglyMeasurable
    · have hline : HasDerivAt (fun s : ℝ ↦ v + s • ei) ei 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add v
      have hdiff_at : HasFDerivAt (fun w ↦ solitonFieldPi P w ω y)
          (fderiv ℝ (fun w ↦ solitonFieldPi P w ω y) v) (v + (0 : ℝ) • ei) := by
        simpa using (hdiff_y y).1.hasFDerivAt
      have hd := hdiff_at.comp_hasDerivAt 0 hline
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      have hnat : Tendsto (fun n : ℕ ↦ (((n + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[≠] (0 : ℝ)) :=
        (tendsto_inv_atTop_nhdsGT_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1)))).mono_right
          (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)
      have hslope_eq : (fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ) •
          (realPartVec (MeasureTheory.unitaryAngularFourierInv
              (solitonFourierPi P (v + ((n + N + 1 : ℕ) : ℝ)⁻¹ • ei) ω) y) -
            realPartVec (MeasureTheory.unitaryAngularFourierInv (solitonFourierPi P v ω) y))) =
          (slope (fun s : ℝ ↦ solitonFieldPi P (v + s • ei) ω y) 0 ∘
            fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ)⁻¹) := by
        ext n
        simp only [Function.comp_apply, slope_def_module, zero_smul, add_zero,
          solitonFieldPi_def, sub_zero, inv_inv]
      rw [hslope_eq, solitonVelDerivPi_def]
      exact hslope.comp hnat
  · rw [solitonVelDerivPi_def]
    have hei_norm : ‖(EuclideanSpace.single i (1 : ℝ) : Vec2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; fin_cases i <;> simp
    calc ‖fderiv ℝ (fun w ↦ solitonFieldPi P w ω y) v (EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖fderiv ℝ (fun w ↦ solitonFieldPi P w ω y) v‖ *
            ‖(EuclideanSpace.single i (1 : ℝ) : Vec2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L_out‖ * ∫ k : Vec2, B k) * 1 :=
          mul_le_mul (hdiff_y y).2 hei_norm.le (norm_nonneg _) (by positivity)
      _ = ‖L_out‖ * ∫ k : Vec2, B k := mul_one _
private theorem tangentBasis_pi_locallyIntegrable (P : SystemParams) {v : Vec2}
    (hv : IsSubluminal v) (ω : ℝ) (j : Fin 6) :
    AEStronglyMeasurable (fun y : Vec2 ↦ (tangentBasis P v ω j).Pi y) volume ∧
      ∃ Cj : ℝ, ∀ y : Vec2, ‖(tangentBasis P v ω j).Pi y‖ ≤ Cj := by
  obtain ⟨r₀, hr₀_pos, hv_mem, hint_pi, h23⟩ := integrable_solitonFourierPi_ball P hv ω
  set s₁ := P.charge.fourier; set s₂ :=
    SchwartzMap.unitaryAngularFourierCLM P.charge.momentToSchwartz
  have hae_ne : ∀ᵐ k : Vec2 ∂volume, k ≠ 0 :=
    ae_iff.mpr (by simp)
  have hof_int : ∀ {g : Vec2 → CVec2}, Integrable g →
      AEStronglyMeasurable (fun y : Vec2 ↦ realPartVec (MeasureTheory.unitaryAngularFourierInv g y))
        volume ∧ ∃ Cg : ℝ, ∀ y : Vec2,
        ‖realPartVec (MeasureTheory.unitaryAngularFourierInv g y)‖ ≤ Cg := fun {g} hg ↦ by
    refine ⟨(realPartVec.toContinuousLinearMap.continuous.comp
      (continuous_unitaryAngularFourierInv hg)).aestronglyMeasurable,
      (2 * Real.pi) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2) * ∫ k : Vec2, ‖g k‖, fun y ↦ ?_⟩
    calc ‖realPartVec (MeasureTheory.unitaryAngularFourierInv g y)‖
        ≤ ‖MeasureTheory.unitaryAngularFourierInv g y‖ := norm_realPartVec_le _
      _ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ Vec2 : ℝ) / 2) * ∫ k : Vec2, ‖g k‖ := by
          rw [MeasureTheory.unitaryAngularFourierInv_eq_unitaryAngularFourier_neg]
          exact MeasureTheory.norm_unitaryAngularFourier_le g (-y)
  have hv1 : ‖v‖ < 1 := (isSubluminal_iff v).mp hv
  have hc₀_pos : 0 < 1 - ((1 + ‖v‖) / 2) ^ 2 := by nlinarith [norm_nonneg v]
  set c₀ := 1 - ((1 + ‖v‖) / 2) ^ 2
  have hden_le : ∀ k : Vec2, c₀ * ‖k‖ ^ 2 ≤ solitonSymbolDenom v k := fun k ↦ by
    have hle : c₀ ≤ 1 - ‖v‖ ^ 2 := by dsimp only [c₀]; nlinarith [norm_nonneg v]
    exact le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖k‖))
      (solitonSymbolDenom_ge_one_sub_norm_sq_mul v k)
  have h01 : ∀ i : Fin 2, AEStronglyMeasurable
      (fun y : Vec2 ↦ solitonNegSpatialDerivPi P v ω i y) volume ∧
      ∃ Ci : ℝ, ∀ y : Vec2, ‖solitonNegSpatialDerivPi P v ω i y‖ ≤ Ci := fun i ↦ by
    refine hof_int ?_
    refine ((s₁.integrable.norm.add s₂.integrable.norm).const_mul (c₀⁻¹ * max 1 |ω|)).mono'
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 _ i))).aestronglyMeasurable.smul
        (aestronglyMeasurable_solitonFourierPi P hv ω)) ?_
    filter_upwards [hae_ne] with k hk
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hdpos : 0 < solitonSymbolDenom v k := solitonSymbolDenom_pos hv hk
    have hpi_le : ‖solitonFourierPi P v ω k‖ ≤
        c₀⁻¹ * max 1 |ω| * (‖k‖⁻¹ * ‖s₁ k‖ + ‖k‖⁻¹ * ‖s₂ k‖) := by
      rw [solitonFourierPi_def, solitonFourierA_def, norm_smul, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hdpos.le]
      have ha : ‖Complex.I * (inner ℝ v k : ℂ)‖ ≤ ‖k‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact le_trans (abs_real_inner_le_norm v k) (mul_le_of_le_one_left hkpos.le hv1.le)
      have hd : (solitonSymbolDenom v k)⁻¹ ≤ c₀⁻¹ * (‖k‖ ^ 2)⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (mul_pos hc₀_pos (pow_pos hkpos 2)) (hden_le k)
      have hb : ‖s₁ k • leraySymbol k (ofRealVec v) - (ω : ℂ) • rotJC (s₂ k)‖ ≤
          max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) := by
        have h1 : ‖s₁ k • leraySymbol k (ofRealVec v)‖ ≤ ‖s₁ k‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            ((norm_leraySymbol_le k (ofRealVec v)).trans ((norm_ofRealVec v).trans_le hv1.le))
        have h2 : ‖(ω : ℂ) • rotJC (s₂ k)‖ ≤ max 1 |ω| * ‖s₂ k‖ := by
          rw [norm_smul, rotJC.norm_map, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (le_max_right 1 |ω|) (norm_nonneg _)
        calc ‖s₁ k • leraySymbol k (ofRealVec v) - (ω : ℂ) • rotJC (s₂ k)‖
            ≤ ‖s₁ k • leraySymbol k (ofRealVec v)‖ + ‖(ω : ℂ) • rotJC (s₂ k)‖ := norm_sub_le _ _
          _ ≤ ‖s₁ k‖ + max 1 |ω| * ‖s₂ k‖ := add_le_add h1 h2
          _ ≤ max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) := by nlinarith [le_max_left 1 |ω|, norm_nonneg (s₁ k)]
      calc ‖Complex.I * (inner ℝ v k : ℂ)‖ * ((solitonSymbolDenom v k)⁻¹ *
            ‖s₁ k • leraySymbol k (ofRealVec v) - (ω : ℂ) • rotJC (s₂ k)‖)
          ≤ ‖k‖ * (c₀⁻¹ * (‖k‖ ^ 2)⁻¹ * (max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖))) := by gcongr
        _ = c₀⁻¹ * max 1 |ω| * (‖k‖⁻¹ * ‖s₁ k‖ + ‖k‖⁻¹ * ‖s₂ k‖) := by field_simp [hkpos.ne']
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hki : |k i| ≤ ‖k‖ := PiLp.norm_apply_le k i
    change |k i| * ‖solitonFourierPi P v ω k‖ ≤ c₀⁻¹ * max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖)
    calc |k i| * ‖solitonFourierPi P v ω k‖
        ≤ ‖k‖ * (c₀⁻¹ * max 1 |ω| * (‖k‖⁻¹ * ‖s₁ k‖ + ‖k‖⁻¹ * ‖s₂ k‖)) := by gcongr
      _ = c₀⁻¹ * max 1 |ω| * (‖s₁ k‖ + ‖s₂ k‖) := by field_simp [hkpos.ne']
  have h5 : AEStronglyMeasurable (fun y : Vec2 ↦ solitonOmegaDerivPi P v ω y) volume ∧
      ∃ C5 : ℝ, ∀ y : Vec2, ‖solitonOmegaDerivPi P v ω y‖ ≤ C5 := by
    let F₁ : Vec2 → CVec2 := fun k ↦ (Complex.I * (inner ℝ v k : ℂ)) •
      ((solitonSymbolDenom v k : ℂ)⁻¹ • (-(rotJC (s₂ k))))
    let F₀ : Vec2 → CVec2 := fun k ↦ (Complex.I * (inner ℝ v k : ℂ)) •
      ((solitonSymbolDenom v k : ℂ)⁻¹ • (s₁ k • leraySymbol k (ofRealVec v)))
    have hF₁_int : Integrable F₁ volume := by
      have hmeas : AEStronglyMeasurable F₁ volume := by
        refine aestronglyMeasurable_of_continuousOn_compl_zero fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by simpa using hk
        have hdpos : 0 < solitonSymbolDenom v k := solitonSymbolDenom_pos hv hk0
        have heq : ∀ k' ∈ ({(0 : Vec2)}ᶜ : Set Vec2), (Complex.I * (inner ℝ v k' : ℂ)) •
            (((‖k'‖ ^ 2 - (inner ℝ v k') ^ 2 : ℝ) : ℂ)⁻¹ • (-(rotJC (s₂ k')))) = F₁ k' :=
          fun k' _ ↦ by simp [F₁, solitonSymbolDenom_def]
        refine (ContinuousAt.congr ?_ (eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hk)
          heq)).continuousWithinAt
        have hne_den : ((‖k‖ ^ 2 - (inner ℝ v k) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          have : ‖k‖ ^ 2 - (inner ℝ v k) ^ 2 ≠ 0 := by
            rw [← solitonSymbolDenom_def]; exact hdpos.ne'
          exact_mod_cast this
        have hden_cont : ContinuousAt
            (fun x : Vec2 ↦ ((‖x‖ ^ 2 - (inner ℝ v x) ^ 2 : ℝ) : ℂ)) k :=
          Complex.continuous_ofReal.continuousAt.comp
            ((continuous_norm.pow 2).sub
              ((continuous_const.inner continuous_id).pow 2)).continuousAt
        exact ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))).continuousAt).smul
          ((hden_cont.inv₀ hne_den).smul
            (rotJC.toContinuousLinearMap.continuous.continuousAt.comp
              s₂.continuous.continuousAt).neg)
      refine ((integrable_inv_norm_mul_schwartz s₂ (fourier_moment_zero P.charge)).const_mul
        c₀⁻¹).mono' hmeas (.of_forall fun k ↦ ?_)
      by_cases hk : k = 0
      · subst hk; simp [F₁]
      · have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
        have hdpos : 0 < solitonSymbolDenom v k := solitonSymbolDenom_pos hv hk
        dsimp only [F₁]
        rw [norm_smul, norm_smul, norm_inv, norm_neg, rotJC.norm_map, Complex.norm_real,
          Real.norm_of_nonneg hdpos.le, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have ha : |inner ℝ v k| ≤ ‖k‖ :=
          le_trans (abs_real_inner_le_norm v k) (mul_le_of_le_one_left hkpos.le hv1.le)
        have hd : (solitonSymbolDenom v k)⁻¹ ≤ c₀⁻¹ * (‖k‖ ^ 2)⁻¹ := by
          rw [← mul_inv]; exact inv_anti₀ (mul_pos hc₀_pos (pow_pos hkpos 2)) (hden_le k)
        change |inner ℝ v k| * ((solitonSymbolDenom v k)⁻¹ * ‖s₂ k‖) ≤ c₀⁻¹ * (‖k‖⁻¹ * ‖s₂ k‖)
        calc |inner ℝ v k| * ((solitonSymbolDenom v k)⁻¹ * ‖s₂ k‖)
            ≤ ‖k‖ * (c₀⁻¹ * (‖k‖ ^ 2)⁻¹ * ‖s₂ k‖) := by gcongr
          _ = c₀⁻¹ * (‖k‖⁻¹ * ‖s₂ k‖) := by field_simp [hkpos.ne']
    have hF₀_int : Integrable F₀ volume := by
      have hsub : F₀ = solitonFourierPi P v ω - (ω : ℂ) • F₁ := by
        ext k i; simp only [Pi.sub_apply, Pi.smul_apply, F₀, F₁, s₁, s₂, solitonFourierPi_def,
          solitonFourierA_def, smul_sub, smul_neg, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.neg_apply, smul_eq_mul]
        ring
      rw [hsub]; exact (hint_pi v hv_mem).sub (hF₁_int.smul (ω : ℂ))
    have hderiv_eq : ∀ y : Vec2, solitonOmegaDerivPi P v ω y =
        realPartVec (MeasureTheory.unitaryAngularFourierInv F₁ y) := fun y ↦ by
      rw [solitonOmegaDerivPi_def]
      have hfn : (fun s : ℝ ↦ solitonFieldPi P v s y) =
          fun s : ℝ ↦ realPartVec (MeasureTheory.unitaryAngularFourierInv F₀ y) +
            s • realPartVec (MeasureTheory.unitaryAngularFourierInv F₁ y) := by
        ext s
        have hdecomp : solitonFourierPi P v s = F₀ + (s : ℂ) • F₁ := by
          ext k i; simp only [Pi.add_apply, Pi.smul_apply, F₀, F₁, s₁, s₂,
            solitonFourierPi_def, solitonFourierA_def, smul_sub, smul_neg, PiLp.sub_apply,
            PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
          ring
        rw [solitonFieldPi_def, hdecomp,
          MeasureTheory.unitaryAngularFourierInv_add hF₀_int (hF₁_int.smul (s : ℂ)),
          MeasureTheory.unitaryAngularFourierInv_smul, map_add,
          show (s : ℂ) • MeasureTheory.unitaryAngularFourierInv F₁ y =
            s • MeasureTheory.unitaryAngularFourierInv F₁ y from rfl,
          realPartVec.map_smul]
      rw [hfn]
      have hd := ((hasDerivAt_id ω).smul_const
        (realPartVec (MeasureTheory.unitaryAngularFourierInv F₁ y))).const_add
        (realPartVec (MeasureTheory.unitaryAngularFourierInv F₀ y))
      simpa using hd.deriv
    simp_rw [hderiv_eq]; exact hof_int hF₁_int
  fin_cases j
  · exact h01 0
  · exact h01 1
  · exact h23 0
  · exact h23 1
  · exact ⟨aestronglyMeasurable_zero, 0, fun _ ↦ by simp⟩
  · exact h5

/-- Non-vacuity witness: for any system parameters, subluminal velocity `v`, and angular velocity
`ω`, there exists a nonzero phase state in the transversal subspace `𝒵_{v, ω}`. -/
theorem exists_nonzero_isTransversal (P : SystemParams) {v : Vec2} (hv : IsSubluminal v)
    (ω : ℝ) : ∃ Z : PhaseState, Z ≠ 0 ∧ IsTransversal P v ω Z := by
  let bump : ℝ → Vec2 → ℝ := fun c x ↦
    (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump c) (‖x‖ ^ 2)
  have hbump_cont : ∀ c : ℝ, Continuous (bump c) := fun c ↦
    (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump c).continuous.comp
      (continuous_norm.pow 2)
  have hbump_supp : ∀ c : ℝ, HasCompactSupport (bump c) := fun c ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Vec2) (Real.sqrt (max (c + 1 / 2) 0))) fun x hx ↦ ?_
    simp only [Function.mem_support, bump] at hx
    have hlt : ‖‖x‖ ^ 2 - c‖ < 1 / 2 := by
      by_contra hge; push Not at hge
      exact hx ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump c).zero_of_le_dist
        (by simpa [Real.dist_eq] using hge))
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Real.norm_eq_abs, abs_lt] at hlt
    exact Real.le_sqrt_of_sq_le (le_max_of_le_left (by linarith))
  let A : Fin 7 → Vec2 → Vec2 := fun i x ↦ WithLp.toLp 2 ![bump (2 * (i : ℝ) + 2) x, 0]
  have hA_cont : ∀ i : Fin 7, Continuous (A i) := fun i ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      fin_cases j; exacts [hbump_cont _, continuous_const])
  have hA_supp : ∀ i : Fin 7, HasCompactSupport (A i) := fun i ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (hbump_supp (2 * (i : ℝ) + 2)).isCompact fun x hx ↦ subset_tsupport _ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; ext j; fin_cases j <;> simp [A, h0]
  have hInt : ∀ (i : Fin 7) (j : Fin 6),
      Integrable (fun x : Vec2 ↦ inner ℝ (A i x) ((tangentBasis P v ω j).Pi x)) volume := by
    intro i j
    obtain ⟨hmeas, Cj, hCj⟩ := tangentBasis_pi_locallyIntegrable P hv ω j
    have hA_int : Integrable (fun x : Vec2 ↦ ‖A i x‖) volume :=
      (hA_cont i).norm.integrable_of_hasCompactSupport (hA_supp i).norm
    refine (hA_int.const_mul (max Cj 0)).mono' ((hA_cont i).aestronglyMeasurable.inner hmeas)
      (.of_forall fun x ↦ ?_)
    change ‖inner ℝ (A i x) ((tangentBasis P v ω j).Pi x)‖ ≤ max Cj 0 * ‖A i x‖
    calc ‖inner ℝ (A i x) ((tangentBasis P v ω j).Pi x)‖
        ≤ ‖A i x‖ * ‖(tangentBasis P v ω j).Pi x‖ := norm_inner_le_norm _ _
      _ ≤ ‖A i x‖ * max Cj 0 := mul_le_mul_of_nonneg_left ((hCj x).trans (le_max_left Cj 0))
          (norm_nonneg _)
      _ = max Cj 0 * ‖A i x‖ := mul_comm _ _
  let Y : (Fin 7 → ℝ) → PhaseState := fun c ↦ ⟨∑ i : Fin 7, c i • A i, 0, 0, 0, 0, 0⟩
  let T : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun c j ↦ ∑ i : Fin 7, c i * ∫ x : Vec2,
      inner ℝ (A i x) ((tangentBasis P v ω j).Pi x)
      map_add' := fun c₁ c₂ ↦ by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker : T.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc_mem, hc_ne⟩ := (Submodule.ne_bot_iff T.ker).mp hker
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
  refine ⟨Y c, ?_, fun j ↦ ?_⟩
  · intro hZ0
    let x₀ : Vec2 := EuclideanSpace.single 0 (Real.sqrt (2 * (i₀ : ℝ) + 2))
    have hx₀_sq : ‖x₀‖ ^ 2 = 2 * (i₀ : ℝ) + 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      suffices Real.sqrt (2 * (i₀ : ℝ) + 2) ^ 2 = 2 * (i₀ : ℝ) + 2 by simpa [x₀]
      exact Real.sq_sqrt (by positivity)
    have hval : (Y c).A x₀ 0 = c i₀ := by
      have hsum : (∑ i : Fin 7, c i • A i) x₀ 0 = ∑ i : Fin 7, (c i • A i x₀) 0 := by
        simp [Finset.sum_apply]
      rw [show (Y c).A = ∑ i : Fin 7, c i • A i from rfl, hsum, Finset.sum_eq_single i₀]
      · have hone : bump (2 * (i₀ : ℝ) + 2) x₀ = 1 :=
          (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump _).one_of_mem_closedBall
            (by simp [hx₀_sq])
        simp [A, hone]
      · intro i _ hi
        have hdist : 1 / 2 ≤ |‖x₀‖ ^ 2 - (2 * (i : ℝ) + 2)| := by
          rw [hx₀_sq]
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
          · have : (i : ℝ) + 1 ≤ (i₀ : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · have : (i₀ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonpos (by linarith)]; linarith
        have hzero : bump (2 * (i : ℝ) + 2) x₀ = 0 :=
          (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump _).zero_of_le_dist
            (by simpa [Real.dist_eq] using hdist)
        simp [A, hzero]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    have hz : (Y c).A x₀ 0 = 0 := by rw [hZ0]; simp
    exact hi₀ (hval.symm.trans hz)
  · rw [isSympOrth_iff, symplecticForm_def]
    simp only [Y, Pi.zero_apply, inner_zero_left, integral_zero, add_zero, zero_mul, sub_zero]
    have hfn : (fun x : Vec2 ↦ inner ℝ ((∑ i : Fin 7, c i • A i) x)
        ((tangentBasis P v ω j).Pi x)) =
        fun x : Vec2 ↦ ∑ i : Fin 7, c i * inner ℝ (A i x) ((tangentBasis P v ω j).Pi x) := by
      ext x
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext i; ring
    have hsum_int : ∀ s : Finset (Fin 7),
        Integrable (fun x : Vec2 ↦ ∑ i ∈ s, c i * inner ℝ (A i x) ((tangentBasis P v ω j).Pi x))
          volume ∧
        (∫ x : Vec2, ∑ i ∈ s, c i * inner ℝ (A i x) ((tangentBasis P v ω j).Pi x)) =
          ∑ i ∈ s, ∫ x : Vec2, c i * inner ℝ (A i x) ((tangentBasis P v ω j).Pi x) := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨((hInt a j).const_mul (c a)).add ih.1,
          (integral_add ((hInt a j).const_mul (c a)) ih.1).trans (by rw [ih.2])⟩
    rw [hfn, (hsum_int Finset.univ).2]
    have hsum_eq : (∑ i : Fin 7, ∫ x : Vec2, c i * inner ℝ (A i x) ((tangentBasis P v ω j).Pi x)) =
        T c j := Finset.sum_congr rfl fun i _ ↦ integral_const_mul (c i) _
    exact hsum_eq.trans (congrFun (LinearMap.mem_ker.mp hc_mem) j)

end SymplecticStructure

/-! ### Weak linearized evolution equation -/

section LinearizedEvolution

/-- Weak phase-space solution predicate for `Ẋ = L_{v, u, ω} X` in `ℰ_β`. -/
def IsLinearizedSolution (P : SystemParams) (β : ℝ) (v u : Vec2) (ω : ℝ)
    (X : ℝ → PhaseState) : Prop :=
  (∀ t : ℝ, MemWeightedPhaseSpace β (X t)) ∧
  (∀ t₀ : ℝ, Filter.Tendsto (fun t : ℝ ↦ phaseNorm β (X t - X t₀)) (𝓝 t₀) (𝓝 0)) ∧
  (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
    HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((X s).A x) (φ x))
      ((∫ x : Vec2, inner ℝ ((X t).Pi x) (φ x)) -
        ∫ x : Vec2, inner ℝ ((X t).A x) (fderiv ℝ φ x u)) t) ∧
  (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
    HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((X s).Pi x) (φ x))
      ((-(∑ j : Fin 2, ∫ x : Vec2, inner ℝ (weakPartial j (X t).A x)
          (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))))) -
        (∫ x : Vec2, inner ℝ ((X t).Pi x) (fderiv ℝ φ x u)) +
        (∫ x : Vec2, inner ℝ (lerayProjectVec2 (fun y : Vec2 ↦ P.mass⁻¹ •
          (P.charge.ρ y • ((X t).p - ∫ z : Vec2, P.charge.ρ z • (X t).A z))) x) (φ x)) -
        (P.inertia⁻¹ * ((X t).M +
          ∫ z : Vec2, inner ℝ ((X t).A z) (rotJ (P.charge.momentField z)))) *
          (∫ x : Vec2, inner ℝ (rotJ (P.charge.momentField x)) (φ x)) +
        ∫ x : Vec2, inner ℝ (linearizedB P v ω (X t).q x) (φ x)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).q)
    (P.mass⁻¹ • ((X t).p - ∫ x : Vec2, P.charge.ρ x • (X t).A x) -
      (ω / P.mass) • rotJ (matMulVec2 (staticMatP P v) (X t).q)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).p)
    (linearizedBStar P v ω (X t).A - matMulVec2 (linearizedG P v ω) (X t).q -
      (P.inertia⁻¹ * inner ℝ (X t).q (matMulVec2 (staticMatP P v) (rotJ v))) •
        matMulVec2 (staticMatP P v) (rotJ v) -
      (ω / P.mass) • matMulVec2 (staticMatP P v) (rotJ (X t).p) +
      (P.inertia⁻¹ * (X t).M) • matMulVec2 (staticMatP P v) (rotJ v)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).φ)
    (P.inertia⁻¹ * ((X t).M +
      ∫ x : Vec2, inner ℝ ((X t).A x) (rotJ (P.charge.momentField x)) -
      inner ℝ (matMulVec2 (staticMatP P v) (rotJ v)) (X t).q)) t) ∧
  (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).M) 0 t)
theorem isLinearizedSolution_iff (P : SystemParams) (β : ℝ) (v u : Vec2) (ω : ℝ)
    (X : ℝ → PhaseState) : IsLinearizedSolution P β v u ω X ↔
      (∀ t : ℝ, MemWeightedPhaseSpace β (X t)) ∧
      (∀ t₀ : ℝ, Filter.Tendsto (fun t : ℝ ↦ phaseNorm β (X t - X t₀)) (𝓝 t₀) (𝓝 0)) ∧
      (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((X s).A x) (φ x))
          ((∫ x : Vec2, inner ℝ ((X t).Pi x) (φ x)) -
            ∫ x : Vec2, inner ℝ ((X t).A x) (fderiv ℝ φ x u)) t) ∧
      (∀ (φ : Vec2 → Vec2), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ ∫ x : Vec2, inner ℝ ((X s).Pi x) (φ x))
          ((-(∑ j : Fin 2, ∫ x : Vec2, inner ℝ (weakPartial j (X t).A x)
              (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))))) -
            (∫ x : Vec2, inner ℝ ((X t).Pi x) (fderiv ℝ φ x u)) +
            (∫ x : Vec2, inner ℝ (lerayProjectVec2 (fun y : Vec2 ↦ P.mass⁻¹ •
              (P.charge.ρ y • ((X t).p - ∫ z : Vec2, P.charge.ρ z • (X t).A z))) x) (φ x)) -
            (P.inertia⁻¹ * ((X t).M +
              ∫ z : Vec2, inner ℝ ((X t).A z) (rotJ (P.charge.momentField z)))) *
              (∫ x : Vec2, inner ℝ (rotJ (P.charge.momentField x)) (φ x)) +
            ∫ x : Vec2, inner ℝ (linearizedB P v ω (X t).q x) (φ x)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).q)
        (P.mass⁻¹ • ((X t).p - ∫ x : Vec2, P.charge.ρ x • (X t).A x) -
          (ω / P.mass) • rotJ (matMulVec2 (staticMatP P v) (X t).q)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).p)
        (linearizedBStar P v ω (X t).A - matMulVec2 (linearizedG P v ω) (X t).q -
          (P.inertia⁻¹ * inner ℝ (X t).q (matMulVec2 (staticMatP P v) (rotJ v))) •
            matMulVec2 (staticMatP P v) (rotJ v) -
          (ω / P.mass) • matMulVec2 (staticMatP P v) (rotJ (X t).p) +
          (P.inertia⁻¹ * (X t).M) • matMulVec2 (staticMatP P v) (rotJ v)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).φ)
        (P.inertia⁻¹ * ((X t).M +
          ∫ x : Vec2, inner ℝ ((X t).A x) (rotJ (P.charge.momentField x)) -
          inner ℝ (matMulVec2 (staticMatP P v) (rotJ v)) (X t).q)) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (X s).M) 0 t) := by rfl

/-- Unconditional non-vacuity witness: `t ↦ 0` is a weak linearized solution in `ℰ_β`. -/
theorem isLinearizedSolution_zero (P : SystemParams) (β : ℝ) (v u : Vec2) (ω : ℝ) :
    IsLinearizedSolution P β v u ω (fun _ ↦ 0) := by
  have hgrad0 : weakGrad (0 : Vec2 → Vec2) =ᵐ[volume] 0 := by
    filter_upwards [weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 0),
      weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero 1)] with x hx0 hx1
    rw [weakGrad_def, hx0, hx1]; rfl
  have hmem0 : MemWeightedPhaseSpace β 0 := by
    rw [memWeightedPhaseSpace_iff, memWeightedFieldSpace_iff]
    refine ⟨isWeakDivFree_zero, isWeakDivFree_zero, ⟨0, hasWeakPartial_zero 0⟩,
      ⟨0, hasWeakPartial_zero 1⟩, ?_, HasCompactSupport.zero.memPolyWeightedL2 continuous_const β⟩
    exact (HasCompactSupport.zero.memPolyWeightedL2 continuous_const β).congr_ae hgrad0.symm
  refine ⟨fun _ ↦ hmem0, fun t₀ ↦ by simp, fun φ _ _ t ↦ ?_, fun φ _ _ t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have hwp : ∀ j : Fin 2,
        ∫ x : Vec2, inner ℝ (weakPartial j (0 : Vec2 → Vec2) x)
          (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ))) = 0 := fun j ↦ by
      have hae : (fun x : Vec2 ↦ inner ℝ (weakPartial j (0 : Vec2 → Vec2) x)
          (fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)))) =ᵐ[volume] 0 := by
        filter_upwards [weakPartial_ae_eq_of_hasWeakPartial (hasWeakPartial_zero j)] with x hx
        simp [hx]
      rw [integral_congr_ae hae]; simp
    have hler0 : ∀ x : Vec2, lerayProjectVec2 (fun _ : Vec2 ↦ (0 : Vec2)) x = 0 :=
      lerayProjectVec2_zero
    simp [PhaseState.zero_A, PhaseState.zero_Pi, PhaseState.zero_q, PhaseState.zero_M,
      hwp, hler0, linearizedB_zero]
    simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : Vec2)
  · simpa using hasDerivAt_const t (0 : Vec2)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

end LinearizedEvolution

/-! ### Laplace-parameterized spectral matrices and dispersion matrix -/

section SpectralMatrix
/-- Laplace-extended spectral matrix `F(λ)`. -/
def specMatF (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦
    ∫ k : Vec2, (((k j * k l * ‖gradFourierReal P.charge k‖ ^ 2 : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k)
theorem specMatF_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specMatF P v lam =
    Matrix.of fun j l ↦
    ∫ k : Vec2, (((k j * k l * ‖gradFourierReal P.charge k‖ ^ 2 : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k) := by rfl
/-- Laplace-extended spectral matrix `V(λ)`. -/
def specMatV (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦
    ∫ k : Vec2, (((inner ℝ v (rotJ k) * (P.charge.fourierReal k) ^ 2 * k j * k l : ℝ) : ℂ) /
      (((‖k‖ ^ 2 : ℝ) : ℂ) * laplaceWaveSymbol v lam k))
theorem specMatV_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specMatV P v lam =
    Matrix.of fun j l ↦
    ∫ k : Vec2, (((inner ℝ v (rotJ k) * (P.charge.fourierReal k) ^ 2 * k j * k l : ℝ) : ℂ) /
      (((‖k‖ ^ 2 : ℝ) : ℂ) * laplaceWaveSymbol v lam k)) := by rfl
/-- Laplace-extended spectral matrix `N(λ)`. -/
def specMatN (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦ ∫ k : Vec2,
    (((inner ℝ v (rotJ k) * P.charge.fourierReal k * k j *
      gradFourierReal P.charge k l : ℝ) : ℂ) / laplaceWaveSymbol v lam k)
theorem specMatN_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specMatN P v lam =
    Matrix.of fun j l ↦
    ∫ k : Vec2, (((inner ℝ v (rotJ k) * P.charge.fourierReal k * k j *
      gradFourierReal P.charge k l : ℝ) : ℂ) / laplaceWaveSymbol v lam k) := by rfl
/-- Laplace-extended spectral matrix `P(λ)`. -/
def specMatP (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦
    ∫ k : Vec2, (((k l * gradFourierReal P.charge k j * P.charge.fourierReal k : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k)
theorem specMatP_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specMatP P v lam =
    Matrix.of fun j l ↦
    ∫ k : Vec2, (((k l * gradFourierReal P.charge k j * P.charge.fourierReal k : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k) := by rfl
/-- Laplace-extended spectral matrix `Q(λ)`. -/
def specMatQ (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦ ∫ k : Vec2,
    ((((‖v‖ ^ 2 * ‖k‖ ^ 2 - (inner ℝ v k) ^ 2) * k l * k j *
      (P.charge.fourierReal k) ^ 2 : ℝ) : ℂ) /
      (((‖k‖ ^ 2 : ℝ) : ℂ) * laplaceWaveSymbol v lam k))
theorem specMatQ_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specMatQ P v lam =
    Matrix.of fun j l ↦
    ∫ k : Vec2, ((((‖v‖ ^ 2 * ‖k‖ ^ 2 - (inner ℝ v k) ^ 2) * k l * k j *
      (P.charge.fourierReal k) ^ 2 : ℝ) : ℂ) /
      (((‖k‖ ^ 2 : ℝ) : ℂ) * laplaceWaveSymbol v lam k)) := by rfl
/-- Laplace-extended spectral matrix `U(λ)`. -/
def specMatU (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j l ↦ ∫ k : Vec2,
    ((((if j = l then ‖k‖ ^ 2 - k j ^ 2 else -(k j * k l)) *
      (P.charge.fourierReal k) ^ 2 : ℝ) : ℂ) /
      (((‖k‖ ^ 2 : ℝ) : ℂ) * laplaceWaveSymbol v lam k))
theorem specMatU_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specMatU P v lam =
    Matrix.of fun j l ↦
    ∫ k : Vec2, ((((if j = l then ‖k‖ ^ 2 - k j ^ 2 else -(k j * k l)) *
      (P.charge.fourierReal k) ^ 2 : ℝ) : ℂ) /
      (((‖k‖ ^ 2 : ℝ) : ℂ) * laplaceWaveSymbol v lam k)) := by rfl
/-- Difference matrix `P̌(λ) = P(0) - P(λ)`. -/
def breveMatP (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  specMatP P v 0 - specMatP P v lam
theorem breveMatP_def (P : SystemParams) (v : Vec2) (lam : ℂ) :
    breveMatP P v lam = specMatP P v 0 - specMatP P v lam := by rfl
/-- Difference matrix `Q̌(λ) = Q(0) - Q(λ)`. -/
def breveMatQ (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  specMatQ P v 0 - specMatQ P v lam
theorem breveMatQ_def (P : SystemParams) (v : Vec2) (lam : ℂ) :
    breveMatQ P v lam = specMatQ P v 0 - specMatQ P v lam := by rfl
/-- Difference matrix `F̌(λ) = F(0) - F(λ)`. -/
def breveMatF (P : SystemParams) (v : Vec2) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  specMatF P v 0 - specMatF P v lam
theorem breveMatF_def (P : SystemParams) (v : Vec2) (lam : ℂ) :
    breveMatF P v lam = specMatF P v 0 - specMatF P v lam := by rfl
@[simp] theorem breveMatP_zero (P : SystemParams) (v : Vec2) :
    breveMatP P v 0 = 0 := by rw [breveMatP_def, sub_self]
@[simp] theorem breveMatQ_zero (P : SystemParams) (v : Vec2) :
    breveMatQ P v 0 = 0 := by rw [breveMatQ_def, sub_self]
@[simp] theorem breveMatF_zero (P : SystemParams) (v : Vec2) :
    breveMatF P v 0 = 0 := by rw [breveMatF_def, sub_self]
/-- Spectral vector `f(λ) = ∫ (ρ̂(k) / D̂(λ, k)) J ∇ρ̂(k) dk`. -/
def specVecF (P : SystemParams) (v : Vec2) (lam : ℂ) (j : Fin 2) : ℂ :=
  ∫ k : Vec2, (((P.charge.fourierReal k * rotJ (gradFourierReal P.charge k) j : ℝ) : ℂ) /
    laplaceWaveSymbol v lam k)
theorem specVecF_def (P : SystemParams) (v : Vec2) (lam : ℂ) (j : Fin 2) : specVecF P v lam j =
    ∫ k : Vec2, (((P.charge.fourierReal k * rotJ (gradFourierReal P.charge k) j : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k) := by rfl
/-- Spectral vector `h(λ) = ∫ (‖∇ρ̂(k)‖² / D̂(λ, k)) k dk`. -/
def specVecH (P : SystemParams) (v : Vec2) (lam : ℂ) (j : Fin 2) : ℂ :=
  ∫ k : Vec2, (((‖gradFourierReal P.charge k‖ ^ 2 * k j : ℝ) : ℂ) / laplaceWaveSymbol v lam k)
theorem specVecH_def (P : SystemParams) (v : Vec2) (lam : ℂ) (j : Fin 2) : specVecH P v lam j =
    ∫ k : Vec2, (((‖gradFourierReal P.charge k‖ ^ 2 * k j : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k) := by rfl
/-- Scalar spectral integral `ϰ(λ) = ∫ ‖∇ρ̂(k)‖² / D̂(λ, k) dk`. -/
def specVarkappa (P : SystemParams) (v : Vec2) (lam : ℂ) : ℂ :=
  ∫ k : Vec2, (((‖gradFourierReal P.charge k‖ ^ 2 : ℝ) : ℂ) / laplaceWaveSymbol v lam k)
theorem specVarkappa_def (P : SystemParams) (v : Vec2) (lam : ℂ) : specVarkappa P v lam =
    ∫ k : Vec2, (((‖gradFourierReal P.charge k‖ ^ 2 : ℝ) : ℂ) /
      laplaceWaveSymbol v lam k) := by rfl
/-- Rotational spectral denominator `κ(λ) = I + ϰ(λ)`. -/
def specKappa (P : SystemParams) (v : Vec2) (lam : ℂ) : ℂ :=
  (P.inertia : ℂ) + specVarkappa P v lam
theorem specKappa_def (P : SystemParams) (v : Vec2) (lam : ℂ) :
    specKappa P v lam = (P.inertia : ℂ) + specVarkappa P v lam := by rfl
/-- Main block `A(λ)` of the Laplace-parameterized dispersion matrix `ℳ(λ)`. -/
def spectralMatrixA (P : SystemParams) (v : Vec2) (ω : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  breveMatQ P v lam + ((ω ^ 2 : ℝ) : ℂ) • breveMatF P v lam +
    (lam ^ 2) • ((P.mass : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + specMatU P v lam) +
    ((ω : ℂ) * lam) • (breveMatP P v lam * rotJMatC + rotJMatC * breveMatP P v lam) +
    (Complex.I * lam) • (rotJMatC * specMatV P v lam - specMatV P v lam * rotJMatC)
theorem spectralMatrixA_def (P : SystemParams) (v : Vec2) (ω : ℝ) (lam : ℂ) :
    spectralMatrixA P v ω lam =
      breveMatQ P v lam + ((ω ^ 2 : ℝ) : ℂ) • breveMatF P v lam +
        (lam ^ 2) • ((P.mass : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + specMatU P v lam) +
        ((ω : ℂ) * lam) • (breveMatP P v lam * rotJMatC + rotJMatC * breveMatP P v lam) +
        (Complex.I * lam) • (rotJMatC * specMatV P v lam - specMatV P v lam * rotJMatC) := by rfl
/-- Rank-one rotational coupling block `B(λ)` of the dispersion matrix `ℳ(λ)`. -/
def spectralMatrixB (P : SystemParams) (v : Vec2) (ω : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let pJv := (breveMatP P v lam).mulVec (rotJMatC.mulVec (fun j ↦ (v j : ℂ)))
  let w : Fin 2 → ℂ := fun j ↦
    Complex.I * lam * specVecF P v lam j - Complex.I * (ω : ℂ) * specVecH P v lam j - pJv j
  let u : Fin 2 → ℂ := fun l ↦
    Complex.I * lam * specVecF P v lam l + Complex.I * (ω : ℂ) * specVecH P v lam l - pJv l
  Matrix.of fun j l ↦ (specKappa P v lam)⁻¹ * (w j * u l)
theorem spectralMatrixB_def (P : SystemParams) (v : Vec2) (ω : ℝ) (lam : ℂ) :
    spectralMatrixB P v ω lam =
      let pJv := (breveMatP P v lam).mulVec (rotJMatC.mulVec (fun j ↦ (v j : ℂ)))
      let w : Fin 2 → ℂ := fun j ↦
        Complex.I * lam * specVecF P v lam j - Complex.I * (ω : ℂ) * specVecH P v lam j - pJv j
      let u : Fin 2 → ℂ := fun l ↦
        Complex.I * lam * specVecF P v lam l + Complex.I * (ω : ℂ) * specVecH P v lam l - pJv l
      Matrix.of fun j l ↦ (specKappa P v lam)⁻¹ * (w j * u l) := by rfl
/-- Laplace-parameterized spectral dispersion matrix `ℳ(λ) = A(λ) + B(λ)`. -/
def spectralMatrix (P : SystemParams) (v : Vec2) (ω : ℝ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  spectralMatrixA P v ω lam + spectralMatrixB P v ω lam
theorem spectralMatrix_def (P : SystemParams) (v : Vec2) (ω : ℝ) (lam : ℂ) :
    spectralMatrix P v ω lam = spectralMatrixA P v ω lam + spectralMatrixB P v ω lam := by rfl
/-- Imaginary-axis spectral non-degeneracy condition: for every `μ ≠ 0`, `ℳ(i μ + 0)` exists
and has nonzero determinant. -/
def SatisfiesSpectralCondition (P : SystemParams) (v : Vec2) (ω : ℝ) : Prop :=
  ∀ μ : ℝ, μ ≠ 0 → ∃ M_lim : Matrix (Fin 2) (Fin 2) ℂ,
    Filter.Tendsto (fun ε : ℝ ↦ spectralMatrix P v ω (Complex.I * (μ : ℂ) + (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 M_lim) ∧ M_lim.det ≠ 0

theorem satisfiesSpectralCondition_iff (P : SystemParams) (v : Vec2) (ω : ℝ) :
    SatisfiesSpectralCondition P v ω ↔
      ∀ μ : ℝ, μ ≠ 0 → ∃ M_lim : Matrix (Fin 2) (Fin 2) ℂ,
        Filter.Tendsto (fun ε : ℝ ↦ spectralMatrix P v ω (Complex.I * (μ : ℂ) + (ε : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 M_lim) ∧ M_lim.det ≠ 0 := by rfl
theorem specMatP_zero_apply (P : SystemParams) (v : Vec2) (j l : Fin 2) :
    specMatP P v 0 j l = (staticMatP P v j l : ℂ) := by
  rw [specMatP_def, staticMatP_def, Matrix.of_apply, Matrix.of_apply]
  simp_rw [laplaceWaveSymbol_zero, ← Complex.ofReal_div]; exact integral_ofReal
theorem specMatF_zero_apply (P : SystemParams) (v : Vec2) (j l : Fin 2) :
    specMatF P v 0 j l = (staticMatF P v j l : ℂ) := by
  rw [specMatF_def, staticMatF_def, Matrix.of_apply, Matrix.of_apply]
  simp_rw [laplaceWaveSymbol_zero, ← Complex.ofReal_div]; exact integral_ofReal
theorem specMatQ_zero_apply (P : SystemParams) (v : Vec2) (j l : Fin 2) :
    specMatQ P v 0 j l = (staticMatQ P v j l : ℂ) := by
  rw [specMatQ_def, staticMatQ_def, Matrix.of_apply, Matrix.of_apply]
  simp_rw [laplaceWaveSymbol_zero, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  exact integral_ofReal
/-- At `λ = 0` and subluminal velocity `v`, `Re κ(0) > 0`. -/
theorem specKappa_zero_re_pos (P : SystemParams) {v : Vec2} (hv : IsSubluminal v) :
    0 < (specKappa P v 0).re := by
  rw [specKappa_def, specVarkappa_def]
  simp_rw [laplaceWaveSymbol_zero, ← Complex.ofReal_div]
  rw [show (∫ k : Vec2, ((‖gradFourierReal P.charge k‖ ^ 2 / solitonSymbolDenom v k : ℝ) : ℂ)) =
    ((∫ k : Vec2, ‖gradFourierReal P.charge k‖ ^ 2 / solitonSymbolDenom v k : ℝ) : ℂ) from
    integral_ofReal]
  simp only [Complex.add_re, Complex.ofReal_re]
  have hint : 0 ≤ ∫ k : Vec2, ‖gradFourierReal P.charge k‖ ^ 2 / solitonSymbolDenom v k :=
    integral_nonneg fun k ↦ div_nonneg (sq_nonneg _)
      (solitonSymbolDenom_nonneg ((isSubluminal_iff v).mp hv).le k)
  linarith [P.inertia_pos]
/-- By oddness of `k ↦ ‖∇ρ̂(k)‖² k_j / D̂₀(v, k)`, the spectral vector `h(0)` vanishes. -/
@[simp] theorem specVecH_zero (P : SystemParams) (v : Vec2) : specVecH P v 0 = 0 := by
  ext j; rw [specVecH_def]; simp_rw [laplaceWaveSymbol_zero, ← Complex.ofReal_div]
  rw [show (∫ k : Vec2, ((‖gradFourierReal P.charge k‖ ^ 2 * k j /
      solitonSymbolDenom v k : ℝ) : ℂ)) =
    ((∫ k : Vec2, ‖gradFourierReal P.charge k‖ ^ 2 * k j /
      solitonSymbolDenom v k : ℝ) : ℂ) from integral_ofReal,
    Pi.zero_apply, Complex.ofReal_eq_zero]
  let g : Vec2 → ℝ := fun k ↦ ‖gradFourierReal P.charge k‖ ^ 2 * k j / solitonSymbolDenom v k
  change ∫ k : Vec2, g k = 0
  have hcomp : ∫ k : Vec2, g (-k) = ∫ k : Vec2, g k := MeasureTheory.integral_neg_eq_self g volume
  have hneg : (fun k : Vec2 ↦ g (-k)) = fun k : Vec2 ↦ -g k := by
    ext k; simp only [g, gradFourierReal_neg, norm_neg, PiLp.neg_apply, solitonSymbolDenom_neg_freq]
    ring
  rw [hneg, integral_neg] at hcomp; linarith
/-- At `λ = 0`, the spectral dispersion matrix `ℳ(0)` vanishes identically. -/
@[simp] theorem spectralMatrix_zero (P : SystemParams) (v : Vec2) (ω : ℝ) :
    spectralMatrix P v ω 0 = 0 := by
  have hA : spectralMatrixA P v ω 0 = 0 := by rw [spectralMatrixA_def]; simp
  have hB : spectralMatrixB P v ω 0 = 0 := by rw [spectralMatrixB_def]; ext j l; simp
  rw [spectralMatrix_def, hA, hB, add_zero]

end SpectralMatrix

end MaxwellLorentz
