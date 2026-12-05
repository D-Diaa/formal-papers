module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Foundations for Pseudo-Euclidean Conformal Maps and Dirac-Projective Cone

Foundational signed-norm calculus, pseudo-Euclidean and 4D ultrahyperbolic Laplacians,
pseudo-gradients, pseudo-conformal regularity (`IsPseudoConformalOn`), pseudo-orthogonal
groups (`IsPseudoOrthMatrix`, `IsPseudoAntiOrthMatrix`, `IsOPlusMinus33`), and the
Dirac-projective cone embedding `dpcCone : ℝ^{2,2} → ℝ^{3,3}`.

## Main declarations

- `PseudoEuclidean.signedNormSq`, `PseudoEuclidean.e42NormSq`, `PseudoEuclidean.e33Sign`,
  `PseudoEuclidean.e33Inner`, `PseudoEuclidean.e33NormSq`,
  `PseudoEuclidean.fderiv_signedNormSq_apply`
- `PseudoEuclidean.pseudoEuclLaplacian`, `PseudoEuclidean.ultrahyperbolicLaplacian`,
  `PseudoEuclidean.pseudoEuclLaplacian_const`, `PseudoEuclidean.pseudoEuclLaplacian_add`,
  `PseudoEuclidean.pseudoEuclLaplacian_smul`,
  `PseudoEuclidean.fderiv_fderiv_single_eq_iteratedDeriv_two`,
  `PseudoEuclidean.fderiv_fderiv_single_eq_iteratedDeriv_two_update`,
  `PseudoEuclidean.pseudoEuclLaplacian_eq_sum_iteratedDeriv_two`
- `PseudoEuclidean.pseudoGrad`, `PseudoEuclidean.signedInner_pseudoGrad_left`,
  `PseudoEuclidean.signedInner_pseudoGrad_right`
- `PseudoEuclidean.IsPseudoConformalOn`, `PseudoEuclidean.IsPseudoConformalOn.bijective_fderiv`,
  `PseudoEuclidean.IsPseudoConformalOn.isUnit_fderiv`,
  `PseudoEuclidean.IsPseudoConformalOn.contDiffOn_lam`,
  `PseudoEuclidean.IsPseudoConformalOn.contDiffOn_two_lam`
- `PseudoEuclidean.IsPseudoOrthMatrix`, `PseudoEuclidean.IsPseudoAntiOrthMatrix`,
  `PseudoEuclidean.IsOPlusMinus33`, `PseudoEuclidean.isUnit_det_of_isOPlusMinus33`,
  `PseudoEuclidean.isOPlusMinus33_iff_e33Inner`
- `PseudoEuclidean.dpcCone`, `PseudoEuclidean.e33NormSq_dpcCone`,
  `PseudoEuclidean.e33Inner_dpcCone`, `PseudoEuclidean.dpcCone_zero_add_five`
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix

namespace PseudoEuclidean

section SignedNorms

/-- Signed squared norm `⟨x, x⟩_ε` on `Fin m → ℝ` for any weight vector `ε`. -/
def signedNormSq {m : ℕ} (ε : Fin m → ℝ) (x : Fin m → ℝ) : ℝ := signedInner ε x x

/-- Definitional unfolding of `PseudoEuclidean.signedNormSq`. -/
theorem signedNormSq_def {m : ℕ} (ε : Fin m → ℝ) (x : Fin m → ℝ) :
    signedNormSq ε x = signedInner ε x x := rfl

/-- Coordinate sum formula for `PseudoEuclidean.signedNormSq`. -/
@[simp, grind =] theorem signedNormSq_apply {m : ℕ} (ε : Fin m → ℝ) (x : Fin m → ℝ) :
    signedNormSq ε x = ∑ i : Fin m, ε i * x i ^ 2 := by
  simp only [signedNormSq_def, signedInner_apply, sq, mul_assoc]

/-- Signed squared norm of zero vanishes. -/
theorem signedNormSq_zero {m : ℕ} (ε : Fin m → ℝ) : signedNormSq ε 0 = 0 := by simp

/-- Negation invariance of `PseudoEuclidean.signedNormSq`. -/
theorem signedNormSq_neg {m : ℕ} (ε : Fin m → ℝ) (x : Fin m → ℝ) :
    signedNormSq ε (-x) = signedNormSq ε x := by simp

/-- Quadratic homogeneity of `PseudoEuclidean.signedNormSq`. -/
theorem signedNormSq_smul {m : ℕ} (ε : Fin m → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    signedNormSq ε (c • x) = c ^ 2 * signedNormSq ε x := by
  simp only [signedNormSq_def, signedInner_smul_left, signedInner_smul_right]; ring

/-- Polarization expansion of `signedNormSq ε (x + y)`. -/
theorem signedNormSq_add {m : ℕ} (ε : Fin m → ℝ) (x y : Fin m → ℝ) :
    signedNormSq ε (x + y) = signedNormSq ε x + 2 * signedInner ε x y + signedNormSq ε y := by
  simp only [signedNormSq_def, signedInner_add_left, signedInner_add_right,
    signedInner_comm ε y x]; ring

/-- Polarization expansion of `signedNormSq ε (x - y)`. -/
theorem signedNormSq_sub {m : ℕ} (ε : Fin m → ℝ) (x y : Fin m → ℝ) :
    signedNormSq ε (x - y) = signedNormSq ε x - 2 * signedInner ε x y + signedNormSq ε y := by
  simp only [signedNormSq_def, signedInner_sub_left, signedInner_sub_right,
    signedInner_comm ε y x]; ring

/-- Neutral four-space `E_2^4` signed squared norm `x₀² + x₁² - x₂² - x₃²`. -/
def e42NormSq (x : Fin 4 → ℝ) : ℝ := signedNormSq e42Sign x

/-- Definitional unfolding of `PseudoEuclidean.e42NormSq`. -/
theorem e42NormSq_def (x : Fin 4 → ℝ) : e42NormSq x = signedNormSq e42Sign x := rfl

/-- Explicit coordinate formula for `PseudoEuclidean.e42NormSq`. -/
@[simp, grind =] theorem e42NormSq_apply (x : Fin 4 → ℝ) :
    e42NormSq x = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  rw [e42NormSq_def, signedNormSq_def, ← e42Inner_def, e42Inner_apply]; ring

/-- Causal sign vector `pseudoEuclideanSign 6 3` of signature `(3, 3)` on `Fin 6`. -/
def e33Sign : Fin 6 → ℝ := pseudoEuclideanSign 6 3

/-- Definitional unfolding of `PseudoEuclidean.e33Sign`. -/
theorem e33Sign_def : e33Sign = pseudoEuclideanSign 6 3 := rfl

/-- Coordinate `0` of `PseudoEuclidean.e33Sign` equals `1`. -/
@[simp, grind =] theorem e33Sign_zero : e33Sign 0 = 1 := by simp [e33Sign_def]

/-- Coordinate `1` of `PseudoEuclidean.e33Sign` equals `1`. -/
@[simp, grind =] theorem e33Sign_one : e33Sign 1 = 1 := by simp [e33Sign_def]

/-- Coordinate `2` of `PseudoEuclidean.e33Sign` equals `1`. -/
@[simp, grind =] theorem e33Sign_two : e33Sign 2 = 1 := by simp [e33Sign_def]

/-- Coordinate `3` of `PseudoEuclidean.e33Sign` equals `-1`. -/
@[simp, grind =] theorem e33Sign_three : e33Sign 3 = -1 := by simp [e33Sign_def]

/-- Coordinate `4` of `PseudoEuclidean.e33Sign` equals `-1`. -/
@[simp, grind =] theorem e33Sign_four : e33Sign 4 = -1 := by simp [e33Sign_def]

/-- Coordinate `5` of `PseudoEuclidean.e33Sign` equals `-1`. -/
@[simp, grind =] theorem e33Sign_five : e33Sign 5 = -1 := by simp [e33Sign_def]

/-- The signature `(3, 3)` sign vector `e33Sign` is causal. -/
theorem isCausalSignVec_e33Sign : IsCausalSignVec e33Sign := isCausalSignVec_pseudoEuclideanSign 6 3

/-- Signature `(3, 3)` signed inner product on `Fin 6 → ℝ`. -/
def e33Inner (u v : Fin 6 → ℝ) : ℝ := signedInner e33Sign u v

/-- Definitional unfolding of `PseudoEuclidean.e33Inner`. -/
theorem e33Inner_def (u v : Fin 6 → ℝ) : e33Inner u v = signedInner e33Sign u v := rfl

/-- Explicit coordinate formula for `PseudoEuclidean.e33Inner`. -/
@[simp, grind =] theorem e33Inner_apply (u v : Fin 6 → ℝ) :
    e33Inner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 - u 4 * v 4 - u 5 * v 5 := by
  rw [e33Inner_def, signedInner_apply, Fin.sum_univ_six]
  simp only [e33Sign_zero, e33Sign_one, e33Sign_two, e33Sign_three, e33Sign_four, e33Sign_five]
  ring

/-- Signature `(3, 3)` signed squared norm on `Fin 6 → ℝ`. -/
def e33NormSq (x : Fin 6 → ℝ) : ℝ := signedNormSq e33Sign x

/-- Definitional unfolding of `PseudoEuclidean.e33NormSq`. -/
theorem e33NormSq_def (x : Fin 6 → ℝ) : e33NormSq x = signedNormSq e33Sign x := rfl

/-- Explicit coordinate formula for `PseudoEuclidean.e33NormSq`. -/
@[simp, grind =] theorem e33NormSq_apply (x : Fin 6 → ℝ) :
    e33NormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2 := by
  rw [e33NormSq_def, signedNormSq_def, ← e33Inner_def, e33Inner_apply]; ring

/-- Continuous linear map encoding the product-rule differential of `signedInner ε`. -/
noncomputable def signedInnerPairCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ε : Fin m → ℝ) (u₀ v₀ : Fin m → ℝ) (g' h' : E →L[ℝ] (Fin m → ℝ)) : E →L[ℝ] ℝ :=
  ∑ i : Fin m, (ε i * v₀ i) • ((ContinuousLinearMap.proj i).comp g') +
    ∑ i : Fin m, (ε i * u₀ i) • ((ContinuousLinearMap.proj i).comp h')

/-- Evaluation formula for `PseudoEuclidean.signedInnerPairCLM`. -/
@[simp, grind =] theorem signedInnerPairCLM_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (ε : Fin m → ℝ) (u₀ v₀ : Fin m → ℝ)
    (g' h' : E →L[ℝ] (Fin m → ℝ)) (v : E) :
    signedInnerPairCLM ε u₀ v₀ g' h' v = signedInner ε (g' v) v₀ + signedInner ε u₀ (h' v) := by
  simp only [signedInnerPairCLM, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, signedInner_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fréchet derivative of `y ↦ signedInner ε (g y) (h y)`. -/
theorem hasFDerivAt_signedInner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ε : Fin m → ℝ) {g h : E → (Fin m → ℝ)} {g' h' : E →L[ℝ] (Fin m → ℝ)} {x : E}
    (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y ↦ signedInner ε (g y) (h y)) (signedInnerPairCLM ε (g x) (h x) g' h') x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, ε i * g y i * h y i)
      (∑ i : Fin m, ((ε i * h x i) • ((ContinuousLinearMap.proj i).comp g') +
        (ε i * g x i) • ((ContinuousLinearMap.proj i).comp h'))) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    refine ((((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hg).const_mul (ε i)).mul
      ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hh)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply]; ring
  rw [show (fun y ↦ signedInner ε (g y) (h y)) = fun y ↦ ∑ i : Fin m, ε i * g y i * h y i from
    funext fun y ↦ signedInner_apply ε (g y) (h y)]
  refine hsum.congr_fderiv ?_; ext v
  simp only [signedInnerPairCLM, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]

/-- Fréchet derivative of `y ↦ signedNormSq ε (g y)`. -/
theorem hasFDerivAt_signedNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ε : Fin m → ℝ) {g : E → (Fin m → ℝ)} {g' : E →L[ℝ] (Fin m → ℝ)} {x : E}
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ signedNormSq ε (g y)) (signedInnerPairCLM ε (g x) (g x) g' g') x := by
  simpa only [signedNormSq_def] using hasFDerivAt_signedInner ε hg hg

/-- `C^n` regularity of `y ↦ signedInner ε (g y) (h y)` on `U`. -/
theorem contDiffOn_signedInner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (ε : Fin m → ℝ) {n : WithTop ℕ∞} {g h : E → (Fin m → ℝ)} {U : Set E}
    (hg : ContDiffOn ℝ n g U) (hh : ContDiffOn ℝ n h U) :
    ContDiffOn ℝ n (fun y ↦ signedInner ε (g y) (h y)) U := by
  rw [show (fun y ↦ signedInner ε (g y) (h y)) = fun y ↦ ∑ i : Fin m, ε i * g y i * h y i from
    funext fun y ↦ signedInner_apply ε (g y) (h y)]
  exact ContDiffOn.sum fun i _ ↦
    (contDiffOn_const.mul ((contDiffOn_pi).mp hg i)).mul ((contDiffOn_pi).mp hh i)

/-- `C^n` regularity of `signedNormSq ε` on `Fin m → ℝ`. -/
theorem contDiff_signedNormSq {m : ℕ} (ε : Fin m → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (signedNormSq ε) := by
  rw [← contDiffOn_univ, show (signedNormSq ε : (Fin m → ℝ) → ℝ) = fun y ↦ signedInner ε y y from
    funext fun y ↦ signedNormSq_def ε y]
  exact contDiffOn_signedInner ε contDiffOn_id contDiffOn_id

/-- Fréchet derivative of `signedNormSq ε` at `x` evaluated on `v` equals
`2 * signedInner ε x v`. -/
theorem fderiv_signedNormSq_apply {m : ℕ} (ε : Fin m → ℝ) (x v : Fin m → ℝ) :
    fderiv ℝ (signedNormSq ε) x v = 2 * signedInner ε x v := by
  have h : HasFDerivAt (signedNormSq ε) (signedInnerPairCLM ε x x
      (ContinuousLinearMap.id ℝ (Fin m → ℝ)) (ContinuousLinearMap.id ℝ (Fin m → ℝ))) x :=
    hasFDerivAt_signedNormSq ε (hasFDerivAt_id x)
  rw [h.fderiv, signedInnerPairCLM_apply, ContinuousLinearMap.id_apply, signedInner_comm ε v x]
  ring

end SignedNorms

section Laplacian

/-- Pseudo-Euclidean Laplacian `∑ i, ε i * D²u(x)(e_i, e_i)` on `Fin m → ℝ`. -/
noncomputable def pseudoEuclLaplacian {m : ℕ} (ε : Fin m → ℝ) (u : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ε i * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single i 1)

/-- Definitional unfolding of `PseudoEuclidean.pseudoEuclLaplacian`. -/
theorem pseudoEuclLaplacian_def {m : ℕ} (ε : Fin m → ℝ) (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    pseudoEuclLaplacian ε u x =
      ∑ i : Fin m, ε i * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single i 1) := rfl

/-- Coordinate sum formula for `PseudoEuclidean.pseudoEuclLaplacian`. -/
@[simp, grind =] theorem pseudoEuclLaplacian_apply {m : ℕ} (ε : Fin m → ℝ)
    (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    pseudoEuclLaplacian ε u x =
      ∑ i : Fin m, ε i * fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single i 1) := rfl

/-- Four-dimensional ultrahyperbolic Laplacian `∂₀²u + ∂₁²u - ∂₂²u - ∂₃²u` on `Fin 4 → ℝ`. -/
noncomputable def ultrahyperbolicLaplacian (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pseudoEuclLaplacian e42Sign u x

/-- Definitional unfolding of `PseudoEuclidean.ultrahyperbolicLaplacian`. -/
theorem ultrahyperbolicLaplacian_def (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    ultrahyperbolicLaplacian u x = pseudoEuclLaplacian e42Sign u x := rfl

/-- Explicit four-coordinate formula for `PseudoEuclidean.ultrahyperbolicLaplacian`. -/
@[simp, grind =] theorem ultrahyperbolicLaplacian_apply (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    ultrahyperbolicLaplacian u x =
      fderiv ℝ (fderiv ℝ u) x (Pi.single 0 1) (Pi.single 0 1) +
        fderiv ℝ (fderiv ℝ u) x (Pi.single 1 1) (Pi.single 1 1) -
        fderiv ℝ (fderiv ℝ u) x (Pi.single 2 1) (Pi.single 2 1) -
        fderiv ℝ (fderiv ℝ u) x (Pi.single 3 1) (Pi.single 3 1) := by
  rw [ultrahyperbolicLaplacian_def, pseudoEuclLaplacian_apply, Fin.sum_univ_four]
  simp only [e42Sign_zero, e42Sign_one, e42Sign_two, e42Sign_three]; ring

/-- Vanishing of `PseudoEuclidean.pseudoEuclLaplacian` on constant functions. -/
theorem pseudoEuclLaplacian_const {m : ℕ} (ε : Fin m → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    pseudoEuclLaplacian ε (fun _ ↦ c) x = 0 := by simp

/-- Additivity of `PseudoEuclidean.pseudoEuclLaplacian` for `C²` functions at `x`. -/
theorem pseudoEuclLaplacian_add {m : ℕ} (ε : Fin m → ℝ) {u v : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    pseudoEuclLaplacian ε (u + v) x =
      pseudoEuclLaplacian ε u x + pseudoEuclLaplacian ε v x := by
  have hev : fderiv ℝ (u + v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    have h1 := ((hu.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
    have h2 := ((hv.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
    filter_upwards [h1, h2] with y hyu hyv using fderiv_add hyu hyv
  have hf2 : fderiv ℝ (fderiv ℝ (u + v)) x = fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ v) x := by
    rw [hev.fderiv_eq, fderiv_add (hu.hasFDerivAt_fderiv le_rfl).differentiableAt
      (hv.hasFDerivAt_fderiv le_rfl).differentiableAt]
  simp only [pseudoEuclLaplacian_apply, hf2, add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PseudoEuclidean.pseudoEuclLaplacian`. -/
theorem pseudoEuclLaplacian_smul {m : ℕ} (ε : Fin m → ℝ) (c : ℝ)
    (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    pseudoEuclLaplacian ε (c • u) x = c * pseudoEuclLaplacian ε u x := by
  simp only [pseudoEuclLaplacian_apply, TauCeti.fderiv_fderiv_const_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Additivity of `PseudoEuclidean.ultrahyperbolicLaplacian` for `C²` functions at `x`. -/
theorem ultrahyperbolicLaplacian_add {u v : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ultrahyperbolicLaplacian (u + v) x =
      ultrahyperbolicLaplacian u x + ultrahyperbolicLaplacian v x :=
  pseudoEuclLaplacian_add e42Sign hu hv

/-- Scalar homogeneity of `PseudoEuclidean.ultrahyperbolicLaplacian`. -/
theorem ultrahyperbolicLaplacian_smul (c : ℝ) (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    ultrahyperbolicLaplacian (c • u) x = c * ultrahyperbolicLaplacian u x :=
  pseudoEuclLaplacian_smul e42Sign c u x

private lemma fderiv_fderiv_single_affine {m : ℕ} {u : (Fin m → ℝ) → ℝ} {a : Fin m → ℝ}
    (i : Fin m) (t : ℝ) (hu : ContDiffAt ℝ 2 u (a + t • Pi.single i 1)) :
    fderiv ℝ (fderiv ℝ u) (a + t • Pi.single i 1) (Pi.single i 1) (Pi.single i 1) =
      iteratedDeriv 2 (fun s : ℝ ↦ u (a + s • Pi.single i 1)) t := by
  have h := TauCeti.iteratedDeriv_two_comp (𝕜 := ℝ) hu
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hd : deriv (fun s : ℝ ↦ a + s • Pi.single i 1) t = Pi.single i 1 := by
    rw [TauCeti.deriv_const_add_smul]
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ a + s • Pi.single i 1) t = 0 := by
    rw [TauCeti.iteratedDeriv_two_const_add_smul]; rfl
  simpa [Function.comp_def, hd, hd2] using h.symm

/-- Coordinate second-derivative matching along `t ↦ x + t • Pi.single i 1`. -/
theorem fderiv_fderiv_single_eq_iteratedDeriv_two {m : ℕ} {u : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single i 1) =
      iteratedDeriv 2 (fun t : ℝ ↦ u (x + t • Pi.single i 1)) 0 := by
  simpa using fderiv_fderiv_single_affine i 0 (by simpa using hu)

/-- Coordinate second-derivative matching along `t ↦ Function.update x i t` at `x i`. -/
theorem fderiv_fderiv_single_eq_iteratedDeriv_two_update {m : ℕ} {u : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hu : ContDiffAt ℝ 2 u x) (i : Fin m) :
    fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single i 1) =
      iteratedDeriv 2 (fun t : ℝ ↦ u (Function.update x i t)) (x i) := by
  classical
  have hfn : (fun t : ℝ ↦ Function.update x i t) =
      fun t : ℝ ↦ Function.update x i 0 + t • Pi.single i 1 := by
    ext t j; by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  have hu0 : ContDiffAt ℝ 2 u (Function.update x i 0 + x i • Pi.single i 1) := by
    rw [← congrFun hfn (x i)]; simpa using hu
  have h := fderiv_fderiv_single_affine i (x i) hu0
  have hx : Function.update x i 0 + x i • Pi.single i 1 = x := by
    rw [← congrFun hfn (x i), Function.update_eq_self]
  have hfn' : (fun s : ℝ ↦ u (Function.update x i 0 + s • Pi.single i 1)) =
      fun t : ℝ ↦ u (Function.update x i t) := funext fun s ↦ congrArg u (congrFun hfn s).symm
  rw [hx, hfn'] at h; exact h

/-- Coordinate second-derivative formula for `PseudoEuclidean.pseudoEuclLaplacian`. -/
theorem pseudoEuclLaplacian_eq_sum_iteratedDeriv_two {m : ℕ} (ε : Fin m → ℝ)
    {u : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    pseudoEuclLaplacian ε u x =
      ∑ i : Fin m, ε i * iteratedDeriv 2 (fun t : ℝ ↦ u (Function.update x i t)) (x i) := by
  rw [pseudoEuclLaplacian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_fderiv_single_eq_iteratedDeriv_two_update hu i]

end Laplacian

section PseudoGradient

/-- Pseudo-Euclidean gradient `(∇_ε φ)(x)_i = ε i * ∂_i φ(x)` on `Fin m → ℝ`. -/
noncomputable def pseudoGrad {m : ℕ} (ε : Fin m → ℝ) (φ : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : Fin m → ℝ := fun i ↦ ε i * fderiv ℝ φ x (Pi.single i 1)

/-- Definitional unfolding of `PseudoEuclidean.pseudoGrad`. -/
theorem pseudoGrad_def {m : ℕ} (ε : Fin m → ℝ) (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    pseudoGrad ε φ x = fun i ↦ ε i * fderiv ℝ φ x (Pi.single i 1) := rfl

/-- Coordinate evaluation formula for `PseudoEuclidean.pseudoGrad`. -/
@[simp, grind =] theorem pseudoGrad_apply {m : ℕ} (ε : Fin m → ℝ)
    (φ : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    pseudoGrad ε φ x i = ε i * fderiv ℝ φ x (Pi.single i 1) := rfl

/-- Left pairing with `PseudoEuclidean.pseudoGrad` recovers the Fréchet derivative. -/
theorem signedInner_pseudoGrad_left {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    (φ : (Fin m → ℝ) → ℝ) (x v : Fin m → ℝ) :
    signedInner ε (pseudoGrad ε φ x) v = fderiv ℝ φ x v := by
  classical
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  rw [signedInner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pseudoGrad_apply, map_smul, smul_eq_mul]
  have hmul : ε i * (ε i * fderiv ℝ φ x (Pi.single i 1)) * v i =
      (ε i * ε i) * (v i * fderiv ℝ φ x (Pi.single i 1)) := by ring
  rw [hmul, hε.mul_self i, one_mul]

/-- Right pairing with `PseudoEuclidean.pseudoGrad` recovers the Fréchet derivative. -/
theorem signedInner_pseudoGrad_right {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    (φ : (Fin m → ℝ) → ℝ) (x u : Fin m → ℝ) :
    signedInner ε u (pseudoGrad ε φ x) = fderiv ℝ φ x u := by
  rw [signedInner_comm, signedInner_pseudoGrad_left hε]

/-- `C^k` regularity of `pseudoGrad ε φ` on open `U` when `φ` is `C^(k+1)` on `U`. -/
theorem contDiffOn_pseudoGrad {m : ℕ} (ε : Fin m → ℝ) {k : ℕ}
    {φ : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)} (hφ : ContDiffOn ℝ (k + 1 : ℕ) φ U)
    (hU : IsOpen U) : ContDiffOn ℝ k (pseudoGrad ε φ) U :=
  contDiffOn_pi.mpr fun _ ↦ contDiffOn_const.mul
    ((hφ.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const)

/-- Hessian pairing identity `⟨D(∇_ε φ)(x) u, v⟩_ε = D²φ(x)(u, v)` for `C²` `φ`. -/
theorem signedInner_fderiv_pseudoGrad {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {φ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hφ : ContDiffAt ℝ 2 φ x) (u v : Fin m → ℝ) :
    signedInner ε (fderiv ℝ (pseudoGrad ε φ) x u) v = fderiv ℝ (fderiv ℝ φ) x u v := by
  have hpg : ContDiffAt ℝ 1 (pseudoGrad ε φ) x := contDiffAt_pi.mpr fun _ ↦
    contDiffAt_const.mul ((hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const)
  have h1 := hasFDerivAt_signedInner ε (hpg.differentiableAt one_ne_zero).hasFDerivAt
    (hasFDerivAt_const v x)
  rw [show (fun y ↦ signedInner ε (pseudoGrad ε φ y) v) = fun y ↦ fderiv ℝ φ y v from
    funext fun y ↦ signedInner_pseudoGrad_left hε φ y v] at h1
  simpa [signedInnerPairCLM_apply] using congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L u)
    (h1.unique (hφ.hasFDerivAt_fderiv_apply le_rfl v))

/-- Scalar-metric Hessian `D²φ(x)(u, v) = c ⟨u, v⟩_ε` implies `D(∇_ε φ)(x) u = c • u`. -/
theorem fderiv_pseudoGrad_eq_smul_of_hessian {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {φ : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hφ : ContDiffAt ℝ 2 φ x) {c : ℝ}
    (hH : ∀ u v, fderiv ℝ (fderiv ℝ φ) x u v = c * signedInner ε u v) (u : Fin m → ℝ) :
    fderiv ℝ (pseudoGrad ε φ) x u = c • u := by
  refine sub_eq_zero.mp (eq_zero_of_forall_signedInner hε fun v ↦ ?_)
  rw [signedInner_sub_left, signedInner_fderiv_pseudoGrad hε hφ u v, hH u v,
    signedInner_smul_left, sub_self]

end PseudoGradient

section PseudoConformal

/-- A map `f : (Fin m → ℝ) → (Fin m → ℝ)` is pseudo-conformal on `U` with conformal factor
`lam` relative to `ε` if at every `x ∈ U`, `f` is differentiable, `lam x ≠ 0`, and
`⟨Df(x) v, Df(x) w⟩_ε = lam x * ⟨v, w⟩_ε`. -/
def IsPseudoConformalOn {m : ℕ} (ε : Fin m → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (U : Set (Fin m → ℝ)) (lam : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, DifferentiableAt ℝ f x ∧ lam x ≠ 0 ∧
    ∀ v w, signedInner ε (fderiv ℝ f x v) (fderiv ℝ f x w) = lam x * signedInner ε v w

/-- Definitional unfolding of `PseudoEuclidean.IsPseudoConformalOn`. -/
theorem isPseudoConformalOn_def {m : ℕ} (ε : Fin m → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ))
    (U : Set (Fin m → ℝ)) (lam : (Fin m → ℝ) → ℝ) :
    IsPseudoConformalOn ε f U lam =
      (∀ x ∈ U, DifferentiableAt ℝ f x ∧ lam x ≠ 0 ∧
        ∀ v w, signedInner ε (fderiv ℝ f x v) (fderiv ℝ f x w) = lam x * signedInner ε v w) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPseudoConformalOn`. -/
@[simp, grind =] theorem isPseudoConformalOn_iff {m : ℕ} {ε : Fin m → ℝ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ} :
    IsPseudoConformalOn ε f U lam ↔
      ∀ x ∈ U, DifferentiableAt ℝ f x ∧ lam x ≠ 0 ∧
        ∀ v w, signedInner ε (fderiv ℝ f x v) (fderiv ℝ f x w) =
          lam x * signedInner ε v w := Iff.rfl

/-- Differentiability at `x ∈ U` of a pseudo-conformal map. -/
theorem IsPseudoConformalOn.differentiableAt {m : ℕ} {ε : Fin m → ℝ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (hf x hx).1

/-- Nonvanishing of the conformal factor `lam x ≠ 0` at `x ∈ U`. -/
theorem IsPseudoConformalOn.lam_ne_zero {m : ℕ} {ε : Fin m → ℝ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    lam x ≠ 0 := (hf x hx).2.1

/-- Metric-scaling identity `⟨Df(x) v, Df(x) w⟩_ε = lam x * ⟨v, w⟩_ε` for `x ∈ U`. -/
theorem IsPseudoConformalOn.signedInner_fderiv {m : ℕ} {ε : Fin m → ℝ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) (v w : Fin m → ℝ) :
    signedInner ε (fderiv ℝ f x v) (fderiv ℝ f x w) = lam x * signedInner ε v w := (hf x hx).2.2 v w

/-- Injectivity of `fderiv ℝ f x` at `x ∈ U` when `ε` is causal. -/
theorem IsPseudoConformalOn.injective_fderiv {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    Function.Injective (fderiv ℝ f x) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  refine eq_zero_of_forall_signedInner hε fun w ↦ ?_
  have h1 := hf.signedInner_fderiv hx v w; rw [hv, signedInner_zero_left] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (hf.lam_ne_zero hx)

/-- Bijectivity of `fderiv ℝ f x` at `x ∈ U` when `ε` is causal. -/
theorem IsPseudoConformalOn.bijective_fderiv {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    Function.Bijective (fderiv ℝ f x) :=
  ⟨hf.injective_fderiv hε hx,
    ((fderiv ℝ f x : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).injective_iff_surjective).mp
      (hf.injective_fderiv hε hx)⟩

/-- Surjectivity of `fderiv ℝ f x` at `x ∈ U` when `ε` is causal. -/
theorem IsPseudoConformalOn.surjective_fderiv {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    Function.Surjective (fderiv ℝ f x) := (hf.bijective_fderiv hε hx).2

/-- Invertibility of `fderiv ℝ f x` as a continuous linear endomorphism at `x ∈ U`. -/
theorem IsPseudoConformalOn.isUnit_fderiv {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    IsUnit (fderiv ℝ f x) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fderiv ℝ f x
  let eC : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
    (LinearEquiv.ofBijective L (hf.bijective_fderiv hε hx)).toContinuousLinearEquiv
  have h1 : (eC : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) = fderiv ℝ f x := by ext v; rfl
  rw [← h1]; exact ⟨⟨eC, eC.symm, by ext v; simp, by ext v; simp⟩, rfl⟩

/-- `C^k` regularity of `lam` on open `U` when `0 < m`, `ε` is causal, and `f` is `C^(k + 1)`. -/
theorem IsPseudoConformalOn.contDiffOn_lam {m k : ℕ} (hm : 0 < m) {ε : Fin m → ℝ}
    (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)}
    {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ (k + 1 : ℕ) f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn ε f U lam) : ContDiffOn ℝ k lam U := by
  let i₀ : Fin m := ⟨0, hm⟩; let e₀ : Fin m → ℝ := Pi.single i₀ 1
  have hfd : ContDiffOn ℝ k (fderiv ℝ f) U := hfC.fderiv_of_isOpen hU (by norm_num)
  have hmain : ContDiffOn ℝ k
      (fun y ↦ ε i₀ * signedInner ε (fderiv ℝ f y e₀) (fderiv ℝ f y e₀)) U :=
    contDiffOn_const.mul
      (contDiffOn_signedInner ε (hfd.clm_apply contDiffOn_const) (hfd.clm_apply contDiffOn_const))
  refine hmain.congr fun y hy ↦ ?_
  rw [hf.signedInner_fderiv hy e₀ e₀, signedInner_pi_single]; simp only [ite_true]
  have hmul : ε i₀ * (lam y * ε i₀) = (ε i₀ * ε i₀) * lam y := by ring
  rw [hmul, hε.mul_self i₀, one_mul]

/-- `C^2` regularity of `lam` on open `U` when `0 < m`, `ε` is causal, and `f` is `C^3`. -/
theorem IsPseudoConformalOn.contDiffOn_two_lam {m : ℕ} (hm : 0 < m) {ε : Fin m → ℝ}
    (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)}
    {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn ε f U lam) : ContDiffOn ℝ 2 lam U :=
  hf.contDiffOn_lam hm hε hfC hU

/-- `C^k` regularity of `√|lam|` on open `U`. -/
theorem IsPseudoConformalOn.contDiffOn_sqrt_abs_lam {m k : ℕ} (hm : 0 < m)
    {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ (k + 1 : ℕ) f U)
    (hU : IsOpen U) (hf : IsPseudoConformalOn ε f U lam) :
    ContDiffOn ℝ k (fun y ↦ Real.sqrt |lam y|) U :=
  have hlam := hf.contDiffOn_lam hm hε hfC hU
  fun y hy ↦ ((Real.contDiffAt_sqrt (abs_ne_zero.mpr (hf.lam_ne_zero hy))).comp_contDiffWithinAt
    y ((contDiffAt_abs (hf.lam_ne_zero hy)).comp_contDiffWithinAt y (hlam y hy)))

/-- `C^k` regularity of `(√|lam|)⁻¹` on open `U`. -/
theorem IsPseudoConformalOn.contDiffOn_inv_sqrt_abs_lam {m k : ℕ} (hm : 0 < m)
    {ε : Fin m → ℝ} (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ (k + 1 : ℕ) f U)
    (hU : IsOpen U) (hf : IsPseudoConformalOn ε f U lam) :
    ContDiffOn ℝ k (fun y ↦ (Real.sqrt |lam y|)⁻¹) U :=
  (hf.contDiffOn_sqrt_abs_lam hm hε hfC hU).inv
    fun _ hy ↦ (Real.sqrt_pos.mpr (abs_pos.mpr (hf.lam_ne_zero hy))).ne'

/-- Local constancy of the sign `(√|lam y|)⁻¹ ^ 2 * lam y` near `x ∈ U`. -/
theorem IsPseudoConformalOn.sign_lam_eventuallyEq {m : ℕ} (hm : 0 < m) {ε : Fin m → ℝ}
    (hε : IsCausalSignVec ε) {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)}
    {lam : (Fin m → ℝ) → ℝ} (hfC : ContDiffOn ℝ 2 f U) (hU : IsOpen U)
    (hf : IsPseudoConformalOn ε f U lam) {x : Fin m → ℝ} (hx : x ∈ U) :
    (fun y ↦ (Real.sqrt |lam y|)⁻¹ ^ 2 * lam y) =ᶠ[𝓝 x]
      fun _ ↦ (Real.sqrt |lam x|)⁻¹ ^ 2 * lam x := by
  have hcont := (hf.contDiffOn_lam hm hε hfC hU).continuousOn.continuousAt (hU.mem_nhds hx)
  rcases lt_or_gt_of_ne (hf.lam_ne_zero hx) with hxneg | hxpos
  · filter_upwards [hcont.eventually (gt_mem_nhds hxneg)] with y hy
    rw [inv_pow, Real.sq_sqrt (abs_nonneg _), abs_of_neg hy, inv_pow, Real.sq_sqrt (abs_nonneg _),
      abs_of_neg hxneg, inv_neg, inv_neg, neg_mul, neg_mul, inv_mul_cancel₀ hy.ne,
      inv_mul_cancel₀ hxneg.ne]
  · filter_upwards [hcont.eventually (lt_mem_nhds hxpos)] with y hy
    rw [inv_pow, Real.sq_sqrt (abs_nonneg _), abs_of_pos hy, inv_pow, Real.sq_sqrt (abs_nonneg _),
      abs_of_pos hxpos, inv_mul_cancel₀ hy.ne', inv_mul_cancel₀ hxpos.ne']

/-- Global sign constancy of `(√|lam y|)⁻¹ ^ 2 * lam y` on a preconnected open set `U`. -/
theorem conformal_const_sign_on {m : ℕ} (hm : 0 < m) {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U : Set (Fin m → ℝ)} {lam : (Fin m → ℝ) → ℝ}
    (hfC : ContDiffOn ℝ 3 f U) (hU : IsOpen U) (hUp : IsPreconnected U)
    (hf : IsPseudoConformalOn ε f U lam) :
    ∃ s : ℝ, (U.Nonempty → s = 1 ∨ s = -1) ∧
      ∀ y ∈ U, (Real.sqrt |lam y|)⁻¹ ^ 2 * lam y = s := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun hne ↦ absurd hne Set.not_nonempty_empty,
      fun _ hy ↦ absurd hy (Set.notMem_empty _)⟩
  have hρC := hf.contDiffOn_inv_sqrt_abs_lam hm hε hfC hU
  have hlamC := hf.contDiffOn_two_lam hm hε hfC hU
  let sgn : (Fin m → ℝ) → ℝ := fun y ↦ (Real.sqrt |lam y|)⁻¹ ^ 2 * lam y
  have hsgn_deriv : Set.EqOn (fderiv ℝ sgn) 0 U := fun y hy ↦ by
    rw [(hf.sign_lam_eventuallyEq hm hε (hfC.of_le (by norm_num)) hU hy).fderiv_eq]; simp
  obtain ⟨s, hs⟩ := hU.exists_is_const_of_fderiv_eq_zero hUp
    (fun y hy ↦ (((hρC.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).pow 2 |>.mul
      ((hlamC.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))).differentiableWithinAt)
    hsgn_deriv
  refine ⟨s, fun _ ↦ ?_, fun y hy ↦ hs y hy⟩
  have hs0 : (Real.sqrt |lam x₀|)⁻¹ ^ 2 * lam x₀ = s := hs x₀ hx₀
  rcases lt_or_gt_of_ne (hf.lam_ne_zero hx₀) with hxneg | hxpos
  · right; rw [← hs0, inv_pow, Real.sq_sqrt (abs_nonneg _), abs_of_neg hxneg, inv_neg, neg_mul,
      inv_mul_cancel₀ hxneg.ne]
  · left; rw [← hs0, inv_pow, Real.sq_sqrt (abs_nonneg _), abs_of_pos hxpos,
      inv_mul_cancel₀ hxpos.ne']

end PseudoConformal

section PseudoOrthogonal

/-- A matrix `A` is `ε`-orthogonal if `Aᵀ * diagonal ε * A = diagonal ε`. -/
def IsPseudoOrthMatrix {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Aᵀ * Matrix.diagonal ε * A = Matrix.diagonal ε

/-- Definitional unfolding of `PseudoEuclidean.IsPseudoOrthMatrix`. -/
theorem isPseudoOrthMatrix_def {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    IsPseudoOrthMatrix ε A = (Aᵀ * Matrix.diagonal ε * A = Matrix.diagonal ε) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPseudoOrthMatrix`. -/
@[simp, grind =] theorem isPseudoOrthMatrix_iff {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsPseudoOrthMatrix ε A ↔ Aᵀ * Matrix.diagonal ε * A = Matrix.diagonal ε := Iff.rfl

/-- A matrix `A` is `ε`-anti-orthogonal if `Aᵀ * diagonal ε * A = -diagonal ε`. -/
def IsPseudoAntiOrthMatrix {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Aᵀ * Matrix.diagonal ε * A = -Matrix.diagonal ε

/-- Definitional unfolding of `PseudoEuclidean.IsPseudoAntiOrthMatrix`. -/
theorem isPseudoAntiOrthMatrix_def {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    IsPseudoAntiOrthMatrix ε A = (Aᵀ * Matrix.diagonal ε * A = -Matrix.diagonal ε) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsPseudoAntiOrthMatrix`. -/
@[simp, grind =] theorem isPseudoAntiOrthMatrix_iff {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsPseudoAntiOrthMatrix ε A ↔ Aᵀ * Matrix.diagonal ε * A = -Matrix.diagonal ε := Iff.rfl

/-- Extended signature `(3, 3)` orthogonal group `O±(3, 3)`: preserving `e33Inner` up to `±1`. -/
def IsOPlusMinus33 (Λ : Matrix (Fin 6) (Fin 6) ℝ) : Prop :=
  IsPseudoOrthMatrix e33Sign Λ ∨ IsPseudoAntiOrthMatrix e33Sign Λ

/-- Definitional unfolding of `PseudoEuclidean.IsOPlusMinus33`. -/
theorem isOPlusMinus33_def (Λ : Matrix (Fin 6) (Fin 6) ℝ) :
    IsOPlusMinus33 Λ = (IsPseudoOrthMatrix e33Sign Λ ∨ IsPseudoAntiOrthMatrix e33Sign Λ) := rfl

/-- Equivalence unfolding `PseudoEuclidean.IsOPlusMinus33`. -/
@[simp, grind =] theorem isOPlusMinus33_iff {Λ : Matrix (Fin 6) (Fin 6) ℝ} :
    IsOPlusMinus33 Λ ↔ IsPseudoOrthMatrix e33Sign Λ ∨ IsPseudoAntiOrthMatrix e33Sign Λ := Iff.rfl

private lemma signedInner_mulVec_eq_dotProduct {m : ℕ} (ε : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    signedInner ε (A.mulVec u) (A.mulVec v) =
      ∑ j : Fin m, ∑ k : Fin m, (Aᵀ * Matrix.diagonal ε * A) j k * u j * v k := by
  rw [signedInner_apply]
  have h1 : ∀ i : Fin m, ε i * (A.mulVec u) i * (A.mulVec v) i =
      ∑ j : Fin m, ∑ k : Fin m, A i j * ε i * A i k * u j * v k := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_assoc]
    rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hentry : (Aᵀ * Matrix.diagonal ε * A) j k = ∑ a : Fin m, A a j * ε a * A a k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [hxa])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]; simp
  rw [hentry, Finset.sum_mul, Finset.sum_mul]

/-- `Aᵀ * diagonal ε * A = c • diagonal ε` iff `A.mulVec` scales `signedInner ε` by `c`. -/
theorem transpose_mul_diagonal_mul_eq_smul_iff {m : ℕ} (ε : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    Aᵀ * Matrix.diagonal ε * A = c • Matrix.diagonal ε ↔
      ∀ u v : Fin m → ℝ, signedInner ε (A.mulVec u) (A.mulVec v) = c * signedInner ε u v := by
  constructor
  · intro hA u v; rw [signedInner_mulVec_eq_dotProduct, hA]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, signedInner_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp; ring
  · intro hinner; ext j k
    have hjk := hinner (Pi.single j (1 : ℝ)) (Pi.single k (1 : ℝ))
    rw [signedInner_mulVec_eq_dotProduct] at hjk
    have hL : (∑ p : Fin m, ∑ q : Fin m, (Aᵀ * Matrix.diagonal ε * A) p q *
        (Pi.single j (1 : ℝ) : Fin m → ℝ) p * (Pi.single k (1 : ℝ) : Fin m → ℝ) q) =
        (Aᵀ * Matrix.diagonal ε * A) j k := by
      rw [Finset.sum_eq_single j (fun p _ hpj ↦ Finset.sum_eq_zero fun q _ ↦ by
        simp [Pi.single_eq_of_ne hpj]) (fun hj ↦ absurd (Finset.mem_univ j) hj),
        Finset.sum_eq_single k (fun q _ hqk ↦ by simp [Pi.single_eq_of_ne hqk])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp
    rw [hL, signedInner_pi_single] at hjk
    simpa [Matrix.smul_apply, Matrix.diagonal_apply, eq_comm] using hjk

/-- Characterization of `IsPseudoOrthMatrix ε A` via preservation of `signedInner ε`. -/
theorem isPseudoOrthMatrix_iff_signedInner {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    IsPseudoOrthMatrix ε A ↔
      ∀ u v : Fin m → ℝ, signedInner ε (A.mulVec u) (A.mulVec v) = signedInner ε u v := by
  simpa [isPseudoOrthMatrix_iff] using transpose_mul_diagonal_mul_eq_smul_iff ε A 1

/-- Characterization of `IsPseudoAntiOrthMatrix ε A` via negation of `signedInner ε`. -/
theorem isPseudoAntiOrthMatrix_iff_signedInner {m : ℕ} (ε : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    IsPseudoAntiOrthMatrix ε A ↔
      ∀ u v : Fin m → ℝ, signedInner ε (A.mulVec u) (A.mulVec v) = -signedInner ε u v := by
  simpa [isPseudoAntiOrthMatrix_iff, neg_one_smul] using
    transpose_mul_diagonal_mul_eq_smul_iff ε A (-1)

/-- Characterization of `IsOPlusMinus33 Λ` via preservation of `e33Inner` up to `±1`. -/
theorem isOPlusMinus33_iff_e33Inner (Λ : Matrix (Fin 6) (Fin 6) ℝ) :
    IsOPlusMinus33 Λ ↔
      (∀ u v : Fin 6 → ℝ, e33Inner (Λ.mulVec u) (Λ.mulVec v) = e33Inner u v) ∨
        (∀ u v : Fin 6 → ℝ, e33Inner (Λ.mulVec u) (Λ.mulVec v) = -e33Inner u v) := by
  simp only [isOPlusMinus33_iff, isPseudoOrthMatrix_iff_signedInner,
    isPseudoAntiOrthMatrix_iff_signedInner, e33Inner_def]

/-- Preservation of squared `e33Inner` under `IsOPlusMinus33 Λ`. -/
theorem IsOPlusMinus33.e33Inner_sq {Λ : Matrix (Fin 6) (Fin 6) ℝ} (hΛ : IsOPlusMinus33 Λ)
    (u v : Fin 6 → ℝ) : e33Inner (Λ.mulVec u) (Λ.mulVec v) ^ 2 = e33Inner u v ^ 2 := by
  rcases (isOPlusMinus33_iff_e33Inner Λ).mp hΛ with h | h
  · rw [h u v]
  · rw [h u v, neg_sq]

/-- Every `Λ` in `O±(3, 3)` satisfies `(Λ.det) ^ 2 = 1`. -/
theorem det_sq_eq_one_of_isOPlusMinus33 {Λ : Matrix (Fin 6) (Fin 6) ℝ} (hΛ : IsOPlusMinus33 Λ) :
    Λ.det ^ 2 = 1 := by
  have hdiag : (Matrix.diagonal e33Sign).det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_six]
    simp only [e33Sign_zero, e33Sign_one, e33Sign_two, e33Sign_three, e33Sign_four, e33Sign_five]
    norm_num
  rcases hΛ with h | h
  · have hd := congrArg Matrix.det h; simp only [Matrix.det_mul, Matrix.det_transpose, hdiag] at hd
    linarith
  · have hd := congrArg Matrix.det h
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin,
      Even.neg_one_pow (by decide : Even 6), one_mul, hdiag] at hd; linarith

/-- Every `Λ` in `O±(3, 3)` has unit determinant (`Λ.det ≠ 0`). -/
theorem isUnit_det_of_isOPlusMinus33 {Λ : Matrix (Fin 6) (Fin 6) ℝ} (hΛ : IsOPlusMinus33 Λ) :
    IsUnit Λ.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hsq := det_sq_eq_one_of_isOPlusMinus33 hΛ; rw [h0] at hsq; norm_num at hsq

/-- Positive witness: the `6 × 6` identity matrix belongs to `O±(3, 3)`. -/
theorem isOPlusMinus33_one : IsOPlusMinus33 1 := Or.inl (by simp [isPseudoOrthMatrix_iff])

/-- Anti-orthogonal witness in `O±(3, 3)` swapping the positive and negative coordinates. -/
theorem exists_isPseudoAntiOrthMatrix_e33Sign :
    ∃ Λ : Matrix (Fin 6) (Fin 6) ℝ, IsPseudoAntiOrthMatrix e33Sign Λ ∧ IsOPlusMinus33 Λ := by
  let Λ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
    if i = ![3, 4, 5, 0, 1, 2] j then 1 else 0
  have hanti : IsPseudoAntiOrthMatrix e33Sign Λ := by
    rw [isPseudoAntiOrthMatrix_iff_signedInner]; intro u v
    have hmul : ∀ w : Fin 6 → ℝ, Λ.mulVec w = ![w 3, w 4, w 5, w 0, w 1, w 2] := fun w ↦ by
      ext i; fin_cases i <;> simp [Λ, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    rw [← e33Inner_def, ← e33Inner_def, hmul u, hmul v, e33Inner_apply, e33Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  exact ⟨Λ, hanti, Or.inr hanti⟩

end PseudoOrthogonal

section DPCCone

/-- Dirac-projective conformal embedding `x ↦ ![(1 - ‖x‖²)/2, x₀, x₁, x₂, x₃, (1 + ‖x‖²)/2]`. -/
noncomputable def dpcCone (x : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![(1 - e42NormSq x) / 2, x 0, x 1, x 2, x 3, (1 + e42NormSq x) / 2]

/-- Definitional unfolding of `PseudoEuclidean.dpcCone`. -/
theorem dpcCone_def (x : Fin 4 → ℝ) :
    dpcCone x = ![(1 - e42NormSq x) / 2, x 0, x 1, x 2, x 3, (1 + e42NormSq x) / 2] := rfl

/-- Coordinate `0` of `PseudoEuclidean.dpcCone x`. -/
@[simp, grind =] theorem dpcCone_zero (x : Fin 4 → ℝ) : dpcCone x 0 = (1 - e42NormSq x) / 2 := rfl

/-- Coordinate `1` of `PseudoEuclidean.dpcCone x`. -/
@[simp, grind =] theorem dpcCone_one (x : Fin 4 → ℝ) : dpcCone x 1 = x 0 := rfl

/-- Coordinate `2` of `PseudoEuclidean.dpcCone x`. -/
@[simp, grind =] theorem dpcCone_two (x : Fin 4 → ℝ) : dpcCone x 2 = x 1 := rfl

/-- Coordinate `3` of `PseudoEuclidean.dpcCone x`. -/
@[simp, grind =] theorem dpcCone_three (x : Fin 4 → ℝ) : dpcCone x 3 = x 2 := rfl

/-- Coordinate `4` of `PseudoEuclidean.dpcCone x`. -/
@[simp, grind =] theorem dpcCone_four (x : Fin 4 → ℝ) : dpcCone x 4 = x 3 := rfl

/-- Coordinate `5` of `PseudoEuclidean.dpcCone x`. -/
@[simp, grind =] theorem dpcCone_five (x : Fin 4 → ℝ) : dpcCone x 5 = (1 + e42NormSq x) / 2 := rfl

/-- Every image `dpcCone x` lies on the null cone of `ℝ^{3,3}`: `e33NormSq (dpcCone x) = 0`. -/
theorem e33NormSq_dpcCone (x : Fin 4 → ℝ) : e33NormSq (dpcCone x) = 0 := by
  simp only [e33NormSq_apply, dpcCone_zero, dpcCone_one, dpcCone_two, dpcCone_three, dpcCone_four,
    dpcCone_five, e42NormSq_apply]; ring

/-- Inner product identity `⟨dpcCone x, dpcCone y⟩_{3,3} = -(1/2) * ‖x - y‖²_{2,2}`. -/
theorem e33Inner_dpcCone (x y : Fin 4 → ℝ) :
    e33Inner (dpcCone x) (dpcCone y) = -(1 / 2 : ℝ) * e42NormSq (x - y) := by
  simp only [e33Inner_apply, dpcCone_zero, dpcCone_one, dpcCone_two, dpcCone_three, dpcCone_four,
    dpcCone_five, e42NormSq_apply, Pi.sub_apply]; ring

/-- Normalization hyperplane condition `dpcCone x 0 + dpcCone x 5 = 1`. -/
theorem dpcCone_zero_add_five (x : Fin 4 → ℝ) : dpcCone x 0 + dpcCone x 5 = 1 := by
  simp only [dpcCone_zero, dpcCone_five]; ring

/-- Difference recovery `dpcCone x 5 - dpcCone x 0 = e42NormSq x`. -/
theorem dpcCone_five_sub_zero (x : Fin 4 → ℝ) : dpcCone x 5 - dpcCone x 0 = e42NormSq x := by
  simp only [dpcCone_zero, dpcCone_five]; ring

/-- Smoothness (`C^n`) of `PseudoEuclidean.dpcCone`. -/
theorem contDiff_dpcCone {n : WithTop ℕ∞} : ContDiff ℝ n dpcCone := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact (contDiff_const.sub (contDiff_signedNormSq e42Sign)).div_const 2
  · exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  · exact (contDiff_const.add (contDiff_signedNormSq e42Sign)).div_const 2

/-- First Fréchet derivative formula for `PseudoEuclidean.dpcCone`. -/
theorem fderiv_dpcCone_apply (x v : Fin 4 → ℝ) :
    fderiv ℝ dpcCone x v = ![-e42Inner x v, v 0, v 1, v 2, v 3, e42Inner x v] := by
  have hd := (contDiff_dpcCone (n := 1)).contDiffAt (x := x) |>.differentiableAt one_ne_zero
  have hQ : HasFDerivAt e42NormSq (signedInnerPairCLM e42Sign x x
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) x :=
    hasFDerivAt_signedNormSq e42Sign (hasFDerivAt_id x)
  have hcoord : ∀ i : Fin 6, fderiv ℝ dpcCone x v i = fderiv ℝ (fun y ↦ dpcCone y i) x v :=
    fun i ↦ by
      have hc := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L v)
        ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv.symm
      simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hc
  ext i; fin_cases i <;> dsimp
  · have h0 := (((hasFDerivAt_const (1 : ℝ) x).fun_sub hQ).mul_const (2 : ℝ)⁻¹).fderiv
    rw [show (fun y ↦ (1 - e42NormSq y) * (2 : ℝ)⁻¹) = fun y ↦ dpcCone y 0 from
      funext fun y ↦ by simp [div_eq_mul_inv]] at h0
    rw [hcoord 0, h0]
    simp [signedInnerPairCLM_apply, e42Inner_apply, Fin.sum_univ_four]; ring
  · rw [hcoord 1,
      show (fun y ↦ dpcCone y 1) = (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) :
        (Fin 4 → ℝ) →L[ℝ] ℝ) from rfl,
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv]
    rfl
  · rw [hcoord 2,
      show (fun y ↦ dpcCone y 2) = (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) :
        (Fin 4 → ℝ) →L[ℝ] ℝ) from rfl,
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv]
    rfl
  · rw [hcoord 3,
      show (fun y ↦ dpcCone y 3) = (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) :
        (Fin 4 → ℝ) →L[ℝ] ℝ) from rfl,
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv]
    rfl
  · rw [hcoord 4,
      show (fun y ↦ dpcCone y 4) = (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4) :
        (Fin 4 → ℝ) →L[ℝ] ℝ) from rfl,
      (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv]
    rfl
  · have h5 := (((hasFDerivAt_const (1 : ℝ) x).fun_add hQ).mul_const (2 : ℝ)⁻¹).fderiv
    rw [show (fun y ↦ (1 + e42NormSq y) * (2 : ℝ)⁻¹) = fun y ↦ dpcCone y 5 from
      funext fun y ↦ by simp [div_eq_mul_inv]] at h5
    rw [hcoord 5, h5]
    simp [signedInnerPairCLM_apply, e42Inner_apply, Fin.sum_univ_four]; ring

/-- Second Fréchet derivative formula for `PseudoEuclidean.dpcCone`. -/
theorem fderiv_fderiv_dpcCone_apply (x u w : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ dpcCone) x u w = e42Inner u w • ![-1, 0, 0, 0, 0, 1] := by
  have hd := (contDiff_dpcCone (n := 2)).contDiffAt (x := x) |>.hasFDerivAt_fderiv_apply le_rfl u
  have hlin : (fun y ↦ fderiv ℝ dpcCone y u) =
      fun y ↦ ![0, u 0, u 1, u 2, u 3, 0] + e42Inner y u • ![-1, 0, 0, 0, 0, 1] := by
    ext y i; rw [fderiv_dpcCone_apply]; fin_cases i <;> simp
  have hin : HasFDerivAt (fun y ↦ e42Inner y u)
      (signedInnerPairCLM e42Sign 0 u (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) 0) x := by
    refine (hasFDerivAt_signedInner e42Sign (hasFDerivAt_id x) (hasFDerivAt_const u x)).congr_fderiv
      ?_
    ext v; simp [signedInnerPairCLM_apply]
  have hL := (hasFDerivAt_const (![0, u 0, u 1, u 2, u 3, 0]) x).add
    (hin.smul_const ![-1, 0, 0, 0, 0, 1])
  rw [hlin] at hd
  have huq := congrArg (fun M : (Fin 4 → ℝ) →L[ℝ] (Fin 6 → ℝ) ↦ M w) (hd.unique hL)
  rw [ContinuousLinearMap.flip_apply] at huq
  rw [((contDiff_dpcCone (n := 2)).contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)).eq u w, huq]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, zero_apply,
    signedInnerPairCLM_apply, signedInner_zero_left, zero_add, ← e42Inner_def,
    signedInner_comm e42Sign w u]
  ext i; fin_cases i <;> simp

/-- Orthogonality of `dpcCone x` and `fderiv ℝ dpcCone x v` in `ℝ^{3,3}`. -/
theorem e33Inner_dpcCone_fderiv (x v : Fin 4 → ℝ) :
    e33Inner (dpcCone x) (fderiv ℝ dpcCone x v) = 0 := by
  rw [fderiv_dpcCone_apply, e33Inner_apply]
  simp only [dpcCone_zero, dpcCone_one, dpcCone_two, dpcCone_three, dpcCone_four, dpcCone_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e42Inner_apply]; ring

/-- Isometric pullback of `e33Inner` under `fderiv ℝ dpcCone x`. -/
theorem e33Inner_fderiv_dpcCone (x u v : Fin 4 → ℝ) :
    e33Inner (fderiv ℝ dpcCone x u) (fderiv ℝ dpcCone x v) = e42Inner u v := by
  rw [fderiv_dpcCone_apply, fderiv_dpcCone_apply]
  simp only [e33Inner_apply, e42Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

end DPCCone

end PseudoEuclidean
