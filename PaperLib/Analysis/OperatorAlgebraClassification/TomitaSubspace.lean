module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Bounded-Operator Tomita–Takesaki Real Subspace Geometry

This module implements the real Hilbert space projection geometry of Rieffel–van Daele for a
concrete von Neumann algebra `M : VonNeumannAlgebra H` with a cyclic and separating vector
`Ω : H`, completely within bounded operator theory.

## Main declarations

- `VonNeumannAlgebra.Realify`, `VonNeumannAlgebra.toRealify`, `VonNeumannAlgebra.ofRealify`,
  `VonNeumannAlgebra.realifyEquiv`, `VonNeumannAlgebra.mulIReal`, `VonNeumannAlgebra.toRealCLM`,
  `VonNeumannAlgebra.liftComplexCLM`, `VonNeumannAlgebra.liftAntilinearCLM`: real Hilbert space
  structure `⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re` on `H` and real/complex operator lifts.
- `VonNeumannAlgebra.saSubspace`, `VonNeumannAlgebra.iSaSubspace`,
  `VonNeumannAlgebra.orthogonal_saSubspace_eq`, `VonNeumannAlgebra.orthogonal_iSaSubspace_eq`:
  closed real subspaces $K = \overline{M_{\mathrm{sa}}\Omega}$ and $iK$, and real orthogonal
  complement duality $K^{\perp_{\mathbb{R}}} = iK'$, $(iK)^{\perp_{\mathbb{R}}} = K'$.
- `VonNeumannAlgebra.projP`, `VonNeumannAlgebra.projQ`, `VonNeumannAlgebra.opR`,
  `VonNeumannAlgebra.opT`, `VonNeumannAlgebra.modT`, `VonNeumannAlgebra.conjJ`: bounded
  projections $P, Q$, positive operator $R = P + Q$ ($0 \le R \le 2$,
  $\ker R = \ker(2 - R) = \{0\}$), conjugate-linear operator $T = P - Q$, modulus $|T|$, and
  antiunitary modular conjugation $J$ with $J^2 = 1$,
  $\langle Jx, Jy\rangle = \langle y, x\rangle$, and $J_{M'} = J_M$.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter Metric TauCeti

namespace VonNeumannAlgebra

section RealifySection

/-- Type wrapper equipping a complex Hilbert space `H` with its underlying real Hilbert space
structure `⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re`, avoiding typeclass diamonds with complex
`PiLp`. -/
def Realify (H : Type*) : Type _ := H

/-- Canonical map `H → Realify H`. -/
def toRealify {H : Type*} (x : H) : Realify H := x

/-- Canonical map `Realify H → H`. -/
def ofRealify {H : Type*} (x : Realify H) : H := x

/-- Inherited `NormedAddCommGroup` structure on `Realify H`. -/
instance instNormedAddCommGroupRealify {H : Type*} [NormedAddCommGroup H] :
    NormedAddCommGroup (Realify H) :=
  inferInstanceAs (NormedAddCommGroup H)

/-- Inherited `CompleteSpace` structure on `Realify H`. -/
instance instCompleteSpaceRealify {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] :
    CompleteSpace (Realify H) :=
  inferInstanceAs (CompleteSpace H)

/-- Real inner product space structure `⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re` on `Realify H`. -/
instance instInnerProductSpaceRealify {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℝ (Realify H) :=
  InnerProductSpace.complexToReal (G := H)

/-- Round-trip identity `ofRealify (toRealify x) = x`. -/
@[simp] theorem ofRealify_toRealify {H : Type*} (x : H) : ofRealify (toRealify x) = x := rfl

/-- Round-trip identity `toRealify (ofRealify x) = x`. -/
@[simp] theorem toRealify_ofRealify {H : Type*} (x : Realify H) :
    toRealify (ofRealify x) = x := rfl

/-- `toRealify` preserves `0`. -/
@[simp] theorem toRealify_zero {H : Type*} [NormedAddCommGroup H] :
    toRealify (0 : H) = 0 := rfl

/-- `toRealify` preserves addition. -/
@[simp] theorem toRealify_add {H : Type*} [NormedAddCommGroup H] (x y : H) :
    toRealify (x + y) = toRealify x + toRealify y := rfl

/-- `toRealify` preserves subtraction. -/
@[simp] theorem toRealify_sub {H : Type*} [NormedAddCommGroup H] (x y : H) :
    toRealify (x - y) = toRealify x - toRealify y := rfl

/-- `toRealify` preserves negation. -/
@[simp] theorem toRealify_neg {H : Type*} [NormedAddCommGroup H] (x : H) :
    toRealify (-x) = -toRealify x := rfl

/-- `ofRealify` preserves `0`. -/
@[simp] theorem ofRealify_zero {H : Type*} [NormedAddCommGroup H] :
    ofRealify (0 : Realify H) = 0 := rfl

/-- `ofRealify` preserves addition. -/
@[simp] theorem ofRealify_add {H : Type*} [NormedAddCommGroup H] (x y : Realify H) :
    ofRealify (x + y) = ofRealify x + ofRealify y := rfl

/-- `ofRealify` preserves subtraction. -/
@[simp] theorem ofRealify_sub {H : Type*} [NormedAddCommGroup H] (x y : Realify H) :
    ofRealify (x - y) = ofRealify x - ofRealify y := rfl

/-- `ofRealify` preserves negation. -/
@[simp] theorem ofRealify_neg {H : Type*} [NormedAddCommGroup H] (x : Realify H) :
    ofRealify (-x) = -ofRealify x := rfl

/-- `toRealify` preserves the norm. -/
@[simp] theorem norm_toRealify {H : Type*} [NormedAddCommGroup H] (x : H) :
    ‖toRealify x‖ = ‖x‖ := rfl

/-- `ofRealify` preserves the norm. -/
@[simp] theorem norm_ofRealify {H : Type*} [NormedAddCommGroup H] (x : Realify H) :
    ‖ofRealify x‖ = ‖x‖ := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `toRealify` intertwines real-coerced complex scalar multiplication with real scaling. -/
theorem toRealify_smul_real (r : ℝ) (x : H) :
    toRealify ((r : ℂ) • x) = r • toRealify x := by
  change (r : ℂ) • x = r • x
  exact algebraMap_smul ℂ r x

/-- `ofRealify` intertwines real scalar multiplication with real-coerced complex scaling. -/
theorem ofRealify_smul_real (r : ℝ) (x : Realify H) :
    ofRealify (r • x) = (r : ℂ) • ofRealify x :=
  (toRealify_smul_real r (ofRealify x)).symm

/-- The real inner product on `Realify H` is the real part of the complex inner product. -/
theorem realify_inner (x y : Realify H) :
    ⟪x, y⟫_ℝ = (⟪ofRealify x, ofRealify y⟫_ℂ).re := rfl

/-- Evaluation of the real inner product on vectors embedded via `toRealify`. -/
theorem realify_inner_toRealify (x y : H) :
    ⟪toRealify x, toRealify y⟫_ℝ = (⟪x, y⟫_ℂ).re := rfl

/-- Real-linear isometric equivalence `H ≃ₗᵢ[ℝ] Realify H`. -/
def realifyEquiv : H ≃ₗᵢ[ℝ] Realify H where
  toFun := toRealify
  invFun := ofRealify
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Multiplication by `i` on `Realify H` as a real-linear isometry equivalence. -/
def mulIRealEquiv : Realify H ≃ₗᵢ[ℝ] Realify H where
  toFun x := toRealify (Complex.I • ofRealify x)
  invFun x := toRealify ((-Complex.I) • ofRealify x)
  left_inv x := by
    change toRealify ((-Complex.I) • (Complex.I • ofRealify x)) = x
    rw [smul_smul]; simp
  right_inv x := by
    change toRealify (Complex.I • ((-Complex.I) • ofRealify x)) = x
    rw [smul_smul]; simp
  map_add' x y := by
    change toRealify (Complex.I • (ofRealify x + ofRealify y)) = _
    simp
  map_smul' r x := by
    change toRealify (Complex.I • ofRealify (r • x)) =
      r • toRealify (Complex.I • ofRealify x)
    rw [ofRealify_smul_real, ← toRealify_smul_real, smul_smul, smul_smul, mul_comm]
  norm_map' x := by
    change ‖Complex.I • ofRealify x‖ = ‖ofRealify x‖
    rw [norm_smul, Complex.norm_I, one_mul]

/-- Multiplication by `i` on `Realify H` as a bounded real-linear operator. -/
def mulIReal : Realify H →L[ℝ] Realify H :=
  (mulIRealEquiv (H := H)).toLinearIsometry.toContinuousLinearMap

/-- Pointwise evaluation of `mulIReal`. -/
@[simp] theorem mulIReal_apply (x : Realify H) :
    mulIReal x = toRealify (Complex.I • ofRealify x) := rfl

/-- Applying `mulIReal` twice negates a vector. -/
theorem mulIReal_mulIReal_apply (x : Realify H) :
    mulIReal (mulIReal x) = -x := by
  change toRealify (Complex.I • (Complex.I • ofRealify x)) = -x
  rw [smul_smul]; simp

/-- Operator identity `mulIReal ∘L mulIReal = -id`. -/
theorem mulIReal_comp_mulIReal :
    (mulIReal (H := H)) ∘L mulIReal = -ContinuousLinearMap.id ℝ (Realify H) := by
  ext x
  exact mulIReal_mulIReal_apply x

/-- Skew-symmetry of `mulIReal` with respect to the real inner product. -/
theorem mulIReal_inner_left (x y : Realify H) :
    ⟪mulIReal x, y⟫_ℝ = -⟪x, mulIReal y⟫_ℝ := by
  rw [realify_inner, realify_inner]
  change (⟪Complex.I • ofRealify x, ofRealify y⟫_ℂ).re =
    -(⟪ofRealify x, Complex.I • ofRealify y⟫_ℂ).re
  rw [inner_smul_left, inner_smul_right]
  simp

/-- The real Hilbert space adjoint of `mulIReal` is `-mulIReal`. -/
theorem mulIReal_adjoint [CompleteSpace H] : (mulIReal (H := H))† = -mulIReal := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [neg_apply, inner_neg_left, mulIReal_inner_left, neg_neg]

/-- Realification of a bounded complex-linear operator `A : H →L[ℂ] H`. -/
def toRealCLM (A : H →L[ℂ] H) : Realify H →L[ℝ] Realify H :=
  (realifyEquiv.toLinearIsometry.toContinuousLinearMap).comp
    ((A.restrictScalars ℝ).comp realifyEquiv.symm.toLinearIsometry.toContinuousLinearMap)

/-- Pointwise evaluation of `toRealCLM`. -/
@[simp] theorem toRealCLM_apply (A : H →L[ℂ] H) (x : Realify H) :
    toRealCLM A x = toRealify (A (ofRealify x)) := rfl

/-- `toRealCLM` maps the identity operator `1` to `ContinuousLinearMap.id`. -/
@[simp] theorem toRealCLM_one :
    toRealCLM (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℝ (Realify H) := rfl

/-- `toRealCLM` preserves addition of operators. -/
@[simp] theorem toRealCLM_add (A B : H →L[ℂ] H) :
    toRealCLM (A + B) = toRealCLM A + toRealCLM B := rfl

/-- `toRealCLM` preserves subtraction of operators. -/
@[simp] theorem toRealCLM_sub (A B : H →L[ℂ] H) :
    toRealCLM (A - B) = toRealCLM A - toRealCLM B := rfl

/-- `toRealCLM` preserves operator composition. -/
@[simp] theorem toRealCLM_comp (A B : H →L[ℂ] H) :
    toRealCLM (A.comp B) = (toRealCLM A).comp (toRealCLM B) := rfl

/-- `toRealCLM` preserves operator multiplication. -/
@[simp] theorem toRealCLM_mul (A B : H →L[ℂ] H) :
    toRealCLM (A * B) = (toRealCLM A) * (toRealCLM B) := rfl

/-- `toRealCLM` maps the scalar operator `2` to `2`. -/
theorem toRealCLM_two :
    toRealCLM (2 : H →L[ℂ] H) = (2 : Realify H →L[ℝ] Realify H) := by
  rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm,
    show (2 : Realify H →L[ℝ] Realify H) = 1 + 1 from one_add_one_eq_two.symm,
    toRealCLM_add]
  rfl

/-- Every realified complex-linear operator commutes with `mulIReal`. -/
theorem toRealCLM_comm_mulIReal (A : H →L[ℂ] H) :
    (toRealCLM A) ∘L mulIReal = mulIReal ∘L (toRealCLM A) := by
  ext x
  change toRealify (A (Complex.I • ofRealify x)) = toRealify (Complex.I • A (ofRealify x))
  rw [map_smul]

/-- `toRealCLM` commutes with taking Hilbert space adjoints. -/
theorem toRealCLM_adjoint [CompleteSpace H] (A : H →L[ℂ] H) :
    (toRealCLM A)† = toRealCLM (A†) := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [realify_inner, realify_inner]
  change (⟪(A†) (ofRealify x), ofRealify y⟫_ℂ).re =
    (⟪ofRealify x, A (ofRealify y)⟫_ℂ).re
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- The realification of a positive complex-linear operator is real-positive. -/
theorem toRealCLM_isPositive [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsPositive) :
    (toRealCLM A).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, toRealCLM_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, hA.isSelfAdjoint.star_eq]
  · rw [realify_inner]
    exact hA.re_inner_nonneg_left (ofRealify x)

/-- Lift a bounded real-linear operator commuting with `mulIReal` to `H →L[ℂ] H`. -/
def liftComplexCLM (A : Realify H →L[ℝ] Realify H)
    (hcomm : A ∘L mulIReal = mulIReal ∘L A) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ofRealify (A (toRealify x))
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by
        have hI : ofRealify (A (toRealify (Complex.I • x))) =
            Complex.I • ofRealify (A (toRealify x)) :=
          congrArg ofRealify (DFunLike.congr_fun hcomm (toRealify x))
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        conv_lhs => rw [hc]
        rw [add_smul, mul_smul, toRealify_add, map_add, ofRealify_add,
          toRealify_smul_real, map_smul, ofRealify_smul_real,
          toRealify_smul_real, map_smul, ofRealify_smul_real,
          hI, ← mul_smul, ← add_smul, ← hc]
        rfl }
    ‖A‖ fun x ↦ by simpa using A.le_opNorm (toRealify x)

/-- Pointwise evaluation of `liftComplexCLM`. -/
@[simp] theorem liftComplexCLM_apply (A : Realify H →L[ℝ] Realify H)
    (hcomm : A ∘L mulIReal = mulIReal ∘L A) (x : H) :
    liftComplexCLM A hcomm x = ofRealify (A (toRealify x)) := rfl

/-- Realifying `liftComplexCLM A hcomm` recovers `A`. -/
@[simp] theorem toRealCLM_liftComplexCLM (A : Realify H →L[ℝ] Realify H)
    (hcomm : A ∘L mulIReal = mulIReal ∘L A) :
    toRealCLM (liftComplexCLM A hcomm) = A := by
  ext x; rfl

/-- Reconstruction of the complex inner product from the real inner product and `mulIReal`. -/
theorem complex_inner_eq_re_sub_I_mul_re (x y : H) :
    ⟪x, y⟫_ℂ = ((⟪toRealify x, toRealify y⟫_ℝ : ℂ) -
      Complex.I * (⟪toRealify x, mulIReal (toRealify y)⟫_ℝ : ℂ)) := by
  have h1 : (⟪toRealify x, toRealify y⟫_ℝ) = (⟪x, y⟫_ℂ).re := rfl
  have h2 : (⟪toRealify x, mulIReal (toRealify y)⟫_ℝ) = -(⟪x, y⟫_ℂ).im := by
    change (⟪x, Complex.I • y⟫_ℂ).re = -(⟪x, y⟫_ℂ).im
    rw [inner_smul_right]; simp
  rw [h1, h2]
  apply Complex.ext <;> simp

/-- Lifting a real-self-adjoint operator commuting with `mulIReal` yields a complex-self-adjoint
operator. -/
theorem isSelfAdjoint_liftComplexCLM [CompleteSpace H] (A : Realify H →L[ℝ] Realify H)
    (hcomm : A ∘L mulIReal = mulIReal ∘L A) (hsa : IsSelfAdjoint A) :
    IsSelfAdjoint (liftComplexCLM A hcomm) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  have hre : ⟪toRealify (liftComplexCLM A hcomm x), toRealify y⟫_ℝ =
      ⟪toRealify x, toRealify (liftComplexCLM A hcomm y)⟫_ℝ := by
    change ⟪A (toRealify x), toRealify y⟫_ℝ = ⟪toRealify x, A (toRealify y)⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
  have him : ⟪toRealify (liftComplexCLM A hcomm x), mulIReal (toRealify y)⟫_ℝ =
      ⟪toRealify x, mulIReal (toRealify (liftComplexCLM A hcomm y))⟫_ℝ := by
    change ⟪A (toRealify x), mulIReal (toRealify y)⟫_ℝ =
      ⟪toRealify x, mulIReal (A (toRealify y))⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, hcomm, ContinuousLinearMap.comp_apply]
  rw [complex_inner_eq_re_sub_I_mul_re, complex_inner_eq_re_sub_I_mul_re, hre, him]

/-- Lifting a real-positive operator commuting with `mulIReal` yields a complex-positive
operator. -/
theorem isPositive_liftComplexCLM [CompleteSpace H] (A : Realify H →L[ℝ] Realify H)
    (hcomm : A ∘L mulIReal = mulIReal ∘L A) (hpos : A.IsPositive) :
    (liftComplexCLM A hcomm).IsPositive := by
  have hsa : IsSelfAdjoint (liftComplexCLM A hcomm) :=
    isSelfAdjoint_liftComplexCLM A hcomm hpos.isSelfAdjoint
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨hsa, fun x ↦ ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · exact hpos.inner_nonneg_left (toRealify x)
  · have hconj : starRingEnd ℂ ⟪liftComplexCLM A hcomm x, x⟫_ℂ =
        ⟪liftComplexCLM A hcomm x, x⟫_ℂ := by
      rw [inner_conj_symm]
      exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa x x).symm
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith

/-- Lift a bounded real-linear operator anticommuting with `mulIReal` to a bounded conjugate-linear
operator `H →L⋆[ℂ] H`. -/
def liftAntilinearCLM (A : Realify H →L[ℝ] Realify H)
    (hanti : A ∘L mulIReal = -(mulIReal ∘L A)) : H →L⋆[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ofRealify (A (toRealify x))
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by
        have hI : ofRealify (A (toRealify (Complex.I • x))) =
            -(Complex.I • ofRealify (A (toRealify x))) :=
          congrArg ofRealify (DFunLike.congr_fun hanti (toRealify x))
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        conv_lhs => rw [hc]
        rw [add_smul, mul_smul, toRealify_add, map_add, ofRealify_add,
          toRealify_smul_real, map_smul, ofRealify_smul_real,
          toRealify_smul_real, map_smul, ofRealify_smul_real, hI, smul_neg, ← mul_smul,
          hconj, sub_smul, sub_eq_add_neg] }
    ‖A‖ fun x ↦ by simpa using A.le_opNorm (toRealify x)

/-- Pointwise evaluation of `liftAntilinearCLM`. -/
@[simp] theorem liftAntilinearCLM_apply (A : Realify H →L[ℝ] Realify H)
    (hanti : A ∘L mulIReal = -(mulIReal ∘L A)) (x : H) :
    liftAntilinearCLM A hanti x = ofRealify (A (toRealify x)) := rfl

end RealifySection

section RealSubspaces

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every orthogonal projection onto a closed submodule is a positive operator. -/
theorem isPositive_starProjection {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    K.starProjection.IsPositive :=
  (ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint
    (Submodule.isIdempotentElem_starProjection K)).mpr (isSelfAdjoint_starProjection K)

/-- Every operator in a von Neumann algebra decomposes into self-adjoint real and imaginary parts
within the algebra. -/
theorem exists_sa_decomp {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ M) :
    ∃ a1 a2 : H →L[ℂ] H, a1 ∈ M ∧ IsSelfAdjoint a1 ∧ a2 ∈ M ∧ IsSelfAdjoint a2 ∧
      a = a1 + Complex.I • a2 ∧ star a = a1 - Complex.I • a2 := by
  let a1 : H →L[ℂ] H := (2⁻¹ : ℂ) • (a + star a)
  let a2 : H →L[ℂ] H := ((2⁻¹ : ℂ) * (-Complex.I)) • (a - star a)
  have h1M : a1 ∈ M := SMulMemClass.smul_mem _ (add_mem ha (star_mem ha))
  have h2M : a2 ∈ M := SMulMemClass.smul_mem _ (sub_mem ha (star_mem ha))
  have h2c : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  have h1sa : IsSelfAdjoint a1 := by
    rw [IsSelfAdjoint]
    change star ((2⁻¹ : ℂ) • (a + star a)) = (2⁻¹ : ℂ) • (a + star a)
    rw [star_smul, star_add, star_star, add_comm, RCLike.star_def, h2c]
  have h2sa : IsSelfAdjoint a2 := by
    rw [IsSelfAdjoint]
    change star (((2⁻¹ : ℂ) * (-Complex.I)) • (a - star a)) =
      ((2⁻¹ : ℂ) * (-Complex.I)) • (a - star a)
    rw [star_smul, star_sub, star_star, RCLike.star_def, map_mul, map_neg, h2c,
      Complex.conj_I, neg_neg, ← neg_sub a (star a), smul_neg, ← neg_smul, mul_neg]
  have ha_eq : a = a1 + Complex.I • a2 := by
    change a = (2⁻¹ : ℂ) • (a + star a) +
      Complex.I • (((2⁻¹ : ℂ) * (-Complex.I)) • (a - star a))
    rw [smul_smul]
    have hc : Complex.I * ((2⁻¹ : ℂ) * -Complex.I) = 2⁻¹ := by
      calc Complex.I * ((2⁻¹ : ℂ) * -Complex.I)
          = (2⁻¹ : ℂ) * (-(Complex.I * Complex.I)) := by ring
        _ = 2⁻¹ := by simp
    rw [hc, ← smul_add]
    have hsum : a + star a + (a - star a) = (2 : ℂ) • a := by rw [two_smul]; abel
    rw [hsum, smul_smul]; simp
  have hstar_eq : star a = a1 - Complex.I • a2 := by
    have h1 : star a1 = a1 := h1sa.star_eq
    have h2 : star a2 = a2 := h2sa.star_eq
    calc star a = star (a1 + Complex.I • a2) := congrArg star ha_eq
      _ = star a1 + star (Complex.I • a2) := star_add a1 (Complex.I • a2)
      _ = a1 + star Complex.I • a2 := by rw [h1, star_smul, h2]
      _ = a1 - Complex.I • a2 := by
        rw [RCLike.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  exact ⟨a1, a2, h1M, h1sa, h2M, h2sa, ha_eq, hstar_eq⟩

/-- The closed real subspace $K = \overline{M_{sa}\Omega}$ in `Realify H`. -/
def saSubspace (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ (Realify H) :=
  (Submodule.span ℝ
    {x : Realify H | ∃ a ∈ M, IsSelfAdjoint a ∧ x = toRealify (a Ω)}).topologicalClosure

/-- The closed real subspace $iK = \overline{i M_{sa}\Omega}$ in `Realify H`. -/
def iSaSubspace (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ (Realify H) :=
  (saSubspace M Ω).map (mulIRealEquiv (H := H)).toLinearMap

/-- The real subspace `saSubspace M Ω` is topologically closed in `Realify H`. -/
theorem isClosed_saSubspace (M : VonNeumannAlgebra H) (Ω : H) :
    IsClosed (saSubspace M Ω : Set (Realify H)) :=
  Submodule.isClosed_topologicalClosure _

/-- Canonical orthogonal projection instance for the closed real subspace `saSubspace M Ω`. -/
instance instHasOrthogonalProjectionSaSubspace (M : VonNeumannAlgebra H) (Ω : H) :
    (saSubspace M Ω).HasOrthogonalProjection :=
  have : CompleteSpace (saSubspace M Ω) := (isClosed_saSubspace M Ω).completeSpace_coe
  inferInstance

/-- The real subspace `iSaSubspace M Ω` is topologically closed in `Realify H`. -/
theorem isClosed_iSaSubspace (M : VonNeumannAlgebra H) (Ω : H) :
    IsClosed (iSaSubspace M Ω : Set (Realify H)) := by
  have heq : (iSaSubspace M Ω : Set (Realify H)) =
      (mulIRealEquiv (H := H)).symm ⁻¹' (saSubspace M Ω : Set (Realify H)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨mulIRealEquiv.symm x, hx, by simp⟩
  rw [heq]
  exact (isClosed_saSubspace M Ω).preimage mulIRealEquiv.symm.continuous

/-- Canonical orthogonal projection instance for the closed real subspace `iSaSubspace M Ω`. -/
instance instHasOrthogonalProjectionISaSubspace (M : VonNeumannAlgebra H) (Ω : H) :
    (iSaSubspace M Ω).HasOrthogonalProjection :=
  have : CompleteSpace (iSaSubspace M Ω) := (isClosed_iSaSubspace M Ω).completeSpace_coe
  inferInstance

/-- For every self-adjoint $a \in M$, the vector `toRealify (a Ω)` lies in `saSubspace M Ω`. -/
theorem apply_mem_saSubspace {M : VonNeumannAlgebra H} {Ω : H} {a : H →L[ℂ] H}
    (ha : a ∈ M) (hsa : IsSelfAdjoint a) : toRealify (a Ω) ∈ saSubspace M Ω :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, hsa, rfl⟩)

/-- Membership in `iSaSubspace M Ω` is equivalent to `mulIReal x ∈ saSubspace M Ω`. -/
theorem mem_iSaSubspace_iff {M : VonNeumannAlgebra H} {Ω : H} {x : Realify H} :
    x ∈ iSaSubspace M Ω ↔ mulIReal x ∈ saSubspace M Ω := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change mulIReal (mulIReal y) ∈ saSubspace M Ω
    rw [mulIReal_mulIReal_apply]
    exact neg_mem hy
  · intro hx
    refine ⟨-mulIReal x, neg_mem hx, ?_⟩
    change mulIReal (-mulIReal x) = x
    rw [map_neg, mulIReal_mulIReal_apply, neg_neg]

/-- Multiplication by `i` maps `saSubspace M Ω` into `iSaSubspace M Ω`. -/
theorem mulIReal_mem_iSaSubspace {M : VonNeumannAlgebra H} {Ω : H} {x : Realify H}
    (hx : x ∈ saSubspace M Ω) : mulIReal x ∈ iSaSubspace M Ω :=
  ⟨x, hx, rfl⟩

/-- Characterization of the real orthogonal complement `(saSubspace M Ω)ᗮ` via self-adjoint
elements of `M`. -/
theorem mem_orthogonal_saSubspace_iff {M : VonNeumannAlgebra H} {Ω : H} {ζ : Realify H} :
    ζ ∈ (saSubspace M Ω)ᗮ ↔
      ∀ a ∈ M, IsSelfAdjoint a → (⟪a Ω, ofRealify ζ⟫_ℂ).re = 0 := by
  constructor
  · intro hζ a ha hsa
    exact (Submodule.mem_orthogonal _ _).mp hζ _ (apply_mem_saSubspace ha hsa)
  · intro h
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hcl : (saSubspace M Ω : Set (Realify H)) ⊆ {y : Realify H | ⟪y, ζ⟫_ℝ = 0} := by
      rw [saSubspace, Submodule.topologicalClosure_coe]
      refine closure_minimal (fun y hy ↦ ?_)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      change ⟪y, ζ⟫_ℝ = 0
      refine Submodule.span_induction (mem := fun _ hmem ↦ ?_) (zero := by simp)
        (add := fun u v _ _ hu hv ↦ by simp [inner_add_left, hu, hv])
        (smul := fun r u _ hu ↦ by simp [inner_smul_left, hu]) hy
      rcases hmem with ⟨a, ha, hsa, rfl⟩
      exact h a ha hsa
    exact hcl hx

private lemma iSaSubspace_commutant_le_orthogonal (M : VonNeumannAlgebra H) (Ω : H) :
    iSaSubspace M.commutant Ω ≤ (saSubspace M Ω)ᗮ := by
  intro x hx
  rw [mem_iSaSubspace_iff] at hx
  rw [mem_orthogonal_saSubspace_iff]
  intro a ha hsa
  have hcl : (saSubspace M.commutant Ω : Set (Realify H)) ⊆
      {y : Realify H | (⟪a Ω, (-Complex.I) • ofRealify y⟫_ℂ).re = 0} := by
    rw [saSubspace, Submodule.topologicalClosure_coe]
    refine closure_minimal (fun y hy ↦ ?_)
      (isClosed_eq (Complex.continuous_re.comp (continuous_const.inner
        (continuous_const.smul realifyEquiv.symm.continuous))) continuous_const)
    change (⟪a Ω, (-Complex.I) • ofRealify y⟫_ℂ).re = 0
    refine Submodule.span_induction (mem := fun _ hmem ↦ ?_) (zero := by simp)
      (add := fun u v _ _ hu hv ↦ by
        rw [ofRealify_add, smul_add, inner_add_right, Complex.add_re, hu, hv, add_zero])
      (smul := fun r u _ hu ↦ by
        rw [ofRealify_smul_real, smul_comm, inner_smul_right, Complex.re_ofReal_mul, hu, mul_zero])
      hy
    rcases hmem with ⟨b, hb, hsb, rfl⟩
    change (⟪a Ω, (-Complex.I) • (b Ω)⟫_ℂ).re = 0
    have hab_sa : IsSelfAdjoint (a * b) := by
      rw [IsSelfAdjoint, star_mul, hsa.star_eq, hsb.star_eq]
      exact (mem_commutant_iff.mp hb a ha).symm
    have hreal : starRingEnd ℂ ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (a * b) Ω⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hab_sa.star_eq]
    have him0 : (⟪Ω, (a * b) Ω⟫_ℂ).im = 0 := by
      have := congrArg Complex.im hreal
      simp only [Complex.conj_im] at this
      linarith
    have hinner :
        ⟪a Ω, (-Complex.I) • (b Ω)⟫_ℂ = (-Complex.I) * ⟪Ω, (a * b) Ω⟫_ℂ := by
      rw [inner_smul_right, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
    rw [hinner, Complex.mul_re]
    simp only [Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im,
      Complex.I_im, him0, mul_zero, sub_self]
  have hmem : (⟪a Ω, (-Complex.I) • ofRealify (mulIReal x)⟫_ℂ).re = 0 := hcl hx
  have hEq : (-Complex.I) • ofRealify (mulIReal x) = ofRealify x := by
    change (-Complex.I) • (Complex.I • ofRealify x) = ofRealify x
    rw [smul_smul]; simp
  rwa [hEq] at hmem

/-- **Rieffel–van Daele real orthogonal duality:** when `Ω` is cyclic for `M`, the real
orthogonal complement of $K = \overline{M_{sa}\Omega}$ is
$iK' = \overline{i M'_{sa}\Omega}$. -/
theorem orthogonal_saSubspace_eq {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω) :
    (saSubspace M Ω)ᗮ = iSaSubspace M.commutant Ω := by
  have hle : iSaSubspace M.commutant Ω ≤ (saSubspace M Ω)ᗮ :=
    iSaSubspace_commutant_le_orthogonal M Ω
  refine le_antisymm ?_ hle
  have hzero : ∀ ζ : Realify H,
      ζ ∈ (saSubspace M Ω)ᗮ → ζ ∈ (iSaSubspace M.commutant Ω)ᗮ → ζ = 0 := by
    intro ζ hζK hζiK'
    let H2 := PiLp 2 (fun _ : Fin 2 ↦ H)
    let v0 : H2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Ω else ofRealify ζ)
    let vPerp : H2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then ofRealify ζ else Ω)
    let W : Submodule ℂ H2 :=
      (Submodule.span ℂ
        {w : H2 | ∃ a ∈ M, w = PiLp.diagStarAlgHom ℂ H (Fin 2) a v0}).topologicalClosure
    have hW_closed : IsClosed (W : Set H2) := Submodule.isClosed_topologicalClosure _
    have _ : CompleteSpace W := hW_closed.completeSpace_coe
    have _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    let E : H2 →L[ℂ] H2 := W.starProjection
    have hE_comm (a : H →L[ℂ] H) (ha : a ∈ M) :
        E * PiLp.diagStarAlgHom ℂ H (Fin 2) a = PiLp.diagStarAlgHom ℂ H (Fin 2) a * E := by
      have hinv (t : H →L[ℂ] H) (ht : t ∈ M) :
          W ∈ Module.End.invtSubmodule ((PiLp.diagStarAlgHom ℂ H (Fin 2) t : H2 →L[ℂ] H2) :
            Module.End ℂ H2) := by
        rw [Module.End.mem_invtSubmodule]
        refine Submodule.topologicalClosure_minimal _ ?_
          (hW_closed.preimage (PiLp.diagStarAlgHom ℂ H (Fin 2) t).continuous)
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, hs, rfl⟩
        change PiLp.diagStarAlgHom ℂ H (Fin 2) t (PiLp.diagStarAlgHom ℂ H (Fin 2) s v0) ∈ W
        rw [← mul_apply_eq_comp, ← map_mul]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨t * s, mul_mem ht hs, rfl⟩)
      have hadj : W ∈ Module.End.invtSubmodule
          (((PiLp.diagStarAlgHom ℂ H (Fin 2) a : H2 →L[ℂ] H2)† : H2 →L[ℂ] H2) :
            Module.End ℂ H2) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        exact hinv (star a) (star_mem ha)
      exact ((Submodule.isReducing_coe_iff_commute_starProjection (U := W)
        (A := PiLp.diagStarAlgHom ℂ H (Fin 2) a)).mp
        (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
          ⟨hinv a ha, hadj⟩)).eq
    let b (i j : Fin 2) : H →L[ℂ] H := E.piLpEntry i j
    have hb_mem (i j : Fin 2) : b i j ∈ M.commutant := by
      rw [mem_commutant_iff]
      intro a ha
      ext x
      have hEq := congrArg (fun w : H2 ↦ w i)
        (DFunLike.congr_fun (hE_comm a ha) (PiLp.single 2 j x))
      rw [mul_apply_eq_comp, mul_apply_eq_comp, PiLp.diagStarAlgHom_apply_single,
        PiLp.diagStarAlgHom_apply] at hEq
      simpa [b, mul_apply_eq_comp] using hEq.symm
    have hE_sa : IsSelfAdjoint E := isSelfAdjoint_starProjection W
    have hb_adj (i j : Fin 2) : (b i j)† = b j i := by
      rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      have h1 : ⟪b j i x, y⟫_ℂ = ⟪E (PiLp.single 2 i x), PiLp.single 2 j y⟫_ℂ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases j <;> simp [b]
      have h2 : ⟪x, b i j y⟫_ℂ = ⟪PiLp.single 2 i x, E (PiLp.single 2 j y)⟫_ℂ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases i <;> simp [b]
      rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, hE_sa.adjoint_eq]
    have hb00_nonneg : 0 ≤ b 0 0 := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
      intro x
      have hpos : E.IsPositive := isPositive_starProjection W
      have h := (ContinuousLinearMap.isPositive_iff_complex E).mp hpos (PiLp.single 2 0 x)
      have heq : ⟪E (PiLp.single 2 0 x), PiLp.single 2 0 x⟫_ℂ = ⟪b 0 0 x, x⟫_ℂ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [b]
      rwa [heq] at h
    have h1_sub_b11_nonneg : 0 ≤ (1 : H →L[ℂ] H) - b 1 1 := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
      intro x
      have hEq : (1 : H2 →L[ℂ] H2) - E = Wᗮ.starProjection :=
        ContinuousLinearMap.ext fun w ↦ by
          have h := Submodule.starProjection_add_starProjection_orthogonal (K := W) w
          change w - E w = Wᗮ.starProjection w
          exact (eq_sub_of_add_eq' h).symm
      have hpos : ((1 : H2 →L[ℂ] H2) - E).IsPositive := by
        rw [hEq]
        exact isPositive_starProjection Wᗮ
      have h := (ContinuousLinearMap.isPositive_iff_complex _).mp hpos (PiLp.single 2 1 x)
      have heq : ⟪((1 : H2 →L[ℂ] H2) - E) (PiLp.single 2 1 x), PiLp.single 2 1 x⟫_ℂ =
          ⟪((1 : H →L[ℂ] H) - b 1 1) x, x⟫_ℂ := by
        rw [sub_apply, sub_apply, one_apply_eq_self, one_apply_eq_self,
          inner_sub_left, inner_sub_left]
        congr 1
        · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
        · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [b]
      rwa [heq] at h
    have hv0_mem : v0 ∈ W := by
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, M.one_mem, ?_⟩)
      simp
    have hvPerp_orth : vPerp ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hcl : (W : Set H2) ⊆ {u : H2 | ⟪u, vPerp⟫_ℂ = 0} := by
        rw [show (W : Set H2) = closure _ from Submodule.topologicalClosure_coe _]
        refine closure_minimal (fun u hu ↦ ?_)
          (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
        change ⟪u, vPerp⟫_ℂ = 0
        refine Submodule.span_induction (mem := fun _ hmem ↦ ?_) (zero := by simp)
          (add := fun x y _ _ hx hy ↦ by simp [inner_add_left, hx, hy])
          (smul := fun c x _ hx ↦ by simp [inner_smul_left, hx]) hu
        rcases hmem with ⟨a, ha, rfl⟩
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [PiLp.diagStarAlgHom_apply]
        change ⟪a Ω, ofRealify ζ⟫_ℂ + ⟪a (ofRealify ζ), Ω⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
        obtain ⟨a1, a2, h1M, h1sa, h2M, h2sa, ha_eq, hstar_eq⟩ := exists_sa_decomp ha
        have hre1 : (⟪a1 Ω, ofRealify ζ⟫_ℂ).re = 0 :=
          (mem_orthogonal_saSubspace_iff.mp hζK) a1 h1M h1sa
        have hre2 : (⟪a2 Ω, ofRealify ζ⟫_ℂ).re = 0 :=
          (mem_orthogonal_saSubspace_iff.mp hζK) a2 h2M h2sa
        rw [hstar_eq, ha_eq]
        simp only [add_apply, sub_apply, smul_apply, inner_add_left, inner_sub_right,
          inner_smul_left, inner_smul_right, Complex.conj_I]
        have h1L : ⟪Ω, a1 (ofRealify ζ)⟫_ℂ = ⟪a1 Ω, ofRealify ζ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            h1sa.star_eq]
        have h2L : ⟪Ω, a2 (ofRealify ζ)⟫_ℂ = ⟪a2 Ω, ofRealify ζ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            h2sa.star_eq]
        have h1R : ⟪a1 (ofRealify ζ), Ω⟫_ℂ = starRingEnd ℂ ⟪a1 Ω, ofRealify ζ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            h1sa.star_eq, inner_conj_symm]
        have h2R : ⟪a2 (ofRealify ζ), Ω⟫_ℂ = starRingEnd ℂ ⟪a2 Ω, ofRealify ζ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            h2sa.star_eq, inner_conj_symm]
        rw [h1L, h2L, h1R, h2R]
        have hc1 :
            ⟪a1 Ω, ofRealify ζ⟫_ℂ + starRingEnd ℂ ⟪a1 Ω, ofRealify ζ⟫_ℂ = 0 := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
              Complex.zero_re, Complex.zero_im, hre1] <;> ring
        have hc2 :
            ⟪a2 Ω, ofRealify ζ⟫_ℂ + starRingEnd ℂ ⟪a2 Ω, ofRealify ζ⟫_ℂ = 0 := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
              Complex.zero_re, Complex.zero_im, hre2] <;> ring
        calc ⟪a1 Ω, ofRealify ζ⟫_ℂ - Complex.I * ⟪a2 Ω, ofRealify ζ⟫_ℂ +
              (starRingEnd ℂ ⟪a1 Ω, ofRealify ζ⟫_ℂ +
                -Complex.I * starRingEnd ℂ ⟪a2 Ω, ofRealify ζ⟫_ℂ)
            = (⟪a1 Ω, ofRealify ζ⟫_ℂ + starRingEnd ℂ ⟪a1 Ω, ofRealify ζ⟫_ℂ) -
                Complex.I * (⟪a2 Ω, ofRealify ζ⟫_ℂ +
                  starRingEnd ℂ ⟪a2 Ω, ofRealify ζ⟫_ℂ) := by ring
          _ = 0 := by rw [hc1, hc2]; ring
      exact hcl hw
    have hEv0 : E v0 = v0 := Submodule.starProjection_eq_self_iff.mpr hv0_mem
    have hEvPerp : E vPerp = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff W).mpr hvPerp_orth
    have eq1 : b 0 0 Ω + b 0 1 (ofRealify ζ) = Ω := by
      have h := congrArg (fun w : H2 ↦ w 0) hEv0
      rw [E.apply_eq_sum_piLpEntry v0 0, Fin.sum_univ_two] at h
      simpa [b, v0] using h
    have eq2 : b 1 0 Ω + b 1 1 (ofRealify ζ) = ofRealify ζ := by
      have h := congrArg (fun w : H2 ↦ w 1) hEv0
      rw [E.apply_eq_sum_piLpEntry v0 1, Fin.sum_univ_two] at h
      simpa [b, v0] using h
    have eq3 : b 0 0 (ofRealify ζ) + b 0 1 Ω = 0 := by
      have h := congrArg (fun w : H2 ↦ w 0) hEvPerp
      rw [E.apply_eq_sum_piLpEntry vPerp 0, Fin.sum_univ_two] at h
      simpa [b, vPerp] using h
    have hsum : (b 0 0 + (1 - b 1 1)) (ofRealify ζ) = (b 1 0 - b 0 1) Ω := by
      have hA : b 0 0 (ofRealify ζ) = -b 0 1 Ω := eq_neg_of_add_eq_zero_left eq3
      have hB : ((1 : H →L[ℂ] H) - b 1 1) (ofRealify ζ) = b 1 0 Ω := by
        change ofRealify ζ - b 1 1 (ofRealify ζ) = b 1 0 Ω
        exact sub_eq_of_eq_add eq2.symm
      simp only [add_apply, sub_apply, hA, hB]
      abel
    have hskew_mem : toRealify ((b 1 0 - b 0 1) Ω) ∈ iSaSubspace M.commutant Ω := by
      rw [mem_iSaSubspace_iff]
      have hT_mem : Complex.I • (b 1 0 - b 0 1) ∈ M.commutant :=
        SMulMemClass.smul_mem _ (sub_mem (hb_mem 1 0) (hb_mem 0 1))
      have hT_sa : IsSelfAdjoint (Complex.I • (b 1 0 - b 0 1)) := by
        rw [IsSelfAdjoint, star_smul, star_sub, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.star_eq_adjoint, hb_adj 1 0, hb_adj 0 1, RCLike.star_def,
          Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
      simpa [mulIReal_apply] using apply_mem_saSubspace (M := M.commutant) hT_mem hT_sa
    have hre0 : (⟪ofRealify ζ, (b 0 0 + (1 - b 1 1)) (ofRealify ζ)⟫_ℂ).re = 0 := by
      rw [hsum]
      exact (Submodule.mem_orthogonal' _ _).mp hζiK' _ hskew_mem
    have hnn1 : 0 ≤ (⟪ofRealify ζ, b 0 0 (ofRealify ζ)⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hb00_nonneg).re_inner_nonneg_right
        (ofRealify ζ)
    have hnn2 : 0 ≤ (⟪ofRealify ζ, ((1 : H →L[ℂ] H) - b 1 1) (ofRealify ζ)⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp h1_sub_b11_nonneg).re_inner_nonneg_right
        (ofRealify ζ)
    have hre_add : (⟪ofRealify ζ, b 0 0 (ofRealify ζ)⟫_ℂ).re +
        (⟪ofRealify ζ, ((1 : H →L[ℂ] H) - b 1 1) (ofRealify ζ)⟫_ℂ).re = 0 := by
      simpa [add_apply, inner_add_right] using hre0
    have hre1_zero : (⟪ofRealify ζ, b 0 0 (ofRealify ζ)⟫_ℂ).re = 0 := by linarith
    have hpos_ker : ∀ (T : H →L[ℂ] H),
        0 ≤ T → ∀ x : H, (⟪x, T x⟫_ℂ).re = 0 → T x = 0 := by
      intro T hT x hx
      obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
      have hnorm : ‖S x‖ ^ 2 = 0 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
        have heq : (⟪S x, S x⟫_ℂ).re = (⟪x, (star S * S) x⟫_ℂ).re := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
        exact heq.trans hx
      have hSx : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      simp [mul_apply_eq_comp, hSx]
    have hb00_ζ : b 0 0 (ofRealify ζ) = 0 := hpos_ker (b 0 0) hb00_nonneg (ofRealify ζ) hre1_zero
    have hsep' : M.commutant.IsSeparatingVector Ω :=
      M.isCyclicVector_iff_isSeparatingVector_commutant.mp hcyc
    have hb01_zero : b 0 1 = 0 := hsep' (hb_mem 0 1) (by simpa [hb00_ζ] using eq3)
    have hb00_one : b 0 0 = 1 := by
      have hdiff : (b 0 0 - 1) Ω = 0 := by
        change b 0 0 Ω - Ω = 0
        have : b 0 0 Ω = Ω := by simpa [hb01_zero] using eq1
        rw [this, sub_self]
      exact sub_eq_zero.mp (hsep' (sub_mem (hb_mem 0 0) M.commutant.one_mem) hdiff)
    have hζ0 : ofRealify ζ = 0 := by simpa [hb00_one] using hb00_ζ
    exact hζ0
  intro x hx
  set y := x - (iSaSubspace M.commutant Ω).starProjection x
  have hy1 : y ∈ (saSubspace M Ω)ᗮ :=
    sub_mem hx (hle (Submodule.starProjection_apply_mem _ x))
  have hy2 : y ∈ (iSaSubspace M.commutant Ω)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hy0 : y = 0 := hzero y hy1 hy2
  have hxeq : x = (iSaSubspace M.commutant Ω).starProjection x := sub_eq_zero.mp hy0
  rw [hxeq]
  exact Submodule.starProjection_apply_mem _ x

/-- Real orthogonal complement of $iK = \overline{i M_{sa}\Omega}$ is
$K' = \overline{M'_{sa}\Omega}$. -/
theorem orthogonal_iSaSubspace_eq {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω) :
    (iSaSubspace M Ω)ᗮ = saSubspace M.commutant Ω := by
  ext x
  constructor
  · intro hx
    have hIx : mulIReal x ∈ (saSubspace M Ω)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [← neg_eq_zero, ← mulIReal_inner_left]
      exact (Submodule.mem_orthogonal _ _).mp hx (mulIReal y) (mulIReal_mem_iSaSubspace hy)
    rw [orthogonal_saSubspace_eq hcyc, mem_iSaSubspace_iff, mulIReal_mulIReal_apply] at hIx
    simpa using neg_mem hIx
  · intro hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [mem_iSaSubspace_iff] at hy
    have hIx : mulIReal x ∈ (saSubspace M Ω)ᗮ := by
      rw [orthogonal_saSubspace_eq hcyc]
      exact mulIReal_mem_iSaSubspace hx
    have h0 := (Submodule.mem_orthogonal _ _).mp hIx (mulIReal y) hy
    have h1 : ⟪mulIReal y, mulIReal x⟫_ℝ = ⟪y, x⟫_ℝ :=
      mulIRealEquiv.inner_map_map y x
    rwa [h1] at h0

end RealSubspaces

section TomitaOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real orthogonal projection $P$ onto $K = \overline{M_{sa}\Omega}$. -/
def projP (M : VonNeumannAlgebra H) (Ω : H) : Realify H →L[ℝ] Realify H :=
  (saSubspace M Ω).starProjection

/-- The real orthogonal projection $Q$ onto $iK = \overline{i M_{sa}\Omega}$. -/
def projQ (M : VonNeumannAlgebra H) (Ω : H) : Realify H →L[ℝ] Realify H :=
  (iSaSubspace M Ω).starProjection

/-- Multiplication by `i` intertwines the projections `projP` and `projQ`: $Q I = I P$. -/
theorem projQ_comp_mulIReal (M : VonNeumannAlgebra H) (Ω : H) :
    projQ M Ω ∘L mulIReal = mulIReal ∘L projP M Ω := by
  ext x
  change (iSaSubspace M Ω).starProjection (mulIReal x) = mulIReal (projP M Ω x)
  have hmem : mulIReal (projP M Ω x) ∈ iSaSubspace M Ω :=
    mulIReal_mem_iSaSubspace (Submodule.starProjection_apply_mem _ x)
  have horth : mulIReal x - mulIReal (projP M Ω x) ∈ (iSaSubspace M Ω)ᗮ := by
    rw [← map_sub, Submodule.mem_orthogonal]
    intro y hy
    rw [mem_iSaSubspace_iff] at hy
    have h1 : ⟪y, mulIReal (x - projP M Ω x)⟫_ℝ =
        ⟪mulIReal y, mulIReal (mulIReal (x - projP M Ω x))⟫_ℝ :=
      (mulIRealEquiv.inner_map_map y _).symm
    rw [h1, mulIReal_mulIReal_apply, inner_neg_right, neg_eq_zero]
    exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal x) _ hy
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

/-- Multiplication by `i` intertwines `projP` and `projQ`: $P I = I Q$. -/
theorem projP_comp_mulIReal (M : VonNeumannAlgebra H) (Ω : H) :
    projP M Ω ∘L mulIReal = mulIReal ∘L projQ M Ω := by
  ext x
  have hx := DFunLike.congr_fun (projQ_comp_mulIReal M Ω) (mulIReal x)
  simp only [ContinuousLinearMap.comp_apply, mulIReal_mulIReal_apply, map_neg] at hx
  have hx2 := congrArg mulIReal hx
  simp only [map_neg, mulIReal_mulIReal_apply] at hx2
  exact neg_inj.mp hx2.symm

/-- For a cyclic vector `Ω`, the projection $P_{M'}$ onto $K'$ equals $1 - Q$. -/
theorem projP_commutant_eq {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω) :
    projP M.commutant Ω = 1 - projQ M Ω := by
  ext x
  change (saSubspace M.commutant Ω).starProjection x = x - (iSaSubspace M Ω).starProjection x
  have hxmem : x - (iSaSubspace M Ω).starProjection x ∈ saSubspace M.commutant Ω := by
    rw [← orthogonal_iSaSubspace_eq hcyc]
    exact Submodule.sub_starProjection_mem_orthogonal x
  have hxorth :
      x - (x - (iSaSubspace M Ω).starProjection x) ∈ (saSubspace M.commutant Ω)ᗮ := by
    rw [sub_sub_cancel, ← orthogonal_iSaSubspace_eq hcyc,
      Submodule.orthogonal_orthogonal (iSaSubspace M Ω)]
    exact Submodule.starProjection_apply_mem _ x
  exact Submodule.eq_starProjection_of_mem_orthogonal hxmem hxorth

/-- For a cyclic vector `Ω`, the projection $Q_{M'}$ onto $iK'$ equals $1 - P$. -/
theorem projQ_commutant_eq {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω) :
    projQ M.commutant Ω = 1 - projP M Ω := by
  ext x
  change (iSaSubspace M.commutant Ω).starProjection x = x - (saSubspace M Ω).starProjection x
  have hxmem : x - (saSubspace M Ω).starProjection x ∈ iSaSubspace M.commutant Ω := by
    rw [← orthogonal_saSubspace_eq hcyc]
    exact Submodule.sub_starProjection_mem_orthogonal x
  have hxorth :
      x - (x - (saSubspace M Ω).starProjection x) ∈ (iSaSubspace M.commutant Ω)ᗮ := by
    rw [sub_sub_cancel, ← orthogonal_saSubspace_eq hcyc,
      Submodule.orthogonal_orthogonal (saSubspace M Ω)]
    exact Submodule.starProjection_apply_mem _ x
  exact Submodule.eq_starProjection_of_mem_orthogonal hxmem hxorth

/-- For a cyclic vector `Ω` and self-adjoint $c \in M'$, $Q(c\Omega) = 0$. -/
theorem projQ_apply_eq_zero_of_commutant {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) {c : H →L[ℂ] H} (hc : c ∈ M.commutant)
    (hsc : IsSelfAdjoint c) : projQ M Ω (toRealify (c Ω)) = 0 := by
  rw [projQ, Submodule.starProjection_apply_eq_zero_iff, orthogonal_iSaSubspace_eq hcyc]
  exact apply_mem_saSubspace hc hsc

/-- The bounded positive complex-linear operator $R = P + Q : H \toL[\mathbb{C}] H$. -/
def opR (M : VonNeumannAlgebra H) (Ω : H) : H →L[ℂ] H :=
  liftComplexCLM (projP M Ω + projQ M Ω) (by
    ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply]
    have hp := DFunLike.congr_fun (projP_comp_mulIReal M Ω) x
    have hq := DFunLike.congr_fun (projQ_comp_mulIReal M Ω) x
    simp only [ContinuousLinearMap.comp_apply] at hp hq
    rw [hp, hq, map_add, add_comm])

/-- The bounded conjugate-linear real-self-adjoint operator $T = P - Q$ on `Realify H`. -/
def opT (M : VonNeumannAlgebra H) (Ω : H) : Realify H →L[ℝ] Realify H :=
  projP M Ω - projQ M Ω

/-- The realification of `opR M Ω` is `projP M Ω + projQ M Ω`. -/
theorem toRealCLM_opR (M : VonNeumannAlgebra H) (Ω : H) :
    toRealCLM (opR M Ω) = projP M Ω + projQ M Ω :=
  toRealCLM_liftComplexCLM _ _

/-- The operator `opT M Ω` anticommutes with `mulIReal`. -/
theorem opT_anti_mulIReal (M : VonNeumannAlgebra H) (Ω : H) :
    opT M Ω ∘L mulIReal = -(mulIReal ∘L opT M Ω) := by
  ext x
  simp only [opT, ContinuousLinearMap.comp_apply, sub_apply, neg_apply]
  have hp := DFunLike.congr_fun (projP_comp_mulIReal M Ω) x
  have hq := DFunLike.congr_fun (projQ_comp_mulIReal M Ω) x
  simp only [ContinuousLinearMap.comp_apply] at hp hq
  rw [hp, hq, map_sub, neg_sub]

/-- The operator `opT M Ω` is real-self-adjoint. -/
theorem isSelfAdjoint_opT (M : VonNeumannAlgebra H) (Ω : H) : IsSelfAdjoint (opT M Ω) :=
  (isSelfAdjoint_starProjection _).sub (isSelfAdjoint_starProjection _)

/-- The complex-linear operator `opR M Ω` is self-adjoint. -/
theorem isSelfAdjoint_opR (M : VonNeumannAlgebra H) (Ω : H) : IsSelfAdjoint (opR M Ω) :=
  isSelfAdjoint_liftComplexCLM _ _
    ((isSelfAdjoint_starProjection _).add (isSelfAdjoint_starProjection _))

/-- Positivity of `opR M Ω`: $0 \le R$. -/
theorem opR_nonneg (M : VonNeumannAlgebra H) (Ω : H) : 0 ≤ opR M Ω := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact isPositive_liftComplexCLM _ _
    ((isPositive_starProjection (saSubspace M Ω)).add
      (isPositive_starProjection (iSaSubspace M Ω)))

/-- Positivity of `2 - opR M Ω`: $0 \le 2 - R$. -/
theorem two_sub_opR_nonneg (M : VonNeumannAlgebra H) (Ω : H) :
    0 ≤ (2 : H →L[ℂ] H) - opR M Ω := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  let A1 : Realify H →L[ℝ] Realify H := 1 - projP M Ω
  let A2 : Realify H →L[ℝ] Realify H := 1 - projQ M Ω
  have h1P : A1.IsPositive := by
    have hEq : A1 = (saSubspace M Ω)ᗮ.starProjection := by
      ext x
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := saSubspace M Ω) x
      exact (eq_sub_of_add_eq' h).symm
    rw [hEq]
    exact isPositive_starProjection (saSubspace M Ω)ᗮ
  have h1Q : A2.IsPositive := by
    have hEq : A2 = (iSaSubspace M Ω)ᗮ.starProjection := by
      ext x
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := iSaSubspace M Ω) x
      exact (eq_sub_of_add_eq' h).symm
    rw [hEq]
    exact isPositive_starProjection (iSaSubspace M Ω)ᗮ
  have hpos := h1P.add h1Q
  have hcomm : (A1 + A2) ∘L mulIReal (H := H) = mulIReal (H := H) ∘L (A1 + A2) := by
    ext x
    have hp := DFunLike.congr_fun (projP_comp_mulIReal M Ω) x
    have hq := DFunLike.congr_fun (projQ_comp_mulIReal M Ω) x
    simp only [A1, A2, ContinuousLinearMap.comp_apply, add_apply, sub_apply] at hp hq ⊢
    change (mulIReal x - projP M Ω (mulIReal x)) + (mulIReal x - projQ M Ω (mulIReal x)) =
      mulIReal ((x - projP M Ω x) + (x - projQ M Ω x))
    rw [hp, hq, map_add, map_sub, map_sub]
    abel
  have hEq : (2 : H →L[ℂ] H) - opR M Ω = liftComplexCLM (A1 + A2) hcomm := by
    ext x
    have h2x : (2 : H →L[ℂ] H) x = x + x := by
      rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]; simp
    change (2 : H →L[ℂ] H) x -
        ofRealify (projP M Ω (toRealify x) + projQ M Ω (toRealify x)) =
      ofRealify ((toRealify x - projP M Ω (toRealify x)) +
        (toRealify x - projQ M Ω (toRealify x)))
    rw [h2x, ofRealify_add, ofRealify_add, ofRealify_sub, ofRealify_sub, ofRealify_toRealify]
    abel
  rw [hEq]
  exact isPositive_liftComplexCLM _ hcomm hpos

/-- Upper operator bound $R \le 2$. -/
theorem opR_le_two (M : VonNeumannAlgebra H) (Ω : H) : opR M Ω ≤ (2 : H →L[ℂ] H) :=
  sub_nonneg.mp (two_sub_opR_nonneg M Ω)

/-- Algebraic identity $T^2 = R(2 - R)$ in realified form. -/
theorem opT_sq (M : VonNeumannAlgebra H) (Ω : H) :
    opT M Ω * opT M Ω = toRealCLM (opR M Ω * ((2 : H →L[ℂ] H) - opR M Ω)) := by
  have hP2 : projP M Ω * projP M Ω = projP M Ω := Submodule.isIdempotentElem_starProjection _
  have hQ2 : projQ M Ω * projQ M Ω = projQ M Ω := Submodule.isIdempotentElem_starProjection _
  rw [toRealCLM_mul, toRealCLM_sub, toRealCLM_two, toRealCLM_opR, opT]
  have hL : (projP M Ω - projQ M Ω) * (projP M Ω - projQ M Ω) =
      projP M Ω + projQ M Ω - projP M Ω * projQ M Ω - projQ M Ω * projP M Ω := by
    rw [sub_mul, mul_sub, mul_sub, hP2, hQ2]; abel
  have hR : (projP M Ω + projQ M Ω) * (2 - (projP M Ω + projQ M Ω)) =
      projP M Ω + projQ M Ω - projP M Ω * projQ M Ω - projQ M Ω * projP M Ω := by
    rw [mul_sub, mul_add, add_mul, add_mul, add_mul, hP2, hQ2,
      show (2 : Realify H →L[ℝ] Realify H) = 1 + 1 from one_add_one_eq_two.symm]
    simp only [mul_add, mul_one]
    abel
  rw [hL, hR]

/-- Intertwining identity $T R = (2 - R) T$ in realified form. -/
theorem opT_comp_opR (M : VonNeumannAlgebra H) (Ω : H) :
    opT M Ω * toRealCLM (opR M Ω) = toRealCLM ((2 : H →L[ℂ] H) - opR M Ω) * opT M Ω := by
  have hP2 : projP M Ω * projP M Ω = projP M Ω := Submodule.isIdempotentElem_starProjection _
  have hQ2 : projQ M Ω * projQ M Ω = projQ M Ω := Submodule.isIdempotentElem_starProjection _
  rw [toRealCLM_sub, toRealCLM_two, toRealCLM_opR, opT]
  rw [sub_mul, mul_add, mul_add, sub_mul, add_mul, mul_sub, mul_sub, mul_sub, hP2, hQ2,
    show (2 : Realify H →L[ℝ] Realify H) = 1 + 1 from one_add_one_eq_two.symm]
  simp only [add_mul, one_mul]
  abel

/-- Action of `opT` on vectors of the form `a Ω` ($a \in M$): $T(a\Omega) = (2 - R)(a^*\Omega)$. -/
theorem opT_apply_mem {M : VonNeumannAlgebra H} {Ω : H} {a : H →L[ℂ] H} (ha : a ∈ M) :
    opT M Ω (toRealify (a Ω)) = toRealify (((2 : H →L[ℂ] H) - opR M Ω) ((star a) Ω)) := by
  have hsa_case : ∀ b ∈ M, IsSelfAdjoint b →
      opT M Ω (toRealify (b Ω)) = toRealify (((2 : H →L[ℂ] H) - opR M Ω) (b Ω)) := by
    intro b hb hsb
    have hP : projP M Ω (toRealify (b Ω)) = toRealify (b Ω) :=
      Submodule.starProjection_eq_self_iff.mpr (apply_mem_saSubspace hb hsb)
    change projP M Ω (toRealify (b Ω)) - projQ M Ω (toRealify (b Ω)) =
      toRealify ((2 : H →L[ℂ] H) (b Ω) - opR M Ω (b Ω))
    rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
    change projP M Ω (toRealify (b Ω)) - projQ M Ω (toRealify (b Ω)) =
      (toRealify (b Ω) + toRealify (b Ω)) -
        (projP M Ω (toRealify (b Ω)) + projQ M Ω (toRealify (b Ω)))
    rw [hP]; abel
  obtain ⟨a1, a2, h1M, h1sa, h2M, h2sa, ha_eq, hstar_eq⟩ := exists_sa_decomp ha
  have hI : opT M Ω (mulIReal (toRealify (a2 Ω))) =
      -(mulIReal (opT M Ω (toRealify (a2 Ω)))) :=
    DFunLike.congr_fun (opT_anti_mulIReal M Ω) (toRealify (a2 Ω))
  rw [hstar_eq, ha_eq]
  simp only [add_apply, sub_apply, smul_apply, toRealify_add, map_add, map_sub, map_smul]
  have h1 := hsa_case a1 h1M h1sa
  have h2 := hsa_case a2 h2M h2sa
  change opT M Ω (toRealify (a1 Ω)) + opT M Ω (mulIReal (toRealify (a2 Ω))) = _
  rw [hI, h1, h2, ← sub_eq_add_neg]
  rfl

/-- Action of `opT` on commutant vectors `b Ω` ($b \in M'$): $T(b\Omega) = R(b^*\Omega)$. -/
theorem opT_apply_mem_commutant {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    {b : H →L[ℂ] H} (hb : b ∈ M.commutant) :
    opT M Ω (toRealify (b Ω)) = toRealify (opR M Ω ((star b) Ω)) := by
  have hsa_case : ∀ c ∈ M.commutant, IsSelfAdjoint c →
      opT M Ω (toRealify (c Ω)) = toRealify (opR M Ω (c Ω)) := by
    intro c hc hsc
    have hQ : projQ M Ω (toRealify (c Ω)) = 0 :=
      projQ_apply_eq_zero_of_commutant hcyc hc hsc
    change projP M Ω (toRealify (c Ω)) - projQ M Ω (toRealify (c Ω)) =
      projP M Ω (toRealify (c Ω)) + projQ M Ω (toRealify (c Ω))
    rw [hQ]; abel
  obtain ⟨b1, b2, h1M, h1sa, h2M, h2sa, hb_eq, hstar_eq⟩ := exists_sa_decomp hb
  have hI : opT M Ω (mulIReal (toRealify (b2 Ω))) =
      -(mulIReal (opT M Ω (toRealify (b2 Ω)))) :=
    DFunLike.congr_fun (opT_anti_mulIReal M Ω) (toRealify (b2 Ω))
  rw [hstar_eq, hb_eq]
  simp only [add_apply, sub_apply, smul_apply, toRealify_add, map_add, map_sub, map_smul]
  have h1 := hsa_case b1 h1M h1sa
  have h2 := hsa_case b2 h2M h2sa
  change opT M Ω (toRealify (b1 Ω)) + opT M Ω (mulIReal (toRealify (b2 Ω))) = _
  rw [hI, h1, h2, ← sub_eq_add_neg]
  rfl

/-- When `Ω` is cyclic for `M`, the positive operator `opR M Ω` is injective. -/
theorem opR_injective {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω) :
    Function.Injective (opR M Ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsum : projP M Ω (toRealify x) + projQ M Ω (toRealify x) = 0 := by
    have h1 := congrArg toRealify hx
    change (projP M Ω + projQ M Ω) (toRealify x) = 0 at h1
    exact h1
  have hinner : ⟪toRealify x, projP M Ω (toRealify x)⟫_ℝ +
      ⟪toRealify x, projQ M Ω (toRealify x)⟫_ℝ = 0 := by
    rw [← inner_add_right, hsum, inner_zero_right]
  have hPnn : 0 ≤ ⟪toRealify x, projP M Ω (toRealify x)⟫_ℝ :=
    (isPositive_starProjection (saSubspace M Ω)).inner_nonneg_right (toRealify x)
  have hQnn : 0 ≤ ⟪toRealify x, projQ M Ω (toRealify x)⟫_ℝ :=
    (isPositive_starProjection (iSaSubspace M Ω)).inner_nonneg_right (toRealify x)
  have hP0 : ⟪toRealify x, projP M Ω (toRealify x)⟫_ℝ = 0 := by linarith
  have hQ0 : ⟪toRealify x, projQ M Ω (toRealify x)⟫_ℝ = 0 := by linarith
  have hPx : projP M Ω (toRealify x) = 0 := by
    have hn : ‖projP M Ω (toRealify x)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hid : ContinuousLinearMap.adjoint (projP M Ω) (projP M Ω (toRealify x)) =
          projP M Ω (toRealify x) := by
        rw [projP, (isSelfAdjoint_starProjection (saSubspace M Ω)).adjoint_eq]
        exact DFunLike.congr_fun
          (Submodule.isIdempotentElem_starProjection (saSubspace M Ω)) (toRealify x)
      rw [← ContinuousLinearMap.adjoint_inner_right, hid]; exact hP0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hQx : projQ M Ω (toRealify x) = 0 := by
    have hn : ‖projQ M Ω (toRealify x)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hid : ContinuousLinearMap.adjoint (projQ M Ω) (projQ M Ω (toRealify x)) =
          projQ M Ω (toRealify x) := by
        rw [projQ, (isSelfAdjoint_starProjection (iSaSubspace M Ω)).adjoint_eq]
        exact DFunLike.congr_fun
          (Submodule.isIdempotentElem_starProjection (iSaSubspace M Ω)) (toRealify x)
      rw [← ContinuousLinearMap.adjoint_inner_right, hid]; exact hQ0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hxK : toRealify x ∈ (saSubspace M Ω)ᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff _).mp hPx
  have hxIK : toRealify x ∈ (iSaSubspace M Ω)ᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff _).mp hQx
  have horthM : x ∈ (M.cyclicSubspace Ω)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hcl : (M.cyclicSubspace Ω : Set H) ⊆ {w : H | ⟪w, x⟫_ℂ = 0} := by
      rw [M.coe_cyclicSubspace Ω]
      refine closure_minimal ?_
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨a1, a2, h1M, h1sa, h2M, h2sa, ha_eq, -⟩ := exists_sa_decomp ha
      have hre (b : H →L[ℂ] H) (hb : b ∈ M) (hsb : IsSelfAdjoint b) :
          ⟪b Ω, x⟫_ℂ = 0 := by
        have h1 : (⟪b Ω, x⟫_ℂ).re = 0 := (mem_orthogonal_saSubspace_iff.mp hxK) b hb hsb
        have h2 : (⟪b Ω, x⟫_ℂ).im = 0 := by
          have h0 : ⟪mulIReal (toRealify (b Ω)), toRealify x⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal _ _).mp hxIK _
              (mulIReal_mem_iSaSubspace (apply_mem_saSubspace hb hsb))
          change (⟪Complex.I • (b Ω), x⟫_ℂ).re = 0 at h0
          rw [inner_smul_left, Complex.conj_I] at h0
          simpa using h0
        exact Complex.ext h1 h2
      change ⟪a Ω, x⟫_ℂ = 0
      rw [ha_eq, add_apply, smul_apply, inner_add_left, inner_smul_left,
        hre a1 h1M h1sa, hre a2 h2M h2sa]
      simp
    exact hcl hv
  rw [hcyc] at horthM
  have hxx : ⟪x, x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp horthM x Submodule.mem_top
  exact inner_self_eq_zero.mp hxx

/-- Duality identity $2 - R_M = R_{M'}$ for a cyclic vector `Ω`. -/
theorem two_sub_opR_eq_opR_commutant {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) :
    (2 : H →L[ℂ] H) - opR M Ω = opR M.commutant Ω := by
  ext x
  have h2x : (2 : H →L[ℂ] H) x = x + x := by
    rw [show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]; simp
  change (2 : H →L[ℂ] H) x - ofRealify (projP M Ω (toRealify x) + projQ M Ω (toRealify x)) =
    ofRealify (projP M.commutant Ω (toRealify x) + projQ M.commutant Ω (toRealify x))
  rw [projP_commutant_eq hcyc, projQ_commutant_eq hcyc]
  change (2 : H →L[ℂ] H) x - ofRealify (projP M Ω (toRealify x) + projQ M Ω (toRealify x)) =
    ofRealify ((toRealify x - projQ M Ω (toRealify x)) +
      (toRealify x - projP M Ω (toRealify x)))
  rw [h2x, ofRealify_add, ofRealify_add, ofRealify_sub, ofRealify_sub, ofRealify_toRealify]
  abel

/-- When `Ω` is cyclic and separating for `M`, the operator $2 - R$ is injective. -/
theorem two_sub_opR_injective {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) :
    Function.Injective ((2 : H →L[ℂ] H) - opR M Ω) := by
  rw [two_sub_opR_eq_opR_commutant hcyc]
  exact opR_injective (M.isSeparatingVector_iff_isCyclicVector_commutant.mp hsep)

/-- When `Ω` is cyclic and separating for `M`, the conjugate-linear operator `opT M Ω` is
injective. -/
theorem opT_injective {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) :
    Function.Injective (opT M Ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsq : opR M Ω (((2 : H →L[ℂ] H) - opR M Ω) (ofRealify x)) = 0 := by
    have h1 := DFunLike.congr_fun (opT_sq M Ω) x
    have h2 : (opT M Ω * opT M Ω) x = 0 := by rw [mul_apply_eq_comp, hx, map_zero]
    rw [h2] at h1
    exact congrArg ofRealify h1.symm
  have hR0 : ((2 : H →L[ℂ] H) - opR M Ω) (ofRealify x) = 0 :=
    opR_injective hcyc (hsq.trans (map_zero _).symm)
  exact two_sub_opR_injective hcyc hsep (hR0.trans (map_zero _).symm)

/-- The bounded positive complex-linear modulus $|T| = \sqrt{R(2 - R)} : H \toL[\mathbb{C}] H$. -/
def modT (M : VonNeumannAlgebra H) (Ω : H) : H →L[ℂ] H :=
  CFC.sqrt (opR M Ω * ((2 : H →L[ℂ] H) - opR M Ω))

/-- Positivity of the modulus $|T| \ge 0$. -/
theorem modT_nonneg (M : VonNeumannAlgebra H) (Ω : H) : 0 ≤ modT M Ω :=
  CFC.sqrt_nonneg _

/-- Positivity of the commuting product $R(2 - R) \ge 0$. -/
theorem opR_mul_two_sub_opR_nonneg (M : VonNeumannAlgebra H) (Ω : H) :
    0 ≤ opR M Ω * ((2 : H →L[ℂ] H) - opR M Ω) := by
  have hcomm : Commute (opR M Ω) ((2 : H →L[ℂ] H) - opR M Ω) := by
    rw [commute_iff_eq, mul_sub, sub_mul,
      show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
    simp [mul_add, add_mul]
  exact hcomm.mul_nonneg (opR_nonneg M Ω) (two_sub_opR_nonneg M Ω)

/-- Square identity $|T|^2 = R(2 - R)$. -/
theorem modT_sq (M : VonNeumannAlgebra H) (Ω : H) :
    modT M Ω * modT M Ω = opR M Ω * ((2 : H →L[ℂ] H) - opR M Ω) :=
  CFC.sqrt_mul_sqrt_self _ (opR_mul_two_sub_opR_nonneg M Ω)

/-- Realification of `modT M Ω` coincides with the real operator modulus `(opT M Ω).modulus`. -/
theorem toRealCLM_modT (M : VonNeumannAlgebra H) (Ω : H) :
    toRealCLM (modT M Ω) = (opT M Ω).modulus := by
  rw [ContinuousLinearMap.eq_modulus_iff]
  refine ⟨toRealCLM_isPositive (ContinuousLinearMap.nonneg_iff_isPositive.mp (modT_nonneg M Ω)),
    ?_⟩
  rw [(isSelfAdjoint_opT M Ω).adjoint_eq]
  change toRealCLM (modT M Ω) * toRealCLM (modT M Ω) = opT M Ω * opT M Ω
  rw [← toRealCLM_mul, modT_sq, opT_sq]

/-- When `Ω` is cyclic and separating for `M`, the modulus `modT M Ω` has dense range. -/
theorem denseRange_modT {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) :
    DenseRange (modT M Ω) := by
  have hker : (opT M Ω).ker = ⊥ := LinearMap.ker_eq_bot.mpr (opT_injective hcyc hsep)
  have htop : (opT M Ω).modulus.range.topologicalClosure = ⊤ := by
    rw [ContinuousLinearMap.topologicalClosure_range_modulus, hker, Submodule.bot_orthogonal_eq_top]
  intro y
  have hy : toRealify y ∈ ((opT M Ω).modulus.range.topologicalClosure : Set (Realify H)) := by
    rw [htop]; trivial
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hy
  have hEq : Set.range (fun x : Realify H ↦ (opT M Ω).modulus x) =
      Set.range (fun x : H ↦ toRealify (modT M Ω x)) := by
    rw [← toRealCLM_modT]
    ext z
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨ofRealify w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨toRealify w, hw⟩⟩
  rw [hEq] at hy
  exact hy

/-- The real polar factor of `opT M Ω` anticommutes with `mulIReal`. -/
theorem polarFactor_opT_anti_mulIReal {M : VonNeumannAlgebra H} {Ω : H}
    (hcyc : M.IsCyclicVector Ω) (hsep : M.IsSeparatingVector Ω) :
    (opT M Ω).polarFactor ∘L mulIReal = -(mulIReal ∘L (opT M Ω).polarFactor) := by
  have hdense : DenseRange (opT M Ω).modulus := by
    rw [← toRealCLM_modT]
    intro y
    exact denseRange_modT hcyc hsep (ofRealify y)
  have hfun := hdense.equalizer ((opT M Ω).polarFactor ∘L mulIReal).continuous
    (-(mulIReal ∘L (opT M Ω).polarFactor)).continuous (funext fun x ↦ by
      have hcomm_mod : (opT M Ω).modulus ∘L mulIReal = mulIReal ∘L (opT M Ω).modulus := by
        rw [← toRealCLM_modT]; exact toRealCLM_comm_mulIReal (modT M Ω)
      have hL : ((opT M Ω).polarFactor ∘L mulIReal) ((opT M Ω).modulus x) =
          opT M Ω (mulIReal x) := by
        change (opT M Ω).polarFactor ((mulIReal ∘L (opT M Ω).modulus) x) = _
        rw [← hcomm_mod, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.polarFactor_modulus_apply]
      have hR : (-(mulIReal ∘L (opT M Ω).polarFactor)) ((opT M Ω).modulus x) =
          -(mulIReal (opT M Ω x)) := by
        simp [ContinuousLinearMap.polarFactor_modulus_apply]
      change ((opT M Ω).polarFactor ∘L mulIReal) ((opT M Ω).modulus x) =
        (-(mulIReal ∘L (opT M Ω).polarFactor)) ((opT M Ω).modulus x)
      rw [hL, hR]
      exact DFunLike.congr_fun (opT_anti_mulIReal M Ω) x)
  exact ContinuousLinearMap.ext (congrFun hfun)

/-- The **modular conjugation** $J : H \toL⋆[\mathbb{C}] H$ for `(M, Ω)`, defined as the polar
factor of the bounded real-self-adjoint operator $T = P - Q$. -/
def conjJ (M : VonNeumannAlgebra H) (Ω : H) (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) : H →L⋆[ℂ] H :=
  liftAntilinearCLM (opT M Ω).polarFactor (polarFactor_opT_anti_mulIReal hcyc hsep)

/-- Pointwise evaluation of `conjJ` in terms of the real polar factor of `opT M Ω`. -/
theorem conjJ_apply {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x : H) :
    conjJ M Ω hcyc hsep x = ofRealify ((opT M Ω).polarFactor (toRealify x)) := rfl

/-- The real polar factor of `opT M Ω` is self-adjoint. -/
theorem polarFactor_opT_adjoint (M : VonNeumannAlgebra H) (Ω : H) :
    (opT M Ω).polarFactor† = (opT M Ω).polarFactor := by
  rw [← ContinuousLinearMap.polarFactor_adjoint, (isSelfAdjoint_opT M Ω).adjoint_eq]

/-- Involutivity of the modular conjugation: $J^2 = 1$. -/
theorem conjJ_involutive {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x : H) :
    conjJ M Ω hcyc hsep (conjJ M Ω hcyc hsep x) = x := by
  have hker : (opT M Ω).ker = ⊥ := LinearMap.ker_eq_bot.mpr (opT_injective hcyc hsep)
  have hsq : (opT M Ω).polarFactor ∘L (opT M Ω).polarFactor =
      ContinuousLinearMap.id ℝ (Realify H) := by
    calc (opT M Ω).polarFactor ∘L (opT M Ω).polarFactor
        = (opT M Ω).polarFactor† ∘L (opT M Ω).polarFactor := by rw [polarFactor_opT_adjoint]
      _ = (opT M Ω).kerᗮ.starProjection :=
          ContinuousLinearMap.adjoint_polarFactor_comp_polarFactor _
      _ = ContinuousLinearMap.id ℝ (Realify H) :=
          ContinuousLinearMap.ext fun z ↦ Submodule.starProjection_eq_self_iff.mpr
            (by rw [hker, Submodule.bot_orthogonal_eq_top]; trivial)
  exact congrArg ofRealify (DFunLike.congr_fun hsq (toRealify x))

/-- Antiunitarity of the modular conjugation: $\langle Jx, Jy\rangle = \langle y, x\rangle$. -/
theorem conjJ_inner {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x y : H) :
    ⟪conjJ M Ω hcyc hsep x, conjJ M Ω hcyc hsep y⟫_ℂ = ⟪y, x⟫_ℂ := by
  let J := conjJ M Ω hcyc hsep
  have hre (u v : H) :
      ⟪toRealify (J u), toRealify (J v)⟫_ℝ = ⟪toRealify u, toRealify v⟫_ℝ := by
    change ⟪(opT M Ω).polarFactor (toRealify u), (opT M Ω).polarFactor (toRealify v)⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, polarFactor_opT_adjoint]
    have hinv : (opT M Ω).polarFactor ((opT M Ω).polarFactor (toRealify v)) = toRealify v :=
      congrArg toRealify (conjJ_involutive hcyc hsep v)
    rw [hinv]
  have hre_eq : (⟪J x, J y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
    calc (⟪J x, J y⟫_ℂ).re = ⟪toRealify (J x), toRealify (J y)⟫_ℝ := rfl
      _ = ⟪toRealify x, toRealify y⟫_ℝ := hre x y
      _ = (⟪x, y⟫_ℂ).re := rfl
      _ = (⟪y, x⟫_ℂ).re := by rw [← inner_conj_symm x y, Complex.conj_re]
  have him_eq : (⟪J x, J y⟫_ℂ).im = (⟪y, x⟫_ℂ).im := by
    have hI := hre x (Complex.I • y)
    have hJiy : J (Complex.I • y) = (-Complex.I) • J y := by
      rw [map_smulₛₗ, Complex.conj_I]
    rw [hJiy] at hI
    change (⟪J x, (-Complex.I) • J y⟫_ℂ).re = (⟪x, Complex.I • y⟫_ℂ).re at hI
    rw [inner_smul_right, inner_smul_right] at hI
    have hsym : (⟪y, x⟫_ℂ).im = -(⟪x, y⟫_ℂ).im := by
      rw [← inner_conj_symm y x, Complex.conj_im]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
      Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg] at hI
    linarith
  exact Complex.ext hre_eq him_eq

/-- Symmetry identity $\langle x, Jy\rangle = \langle y, Jx\rangle$ for the modular conjugation. -/
theorem conjJ_inner_symm {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x y : H) :
    ⟪x, conjJ M Ω hcyc hsep y⟫_ℂ = ⟪y, conjJ M Ω hcyc hsep x⟫_ℂ := by
  calc ⟪x, conjJ M Ω hcyc hsep y⟫_ℂ
      = ⟪conjJ M Ω hcyc hsep (conjJ M Ω hcyc hsep x), conjJ M Ω hcyc hsep y⟫_ℂ := by
          rw [conjJ_involutive]
    _ = ⟪y, conjJ M Ω hcyc hsep x⟫_ℂ := conjJ_inner hcyc hsep _ _

/-- Polar decomposition identity $J |T| x = T x$. -/
theorem conjJ_modT_apply {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x : H) :
    conjJ M Ω hcyc hsep (modT M Ω x) = ofRealify (opT M Ω (toRealify x)) := by
  change ofRealify ((opT M Ω).polarFactor (toRealCLM (modT M Ω) (toRealify x))) = _
  rw [toRealCLM_modT, ContinuousLinearMap.polarFactor_modulus_apply]

/-- Commuted polar decomposition identity $|T| J x = T x$. -/
theorem modT_conjJ_apply {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x : H) :
    modT M Ω (conjJ M Ω hcyc hsep x) = ofRealify (opT M Ω (toRealify x)) := by
  change ofRealify ((toRealCLM (modT M Ω)) ((opT M Ω).polarFactor (toRealify x))) = _
  rw [toRealCLM_modT, ← polarFactor_opT_adjoint,
    ContinuousLinearMap.modulus_apply_adjoint_polarFactor_apply,
    (isSelfAdjoint_opT M Ω).adjoint_eq]

/-- Intertwining identity $J R x = (2 - R) J x$. -/
theorem conjJ_opR_apply {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) (x : H) :
    conjJ M Ω hcyc hsep (opR M Ω x) =
      ((2 : H →L[ℂ] H) - opR M Ω) (conjJ M Ω hcyc hsep x) := by
  have hcommR : modT M Ω * opR M Ω = opR M Ω * modT M Ω := by
    have hcomm : Commute (opR M Ω * ((2 : H →L[ℂ] H) - opR M Ω)) (opR M Ω) := by
      rw [commute_iff_eq, mul_assoc]
      congr 1
      rw [sub_mul, mul_sub, show (2 : H →L[ℂ] H) = 1 + 1 from one_add_one_eq_two.symm]
      simp [mul_add, add_mul]
    exact (hcomm.cfcₙ_nnreal NNReal.sqrt).eq
  have hdense : DenseRange (modT M Ω) := denseRange_modT hcyc hsep
  have hfun := hdense.equalizer ((conjJ M Ω hcyc hsep).comp (opR M Ω)).continuous
    ((((2 : H →L[ℂ] H) - opR M Ω).comp (conjJ M Ω hcyc hsep))).continuous (funext fun y ↦ by
      change conjJ M Ω hcyc hsep (opR M Ω (modT M Ω y)) =
        ((2 : H →L[ℂ] H) - opR M Ω) (conjJ M Ω hcyc hsep (modT M Ω y))
      have hmy : opR M Ω (modT M Ω y) = modT M Ω (opR M Ω y) :=
        (DFunLike.congr_fun hcommR y).symm
      rw [hmy, conjJ_modT_apply, conjJ_modT_apply]
      exact congrArg ofRealify (DFunLike.congr_fun (opT_comp_opR M Ω) (toRealify y)))
  exact congrFun hfun x

/-- The modular conjugation of the commutant `M'` equals the modular conjugation of `M`:
$J_{M'} = J_M$. -/
theorem conjJ_commutant_eq {M : VonNeumannAlgebra H} {Ω : H} (hcyc : M.IsCyclicVector Ω)
    (hsep : M.IsSeparatingVector Ω) :
    conjJ M.commutant Ω (M.isSeparatingVector_iff_isCyclicVector_commutant.mp hsep)
      (M.isCyclicVector_iff_isSeparatingVector_commutant.mp hcyc) =
      conjJ M Ω hcyc hsep := by
  have hT : opT M.commutant Ω = opT M Ω := by
    rw [opT, projP_commutant_eq hcyc, projQ_commutant_eq hcyc, opT]
    abel
  ext x
  simp only [conjJ_apply, hT]

end TomitaOperators

end VonNeumannAlgebra

end
