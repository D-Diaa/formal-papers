module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.Frames
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Jordan Automorphisms, Inner Derivation Exponentials, and the Weakly Spectral Commutation Principle

Automorphism group theory, inner-derivation one-parameter flows, weakly spectral sets and
functions, and the Gowda–Jeong commutation principle in Euclidean Jordan algebras (Faraut–Korányi,
*Analysis on Symmetric Cones*, Chapters III–IV; Gowda–Jeong 2017):

1. **Jordan algebra automorphisms `JordanAut J`**:
   bundled `ℝ`-linear bijections preserving Jordan multiplication, equipped with `Group`,
   `EquivLike`, `LinearEquivClass`, `MulEquivClass`, `@[ext]`, and actions on primitive
   idempotents and Jordan frames (`map_isPrimitiveIdempotent`, `mapJordanFrame`). Under
   `[FiniteDimensional ℝ J]` every automorphism preserves `jordanTrace J` (`jordanTrace_map`),
   and under `[IsCanonicalTraceInner J]` it is an orthogonal linear isometry (`inner_map_map`,
   `norm_map`, `toLinearIsometryEquiv`).
2. **Exponentials of derivations and inner-derivation flows `expInnerDeriv`**:
   for any derivation `D : TauCeti.derivationLieAlgebra ℝ J` on a finite-dimensional Euclidean
   Jordan algebra `J`, the operator exponential `NormedSpace.exp (t • D.toContinuousLinearMap)`
   is a Jordan algebra automorphism (`expDeriv`), proved via the vanishing derivative of
   `t ↦ exp ((1 - t) • D) (exp (t • D) x * exp (t • D) y)`. Specializing to inner derivations
   `TauCeti.jordanInnerDerivation ℝ u v` yields the one-parameter flow `expInnerDeriv u v t`
   with velocity `TauCeti.jordanInnerDerivation ℝ u v x` at `t = 0` (`hasDerivAt_expInnerDeriv`).
3. **Weakly spectral sets/functions and operator commutation identity**:
   `IsWeaklySpectralSet Ω` (`∀ A : JordanAut J, A '' Ω = Ω`) and `IsWeaklySpectralFun F`
   (`∀ A : JordanAut J, ∀ x : J, F (A x) = F x`), together with the skew-symmetry identity
   `inner_jordanInnerDerivation_eq` and the characterization
   `operatorCommute_iff_inner_jordanInnerDerivation_eq_zero`:
   `OperatorCommute x y ↔ ∀ u v : J, ⟪y, (TauCeti.jordanInnerDerivation ℝ u v) x⟫_ℝ = 0`.
4. **Gowda–Jeong weakly spectral commutation principle**:
   if `Ω` is weakly spectral, `F : J → ℝ` is weakly spectral, `Θ : J → ℝ` has Fréchet derivative
   `innerSL ℝ g` (equivalently `HasGradientAt Θ g x₀`) at `x₀ ∈ Ω`, and `x₀` is a local
   minimizer, local maximizer, or local extremum of `x ↦ Θ x + F x` on `Ω`, then
   `OperatorCommute x₀ g`. Concrete `[Nontrivial]` positive and negative witnesses are provided on
   `DiagJordan 2`.

## Main declarations

- `CommJordan.JordanAut`, `CommJordan.JordanAut.instGroup`,
  `CommJordan.JordanAut.map_isPrimitiveIdempotent`, `CommJordan.JordanAut.mapJordanFrame`,
  `CommJordan.JordanAut.jordanTrace_map`, `CommJordan.JordanAut.inner_map_map`,
  `CommJordan.JordanAut.toLinearIsometryEquiv`
- `CommJordan.expDeriv`, `CommJordan.expInnerDeriv`, `CommJordan.hasDerivAt_expInnerDeriv`
- `CommJordan.IsWeaklySpectralSet`, `CommJordan.IsWeaklySpectralFun`,
  `CommJordan.inner_jordanInnerDerivation_eq`,
  `CommJordan.operatorCommute_iff_inner_jordanInnerDerivation_eq_zero`
- `CommJordan.operatorCommute_of_isLocalMinOn_weaklySpectral`,
  `CommJordan.operatorCommute_of_isLocalMaxOn_weaklySpectral`,
  `CommJordan.operatorCommute_of_isLocalExtrOn_weaklySpectral`,
  `CommJordan.operatorCommute_of_hasGradientAt_isLocalMinOn_weaklySpectral`,
  `CommJordan.operatorCommute_of_hasGradientAt_isLocalMaxOn_weaklySpectral`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CommJordan

/-! ### 1. Jordan algebra automorphisms `JordanAut J` -/

/-- A *Jordan algebra automorphism* of a Euclidean Jordan algebra `J` is an `ℝ`-linear bijection
`J ≃ₗ[ℝ] J` preserving the Jordan product: `A (x * y) = A x * A y` for all `x y : J`. -/
structure JordanAut (J : Type*) [EuclideanJordanAlgebra J] where
  /-- The underlying `ℝ`-linear equivalence of a Jordan algebra automorphism. -/
  toLinearEquiv : J ≃ₗ[ℝ] J
  /-- Preservation of the Jordan product. -/
  map_mul' : ∀ x y : J, toLinearEquiv (x * y) = toLinearEquiv x * toLinearEquiv y

namespace JordanAut

section BasicAPI

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- `EquivLike` instance for `JordanAut J`. -/
instance instEquivLike : EquivLike (JordanAut J) J J where
  coe A := A.toLinearEquiv
  inv A := A.toLinearEquiv.symm
  left_inv A := A.toLinearEquiv.left_inv
  right_inv A := A.toLinearEquiv.right_inv
  coe_injective' A B h _ := by
    cases A; cases B
    congr 1
    exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance for `JordanAut J`. -/
instance instLinearEquivClass : LinearEquivClass (JordanAut J) ℝ J J where
  map_add A := A.toLinearEquiv.map_add
  map_smulₛₗ A := A.toLinearEquiv.map_smul

/-- `MulEquivClass` instance for `JordanAut J`. -/
instance instMulEquivClass : MulEquivClass (JordanAut J) J J where
  map_mul A := A.map_mul'

/-- Extensionality for Jordan algebra automorphisms. -/
@[ext]
theorem ext {A B : JordanAut J} (h : ∀ x : J, A x = B x) : A = B :=
  DFunLike.ext A B h

/-- Evaluation of `A.toLinearEquiv` agrees with `A`. -/
@[simp, grind =]
theorem coe_toLinearEquiv (A : JordanAut J) (x : J) : A.toLinearEquiv x = A x := rfl

/-- The identity Jordan algebra automorphism. -/
def refl : JordanAut J where
  toLinearEquiv := LinearEquiv.refl ℝ J
  map_mul' _ _ := rfl

/-- The inverse of a Jordan algebra automorphism. -/
def symm (A : JordanAut J) : JordanAut J where
  toLinearEquiv := A.toLinearEquiv.symm
  map_mul' x y := by
    apply A.toLinearEquiv.injective
    rw [A.toLinearEquiv.apply_symm_apply, A.map_mul',
      A.toLinearEquiv.apply_symm_apply, A.toLinearEquiv.apply_symm_apply]

/-- Composition of two Jordan algebra automorphisms (`B.comp A` applies `A` then `B`). -/
def comp (B A : JordanAut J) : JordanAut J where
  toLinearEquiv := A.toLinearEquiv.trans B.toLinearEquiv
  map_mul' x y := by
    change B.toLinearEquiv (A.toLinearEquiv (x * y)) =
      B.toLinearEquiv (A.toLinearEquiv x) * B.toLinearEquiv (A.toLinearEquiv y)
    rw [A.map_mul', B.map_mul']

/-- Group structure on `JordanAut J` under composition. -/
instance instGroup : Group (JordanAut J) where
  one := refl
  mul := comp
  inv := symm
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel A := ext fun x ↦ A.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem one_apply (x : J) : (1 : JordanAut J) x = x := rfl

@[simp, grind =]
theorem mul_apply (A B : JordanAut J) (x : J) : (A * B) x = A (B x) := rfl

@[simp, grind =]
theorem inv_apply_apply (A : JordanAut J) (x : J) : A⁻¹ (A x) = x :=
  A.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_inv_apply (A : JordanAut J) (x : J) : A (A⁻¹ x) = x :=
  A.toLinearEquiv.apply_symm_apply x

@[simp]
theorem symm_eq_inv (A : JordanAut J) : A.symm = A⁻¹ := rfl

@[simp]
theorem refl_eq_one : (refl : JordanAut J) = 1 := rfl

@[simp]
theorem comp_eq_mul (A B : JordanAut J) : A.comp B = A * B := rfl

/-- Jordan automorphisms preserve zero. -/
theorem map_zero (A : JordanAut J) : A 0 = 0 := _root_.map_zero A

/-- Jordan automorphisms preserve addition. -/
theorem map_add (A : JordanAut J) (x y : J) : A (x + y) = A x + A y := _root_.map_add A x y

/-- Jordan automorphisms preserve scalar multiplication. -/
theorem map_smul (A : JordanAut J) (r : ℝ) (x : J) : A (r • x) = r • A x :=
  _root_.map_smul A r x

/-- Jordan automorphisms preserve multiplication. -/
theorem map_mul (A : JordanAut J) (x y : J) : A (x * y) = A x * A y := A.map_mul' x y

/-- Every Jordan algebra automorphism fixes the multiplicative identity `1`. -/
@[simp]
theorem map_one (A : JordanAut J) : A 1 = 1 := by
  have h : A 1 * 1 = 1 := by
    calc A 1 * 1 = A 1 * A (A⁻¹ 1) := by rw [apply_inv_apply]
      _ = A (1 * A⁻¹ 1) := (A.map_mul 1 (A⁻¹ 1)).symm
      _ = A (A⁻¹ 1) := by rw [one_mul]
      _ = 1 := apply_inv_apply A 1
  rwa [mul_one] at h

/-- Every Jordan algebra automorphism preserves idempotents. -/
theorem map_isIdempotentElem (A : JordanAut J) {c : J} (hc : IsIdempotentElem c) :
    IsIdempotentElem (A c) := by
  rw [IsIdempotentElem, ← A.map_mul, hc.eq]

/-- Every Jordan algebra automorphism preserves primitive idempotents. -/
theorem map_isPrimitiveIdempotent (A : JordanAut J) {c : J} (hc : IsPrimitiveIdempotent c) :
    IsPrimitiveIdempotent (A c) := by
  refine ⟨A.map_isIdempotentElem hc.1, fun h0 ↦ hc.2.1 ?_, fun a b ha hb hab hadd ↦ ?_⟩
  · exact EquivLike.injective A (h0.trans A.map_zero.symm)
  · have ha' : IsIdempotentElem (A⁻¹ a) := A⁻¹.map_isIdempotentElem ha
    have hb' : IsIdempotentElem (A⁻¹ b) := A⁻¹.map_isIdempotentElem hb
    have hab' : A⁻¹ a * A⁻¹ b = 0 := by rw [← A⁻¹.map_mul, hab, A⁻¹.map_zero]
    have hadd' : A⁻¹ a + A⁻¹ b = c := by rw [← A⁻¹.map_add, hadd, inv_apply_apply]
    rcases hc.2.2 _ _ ha' hb' hab' hadd' with h | h
    · left; exact EquivLike.injective A⁻¹ (h.trans A⁻¹.map_zero.symm)
    · right; exact EquivLike.injective A⁻¹ (h.trans A⁻¹.map_zero.symm)

/-- Action of a Jordan algebra automorphism `A : JordanAut J` on a Jordan frame
`F : JordanFrame J r`. -/
def mapJordanFrame (A : JordanAut J) {r : ℕ} (F : JordanFrame J r) : JordanFrame J r where
  idem i := A (F.idem i)
  isPrimitive i := A.map_isPrimitiveIdempotent (F.isPrimitive i)
  orthogonal i j hij := by
    change A (F.idem i) * A (F.idem j) = 0
    rw [← A.map_mul, F.orthogonal hij, A.map_zero]
  sum_eq_one := by rw [← _root_.map_sum, F.sum_eq_one, A.map_one]

/-- Coordinate evaluation of `A.mapJordanFrame F`. -/
@[simp, grind =]
theorem mapJordanFrame_idem (A : JordanAut J) {r : ℕ} (F : JordanFrame J r) (i : Fin r) :
    (A.mapJordanFrame F).idem i = A (F.idem i) := rfl

/-- The identity automorphism acts trivially on Jordan frames. -/
@[simp]
theorem mapJordanFrame_one {r : ℕ} (F : JordanFrame J r) :
    (1 : JordanAut J).mapJordanFrame F = F := by
  ext i; rfl

/-- Composition of automorphisms acts functorially on Jordan frames. -/
theorem mapJordanFrame_mul (A B : JordanAut J) {r : ℕ} (F : JordanFrame J r) :
    (A * B).mapJordanFrame F = A.mapJordanFrame (B.mapJordanFrame F) := by
  ext i; rfl

/-- Jordan automorphisms preserve `Diag`: `A (Diag u F) = Diag u (A.mapJordanFrame F)`. -/
theorem map_Diag (A : JordanAut J) {r : ℕ} (u : EuclideanSpace ℝ (Fin r))
    (F : JordanFrame J r) :
    A (Diag u F) = Diag u (A.mapJordanFrame F) := by
  rw [Diag_def, Diag_def, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.map_smul, mapJordanFrame_idem]

end BasicAPI

section TraceAndIsometry

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Every Jordan algebra automorphism preserves the canonical Jordan trace `jordanTrace J`. -/
@[simp]
theorem jordanTrace_map (A : JordanAut J) (x : J) : jordanTrace J (A x) = jordanTrace J x := by
  obtain ⟨F, α, rfl⟩ := exists_jordanFrame_spectral_decomp_rank x
  have hAx : A (∑ i, α i • F.idem i) = ∑ i, α i • (A.mapJordanFrame F).idem i := by
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [A.map_smul, mapJordanFrame_idem]
  rw [hAx, jordanTrace_sum_jordanFrame, jordanTrace_sum_jordanFrame]

variable [IsCanonicalTraceInner J]

/-- Under `IsCanonicalTraceInner J`, every Jordan algebra automorphism preserves the inner
product: `⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ`. -/
@[simp]
theorem inner_map_map (A : JordanAut J) (x y : J) : ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [IsCanonicalTraceInner.inner_eq_jordanTrace_mul,
    IsCanonicalTraceInner.inner_eq_jordanTrace_mul, ← A.map_mul, jordanTrace_map]

/-- Under `IsCanonicalTraceInner J`, every Jordan algebra automorphism preserves the norm. -/
@[simp]
theorem norm_map (A : JordanAut J) (x : J) : ‖A x‖ = ‖x‖ := by
  have hsq : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_map_map]
  nlinarith [norm_nonneg (A x), norm_nonneg x]

/-- Under `IsCanonicalTraceInner J`, every Jordan algebra automorphism induces a linear isometry
equivalence `J ≃ₗᵢ[ℝ] J`. -/
def toLinearIsometryEquiv (A : JordanAut J) : J ≃ₗᵢ[ℝ] J where
  toLinearEquiv := A.toLinearEquiv
  norm_map' x := A.norm_map x

/-- Evaluation of `A.toLinearIsometryEquiv` agrees with `A`. -/
@[simp, grind =]
theorem coe_toLinearIsometryEquiv (A : JordanAut J) (x : J) :
    A.toLinearIsometryEquiv x = A x := rfl

/-- Evaluation of `A.toLinearIsometryEquiv.symm` agrees with `A⁻¹`. -/
@[simp, grind =]
theorem coe_toLinearIsometryEquiv_symm (A : JordanAut J) (x : J) :
    A.toLinearIsometryEquiv.symm x = A⁻¹ x := rfl

/-- Under `IsCanonicalTraceInner J`, `diag` is invariant under simultaneous automorphism action:
`diag (A x) (A.mapJordanFrame F) = diag x F`. -/
@[simp]
theorem diag_map_mapJordanFrame (A : JordanAut J) {r : ℕ} (x : J) (F : JordanFrame J r) :
    diag (A x) (A.mapJordanFrame F) = diag x F := by
  ext i
  simp only [diag_apply, mapJordanFrame_idem, inner_map_map]

/-- Under `IsCanonicalTraceInner J`, `A.mapJordanFrame F ∈ frames (A x)` iff `F ∈ frames x`. -/
theorem mapJordanFrame_mem_frames_iff (A : JordanAut J) {x : J}
    {F : JordanFrame J (jordanRank J)} :
    A.mapJordanFrame F ∈ frames (A x) ↔ F ∈ frames x := by
  simp only [mem_frames_iff, diag_map_mapJordanFrame, ← map_Diag, EquivLike.apply_eq_iff_eq]

end TraceAndIsometry

end JordanAut

/-! ### 2. Exponentials of derivations and inner-derivation flows -/

section DerivationExp

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- On a finite-dimensional Euclidean Jordan algebra `J`, the Jordan product is a continuous
`ℝ`-bilinear map `J →L[ℝ] J →L[ℝ] J`. -/
private noncomputable def jordanMulCLM : J →L[ℝ] J →L[ℝ] J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mulLeft ℝ x).toContinuousLinearMap
      map_add' := fun x y ↦ by
        ext z; simp [add_mul]
      map_smul' := fun r x ↦ by
        ext z; simp [smul_mul_assoc] }

private lemma jordanMulCLM_apply (x y : J) : jordanMulCLM x y = x * y := rfl

/-- If `D : J →L[ℝ] J` satisfies the Leibniz rule `D (x * y) = D x * y + x * D y`, then its
operator exponential `NormedSpace.exp D` preserves the Jordan product. -/
theorem exp_mul_of_leibniz (D : J →L[ℝ] J) (hD : ∀ x y : J, D (x * y) = D x * y + x * D y)
    (x y : J) :
    NormedSpace.exp D (x * y) = NormedSpace.exp D x * NormedSpace.exp D y := by
  let g : ℝ → J := fun t ↦ NormedSpace.exp (t • D) x
  let h : ℝ → J := fun t ↦ NormedSpace.exp (t • D) y
  let A : ℝ → (J →L[ℝ] J) := fun t ↦ NormedSpace.exp ((1 - t) • D)
  let φ : ℝ → J := fun t ↦ A t (g t * h t)
  have hg : ∀ t : ℝ, HasDerivAt g (D (g t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • D))
        (D * NormedSpace.exp (t • D)) t :=
      hasDerivAt_exp_smul_const' D t
    have h2 := h1.clm_apply (hasDerivAt_const t x)
    simpa [g, mul_apply_eq_comp] using h2
  have hh : ∀ t : ℝ, HasDerivAt h (D (h t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • D))
        (D * NormedSpace.exp (t • D)) t :=
      hasDerivAt_exp_smul_const' D t
    have h2 := h1.clm_apply (hasDerivAt_const t y)
    simpa [h, mul_apply_eq_comp] using h2
  have hgh : ∀ t : ℝ, HasDerivAt (fun s ↦ g s * h s) (D (g t) * h t + g t * D (h t)) t :=
    fun t ↦ by
      have hbil := (jordanMulCLM (J := J)).hasFDerivAt_of_bilinear
        (hg t).hasFDerivAt (hh t).hasFDerivAt
      simpa [jordanMulCLM_apply, add_comm] using hbil.hasDerivAt
  have hA : ∀ t : ℝ, HasDerivAt A (-(A t * D)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • D))
        (NormedSpace.exp ((1 - t) • D) * D) (1 - t) :=
      hasDerivAt_exp_smul_const D (1 - t)
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rwa [zero_sub] at h0
    have hcomp := h1.scomp t hsub
    rw [neg_one_smul] at hcomp
    exact hcomp
  have hφ : ∀ t : ℝ, HasDerivAt φ 0 t := fun t ↦ by
    have h1 := (hA t).clm_apply (hgh t)
    have hzero : (-(A t * D)) (g t * h t) + A t (D (g t) * h t + g t * D (h t)) = 0 := by
      rw [neg_apply, mul_apply_eq_comp, ← hD (g t) (h t), neg_add_cancel]
    exact hzero ▸ h1
  have hconst : φ 0 = φ 1 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt) (fun t ↦ (hφ t).deriv) 0 1
  simpa [φ, A, g, h, NormedSpace.exp_zero] using hconst

/-- The exponential of a continuous linear map `D : J →L[ℝ] J` satisfying the Leibniz rule is a
Jordan algebra automorphism `JordanAut J`. -/
noncomputable def expDerivCLM (D : J →L[ℝ] J)
    (hD : ∀ x y : J, D (x * y) = D x * y + x * D y) : JordanAut J where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (NormedSpace.exp D).toLinearMap (NormedSpace.exp (-D)).toLinearMap
      (by
        let +nondep : NormedAlgebra ℚ (J →L[ℝ] J) := .restrictScalars ℚ ℝ (J →L[ℝ] J)
        ext x
        have hc : Commute D (-D) := (Commute.refl D).neg_right
        change (NormedSpace.exp D * NormedSpace.exp (-D)) x = x
        rw [← NormedSpace.exp_add_of_commute hc, add_neg_cancel, NormedSpace.exp_zero]
        rfl)
      (by
        let +nondep : NormedAlgebra ℚ (J →L[ℝ] J) := .restrictScalars ℚ ℝ (J →L[ℝ] J)
        ext x
        have hc : Commute (-D) D := (Commute.refl D).neg_left
        change (NormedSpace.exp (-D) * NormedSpace.exp D) x = x
        rw [← NormedSpace.exp_add_of_commute hc, neg_add_cancel, NormedSpace.exp_zero]
        rfl)
  map_mul' := exp_mul_of_leibniz D hD

/-- Pointwise evaluation of `expDerivCLM`. -/
@[simp, grind =]
theorem expDerivCLM_apply (D : J →L[ℝ] J)
    (hD : ∀ x y : J, D (x * y) = D x * y + x * D y) (x : J) :
    expDerivCLM D hD x = NormedSpace.exp D x := rfl

/-- The exponential of a derivation `D : TauCeti.derivationLieAlgebra ℝ J` as a Jordan algebra
automorphism `JordanAut J`. -/
noncomputable def expDeriv (D : TauCeti.derivationLieAlgebra ℝ J) : JordanAut J :=
  expDerivCLM (LinearMap.toContinuousLinearMap (D : J →ₗ[ℝ] J)) fun x y ↦
    TauCeti.derivationLieAlgebra.leibniz D x y

/-- Pointwise evaluation of `expDeriv`. -/
@[simp, grind =]
theorem expDeriv_apply (D : TauCeti.derivationLieAlgebra ℝ J) (x : J) :
    expDeriv D x = NormedSpace.exp (LinearMap.toContinuousLinearMap (D : J →ₗ[ℝ] J)) x := rfl

/-- The one-parameter family of Jordan automorphisms `t ↦ exp (t • D_{u, v})` generated by the
inner derivation `TauCeti.jordanInnerDerivation ℝ u v`. -/
noncomputable def expInnerDeriv (u v : J) (t : ℝ) : JordanAut J :=
  expDeriv (t • TauCeti.jordanInnerDerivation ℝ u v)

/-- Definitional unfolding of `expInnerDeriv`. -/
theorem expInnerDeriv_def (u v : J) (t : ℝ) :
    expInnerDeriv u v t = expDeriv (t • TauCeti.jordanInnerDerivation ℝ u v) := rfl

/-- Pointwise evaluation of `expInnerDeriv`. -/
@[simp, grind =]
theorem expInnerDeriv_apply (u v : J) (t : ℝ) (x : J) :
    expInnerDeriv u v t x =
      NormedSpace.exp
        (t • LinearMap.toContinuousLinearMap
          (TauCeti.jordanInnerDerivation ℝ u v : J →ₗ[ℝ] J)) x := by
  change NormedSpace.exp
    (LinearMap.toContinuousLinearMap
      ((t • TauCeti.jordanInnerDerivation ℝ u v : TauCeti.derivationLieAlgebra ℝ J) :
        J →ₗ[ℝ] J)) x = _
  congr 1

/-- At `t = 0`, `expInnerDeriv u v 0` is the identity automorphism. -/
@[simp]
theorem expInnerDeriv_zero (u v : J) : expInnerDeriv u v 0 = 1 := by
  ext x
  simp [expInnerDeriv_apply]

/-- Derivative of the orbit `t ↦ expInnerDeriv u v t x` at any `t : ℝ`. -/
theorem hasDerivAt_expInnerDeriv_at (u v x : J) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expInnerDeriv u v s x)
      ((TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) (expInnerDeriv u v t x)) t := by
  let D : J →L[ℝ] J :=
    LinearMap.toContinuousLinearMap (TauCeti.jordanInnerDerivation ℝ u v : J →ₗ[ℝ] J)
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • D))
      (D * NormedSpace.exp (t • D)) t :=
    hasDerivAt_exp_smul_const' D t
  have h2 := h1.clm_apply (hasDerivAt_const t x)
  have heq : (fun s : ℝ ↦ expInnerDeriv u v s x) = fun s : ℝ ↦ NormedSpace.exp (s • D) x := by
    funext s; exact expInnerDeriv_apply u v s x
  rw [heq]
  simpa [D, expInnerDeriv_apply, mul_apply_eq_comp] using h2

/-- Derivative of the orbit `t ↦ expInnerDeriv u v t x` at `t = 0` equals
`TauCeti.jordanInnerDerivation ℝ u v x`. -/
theorem hasDerivAt_expInnerDeriv (u v x : J) :
    HasDerivAt (fun t : ℝ ↦ expInnerDeriv u v t x)
      ((TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x) 0 := by
  simpa [expInnerDeriv_zero] using hasDerivAt_expInnerDeriv_at u v x 0

end DerivationExp

/-! ### 3. Weakly spectral sets, weakly spectral functions, and operator commutation identity -/

section WeaklySpectral

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- A subset `Ω ⊆ J` of a Euclidean Jordan algebra is *weakly spectral* if it is invariant under
every Jordan algebra automorphism: `A '' Ω = Ω` for all `A : JordanAut J`. -/
def IsWeaklySpectralSet (Ω : Set J) : Prop :=
  ∀ A : JordanAut J, A '' Ω = Ω

/-- Definitional unfolding of `IsWeaklySpectralSet`. -/
theorem isWeaklySpectralSet_def (Ω : Set J) :
    IsWeaklySpectralSet Ω ↔ ∀ A : JordanAut J, A '' Ω = Ω := Iff.rfl

/-- Pointwise membership characterization of `IsWeaklySpectralSet`: `Ω` is weakly spectral if and
only if `∀ A : JordanAut J, ∀ x ∈ Ω, A x ∈ Ω`. -/
theorem isWeaklySpectralSet_iff {Ω : Set J} :
    IsWeaklySpectralSet Ω ↔ ∀ A : JordanAut J, ∀ x ∈ Ω, A x ∈ Ω := by
  constructor
  · intro h A x hx
    rw [← h A]
    exact ⟨x, hx, rfl⟩
  · intro h A
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h A x hx
    · intro hy
      exact ⟨A⁻¹ y, h A⁻¹ y hy, JordanAut.apply_inv_apply A y⟩

/-- Membership preservation under Jordan automorphisms for weakly spectral sets. -/
theorem mem_of_mem_of_isWeaklySpectralSet {Ω : Set J} (hΩ : IsWeaklySpectralSet Ω)
    (A : JordanAut J) {x : J} (hx : x ∈ Ω) : A x ∈ Ω :=
  isWeaklySpectralSet_iff.mp hΩ A x hx

/-- The universal set `Set.univ` is weakly spectral. -/
theorem isWeaklySpectralSet_univ : IsWeaklySpectralSet (Set.univ : Set J) :=
  isWeaklySpectralSet_iff.mpr fun _ _ _ ↦ Set.mem_univ _

/-- The empty set `∅` is weakly spectral. -/
theorem isWeaklySpectralSet_empty : IsWeaklySpectralSet (∅ : Set J) :=
  isWeaklySpectralSet_iff.mpr fun _ _ hx ↦ hx.elim

/-- A function `F : J → α` on a Euclidean Jordan algebra is *weakly spectral* if it is invariant
under every Jordan algebra automorphism: `F (A x) = F x` for all `A : JordanAut J` and `x : J`. -/
def IsWeaklySpectralFun {α : Type*} (F : J → α) : Prop :=
  ∀ A : JordanAut J, ∀ x : J, F (A x) = F x

/-- Definitional unfolding of `IsWeaklySpectralFun`. -/
theorem isWeaklySpectralFun_def {α : Type*} (F : J → α) :
    IsWeaklySpectralFun F ↔ ∀ A : JordanAut J, ∀ x : J, F (A x) = F x := Iff.rfl

/-- Characterization of `IsWeaklySpectralFun`. -/
@[grind =]
theorem isWeaklySpectralFun_iff {α : Type*} {F : J → α} :
    IsWeaklySpectralFun F ↔ ∀ A : JordanAut J, ∀ x : J, F (A x) = F x := Iff.rfl

/-- Constant functions are weakly spectral. -/
theorem isWeaklySpectralFun_const {α : Type*} (c : α) :
    IsWeaklySpectralFun (fun _ : J ↦ c) := fun _ _ ↦ rfl

/-- Post-composition preserves weak spectrality. -/
theorem IsWeaklySpectralFun.comp {α β : Type*} {F : J → α} (hF : IsWeaklySpectralFun F)
    (g : α → β) : IsWeaklySpectralFun (g ∘ F) := fun A x ↦ congrArg g (hF A x)

/-- The canonical trace `jordanTrace J` is a weakly spectral function on any finite-dimensional
Euclidean Jordan algebra. -/
theorem isWeaklySpectralFun_jordanTrace [FiniteDimensional ℝ J] :
    IsWeaklySpectralFun (fun x : J ↦ jordanTrace J x) := fun A x ↦ A.jordanTrace_map x

/-- Under `IsCanonicalTraceInner J`, the norm function `x ↦ ‖x‖` is weakly spectral. -/
theorem isWeaklySpectralFun_norm [FiniteDimensional ℝ J] [IsCanonicalTraceInner J] :
    IsWeaklySpectralFun (fun x : J ↦ ‖x‖) := fun A x ↦ A.norm_map x

/-- **Inner-derivation adjoint-swap identity** in a Euclidean Jordan algebra:
`⟪y, D_{u, v}(x)⟫_ℝ = ⟪u, D_{y, x}(v)⟫_ℝ` for all `u v x y : J`. -/
theorem inner_jordanInnerDerivation_eq (u v x y : J) :
    ⟪y, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x⟫_ℝ =
      ⟪u, (TauCeti.jordanInnerDerivation ℝ y x : Module.End ℝ J) v⟫_ℝ := by
  simp only [TauCeti.jordanInnerDerivation_apply, inner_sub_right]
  have h1 : ⟪y, u * (v * x)⟫_ℝ = ⟪u, y * (x * v)⟫_ℝ := by
    calc ⟪y, u * (v * x)⟫_ℝ = ⟪y * u, v * x⟫_ℝ :=
          (EuclideanJordanAlgebra.inner_mul_left y u (v * x)).symm
      _ = ⟪u * y, v * x⟫_ℝ := by rw [mul_comm y u]
      _ = ⟪u, y * (v * x)⟫_ℝ := EuclideanJordanAlgebra.inner_mul_left u y (v * x)
      _ = ⟪u, y * (x * v)⟫_ℝ := by rw [mul_comm v x]
  have h2 : ⟪y, v * (u * x)⟫_ℝ = ⟪u, x * (y * v)⟫_ℝ := by
    calc ⟪y, v * (u * x)⟫_ℝ = ⟪y * v, u * x⟫_ℝ :=
          (EuclideanJordanAlgebra.inner_mul_left y v (u * x)).symm
      _ = ⟪u * x, y * v⟫_ℝ := real_inner_comm _ _
      _ = ⟪u, x * (y * v)⟫_ℝ := EuclideanJordanAlgebra.inner_mul_left u x (y * v)
  rw [h1, h2]

/-- **Operator commutativity via inner derivations**: two elements `x, y : J` of a Euclidean
Jordan algebra operator-commute if and only if `⟪y, D_{u, v}(x)⟫_ℝ = 0` for all `u, v : J`. -/
theorem operatorCommute_iff_inner_jordanInnerDerivation_eq_zero {x y : J} :
    OperatorCommute x y ↔
      ∀ u v : J, ⟪y, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x⟫_ℝ = 0 := by
  rw [operatorCommute_iff]
  constructor
  · intro hcomm u v
    rw [inner_jordanInnerDerivation_eq, TauCeti.jordanInnerDerivation_apply,
      (hcomm v).symm, sub_self, inner_zero_right]
  · intro h v
    have h0 : (TauCeti.jordanInnerDerivation ℝ y x : Module.End ℝ J) v = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      have hu := h ((TauCeti.jordanInnerDerivation ℝ y x : Module.End ℝ J) v) v
      rwa [inner_jordanInnerDerivation_eq] at hu
    rw [TauCeti.jordanInnerDerivation_apply, sub_eq_zero] at h0
    exact h0.symm

end WeaklySpectral

/-! ### 4. Gowda–Jeong weakly spectral commutation principle -/

section CommutationPrinciple

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Helper: given a local extremum `x₀ ∈ Ω` of `Θ + F` on a weakly spectral set `Ω` with weakly
spectral `F : J → ℝ` and `HasFDerivAt Θ (innerSL ℝ g) x₀`, every inner derivation direction
`D_{u, v}(x₀)` is orthogonal to `g`. -/
private lemma inner_jordanInnerDerivation_eq_zero_of_isLocalExtrOn
    {Ω : Set J} {Θ F : J → ℝ} {x₀ g : J}
    (hΩ : IsWeaklySpectralSet Ω) (hF : IsWeaklySpectralFun F) (hx₀ : x₀ ∈ Ω)
    (hΘ : HasFDerivAt Θ (innerSL ℝ g) x₀)
    (hextr : IsLocalExtrOn (fun x ↦ Θ x + F x) Ω x₀) (u v : J) :
    ⟪g, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x₀⟫_ℝ = 0 := by
  let γ : ℝ → J := fun t ↦ expInnerDeriv u v t x₀
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_deriv : HasDerivAt γ
      ((TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x₀) 0 :=
    hasDerivAt_expInnerDeriv u v x₀
  have hγ_mem : ∀ t : ℝ, γ t ∈ Ω := fun t ↦ mem_of_mem_of_isWeaklySpectralSet hΩ _ hx₀
  have hF_const : ∀ t : ℝ, F (γ t) = F x₀ := fun t ↦ hF (expInnerDeriv u v t) x₀
  have hΘγ : HasDerivAt (fun t : ℝ ↦ Θ (γ t) + F (γ t))
      ⟪g, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x₀⟫_ℝ 0 := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ Θ (γ t))
        ⟪g, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x₀⟫_ℝ 0 := by
      have h1 := hΘ.comp_hasDerivAt_of_eq 0 hγ_deriv hγ0.symm
      exact (innerSL_apply_apply ℝ g _).symm ▸ h1
    have hadd : HasDerivAt (fun t : ℝ ↦ Θ (γ t) + F x₀)
        (⟪g, (TauCeti.jordanInnerDerivation ℝ u v : Module.End ℝ J) x₀⟫_ℝ + 0) 0 :=
      hcomp.add (hasDerivAt_const (0 : ℝ) (F x₀))
    rw [add_zero] at hadd
    have hfun : (fun t : ℝ ↦ Θ (γ t) + F (γ t)) = fun t : ℝ ↦ Θ (γ t) + F x₀ := by
      funext t; rw [hF_const t]
    rwa [hfun]
  have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
  have hloc : IsLocalExtr (fun t : ℝ ↦ Θ (γ t) + F (γ t)) 0 := by
    have hnhds : Filter.Tendsto γ (nhdsWithin 0 Set.univ) (nhdsWithin (γ 0) Ω) := by
      rw [nhdsWithin_univ, tendsto_nhdsWithin_iff]
      exact ⟨hγ_cont.tendsto, Filter.Eventually.of_forall hγ_mem⟩
    rcases hextr with hmin | hmax
    · rw [← hγ0] at hmin
      exact Or.inl (isLocalMinOn_univ_iff.mp (hmin.comp_of_tendsto hnhds))
    · rw [← hγ0] at hmax
      exact Or.inr (isLocalMaxOn_univ_iff.mp (hmax.comp_of_tendsto hnhds))
  exact hloc.hasDerivAt_eq_zero hΘγ

/-- **Gowda–Jeong weakly spectral commutation principle (local extremum form)**:
if `Ω` is a weakly spectral set, `F : J → ℝ` is a weakly spectral function, `Θ : J → ℝ` has
Fréchet derivative `innerSL ℝ g` at `x₀ ∈ Ω`, and `x₀` is a local extremum (local minimum or
local maximum) of `x ↦ Θ x + F x` on `Ω`, then `x₀` and `g` operator-commute. -/
theorem operatorCommute_of_isLocalExtrOn_weaklySpectral
    {Ω : Set J} {Θ F : J → ℝ} {x₀ g : J}
    (hΩ : IsWeaklySpectralSet Ω) (hF : IsWeaklySpectralFun F) (hx₀ : x₀ ∈ Ω)
    (hΘ : HasFDerivAt Θ (innerSL ℝ g) x₀)
    (hextr : IsLocalExtrOn (fun x ↦ Θ x + F x) Ω x₀) :
    OperatorCommute x₀ g :=
  operatorCommute_iff_inner_jordanInnerDerivation_eq_zero.mpr
    (inner_jordanInnerDerivation_eq_zero_of_isLocalExtrOn hΩ hF hx₀ hΘ hextr)

/-- **Gowda–Jeong weakly spectral commutation principle (local minimum form)**:
if `Ω` is weakly spectral, `F : J → ℝ` is weakly spectral, `Θ : J → ℝ` has Fréchet derivative
`innerSL ℝ g` at `x₀ ∈ Ω`, and `x₀` is a local minimizer of `x ↦ Θ x + F x` on `Ω`, then
`OperatorCommute x₀ g`. -/
theorem operatorCommute_of_isLocalMinOn_weaklySpectral
    {Ω : Set J} {Θ F : J → ℝ} {x₀ g : J}
    (hΩ : IsWeaklySpectralSet Ω) (hF : IsWeaklySpectralFun F) (hx₀ : x₀ ∈ Ω)
    (hΘ : HasFDerivAt Θ (innerSL ℝ g) x₀)
    (hmin : IsLocalMinOn (fun x ↦ Θ x + F x) Ω x₀) :
    OperatorCommute x₀ g :=
  operatorCommute_of_isLocalExtrOn_weaklySpectral hΩ hF hx₀ hΘ (Or.inl hmin)

/-- **Gowda–Jeong weakly spectral commutation principle (local maximum form)**:
if `Ω` is weakly spectral, `F : J → ℝ` is weakly spectral, `Θ : J → ℝ` has Fréchet derivative
`innerSL ℝ g` at `x₀ ∈ Ω`, and `x₀` is a local maximizer of `x ↦ Θ x + F x` on `Ω`, then
`OperatorCommute x₀ g`. -/
theorem operatorCommute_of_isLocalMaxOn_weaklySpectral
    {Ω : Set J} {Θ F : J → ℝ} {x₀ g : J}
    (hΩ : IsWeaklySpectralSet Ω) (hF : IsWeaklySpectralFun F) (hx₀ : x₀ ∈ Ω)
    (hΘ : HasFDerivAt Θ (innerSL ℝ g) x₀)
    (hmax : IsLocalMaxOn (fun x ↦ Θ x + F x) Ω x₀) :
    OperatorCommute x₀ g :=
  operatorCommute_of_isLocalExtrOn_weaklySpectral hΩ hF hx₀ hΘ (Or.inr hmax)

/-- Gradient formulation of the Gowda–Jeong commutation principle for local minimizers. -/
theorem operatorCommute_of_hasGradientAt_isLocalMinOn_weaklySpectral
    {Ω : Set J} {Θ F : J → ℝ} {x₀ g : J}
    (hΩ : IsWeaklySpectralSet Ω) (hF : IsWeaklySpectralFun F) (hx₀ : x₀ ∈ Ω)
    (hΘ : HasGradientAt Θ g x₀)
    (hmin : IsLocalMinOn (fun x ↦ Θ x + F x) Ω x₀) :
    OperatorCommute x₀ g :=
  operatorCommute_of_isLocalMinOn_weaklySpectral hΩ hF hx₀ hΘ.hasFDerivAt hmin

/-- Gradient formulation of the Gowda–Jeong commutation principle for local maximizers. -/
theorem operatorCommute_of_hasGradientAt_isLocalMaxOn_weaklySpectral
    {Ω : Set J} {Θ F : J → ℝ} {x₀ g : J}
    (hΩ : IsWeaklySpectralSet Ω) (hF : IsWeaklySpectralFun F) (hx₀ : x₀ ∈ Ω)
    (hΘ : HasGradientAt Θ g x₀)
    (hmax : IsLocalMaxOn (fun x ↦ Θ x + F x) Ω x₀) :
    OperatorCommute x₀ g :=
  operatorCommute_of_isLocalMaxOn_weaklySpectral hΩ hF hx₀ hΘ.hasFDerivAt hmax

end CommutationPrinciple

/-! ### 5. Non-vacuity and non-tautology witnesses on `DiagJordan 2` -/

section Witnesses

/-- Coordinate-swap automorphism `(x₀, x₁) ↦ (x₁, x₀)` on `DiagJordan 2`. -/
noncomputable def swapDiagJordanTwo : JordanAut (DiagJordan 2) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 fun i ↦ x.toLp.ofLp (Equiv.swap (0 : Fin 2) 1 i)⟩
      invFun := fun x ↦ ⟨WithLp.toLp 2 fun i ↦ x.toLp.ofLp (Equiv.swap (0 : Fin 2) 1 i)⟩
      left_inv := fun x ↦ DiagJordan.ext (by ext i; simp)
      right_inv := fun x ↦ DiagJordan.ext (by ext i; simp)
      map_add' := fun x y ↦ DiagJordan.ext (by ext i; simp)
      map_smul' := fun r x ↦ DiagJordan.ext (by ext i; simp) }
  map_mul' := fun x y ↦ DiagJordan.ext (by ext i; simp)

@[simp]
theorem swapDiagJordanTwo_coord (x : DiagJordan 2) (i : Fin 2) :
    (swapDiagJordanTwo x).toLp.ofLp i = x.toLp.ofLp (Equiv.swap (0 : Fin 2) 1 i) := rfl

/-- Positive witness: `jordanTrace (DiagJordan 2)` is a weakly spectral function on the
nontrivial Euclidean Jordan algebra `DiagJordan 2`. -/
theorem exists_isWeaklySpectralFun_diagJordanTwo :
    ∃ F : DiagJordan 2 → ℝ, IsWeaklySpectralFun F :=
  ⟨fun x ↦ jordanTrace (DiagJordan 2) x, isWeaklySpectralFun_jordanTrace⟩

/-- Negative witness: the first-coordinate projection `x ↦ x.toLp.ofLp 0` on `DiagJordan 2` is
not weakly spectral (violated by `swapDiagJordanTwo`). -/
theorem exists_not_isWeaklySpectralFun_diagJordanTwo :
    ∃ F : DiagJordan 2 → ℝ, ¬ IsWeaklySpectralFun F := by
  refine ⟨fun x ↦ x.toLp.ofLp 0, fun hF ↦ ?_⟩
  have h := hF swapDiagJordanTwo (DiagJordan.basisIdem 0)
  simp only [swapDiagJordanTwo_coord, Equiv.swap_apply_left, DiagJordan.basisIdem_apply] at h
  norm_num at h

/-- Positive witness: `Set.univ : Set (DiagJordan 2)` is a weakly spectral set. -/
theorem exists_isWeaklySpectralSet_diagJordanTwo :
    ∃ Ω : Set (DiagJordan 2), IsWeaklySpectralSet Ω :=
  ⟨Set.univ, isWeaklySpectralSet_univ⟩

/-- Negative witness: the singleton `{DiagJordan.basisIdem 0}` in `DiagJordan 2` is not weakly
spectral (not invariant under `swapDiagJordanTwo`). -/
theorem exists_not_isWeaklySpectralSet_diagJordanTwo :
    ∃ Ω : Set (DiagJordan 2), ¬ IsWeaklySpectralSet Ω := by
  refine ⟨{DiagJordan.basisIdem 0}, fun hΩ ↦ ?_⟩
  have hmem : swapDiagJordanTwo (DiagJordan.basisIdem 0) ∈ ({DiagJordan.basisIdem 0} : Set _) :=
    mem_of_mem_of_isWeaklySpectralSet hΩ swapDiagJordanTwo rfl
  rw [Set.mem_singleton_iff] at hmem
  have h0 := congrArg (fun x : DiagJordan 2 ↦ x.toLp.ofLp 0) hmem
  simp only [swapDiagJordanTwo_coord, Equiv.swap_apply_left, DiagJordan.basisIdem_apply] at h0
  norm_num at h0

/-- Active witness for `operatorCommute_of_isLocalMinOn_weaklySpectral`: on `DiagJordan 2`,
minimizing `Θ(x) + F(x) = -⟪1, x⟫_ℝ + (1/2) ‖x‖²` over `Set.univ` at the nonzero point `x₀ = 1`
with nonzero gradient `g = -1` satisfies all hypotheses and yields `OperatorCommute x₀ g`. -/
theorem exists_active_witness_commutation_diagJordanTwo :
    ∃ (Ω : Set (DiagJordan 2)) (Θ F : DiagJordan 2 → ℝ) (x₀ g : DiagJordan 2),
      x₀ ≠ 0 ∧ g ≠ 0 ∧
      IsWeaklySpectralSet Ω ∧ IsWeaklySpectralFun F ∧ x₀ ∈ Ω ∧
      HasFDerivAt Θ (innerSL ℝ g) x₀ ∧
      IsLocalMinOn (fun x ↦ Θ x + F x) Ω x₀ ∧
      OperatorCommute x₀ g := by
  let Ω : Set (DiagJordan 2) := Set.univ
  let x₀ : DiagJordan 2 := 1
  let g : DiagJordan 2 := -1
  let Θ : DiagJordan 2 → ℝ := fun x ↦ ⟪g, x⟫_ℝ
  let F : DiagJordan 2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hx₀_ne : x₀ ≠ 0 := one_ne_zero
  have hg_ne : g ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hF : IsWeaklySpectralFun F := fun A x ↦ by
    change (1 / 2 : ℝ) * ‖A x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2
    rw [A.norm_map]
  have hΘ : HasFDerivAt Θ (innerSL ℝ g) x₀ := (innerSL ℝ g).hasFDerivAt
  have hmin : IsLocalMinOn (fun x ↦ Θ x + F x) Ω x₀ := by
    rw [isLocalMinOn_univ_iff]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change ⟪(-1 : DiagJordan 2), 1⟫_ℝ + (1 / 2 : ℝ) * ‖(1 : DiagJordan 2)‖ ^ 2 ≤
      ⟪(-1 : DiagJordan 2), x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2
    have hsq : 0 ≤ ‖x - (1 : DiagJordan 2)‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (1 : DiagJordan 2) x, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hsq
    rw [inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]
    linarith
  exact ⟨Ω, Θ, F, x₀, g, hx₀_ne, hg_ne, isWeaklySpectralSet_univ, hF, Set.mem_univ _, hΘ, hmin,
    operatorCommute_of_isLocalMinOn_weaklySpectral isWeaklySpectralSet_univ hF (Set.mem_univ _)
      hΘ hmin⟩

end Witnesses

end CommJordan
