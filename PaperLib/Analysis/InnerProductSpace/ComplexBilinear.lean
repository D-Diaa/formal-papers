module

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Conjugation-Twisted Complex Bilinear Forms and Parameter Sensitivity

Conjugation involutions on complex spaces, twisted sesquilinear coercivity and Lax--Milgram
solvability for `B : V →L[ℂ] V →L[ℂ] ℂ`, Banach-space Fréchet sensitivity of invertible
operator equations, symmetric variational reciprocity, and mixed second-order reciprocity when a
first-order perturbation is independent of a second parameter.

## Main declarations

* `ContinuousLinearMap.IsConjInvolution`, `ContinuousLinearMap.isConjInvolution_def`,
  `ContinuousLinearMap.isConjInvolution_iff`, `WithLp.complexificationConj`,
  `WithLp.norm_complexificationConj_apply`, `WithLp.isometry_complexificationConj`,
  `WithLp.isConjInvolution_complexificationConj`, `ContinuousLinearMap.bilinTwistSesq`,
  `ContinuousLinearMap.bilinTwistSesq_def`, `ContinuousLinearMap.bilinTwistSesq_apply`.
* `ContinuousLinearMap.bilinEquivOfTwistedCoercive`, `ContinuousLinearMap.bilinSolOp`,
  `ContinuousLinearMap.existsUnique_forall_bilin_eq`,
  `ContinuousLinearMap.mul_norm_bilinSolOp_apply_le`,
  `ContinuousLinearMap.norm_bilinSolOp_apply_le`,
  `ContinuousLinearMap.bilinSolOp_symm_reciprocity`.
* `ContinuousLinearMap.eventually_isInvertible_of_hasFDerivAt`,
  `ContinuousLinearMap.hasFDerivAt_ringInverse_comp`,
  `ContinuousLinearMap.hasFDerivAt_ringInverse_comp_apply`,
  `ContinuousLinearMap.hasFDerivAt_clm_inverse`,
  `ContinuousLinearMap.hasFDerivAt_clm_inverse_apply`,
  `ContinuousLinearMap.hasFDerivAt_sol_of_eventuallyEq`.
* `ContinuousLinearMap.hasFDerivAt_bilinSol`, `ContinuousLinearMap.apply_fderiv_bilinSol`,
  `ContinuousLinearMap.hasFDerivAt_bilinSol_of_twistedCoercive`,
  `ContinuousLinearMap.reciprocity_fderiv_bilinSol`,
  `ContinuousLinearMap.hasFDerivAt_pairing_bilinSol`,
  `ContinuousLinearMap.hasFDerivAt_bilin_pairing`,
  `ContinuousLinearMap.fderiv_symm_bilin_pairing_self`,
  `ContinuousLinearMap.mixed_fderiv_bilinSol_reciprocity`,
  `ContinuousLinearMap.mixed_fderiv_bilinSol_reciprocity_adjoint`,
  `ContinuousLinearMap.mixed_fderiv_bilinSol_comm`.
* `InnerProductSpace.exists_complex_bilin_twistedCoercive_witness`,
  `InnerProductSpace.exists_complexification_bilin_sensitivity_witness`,
  `InnerProductSpace.exists_degenerate_complex_bilin_witness`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Conjugation Involutions and Twisted Sesquilinear Forms -/

namespace ContinuousLinearMap

section ConjInvolution

variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℂ V]

/-- A continuous conjugate-linear map `J : V →L⋆[ℂ] V` is a *conjugation involution* if
`J (J v) = v` for every `v : V`. -/
def IsConjInvolution (J : V →L⋆[ℂ] V) : Prop :=
  ∀ v : V, J (J v) = v

/-- Unfolding characterization of `ContinuousLinearMap.IsConjInvolution`. -/
theorem isConjInvolution_def (J : V →L⋆[ℂ] V) :
    J.IsConjInvolution ↔ ∀ v : V, J (J v) = v :=
  Iff.rfl

/-- Characterization of `ContinuousLinearMap.IsConjInvolution`. -/
@[simp, grind =]
theorem isConjInvolution_iff (J : V →L⋆[ℂ] V) :
    J.IsConjInvolution ↔ ∀ v : V, J (J v) = v :=
  Iff.rfl

namespace IsConjInvolution

variable {J : V →L⋆[ℂ] V}

/-- Applying a conjugation involution twice returns the original vector. -/
theorem apply_apply (hJ : J.IsConjInvolution) (v : V) : J (J v) = v := hJ v

/-- A conjugation involution is involutive, bijective, injective, and surjective. -/
theorem involutive (hJ : J.IsConjInvolution) : Function.Involutive J := hJ

theorem bijective (hJ : J.IsConjInvolution) : Function.Bijective J := hJ.involutive.bijective

theorem injective (hJ : J.IsConjInvolution) : Function.Injective J := hJ.involutive.injective

theorem surjective (hJ : J.IsConjInvolution) : Function.Surjective J := hJ.involutive.surjective

/-- Composing a conjugation involution with itself gives the identity map. -/
theorem comp_self (hJ : J.IsConjInvolution) : J.comp J = ContinuousLinearMap.id ℂ V := by
  ext v; exact hJ v

/-- A conjugation involution packages as a continuous conjugate-linear equivalence `V ≃L⋆[ℂ] V`. -/
def toContinuousLinearEquiv (hJ : J.IsConjInvolution) : V ≃L⋆[ℂ] V :=
  ContinuousLinearEquiv.equivOfInverse J J hJ hJ

@[simp, grind =] theorem toContinuousLinearEquiv_apply (hJ : J.IsConjInvolution) (v : V) :
    hJ.toContinuousLinearEquiv v = J v := rfl

@[simp, grind =] theorem toContinuousLinearEquiv_symm_apply (hJ : J.IsConjInvolution) (v : V) :
    hJ.toContinuousLinearEquiv.symm v = J v := rfl

end IsConjInvolution

/-- Conjugating a conjugation involution by `e : W ≃L[ℂ] V` yields a conjugation involution. -/
theorem IsConjInvolution.conj_equiv {W : Type*} [TopologicalSpace W] [AddCommMonoid W]
    [Module ℂ W] {J : V →L⋆[ℂ] V} (hJ : J.IsConjInvolution) (e : W ≃L[ℂ] V) :
    ((e.symm : V →L[ℂ] W).comp (J.comp (e : W →L[ℂ] V))).IsConjInvolution := fun w ↦ by
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, hJ (e w),
    e.symm_apply_apply]

end ConjInvolution

section BilinTwist

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]

/-- The conjugation-twisted sesquilinear form `(u, v) ↦ B (J u) v` associated with a continuous
complex bilinear form `B : V →L[ℂ] V →L[ℂ] ℂ` and `J : V →L⋆[ℂ] V`. -/
def bilinTwistSesq (B : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
  B.comp J

/-- Unfolding formula for `ContinuousLinearMap.bilinTwistSesq`. -/
theorem bilinTwistSesq_def (B : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) :
    B.bilinTwistSesq J = B.comp J := rfl

/-- Evaluation of the conjugation-twisted sesquilinear form. -/
@[simp, grind =]
theorem bilinTwistSesq_apply (B : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) (u v : V) :
    B.bilinTwistSesq J u v = B (J u) v := rfl

@[simp] theorem bilinTwistSesq_zero (J : V →L⋆[ℂ] V) :
    (0 : V →L[ℂ] V →L[ℂ] ℂ).bilinTwistSesq J = 0 := rfl

@[simp] theorem bilinTwistSesq_add (B₁ B₂ : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) :
    (B₁ + B₂).bilinTwistSesq J = B₁.bilinTwistSesq J + B₂.bilinTwistSesq J := rfl

@[simp] theorem bilinTwistSesq_neg (B : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) :
    (-B).bilinTwistSesq J = -(B.bilinTwistSesq J) := rfl

@[simp] theorem bilinTwistSesq_sub (B₁ B₂ : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) :
    (B₁ - B₂).bilinTwistSesq J = B₁.bilinTwistSesq J - B₂.bilinTwistSesq J := rfl

@[simp] theorem bilinTwistSesq_smul (c : ℂ) (B : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) :
    (c • B).bilinTwistSesq J = c • B.bilinTwistSesq J := rfl

/-- Operator-norm bound for the conjugation-twisted sesquilinear form. -/
theorem norm_bilinTwistSesq_le (B : V →L[ℂ] V →L[ℂ] ℂ) (J : V →L⋆[ℂ] V) :
    ‖B.bilinTwistSesq J‖ ≤ ‖B‖ * ‖J‖ :=
  B.opNorm_comp_le J

/-- Untwisting identity: when `J` is a conjugation involution,
`B u v = (B.bilinTwistSesq J) (J u) v`. -/
theorem bilin_eq_bilinTwistSesq_apply {J : V →L⋆[ℂ] V} (hJ : J.IsConjInvolution)
    (B : V →L[ℂ] V →L[ℂ] ℂ) (u v : V) :
    B u v = B.bilinTwistSesq J (J u) v := by
  rw [bilinTwistSesq_apply, hJ u]

end BilinTwist

end ContinuousLinearMap

namespace WithLp

open TauCeti

section ComplexificationConj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The canonical complex conjugation `x + i y ↦ x - i y` on the Hilbert-space complexification
`WithLp 2 (TauCeti.Complexification E)`, as a continuous conjugate-linear map. -/
def complexificationConj :
    WithLp 2 (Complexification E) →L⋆[ℂ] WithLp 2 (Complexification E) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ toLp 2 (Complexification.conj E z.ofLp)
      map_add' := fun _ _ ↦ by apply ofLp_injective 2; simp [map_add]
      map_smul' := fun _ _ ↦ by apply ofLp_injective 2; simp [map_smulₛₗ] }
    1 fun z ↦ by
      have hsq : ‖toLp 2 (Complexification.conj E z.ofLp)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [complexification_norm_sq_eq, complexification_norm_sq_eq]
        simp [Complexification.conj_re, Complexification.conj_im]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq]

/-- Defining evaluation formula for `WithLp.complexificationConj`. -/
theorem complexificationConj_def (z : WithLp 2 (Complexification E)) :
    complexificationConj z = toLp 2 (Complexification.conj E z.ofLp) := rfl

@[simp, grind =] theorem ofLp_complexificationConj_apply (z : WithLp 2 (Complexification E)) :
    (complexificationConj z).ofLp = Complexification.conj E z.ofLp := rfl

@[simp, grind =] theorem complexificationConj_toLp (z : Complexification E) :
    complexificationConj (toLp 2 z) = toLp 2 (Complexification.conj E z) := rfl

@[simp, grind =] theorem complexificationConj_complexificationConj
    (z : WithLp 2 (Complexification E)) :
    complexificationConj (complexificationConj z) = z := by
  apply ofLp_injective 2
  rw [ofLp_complexificationConj_apply, ofLp_complexificationConj_apply, Complexification.conj_conj]

/-- `WithLp.complexificationConj` is a conjugation involution. -/
theorem isConjInvolution_complexificationConj :
    (complexificationConj (E := E)).IsConjInvolution := complexificationConj_complexificationConj

/-- `WithLp.complexificationConj` preserves the Hilbert norm pointwise. -/
@[simp] theorem norm_complexificationConj_apply (z : WithLp 2 (Complexification E)) :
    ‖complexificationConj z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexification_norm_sq_eq,
    complexification_norm_sq_eq, ofLp_complexificationConj_apply, Complexification.conj_re,
    Complexification.conj_im, norm_neg]

/-- `WithLp.complexificationConj` is an isometry. -/
theorem isometry_complexificationConj : Isometry (complexificationConj (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_complexificationConj_apply

/-- `WithLp.complexificationConj` has operator norm at most `1`. -/
theorem opNorm_complexificationConj_le : ‖(complexificationConj (E := E))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul, norm_complexificationConj_apply]

/-- On a nontrivial real inner product space, `WithLp.complexificationConj` has operator norm `1`.
-/
@[simp] theorem opNorm_complexificationConj [Nontrivial E] :
    ‖(complexificationConj (E := E))‖ = 1 := by
  refine le_antisymm opNorm_complexificationConj_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let z : WithLp 2 (Complexification E) := toLp 2 (Complexification.ofReal x)
  have h := (complexificationConj (E := E)).le_opNorm z
  rw [norm_complexificationConj_apply] at h
  exact le_of_mul_le_mul_right (by simpa [one_mul] using h) (by simp [z, hx])

/-- `WithLp.complexificationConj` reverses the complex inner product:
`⟪complexificationConj z, complexificationConj w⟫_ℂ = ⟪w, z⟫_ℂ`. -/
@[simp] theorem inner_complexificationConj (z w : WithLp 2 (Complexification E)) :
    ⟪complexificationConj z, complexificationConj w⟫_ℂ = ⟪w, z⟫_ℂ := by
  apply Complex.ext
  · simp only [complexification_re_inner, ofLp_complexificationConj_apply,
      Complexification.conj_re, Complexification.conj_im, inner_neg_left, inner_neg_right,
      neg_neg, real_inner_comm]
  · simp only [complexification_im_inner, ofLp_complexificationConj_apply,
      Complexification.conj_re, Complexification.conj_im, inner_neg_left, inner_neg_right,
      real_inner_comm]
    ring

end ComplexificationConj

end WithLp

/-! ### 2. Complex Bilinear Lax--Milgram Theory and Solution Operator -/

namespace ContinuousLinearMap

section ComplexBilinearLaxMilgram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {B : V →L[ℂ] V →L[ℂ] ℂ} {J : V →L⋆[ℂ] V}

/-- **Complex bilinear Lax--Milgram equivalence**: if `J` is a conjugation involution and
`B.bilinTwistSesq J` is coercive, then `B : V →L[ℂ] StrongDual ℂ V` is an equivalence. -/
def bilinEquivOfTwistedCoercive (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) : V ≃L[ℂ] StrongDual ℂ V :=
  ContinuousLinearEquiv.equivOfInverse B (J.comp hB.solutionOfFunctional)
    (fun u ↦ by
      have hsol : J u = hB.solutionOfFunctional (B u) :=
        hB.eq_solutionOfFunctional fun v ↦ by rw [bilinTwistSesq_apply, hJ u]
      rw [comp_apply, ← hsol, hJ u])
    (fun ℓ ↦ by
      ext v; rw [comp_apply, ← bilinTwistSesq_apply B J]
      exact hB.apply_solutionOfFunctional_eq ℓ v)

@[simp, grind =] theorem toContinuousLinearMap_bilinEquivOfTwistedCoercive
    (hJ : J.IsConjInvolution) (hB : (B.bilinTwistSesq J).IsSesqCoercive) :
    (bilinEquivOfTwistedCoercive hJ hB : V →L[ℂ] StrongDual ℂ V) = B := rfl

@[simp, grind =] theorem bilinEquivOfTwistedCoercive_apply (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) (u v : V) :
    bilinEquivOfTwistedCoercive hJ hB u v = B u v := rfl

/-- Bijectivity and invertibility of `B : V →L[ℂ] StrongDual ℂ V` under twisted coercivity. -/
theorem bijective_of_twistedCoercive (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) :
    Function.Bijective (B : V →L[ℂ] StrongDual ℂ V) :=
  (bilinEquivOfTwistedCoercive hJ hB).bijective

theorem isInvertible_of_twistedCoercive (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) :
    (B : V →L[ℂ] StrongDual ℂ V).IsInvertible := ⟨bilinEquivOfTwistedCoercive hJ hB, rfl⟩

/-- The continuous `ℂ`-linear Lax--Milgram solution operator `StrongDual ℂ V →L[ℂ] V`. -/
def bilinSolOp (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) : StrongDual ℂ V →L[ℂ] V :=
  (bilinEquivOfTwistedCoercive hJ hB).symm.toContinuousLinearMap

theorem bilinSolOp_def (hJ : J.IsConjInvolution) (hB : (B.bilinTwistSesq J).IsSesqCoercive) :
    bilinSolOp hJ hB = (bilinEquivOfTwistedCoercive hJ hB).symm.toContinuousLinearMap := rfl

theorem bilinSolOp_eq_comp (hJ : J.IsConjInvolution) (hB : (B.bilinTwistSesq J).IsSesqCoercive) :
    bilinSolOp hJ hB = J.comp hB.solutionOfFunctional := rfl

theorem inverse_eq_bilinSolOp (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) :
    (B : V →L[ℂ] StrongDual ℂ V).inverse = bilinSolOp hJ hB :=
  ContinuousLinearMap.inverse_equiv (bilinEquivOfTwistedCoercive hJ hB)

@[grind =] theorem apply_bilinSolOp_eq (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) (ℓ : StrongDual ℂ V) (v : V) :
    B (bilinSolOp hJ hB ℓ) v = ℓ v :=
  ContinuousLinearMap.ext_iff.mp ((bilinEquivOfTwistedCoercive hJ hB).apply_symm_apply ℓ) v

@[simp, grind =] theorem bilin_bilinSolOp (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) (ℓ : StrongDual ℂ V) :
    B (bilinSolOp hJ hB ℓ) = ℓ := (bilinEquivOfTwistedCoercive hJ hB).apply_symm_apply ℓ

@[simp, grind =] theorem bilinSolOp_apply_self (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) (u : V) :
    bilinSolOp hJ hB (B u) = u := (bilinEquivOfTwistedCoercive hJ hB).symm_apply_apply u

/-- Uniqueness characterization of `bilinSolOp hJ hB ℓ`. -/
theorem eq_bilinSolOp (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) {ℓ : StrongDual ℂ V} {u : V}
    (hu : ∀ v : V, B u v = ℓ v) : u = bilinSolOp hJ hB ℓ := by
  rw [← bilinSolOp_apply_self hJ hB u]; exact congrArg _ (ContinuousLinearMap.ext hu)

/-- **Complex bilinear Lax--Milgram theorem**: unique solvability of `∀ v, B u v = ℓ v`. -/
theorem existsUnique_forall_bilin_eq (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) (ℓ : StrongDual ℂ V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v :=
  ⟨bilinSolOp hJ hB ℓ, apply_bilinSolOp_eq hJ hB ℓ, fun _ hu ↦ eq_bilinSolOp hJ hB hu⟩

/-- Quantitative stability bound `c * ‖bilinSolOp hJ hB ℓ‖ ≤ ‖J‖ * ‖ℓ‖`. -/
theorem mul_norm_bilinSolOp_apply_le (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) {c : ℝ}
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B (J v) v)) (ℓ : StrongDual ℂ V) :
    c * ‖bilinSolOp hJ hB ℓ‖ ≤ ‖J‖ * ‖ℓ‖ := by
  by_cases hc : 0 ≤ c
  · have h1 := hB.mul_norm_solutionOfFunctional_apply_le hcoer ℓ
    have h2 : ‖bilinSolOp hJ hB ℓ‖ ≤ ‖J‖ * ‖hB.solutionOfFunctional ℓ‖ := J.le_opNorm _
    calc c * ‖bilinSolOp hJ hB ℓ‖ ≤ c * (‖J‖ * ‖hB.solutionOfFunctional ℓ‖) :=
        mul_le_mul_of_nonneg_left h2 hc
      _ = ‖J‖ * (c * ‖hB.solutionOfFunctional ℓ‖) := by ring
      _ ≤ ‖J‖ * ‖ℓ‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg J)
  · exact (mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge hc).le (norm_nonneg _)).trans
      (mul_nonneg (norm_nonneg J) (norm_nonneg ℓ))

/-- Divided stability bound `‖bilinSolOp hJ hB ℓ‖ ≤ ‖J‖ * ‖ℓ‖ / c` for `0 < c`. -/
theorem norm_bilinSolOp_apply_le (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B (J v) v)) (ℓ : StrongDual ℂ V) :
    ‖bilinSolOp hJ hB ℓ‖ ≤ ‖J‖ * ‖ℓ‖ / c :=
  (le_div_iff₀' hc).mpr (mul_norm_bilinSolOp_apply_le hJ hB hcoer ℓ)

/-- Operator-norm bound `‖bilinSolOp hJ hB‖ ≤ ‖J‖ / c`. -/
theorem opNorm_bilinSolOp_le (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B (J v) v)) :
    ‖bilinSolOp hJ hB‖ ≤ ‖J‖ / c :=
  opNorm_le_bound _ (div_nonneg (norm_nonneg J) hc.le) fun ℓ ↦ by
    rw [div_mul_eq_mul_div]; exact norm_bilinSolOp_apply_le hJ hB hc hcoer ℓ

/-- Sharp stability bound `‖bilinSolOp hJ hB ℓ‖ ≤ ‖ℓ‖ / c` when `J` is an isometry. -/
theorem norm_bilinSolOp_apply_le_of_isometry (hJ : J.IsConjInvolution)
    (hJiso : ∀ v : V, ‖J v‖ = ‖v‖) (hB : (B.bilinTwistSesq J).IsSesqCoercive) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B (J v) v)) (ℓ : StrongDual ℂ V) :
    ‖bilinSolOp hJ hB ℓ‖ ≤ ‖ℓ‖ / c := by
  simpa only [bilinSolOp_eq_comp, comp_apply, hJiso] using
    hB.norm_solutionOfFunctional_apply_le hc hcoer ℓ

/-- **Symmetric reciprocity**: if `B` is symmetric, then
`ℓ₂ (bilinSolOp hJ hB ℓ₁) = ℓ₁ (bilinSolOp hJ hB ℓ₂)`. -/
theorem bilinSolOp_symm_reciprocity (hJ : J.IsConjInvolution)
    (hB : (B.bilinTwistSesq J).IsSesqCoercive) (hsymm : ∀ w v : V, B w v = B v w)
    (ℓ₁ ℓ₂ : StrongDual ℂ V) :
    ℓ₂ (bilinSolOp hJ hB ℓ₁) = ℓ₁ (bilinSolOp hJ hB ℓ₂) := by
  calc ℓ₂ (bilinSolOp hJ hB ℓ₁) = B (bilinSolOp hJ hB ℓ₂) (bilinSolOp hJ hB ℓ₁) :=
      (apply_bilinSolOp_eq hJ hB ℓ₂ _).symm
    _ = B (bilinSolOp hJ hB ℓ₁) (bilinSolOp hJ hB ℓ₂) := hsymm _ _
    _ = ℓ₁ (bilinSolOp hJ hB ℓ₂) := apply_bilinSolOp_eq hJ hB ℓ₁ _

end ComplexBilinearLaxMilgram

/-! ### 3. Fréchet Differentiability and Sensitivity of Invertible Bilinear Forms -/

section BanachInverseSensitivity

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {A : P → (E →L[𝕜] F)} {DA : P →L[𝕜] (E →L[𝕜] F)} {p₀ : P} {e : E ≃L[𝕜] F}

/-- If `HasFDerivAt A DA p₀` and `(e : E →L[𝕜] F) = A p₀`, `A p` stays invertible near `p₀`. -/
theorem eventually_isInvertible_of_hasFDerivAt (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) : ∀ᶠ p in 𝓝 p₀, (A p).IsInvertible :=
  hA.continuousAt.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨e, he⟩)

/-- If `HasFDerivAt A DA p₀` and `(e : E →L[𝕜] F) = A p₀`, `e.symm ∘ A p` is a unit near `p₀`. -/
theorem eventually_isUnit_comp_of_hasFDerivAt (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) :
    ∀ᶠ p in 𝓝 p₀, IsUnit ((e.symm : F →L[𝕜] E).comp (A p)) := by
  have hgcont : ContinuousAt (fun p ↦ (e.symm : F →L[𝕜] E).comp (A p)) p₀ :=
    (compL 𝕜 E F E (e.symm : F →L[𝕜] E)).continuous.continuousAt.comp hA.continuousAt
  have hg0 : (e.symm : F →L[𝕜] E).comp (A p₀) = ((1 : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) := by
    ext x; simp [← he]
  have hnhds : {x : E →L[𝕜] E | IsUnit x} ∈ 𝓝 ((e.symm : F →L[𝕜] E).comp (A p₀)) :=
    hg0.symm ▸ Units.nhds (1 : (E →L[𝕜] E)ˣ)
  exact hgcont.eventually hnhds

/-- Fréchet derivative of `p ↦ Ring.inverse ((e.symm : F →L[𝕜] E).comp (A p))` at `p₀`. -/
theorem hasFDerivAt_ringInverse_comp (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) :
    HasFDerivAt (fun p ↦ Ring.inverse ((e.symm : F →L[𝕜] E).comp (A p)))
      (-((compL 𝕜 E F E (e.symm : F →L[𝕜] E)).comp DA)) p₀ := by
  let g : P → (E →L[𝕜] E) := fun p ↦ (e.symm : F →L[𝕜] E).comp (A p)
  have hg := (compL 𝕜 E F E (e.symm : F →L[𝕜] E)).hasFDerivAt.comp p₀ hA
  have hg0 : g p₀ = ((1 : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) := by ext x; simp [g, ← he]
  have hinv : HasFDerivAt Ring.inverse
      (-mulLeftRight 𝕜 (E →L[𝕜] E)
        ((1 : (E →L[𝕜] E)ˣ)⁻¹ : (E →L[𝕜] E)ˣ)
        ((1 : (E →L[𝕜] E)ˣ)⁻¹ : (E →L[𝕜] E)ˣ)) (g p₀) :=
    hg0 ▸ hasFDerivAt_ringInverse (𝕜 := 𝕜) (1 : (E →L[𝕜] E)ˣ)
  exact HasFDerivAt.congr_fderiv (hinv.comp p₀ hg) (by ext h x; simp)

/-- Pointwise derivative of `p ↦ Ring.inverse ((e.symm : F →L[𝕜] E).comp (A p)) (e.symm ℓ)`. -/
theorem hasFDerivAt_ringInverse_comp_apply (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) (ℓ : F) :
    HasFDerivAt (fun p ↦ Ring.inverse ((e.symm : F →L[𝕜] E).comp (A p)) (e.symm ℓ))
      (-((e.symm : F →L[𝕜] E).comp (DA.flip (e.symm ℓ)))) p₀ :=
  HasFDerivAt.congr_fderiv
    ((apply 𝕜 E (e.symm ℓ)).hasFDerivAt.comp p₀ (hasFDerivAt_ringInverse_comp hA he))
    (by ext h; simp)

/-- Fréchet derivative of operator inversion `p ↦ (A p).inverse` at `p₀`. -/
theorem hasFDerivAt_clm_inverse (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) :
    HasFDerivAt (fun p ↦ (A p).inverse)
      (-(((compL 𝕜 F E E).flip (e.symm : F →L[𝕜] E)).comp
        ((compL 𝕜 E F E (e.symm : F →L[𝕜] E)).comp DA))) p₀ := by
  rw [show (fun p ↦ (A p).inverse) =
      fun p ↦ (Ring.inverse ((e.symm : F →L[𝕜] E).comp (A p))).comp (e.symm : F →L[𝕜] E) from
    funext fun p ↦ ContinuousLinearMap.inverse_eq_ringInverse e (A p)]
  exact HasFDerivAt.congr_fderiv
    (((compL 𝕜 F E E).flip (e.symm : F →L[𝕜] E)).hasFDerivAt.comp p₀
      (hasFDerivAt_ringInverse_comp hA he)) (by ext h x; simp)

/-- Pointwise Fréchet derivative of `p ↦ (A p).inverse ℓ` at `p₀`. -/
theorem hasFDerivAt_clm_inverse_apply (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) (ℓ : F) :
    HasFDerivAt (fun p ↦ (A p).inverse ℓ)
      (-((e.symm : F →L[𝕜] E).comp (DA.flip (e.symm ℓ)))) p₀ := by
  rw [show (fun p ↦ (A p).inverse ℓ) =
      fun p ↦ Ring.inverse ((e.symm : F →L[𝕜] E).comp (A p)) (e.symm ℓ) from
    funext fun p ↦ congrArg (fun T : F →L[𝕜] E ↦ T ℓ)
      (ContinuousLinearMap.inverse_eq_ringInverse e (A p))]
  exact hasFDerivAt_ringInverse_comp_apply hA he ℓ

/-- Any local solution `u` satisfying `A p (u p) = ℓ` near `p₀` has Fréchet derivative
`h ↦ -e.symm ((DA h) (e.symm ℓ))` at `p₀`. -/
theorem hasFDerivAt_sol_of_eventuallyEq (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) (ℓ : F) {u : P → E}
    (hu : ∀ᶠ p in 𝓝 p₀, A p (u p) = ℓ) :
    HasFDerivAt u (-((e.symm : F →L[𝕜] E).comp (DA.flip (e.symm ℓ)))) p₀ := by
  refine (hasFDerivAt_clm_inverse_apply hA he ℓ).congr_of_eventuallyEq ?_
  filter_upwards [eventually_isInvertible_of_hasFDerivAt hA he, hu] with p hp hpu
  exact (hp.inverse_apply_eq.mpr hpu.symm).symm

/-- Varying-RHS version: if `A p (u p) = ℓ p` near `p₀` and `HasFDerivAt ℓ Dℓ p₀`, then
`Du h = e.symm (Dℓ h) - e.symm ((DA h) (e.symm (ℓ p₀)))`. -/
theorem hasFDerivAt_sol_of_eventuallyEq_rhs (hA : HasFDerivAt A DA p₀)
    (he : (e : E →L[𝕜] F) = A p₀) {ℓ : P → F} {Dℓ : P →L[𝕜] F}
    (hℓ : HasFDerivAt ℓ Dℓ p₀) {u : P → E} (hu : ∀ᶠ p in 𝓝 p₀, A p (u p) = ℓ p) :
    HasFDerivAt u
      ((e.symm : F →L[𝕜] E).comp Dℓ -
        (e.symm : F →L[𝕜] E).comp (DA.flip (e.symm (ℓ p₀)))) p₀ := by
  have hev : u =ᶠ[𝓝 p₀] fun p ↦ (A p).inverse (ℓ p) := by
    filter_upwards [eventually_isInvertible_of_hasFDerivAt hA he, hu] with p hp hpu
    exact (hp.inverse_apply_eq.mpr hpu.symm).symm
  exact HasFDerivAt.congr_fderiv
    ((hasFDerivAt_clm_inverse hA he).clm_apply hℓ |>.congr_of_eventuallyEq hev)
    (by ext h; simp [← he, sub_eq_add_neg])

end BanachInverseSensitivity

section ComplexBilinearSensitivityBasic

variable {P V : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {B : P → (V →L[ℂ] V →L[ℂ] ℂ)} {p₀ : P}

/-- Persistence of twisted sesquilinear coercivity under continuous parameter perturbations. -/
theorem eventually_isSesqCoercive_bilinTwistSesq_of_continuousAt
    (hBcont : ContinuousAt B p₀) {J : V →L⋆[ℂ] V}
    (hB₀ : ((B p₀).bilinTwistSesq J).IsSesqCoercive) :
    ∀ᶠ p in 𝓝 p₀, ((B p).bilinTwistSesq J).IsSesqCoercive := by
  obtain ⟨c, hc, hcoer⟩ := hB₀
  let M : ℝ := c / (2 * (‖J‖ + 1))
  have hM : 0 < M := by positivity
  have ht : Tendsto (fun p ↦ ‖B p - B p₀‖) (𝓝 p₀) (𝓝 0) := by
    simpa using (hBcont.sub (continuousAt_const (y := B p₀))).norm.tendsto
  filter_upwards [ht.eventually (Iio_mem_nhds hM)] with p hp
  refine ⟨c / 2, half_pos hc, fun v ↦ ?_⟩
  have hdiff : ‖(B p - B p₀) (J v) v‖ ≤ ‖B p - B p₀‖ * ‖J‖ * ‖v‖ ^ 2 := by
    calc ‖(B p - B p₀) (J v) v‖ ≤ ‖B p - B p₀‖ * ‖J v‖ * ‖v‖ := (B p - B p₀).le_opNorm₂ (J v) v
      _ ≤ ‖B p - B p₀‖ * (‖J‖ * ‖v‖) * ‖v‖ := by gcongr; exact J.le_opNorm v
      _ = ‖B p - B p₀‖ * ‖J‖ * ‖v‖ ^ 2 := by ring
  have hre : ‖B p - B p₀‖ * ‖J‖ ≤ c / 2 :=
    (mul_le_mul_of_nonneg_right hp.le (norm_nonneg J)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hM.le).trans_eq
        (by dsimp [M]; field_simp))
  have hneg : -‖(B p - B p₀) (J v) v‖ ≤ RCLike.re ((B p - B p₀) (J v) v) :=
    neg_le.mp (by rw [← map_neg, ← norm_neg]; exact RCLike.re_le_norm _)
  have hre_diff : -((c / 2) * ‖v‖ ^ 2) ≤ RCLike.re ((B p - B p₀) (J v) v) :=
    (neg_le_neg (hdiff.trans (mul_le_mul_of_nonneg_right hre (sq_nonneg ‖v‖)))).trans hneg
  have hsplit : RCLike.re (B p (J v) v) =
      RCLike.re (B p₀ (J v) v) + RCLike.re ((B p - B p₀) (J v) v) := by
    rw [show B p (J v) v = B p₀ (J v) v + (B p - B p₀) (J v) v by simp, map_add]
  have h0 := hcoer v; rw [bilinTwistSesq_apply] at h0 ⊢; linarith

variable [NormedSpace ℂ P] {DB : P →L[ℂ] (V →L[ℂ] V →L[ℂ] ℂ)}

/-- Direct variational derivative identity when `HasFDerivAt u Du p₀` is already given. -/
theorem apply_hasFDerivAt_bilinSol (hB : HasFDerivAt B DB p₀)
    {Du : P →L[ℂ] V} {u : P → V} (hu : HasFDerivAt u Du p₀)
    {ℓ : StrongDual ℂ V} (hsol : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v)
    (h : P) (v : V) : B p₀ (Du h) v = -(DB h) (u p₀) v := by
  have hscalar : HasFDerivAt (fun p ↦ B p (u p) v)
      ((apply ℂ ℂ v).comp ((B p₀).comp Du + DB.flip (u p₀))) p₀ :=
    (apply ℂ ℂ v).hasFDerivAt.comp p₀ (hB.clm_apply hu)
  have hzero := (hscalar.congr_of_eventuallyEq (hsol.mono fun p hp ↦ (hp v).symm)).unique
    (hasFDerivAt_const _ _)
  have h0 := DFunLike.congr_fun hzero h
  simp only [comp_apply, add_apply, apply_apply, flip_apply, zero_apply] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- **First-order reciprocity / sampling formula** (with explicit `HasFDerivAt`). -/
theorem reciprocity_of_hasFDerivAt_bilinSol (hB : HasFDerivAt B DB p₀)
    {Du : P →L[ℂ] V} {u : P → V} (hu : HasFDerivAt u Du p₀)
    {ℓ : StrongDual ℂ V} (hsol : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v)
    (hsymm : ∀ w v : V, B p₀ w v = B p₀ v w) {ℓtilde : StrongDual ℂ V} {utilde : V}
    (hutilde : ∀ v : V, B p₀ utilde v = ℓtilde v) (h : P) :
    ℓtilde (Du h) = -(DB h) (u p₀) utilde := by
  calc ℓtilde (Du h) = B p₀ utilde (Du h) := (hutilde _).symm
    _ = B p₀ (Du h) utilde := hsymm _ _
    _ = -(DB h) (u p₀) utilde := apply_hasFDerivAt_bilinSol hB hu hsol h utilde

/-- Fréchet derivative of a bilinear pairing `p ↦ K (u₁ p) (u₂ p)`. -/
theorem hasFDerivAt_bilin_pairing (K : V →L[ℂ] V →L[ℂ] ℂ)
    {u₁ u₂ : P → V} {Du₁ Du₂ : P →L[ℂ] V}
    (hu₁ : HasFDerivAt u₁ Du₁ p₀) (hu₂ : HasFDerivAt u₂ Du₂ p₀) :
    HasFDerivAt (fun p ↦ K (u₁ p) (u₂ p))
      (K.precompR P (u₁ p₀) Du₂ + K.precompL P Du₁ (u₂ p₀)) p₀ :=
  K.hasFDerivAt_of_bilinear hu₁ hu₂

end ComplexBilinearSensitivityBasic

section ComplexBilinearSensitivity

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {B : P → (V →L[ℂ] V →L[ℂ] ℂ)} {DB : P →L[ℂ] (V →L[ℂ] V →L[ℂ] ℂ)} {p₀ : P}

/-- **Fréchet sensitivity of complex bilinear solutions**: if `B p (u p) v = ℓ v` near `p₀` and
`(e : V →L[ℂ] StrongDual ℂ V) = B p₀`, then `HasFDerivAt u (-e.symm ∘L DB.flip (u p₀)) p₀`. -/
theorem hasFDerivAt_bilinSol (hB : HasFDerivAt B DB p₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₀)
    (ℓ : StrongDual ℂ V) {u : P → V} (hu : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v) :
    HasFDerivAt u (-((e.symm : StrongDual ℂ V →L[ℂ] V).comp (DB.flip (u p₀)))) p₀ := by
  have he0 : e (u p₀) = ℓ := by
    ext v; rw [← ContinuousLinearEquiv.coe_coe, he]; exact hu.self_of_nhds v
  have hsymm : e.symm ℓ = u p₀ := e.symm_apply_eq.mpr he0.symm
  rw [← hsymm]
  exact hasFDerivAt_sol_of_eventuallyEq hB he ℓ <| hu.mono fun p hp ↦ ContinuousLinearMap.ext hp

/-- Variational PDE identity satisfied by the Fréchet derivative of a bilinear solution:
`B p₀ (fderiv ℂ u p₀ h) v = -(DB h) (u p₀) v`. -/
theorem apply_fderiv_bilinSol (hB : HasFDerivAt B DB p₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₀)
    (ℓ : StrongDual ℂ V) {u : P → V} (hu : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v)
    (h : P) (v : V) :
    B p₀ (fderiv ℂ u p₀ h) v = -(DB h) (u p₀) v := by
  rw [(hasFDerivAt_bilinSol hB he ℓ hu).fderiv]
  change B p₀ (-e.symm ((DB h) (u p₀))) v = -(DB h) (u p₀) v
  rw [map_neg, neg_apply, ← he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]

/-- **Twisted-coercive specialization of `hasFDerivAt_bilinSol`**: when `(B p₀).bilinTwistSesq J`
is coercive, `Du(p₀; h) = -bilinSolOp hJ hB₀ ((DB h) (u p₀))`. -/
theorem hasFDerivAt_bilinSol_of_twistedCoercive (hB : HasFDerivAt B DB p₀)
    {J : V →L⋆[ℂ] V} (hJ : J.IsConjInvolution)
    (hB₀ : ((B p₀).bilinTwistSesq J).IsSesqCoercive)
    (ℓ : StrongDual ℂ V) {u : P → V} (hu : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v) :
    HasFDerivAt u (-(bilinSolOp hJ hB₀).comp (DB.flip (u p₀))) p₀ :=
  hasFDerivAt_bilinSol hB (toContinuousLinearMap_bilinEquivOfTwistedCoercive hJ hB₀) ℓ hu

/-- **First-order reciprocity / sampling formula**: when `B p₀` is symmetric, invertible, and
`ũ` solves `∀ v, B p₀ ũ v = ℓ̃ v`, we have `ℓ̃ (fderiv ℂ u p₀ h) = -(DB h) (u p₀) ũ`. -/
theorem reciprocity_fderiv_bilinSol (hB : HasFDerivAt B DB p₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₀)
    {ℓ : StrongDual ℂ V} {u : P → V} (hu : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v)
    (hsymm : ∀ w v : V, B p₀ w v = B p₀ v w)
    {ℓtilde : StrongDual ℂ V} {utilde : V}
    (hutilde : ∀ v : V, B p₀ utilde v = ℓtilde v) (h : P) :
    ℓtilde (fderiv ℂ u p₀ h) = -(DB h) (u p₀) utilde := by
  have hfd := hasFDerivAt_bilinSol hB he ℓ hu
  rw [hfd.fderiv]
  exact reciprocity_of_hasFDerivAt_bilinSol hB hfd hu hsymm hutilde h

/-- Fréchet derivative of the scalar pairing `p ↦ ℓ̃ (u p)` in reciprocity form:
`h ↦ -(DB h) (u p₀) ũ`. -/
theorem hasFDerivAt_pairing_bilinSol (hB : HasFDerivAt B DB p₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₀)
    {ℓ : StrongDual ℂ V} {u : P → V} (hu : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v)
    (hsymm : ∀ w v : V, B p₀ w v = B p₀ v w)
    {ℓtilde : StrongDual ℂ V} {utilde : V}
    (hutilde : ∀ v : V, B p₀ utilde v = ℓtilde v) :
    HasFDerivAt (fun p ↦ ℓtilde (u p))
      (-((apply ℂ ℂ utilde).comp (DB.flip (u p₀)))) p₀ := by
  have hfd := hasFDerivAt_bilinSol hB he ℓ hu
  exact HasFDerivAt.congr_fderiv (ℓtilde.hasFDerivAt.comp p₀ hfd) <| by
    ext h
    simpa using reciprocity_of_hasFDerivAt_bilinSol hB hfd hu hsymm hutilde h

/-- Derivative of a diagonal symmetric pairing `p ↦ K (u p) (u p)` along a symmetric invertible
bilinear family: `fderiv ℂ (fun p ↦ K (u p) (u p)) p₀ h = -2 * (DB h) (u p₀) w`. -/
theorem fderiv_symm_bilin_pairing_self (hB : HasFDerivAt B DB p₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₀)
    (hsymmB : ∀ w v : V, B p₀ w v = B p₀ v w)
    {K : V →L[ℂ] V →L[ℂ] ℂ} (hsymmK : ∀ w v : V, K w v = K v w)
    {ℓ : StrongDual ℂ V} {u : P → V} (hu : ∀ᶠ p in 𝓝 p₀, ∀ v : V, B p (u p) v = ℓ v)
    {w : V} (hw : ∀ v : V, B p₀ w v = K (u p₀) v) (h : P) :
    fderiv ℂ (fun p ↦ K (u p) (u p)) p₀ h = -(2 : ℂ) * (DB h) (u p₀) w := by
  have hfd := hasFDerivAt_bilinSol hB he ℓ hu
  rw [(hasFDerivAt_bilin_pairing K hfd hfd).fderiv]
  have h1 : K (u p₀) (fderiv ℂ u p₀ h) = -(DB h) (u p₀) w := by
    rw [hfd.fderiv]; exact reciprocity_of_hasFDerivAt_bilinSol hB hfd hu hsymmB hw h
  have h2 : K (fderiv ℂ u p₀ h) (u p₀) = -(DB h) (u p₀) w := (hsymmK _ _).trans h1
  simp only [add_apply, precompR_apply, precompL_apply, compL_apply, comp_apply, ← hfd.fderiv]
  rw [h1, h2]
  ring

end ComplexBilinearSensitivity

section MixedSecondOrderReciprocity

variable {P₁ P₂ V : Type*}
  [NormedAddCommGroup P₁] [NormedSpace ℂ P₁]
  [NormedAddCommGroup P₂] [NormedSpace ℂ P₂]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Mixed second-order reciprocity**: when the first-order perturbation `D₁B p₂ h₁ = K` is
independent of `p₂` near `p₂₀`, differentiating `p₂ ↦ fderiv ℂ (fun p₁ ↦ ℓ₂ (u₁ p₁ p₂)) p₁₀ h₁`
wrt `p₂` at `p₂₀` gives `-(K (D₂u₁ h₂) (u₂ p₁₀ p₂₀) + K (u₁ p₁₀ p₂₀) (D₂u₂ h₂))`. -/
theorem mixed_fderiv_bilinSol_reciprocity
    {B : P₁ → P₂ → (V →L[ℂ] V →L[ℂ] ℂ)} {p₁₀ : P₁} {p₂₀ : P₂}
    {D₁B : P₂ → P₁ →L[ℂ] (V →L[ℂ] V →L[ℂ] ℂ)} {D₂B : P₂ →L[ℂ] (V →L[ℂ] V →L[ℂ] ℂ)}
    (hB₁ : ∀ᶠ p₂ in 𝓝 p₂₀, HasFDerivAt (fun p₁ ↦ B p₁ p₂) (D₁B p₂) p₁₀)
    {h₁ : P₁} {K : V →L[ℂ] V →L[ℂ] ℂ} (hK : ∀ᶠ p₂ in 𝓝 p₂₀, D₁B p₂ h₁ = K)
    (hB₂ : HasFDerivAt (fun p₂ ↦ B p₁₀ p₂) D₂B p₂₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₁₀ p₂₀)
    (hsymm : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ w v : V, B p₁₀ p₂ w v = B p₁₀ p₂ v w)
    {ℓ₁ ℓ₂ : StrongDual ℂ V} {u₁ u₂ : P₁ → P₂ → V}
    (hu₁ : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ᶠ p₁ in 𝓝 p₁₀, ∀ v : V, B p₁ p₂ (u₁ p₁ p₂) v = ℓ₁ v)
    (hu₂ : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ v : V, B p₁₀ p₂ (u₂ p₁₀ p₂) v = ℓ₂ v) :
    HasFDerivAt (fun p₂ ↦ fderiv ℂ (fun p₁ ↦ ℓ₂ (u₁ p₁ p₂)) p₁₀ h₁)
      (-(K.precompR P₂ (u₁ p₁₀ p₂₀)
          (-((e.symm : StrongDual ℂ V →L[ℂ] V).comp (D₂B.flip (u₂ p₁₀ p₂₀)))) +
        K.precompL P₂
          (-((e.symm : StrongDual ℂ V →L[ℂ] V).comp (D₂B.flip (u₁ p₁₀ p₂₀))))
          (u₂ p₁₀ p₂₀))) p₂₀ := by
  have hu₁_p₂ : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ v : V, B p₁₀ p₂ (u₁ p₁₀ p₂) v = ℓ₁ v :=
    hu₁.mono fun _ hp ↦ hp.self_of_nhds
  have hpair := hasFDerivAt_bilin_pairing K
    (hasFDerivAt_bilinSol hB₂ he ℓ₁ hu₁_p₂) (hasFDerivAt_bilinSol hB₂ he ℓ₂ hu₂)
  have heq : (fun p₂ ↦ fderiv ℂ (fun p₁ ↦ ℓ₂ (u₁ p₁ p₂)) p₁₀ h₁) =ᶠ[𝓝 p₂₀]
      fun p₂ ↦ -(K (u₁ p₁₀ p₂) (u₂ p₁₀ p₂)) := by
    filter_upwards [hB₁, hK, eventually_isInvertible_of_hasFDerivAt hB₂ he, hsymm, hu₁, hu₂]
      with p₂ hB₁p hKp hinvp hsymmp hu₁p hu₂p
    obtain ⟨ep, hep⟩ := hinvp
    have hfdp := hasFDerivAt_pairing_bilinSol hB₁p hep hu₁p hsymmp hu₂p
    simpa [hKp] using DFunLike.congr_fun hfdp.fderiv h₁
  exact hpair.neg.congr_of_eventuallyEq heq

/-- Adjoint-state evaluation of `mixed_fderiv_bilinSol_reciprocity`: when `w₁, w₂` solve
`B p₁₀ p₂₀ w₁ v = K (u₁ p₁₀ p₂₀) v` and `B p₁₀ p₂₀ w₂ v = K v (u₂ p₁₀ p₂₀)`, the mixed second
derivative equals `(D₂B h₂) (u₁ p₁₀ p₂₀) w₂ + (D₂B h₂) (u₂ p₁₀ p₂₀) w₁`. -/
theorem mixed_fderiv_bilinSol_reciprocity_adjoint
    {B : P₁ → P₂ → (V →L[ℂ] V →L[ℂ] ℂ)} {p₁₀ : P₁} {p₂₀ : P₂}
    {D₁B : P₂ → P₁ →L[ℂ] (V →L[ℂ] V →L[ℂ] ℂ)} {D₂B : P₂ →L[ℂ] (V →L[ℂ] V →L[ℂ] ℂ)}
    (hB₁ : ∀ᶠ p₂ in 𝓝 p₂₀, HasFDerivAt (fun p₁ ↦ B p₁ p₂) (D₁B p₂) p₁₀)
    {h₁ : P₁} {K : V →L[ℂ] V →L[ℂ] ℂ} (hK : ∀ᶠ p₂ in 𝓝 p₂₀, D₁B p₂ h₁ = K)
    (hB₂ : HasFDerivAt (fun p₂ ↦ B p₁₀ p₂) D₂B p₂₀)
    {e : V ≃L[ℂ] StrongDual ℂ V} (he : (e : V →L[ℂ] StrongDual ℂ V) = B p₁₀ p₂₀)
    (hsymm : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ w v : V, B p₁₀ p₂ w v = B p₁₀ p₂ v w)
    {ℓ₁ ℓ₂ : StrongDual ℂ V} {u₁ u₂ : P₁ → P₂ → V}
    (hu₁ : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ᶠ p₁ in 𝓝 p₁₀, ∀ v : V, B p₁ p₂ (u₁ p₁ p₂) v = ℓ₁ v)
    (hu₂ : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ v : V, B p₁₀ p₂ (u₂ p₁₀ p₂) v = ℓ₂ v)
    {w₁ w₂ : V} (hw₁ : ∀ v : V, B p₁₀ p₂₀ w₁ v = K (u₁ p₁₀ p₂₀) v)
    (hw₂ : ∀ v : V, B p₁₀ p₂₀ w₂ v = K v (u₂ p₁₀ p₂₀)) (h₂ : P₂) :
    fderiv ℂ (fun p₂ ↦ fderiv ℂ (fun p₁ ↦ ℓ₂ (u₁ p₁ p₂)) p₁₀ h₁) p₂₀ h₂ =
      (D₂B h₂) (u₁ p₁₀ p₂₀) w₂ + (D₂B h₂) (u₂ p₁₀ p₂₀) w₁ := by
  rw [(mixed_fderiv_bilinSol_reciprocity hB₁ hK hB₂ he hsymm hu₁ hu₂).fderiv]
  have hu₁_p₂ : ∀ᶠ p₂ in 𝓝 p₂₀, ∀ v : V, B p₁₀ p₂ (u₁ p₁₀ p₂) v = ℓ₁ v :=
    hu₁.mono fun _ hp ↦ hp.self_of_nhds
  have hr₁ := reciprocity_of_hasFDerivAt_bilinSol hB₂ (hasFDerivAt_bilinSol hB₂ he ℓ₂ hu₂)
    hu₂ hsymm.self_of_nhds hw₁ h₂
  have hr₂ := reciprocity_of_hasFDerivAt_bilinSol hB₂ (hasFDerivAt_bilinSol hB₂ he ℓ₁ hu₁_p₂)
    hu₁_p₂ hsymm.self_of_nhds (ℓtilde := K.flip (u₂ p₁₀ p₂₀)) hw₂ h₂
  simp only [neg_apply, add_apply, precompR_apply, precompL_apply, compL_apply, comp_apply,
    ContinuousLinearEquiv.coe_coe, flip_apply] at hr₁ hr₂ ⊢
  rw [hr₁, hr₂]; ring

private lemma fderiv_prod_fst {F : P₁ × P₂ → ℂ} {p₁ : P₁} {p₂ : P₂}
    (hF : DifferentiableAt ℂ F (p₁, p₂)) (h₁ : P₁) :
    fderiv ℂ (fun x ↦ F (x, p₂)) p₁ h₁ = fderiv ℂ F (p₁, p₂) (h₁, 0) := by
  have hmap : HasFDerivAt (fun x : P₁ ↦ (x, p₂)) (inl ℂ P₁ P₂) p₁ :=
    (hasFDerivAt_id p₁).prodMk (hasFDerivAt_const p₂ p₁)
  exact DFunLike.congr_fun
    (HasFDerivAt.comp (g := F) (f := fun x : P₁ ↦ (x, p₂)) p₁ hF.hasFDerivAt hmap).fderiv h₁

private lemma fderiv_prod_snd {F : P₁ × P₂ → ℂ} {p₁ : P₁} {p₂ : P₂}
    (hF : DifferentiableAt ℂ F (p₁, p₂)) (h₂ : P₂) :
    fderiv ℂ (fun y ↦ F (p₁, y)) p₂ h₂ = fderiv ℂ F (p₁, p₂) (0, h₂) := by
  have hmap : HasFDerivAt (fun y : P₂ ↦ (p₁, y)) (inr ℂ P₁ P₂) p₂ :=
    (hasFDerivAt_const p₁ p₂).prodMk (hasFDerivAt_id p₂)
  exact DFunLike.congr_fun
    (HasFDerivAt.comp (g := F) (f := fun y : P₂ ↦ (p₁, y)) p₂ hF.hasFDerivAt hmap).fderiv h₂

/-- **Mixed second-order derivative symmetry for `C^2` bilinear solution pairings**: if `B` is
`C^2` at `(p₁₀, p₂₀)` and `(B (p₁₀, p₂₀) : V →L[ℂ] StrongDual ℂ V)` is invertible, then the
mixed partial derivatives of `p ↦ ℓ₂ ((B p : V →L[ℂ] StrongDual ℂ V).inverse ℓ₁)` commute. -/
theorem mixed_fderiv_bilinSol_comm
    {B : P₁ × P₂ → (V →L[ℂ] V →L[ℂ] ℂ)} {p₁₀ : P₁} {p₂₀ : P₂}
    (hB : ContDiffAt ℂ 2 B (p₁₀, p₂₀))
    (hinv : (B (p₁₀, p₂₀) : V →L[ℂ] StrongDual ℂ V).IsInvertible)
    (ℓ₁ ℓ₂ : StrongDual ℂ V) (h₁ : P₁) (h₂ : P₂) :
    fderiv ℂ (fun p₂ ↦
      fderiv ℂ (fun p₁ ↦ ℓ₂ ((B (p₁, p₂) : V →L[ℂ] StrongDual ℂ V).inverse ℓ₁)) p₁₀ h₁) p₂₀ h₂ =
    fderiv ℂ (fun p₁ ↦
      fderiv ℂ (fun p₂ ↦ ℓ₂ ((B (p₁, p₂) : V →L[ℂ] StrongDual ℂ V).inverse ℓ₁)) p₂₀ h₂) p₁₀ h₁ := by
  let F : P₁ × P₂ → ℂ := fun p ↦ ℓ₂ ((B p : V →L[ℂ] StrongDual ℂ V).inverse ℓ₁)
  have hF : ContDiffAt ℂ 2 F (p₁₀, p₂₀) := ℓ₂.contDiff.contDiffAt.comp (p₁₀, p₂₀) <|
    (hinv.contDiffAt_map_inverse.comp (p₁₀, p₂₀) hB).clm_apply contDiffAt_const
  have hF_ev : ∀ᶠ p in 𝓝 (p₁₀, p₂₀), DifferentiableAt ℂ F p := by
    obtain ⟨U, hU, hUcd⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨O, hOU, hOopen, hpO⟩
    filter_upwards [hOopen.mem_nhds hpO] with p hp
    exact ((hUcd.mono hOU p hp).contDiffAt (hOopen.mem_nhds hp)).differentiableAt (by simp)
  have hDf : DifferentiableAt ℂ (fderiv ℂ F) (p₁₀, p₂₀) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hF_diff₁ : (fun p₂ ↦ fderiv ℂ (fun p₁ ↦ F (p₁, p₂)) p₁₀ h₁) =ᶠ[𝓝 p₂₀]
      fun p₂ ↦ fderiv ℂ F (p₁₀, p₂) (h₁, 0) :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hF_ev).mono fun p₂ hp₂ ↦
      fderiv_prod_fst hp₂ h₁
  have hF_diff₂ : (fun p₁ ↦ fderiv ℂ (fun p₂ ↦ F (p₁, p₂)) p₂₀ h₂) =ᶠ[𝓝 p₁₀]
      fun p₁ ↦ fderiv ℂ F (p₁, p₂₀) (0, h₂) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hF_ev).mono fun p₁ hp₁ ↦
      fderiv_prod_snd hp₁ h₂
  have hmap₂ : HasFDerivAt (fun p₂ : P₂ ↦ (p₁₀, p₂)) (inr ℂ P₁ P₂) p₂₀ :=
    (hasFDerivAt_const p₁₀ p₂₀).prodMk (hasFDerivAt_id p₂₀)
  have hmap₁ : HasFDerivAt (fun p₁ : P₁ ↦ (p₁, p₂₀)) (inl ℂ P₁ P₂) p₁₀ :=
    (hasFDerivAt_id p₁₀).prodMk (hasFDerivAt_const p₂₀ p₁₀)
  have h1 := HasFDerivAt.comp (g := fun q : P₁ × P₂ ↦ fderiv ℂ F q (h₁, 0))
    (f := fun p₂ : P₂ ↦ (p₁₀, p₂)) p₂₀
    (by simpa using hDf.hasFDerivAt.clm_apply (hasFDerivAt_const (h₁, 0) (p₁₀, p₂₀))) hmap₂
  have h2 := HasFDerivAt.comp (g := fun q : P₁ × P₂ ↦ fderiv ℂ F q (0, h₂))
    (f := fun p₁ : P₁ ↦ (p₁, p₂₀)) p₁₀
    (by simpa using hDf.hasFDerivAt.clm_apply (hasFDerivAt_const (0, h₂) (p₁₀, p₂₀))) hmap₁
  have h1' : fderiv ℂ (fun p₂ ↦ fderiv ℂ F (p₁₀, p₂) (h₁, 0)) p₂₀ h₂ =
      fderiv ℂ (fderiv ℂ F) (p₁₀, p₂₀) (0, h₂) (h₁, 0) := by
    rw [show (fun p₂ ↦ fderiv ℂ F (p₁₀, p₂) (h₁, 0)) =
        (fun q : P₁ × P₂ ↦ fderiv ℂ F q (h₁, 0)) ∘ fun p₂ : P₂ ↦ (p₁₀, p₂) from rfl, h1.fderiv]
    simp
  have h2' : fderiv ℂ (fun p₁ ↦ fderiv ℂ F (p₁, p₂₀) (0, h₂)) p₁₀ h₁ =
      fderiv ℂ (fderiv ℂ F) (p₁₀, p₂₀) (h₁, 0) (0, h₂) := by
    rw [show (fun p₁ ↦ fderiv ℂ F (p₁, p₂₀) (0, h₂)) =
        (fun q : P₁ × P₂ ↦ fderiv ℂ F q (0, h₂)) ∘ fun p₁ : P₁ ↦ (p₁, p₂₀) from rfl, h2.fderiv]
    simp
  rw [hF_diff₁.fderiv_eq, h1', hF_diff₂.fderiv_eq, h2']
  exact (hF.isSymmSndFDerivAt (by simp)).eq (0, h₂) (h₁, 0)

end MixedSecondOrderReciprocity
end ContinuousLinearMap

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

namespace InnerProductSpace

section Witnesses
open ContinuousLinearMap

/-- **Positive 1D complex non-Hermitian symmetric bilinear witness on `ℂ`**:
`B u v = (1 + I) * u * v` is symmetric, while `B.bilinTwistSesq J` is coercive and
non-Hermitian. -/
theorem exists_complex_bilin_twistedCoercive_witness :
    ∃ (B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (J : ℂ →L⋆[ℂ] ℂ),
      J.IsConjInvolution ∧
      (∀ w v : ℂ, B w v = B v w) ∧ (B.bilinTwistSesq J).IsSesqCoercive ∧
      B.bilinTwistSesq J ≠ (B.bilinTwistSesq J).sesqAdjoint := by
  let J : ℂ →L⋆[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  let B : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := (1 + Complex.I) • ContinuousLinearMap.mul ℂ ℂ
  refine ⟨B, J, fun z ↦ star_star z, ?_, ⟨1, one_pos, fun z ↦ ?_⟩, ?_⟩
  · intro w v; simp only [B, smul_apply, mul_apply', smul_eq_mul]; ring
  · have h1 : (B.bilinTwistSesq J) z z = (1 + Complex.I) * (starRingEnd ℂ z * z) := by
      simp [B, J]
    have hre : RCLike.re ((B.bilinTwistSesq J) z z) = ‖z‖ ^ 2 := by
      rw [h1, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj', ← Complex.ofReal_pow,
        RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
    rw [hre, one_mul]
  · intro heq
    have hL : (B.bilinTwistSesq J) 1 1 = 1 + Complex.I := by simp [B, J]
    have hR : (B.bilinTwistSesq J).sesqAdjoint 1 1 = 1 - Complex.I := by
      rw [sesqAdjoint_apply, hL, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun heq 1) 1
    rw [hL, hR] at h1; have him := congrArg Complex.im h1; simp at him; linarith

/-- **Positive 2D complexification bilinear sensitivity witness** on
`WithLp 2 (TauCeti.Complexification (EuclideanSpace ℝ (Fin 2)))`: symmetric, non-Hermitian,
twisted-coercive at `(0, 0)`, with `p₁`-perturbation independent of `p₂`. -/
theorem exists_complexification_bilin_sensitivity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let V := WithLp 2 (TauCeti.Complexification E)
    let J : V →L⋆[ℂ] V := WithLp.complexificationConj
    ∃ (B : ℂ → ℂ → (V →L[ℂ] V →L[ℂ] ℂ)) (K : V →L[ℂ] V →L[ℂ] ℂ) (ℓ : StrongDual ℂ V),
      (∀ p₁ p₂ w v, B p₁ p₂ w v = B p₁ p₂ v w) ∧ ((B 0 0).bilinTwistSesq J).IsSesqCoercive ∧
      (B 0 0).bilinTwistSesq J ≠ ((B 0 0).bilinTwistSesq J).sesqAdjoint ∧
      (∀ p₂ : ℂ, HasFDerivAt (fun p₁ ↦ B p₁ p₂) (ContinuousLinearMap.toSpanSingleton ℂ K) 0) ∧
      ℓ ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let V := WithLp 2 (TauCeti.Complexification E)
  let J : V →L⋆[ℂ] V := WithLp.complexificationConj
  have hJ : J.IsConjInvolution := WithLp.isConjInvolution_complexificationConj
  let B₀ : V →L[ℂ] V →L[ℂ] ℂ := (innerSL ℂ).comp J
  let e₀ : V := WithLp.toLp 2 (TauCeti.Complexification.ofReal (WithLp.toLp 2 ![1, 0]))
  let e₁ : V := WithLp.toLp 2 (TauCeti.Complexification.ofReal (WithLp.toLp 2 ![0, 1]))
  let K : V →L[ℂ] V →L[ℂ] ℂ := (B₀ e₁).smulRight (B₀ e₁)
  let B : ℂ → ℂ → (V →L[ℂ] V →L[ℂ] ℂ) := fun p₁ p₂ ↦ (1 + Complex.I + p₂) • B₀ + p₁ • K
  have hB₀symm : ∀ w v : V, B₀ w v = B₀ v w := fun w v ↦ by
    change ⟪J w, v⟫_ℂ = ⟪J v, w⟫_ℂ; conv_lhs => rw [← hJ v]
    exact WithLp.inner_complexificationConj w (J v)
  have hJe₀ : J e₀ = e₀ := by
    dsimp [J, e₀]; rw [WithLp.complexificationConj_toLp, TauCeti.Complexification.conj_ofReal]
  have he₀norm : ‖e₀‖ = 1 := by
    rw [WithLp.complexification_norm_toLp_ofReal, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  refine ⟨B, K, B₀ e₀, ?_, ⟨1, one_pos, fun v ↦ ?_⟩, ?_, ?_, ?_⟩
  · intro p₁ p₂ w v
    simp only [B, add_apply, smul_apply, smul_eq_mul, hB₀symm w v, K, smulRight_apply]; ring
  · have h1 : B₀ (J v) v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪J (J v), v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ)
      rw [hJ v, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
    have hre : RCLike.re (((1 + Complex.I) • B₀) (J v) v) = ‖v‖ ^ 2 := by
      change RCLike.re ((1 + Complex.I) * B₀ (J v) v) = ‖v‖ ^ 2
      rw [h1, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
    have hB0 : (B 0 0).bilinTwistSesq J v v = ((1 + Complex.I) • B₀) (J v) v := by
      simp [bilinTwistSesq_apply, B]
    rw [hB0, hre, one_mul]
  · intro heq
    have hL : ((B 0 0).bilinTwistSesq J) e₀ e₀ = 1 + Complex.I := by
      have h0 : ((B 0 0).bilinTwistSesq J) e₀ e₀ = (1 + Complex.I) * ⟪J (J e₀), e₀⟫_ℂ := by
        simp [bilinTwistSesq_apply, B, B₀]
      rw [h0, hJ e₀, inner_self_eq_norm_sq_to_K, he₀norm]; simp
    have hR : ((B 0 0).bilinTwistSesq J).sesqAdjoint e₀ e₀ = 1 - Complex.I := by
      rw [sesqAdjoint_apply, hL, map_add, map_one, Complex.conj_I, sub_eq_add_neg]
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun heq e₀) e₀
    rw [hL, hR] at h1; have him := congrArg Complex.im h1; simp at him; linarith
  · intro p₂
    have hl : HasFDerivAt (fun p₁ : ℂ ↦ p₁ • K) (ContinuousLinearMap.toSpanSingleton ℂ K) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℂ K).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun p₁ ↦ (toSpanSingleton_apply ℂ K p₁).symm)
    exact hl.const_add ((1 + Complex.I + p₂) • B₀)
  · intro hzero
    have hval := DFunLike.congr_fun hzero e₀
    have hB0 : B₀ e₀ e₀ = 1 := by
      change ⟪J e₀, e₀⟫_ℂ = 1; rw [hJe₀, inner_self_eq_norm_sq_to_K, he₀norm]; simp
    rw [zero_apply, hB0] at hval; exact one_ne_zero hval

/-- **Negative witness**: on any nontrivial complex Hilbert space `V`, `B = 0` fails twisted
coercivity for every conjugation `J` and fails surjectivity onto `StrongDual ℂ V`. -/
theorem exists_degenerate_complex_bilin_witness {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Nontrivial V] (J : V →L⋆[ℂ] V) :
    ¬ ((0 : V →L[ℂ] V →L[ℂ] ℂ).bilinTwistSesq J).IsSesqCoercive ∧
      ¬ Function.Bijective (0 : V →L[ℂ] StrongDual ℂ V) ∧
      ∃ ℓ : StrongDual ℂ V, ¬ ∃ u : V, ∀ v : V, (0 : V →L[ℂ] V →L[ℂ] ℂ) u v = ℓ v := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  refine ⟨?_, ?_, innerSL ℂ v₀, ?_⟩
  · rintro ⟨c, hc, hcoer⟩
    have h0 := hcoer v₀; simp only [bilinTwistSesq_zero, zero_apply, map_zero] at h0
    linarith [mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv₀))]
  · intro hbij; exact hv₀ (hbij.1 (by simp))
  · rintro ⟨u, hu⟩; have h := hu v₀; simp only [zero_apply, innerSL_apply_apply] at h
    exact hv₀ (inner_self_eq_zero.mp h.symm)

end Witnesses
end InnerProductSpace
