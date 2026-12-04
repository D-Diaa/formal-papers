module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import PaperLib.AlgebraicGeometry.Blowup.OriginBlowup.Charts

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Polynomial Singularities and Affine Origin Blowup Charts

This module develops two reusable building blocks for singularity resolution in affine space:
1. The Jacobian singularity predicate `MvPolynomial.IsSingularAt` over any commutative semiring,
   its single-row Jacobian characterization over fields, and its equivalence with vanishing or
   non-surjectivity of the analytic Fréchet derivative over nontrivially normed fields.
2. Explicit polynomial coordinate families `AlgebraicGeometry.originBlowupPoly`, algebra
   endomorphisms `AlgebraicGeometry.originBlowupEnd`, point maps
   `AlgebraicGeometry.originBlowupMap`, and their `m`-fold iterated counterparts on
   `𝔸^{d+1}_R`, linked directly to the scheme-theoretic origin blowup charts
   `AlgebraicGeometry.originBlowupChartι`, together with their exact Jacobian determinants
   `u i ^ d` and `u i ^ (m * d)` and the general polynomial Jacobian chain rule via dual numbers.

## Main declarations

* `MvPolynomial.IsSingularAt`, `MvPolynomial.isSingularAt_iff`,
  `MvPolynomial.isSingularAt_of_dvd_sq`, `MvPolynomial.isSingularAt_mul_of_eval_zero`,
  `MvPolynomial.isSingularAt_iff_not_mulVec_surjective`,
  `MvPolynomial.isSingularAt_iff_fderiv_eq_zero`,
  `MvPolynomial.not_isSingularAt_of_eval_zero_iff_surjective_fderiv`,
  `MvPolynomial.isSingularAt_fin3_iff`: algebraic and analytic singularity criteria.
* `AlgebraicGeometry.originBlowupPoly`, `AlgebraicGeometry.originBlowupEnd`,
  `AlgebraicGeometry.originBlowupMap`,
  `AlgebraicGeometry.originBlowupChartι_toAffineSpace_eq_originBlowupEnd`,
  `AlgebraicGeometry.jacobiMatrixAt_originBlowupPoly_apply`,
  `AlgebraicGeometry.det_jacobiMatrixAt_originBlowupPoly`,
  `AlgebraicGeometry.fderiv_originBlowupMap_eq_jacobiMatrixAt`: single-step affine origin blowup
  charts and exact Jacobian determinant `u i ^ d`.
* `AlgebraicGeometry.iteratedOriginBlowupPoly`, `AlgebraicGeometry.iteratedOriginBlowupEnd`,
  `AlgebraicGeometry.iteratedOriginBlowupMap`, `AlgebraicGeometry.iteratedOriginBlowupEnd_add`,
  `AlgebraicGeometry.iteratedOriginBlowupMap_add`,
  `AlgebraicGeometry.det_jacobiMatrixAt_iteratedOriginBlowupPoly`,
  `AlgebraicGeometry.det_jacobiMatrixAt_originBlowupPoly_fin3`,
  `AlgebraicGeometry.det_jacobiMatrixAt_iteratedOriginBlowupPoly_fin3`: iterated blowup charts
  and three-dimensional specializations.
* `AlgebraicGeometry.jacobiMatrixAt_aeval_comp`,
  `AlgebraicGeometry.det_jacobiMatrixAt_aeval_comp`: polynomial Jacobian chain rule.
* `AlgebraicGeometry.exists_nontrivial_blowupChart_witnesses`: non-vacuity witnesses over `ℤ`.
-/

public section

/-! ### Section 1: Polynomial Singularity and Smoothness -/

namespace MvPolynomial

section CommSemiring

variable {R σ : Type*} [CommSemiring R]

/-- A multivariate polynomial `p` over a commutative semiring `R` is singular at `v : σ → R`
if both `p` and all of its formal partial derivatives vanish at `v`. -/
def IsSingularAt (p : MvPolynomial σ R) (v : σ → R) : Prop :=
  eval v p = 0 ∧ ∀ i, eval v (pderiv i p) = 0

/-- Definitional unfolding of `MvPolynomial.IsSingularAt`. -/
theorem isSingularAt_def (p : MvPolynomial σ R) (v : σ → R) :
    p.IsSingularAt v = (eval v p = 0 ∧ ∀ i, eval v (pderiv i p) = 0) := by rfl

/-- Characterization of `MvPolynomial.IsSingularAt` in terms of polynomial evaluation and
formal partial derivatives. -/
@[simp]
theorem isSingularAt_iff (p : MvPolynomial σ R) (v : σ → R) :
    p.IsSingularAt v ↔ eval v p = 0 ∧ ∀ i, eval v (pderiv i p) = 0 := by rfl

/-- A polynomial that is singular at `v` vanishes at `v`. -/
theorem IsSingularAt.eval_eq_zero {p : MvPolynomial σ R} {v : σ → R} (h : p.IsSingularAt v) :
    eval v p = 0 := h.1

/-- Every formal partial derivative of a polynomial singular at `v` vanishes at `v`. -/
theorem IsSingularAt.eval_pderiv_eq_zero {p : MvPolynomial σ R} {v : σ → R}
    (h : p.IsSingularAt v) (i : σ) : eval v (pderiv i p) = 0 := h.2 i

/-- A polynomial is nonsingular at `v` if and only if either it does not vanish at `v` or some
formal partial derivative does not vanish at `v`. -/
theorem not_isSingularAt_iff (p : MvPolynomial σ R) (v : σ → R) :
    ¬ p.IsSingularAt v ↔ eval v p ≠ 0 ∨ ∃ i, eval v (pderiv i p) ≠ 0 := by
  rw [isSingularAt_iff, not_and_or, not_forall]

/-- The product of two polynomials vanishing at `v` is singular at `v`. -/
theorem isSingularAt_mul_of_eval_zero {p q : MvPolynomial σ R} {v : σ → R}
    (hp : eval v p = 0) (hq : eval v q = 0) : (p * q).IsSingularAt v := by
  refine ⟨by simp [hp], fun i ↦ ?_⟩
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, hq]
  simp

/-- Any polynomial divisible by the square of a polynomial vanishing at `v` is singular at `v`. -/
theorem isSingularAt_of_dvd_sq {p q : MvPolynomial σ R} {v : σ → R}
    (hq : eval v q = 0) (hdvd : q ^ 2 ∣ p) : p.IsSingularAt v := by
  obtain ⟨r, rfl⟩ := hdvd
  rw [sq, mul_assoc]
  exact isSingularAt_mul_of_eval_zero hq (by simp [hq])

/-- Explicit three-variable form of `MvPolynomial.IsSingularAt` on `Fin 3`. -/
theorem isSingularAt_fin3_iff (p : MvPolynomial (Fin 3) R) (v : Fin 3 → R) :
    p.IsSingularAt v ↔
      eval v p = 0 ∧ eval v (pderiv 0 p) = 0 ∧ eval v (pderiv 1 p) = 0 ∧
        eval v (pderiv 2 p) = 0 := by
  rw [isSingularAt_iff]
  refine ⟨fun ⟨h, hp⟩ ↦ ⟨h, hp 0, hp 1, hp 2⟩,
    fun ⟨h, h0, h1, h2⟩ ↦ ⟨h, fun i ↦ by fin_cases i <;> assumption⟩⟩

end CommSemiring

section Field

variable {𝕜 σ : Type*} [Field 𝕜] [Fintype σ]

/-- Over a field, a polynomial `p` is singular at `v` if and only if `p(v) = 0` and the
single-row Jacobian matrix of `p` at `v` is not surjective as a linear map. -/
theorem isSingularAt_iff_not_mulVec_surjective (p : MvPolynomial σ 𝕜) (v : σ → 𝕜) :
    p.IsSingularAt v ↔
      eval v p = 0 ∧ ¬ (TauCeti.jacobiMatrixAt (fun _ : Unit ↦ p) v).mulVec.Surjective := by
  rw [isSingularAt_iff, TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero]
  push Not
  rfl

end Field

section NormedField

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Finite σ]

/-- Over a nontrivially normed field with finitely many variables, `p` is singular at `v` if and
only if `p(v) = 0` and the Fréchet derivative of polynomial evaluation vanishes at `v`. -/
theorem isSingularAt_iff_fderiv_eq_zero (p : MvPolynomial σ 𝕜) (v : σ → 𝕜) :
    p.IsSingularAt v ↔ eval v p = 0 ∧ fderiv 𝕜 (fun y ↦ eval y p) v = 0 := by
  classical
  let := Fintype.ofFinite σ
  rw [isSingularAt_iff, (p.hasFDerivAt_eval v).fderiv]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by ext w; simp [h], fun h i ↦ ?_⟩
  have hi := congrArg (fun L : (σ → 𝕜) →L[𝕜] 𝕜 ↦ L (Pi.single i 1)) h
  simpa [sum_apply, Pi.single_apply] using hi

/-- At a zero of `p` over a nontrivially normed field with finitely many variables, nonsingularity
is equivalent to surjectivity of the Fréchet derivative of polynomial evaluation. -/
theorem not_isSingularAt_of_eval_zero_iff_surjective_fderiv {p : MvPolynomial σ 𝕜}
    {v : σ → 𝕜} (hv : eval v p = 0) :
    ¬ p.IsSingularAt v ↔ Function.Surjective (fderiv 𝕜 (fun y ↦ eval y p) v) := by
  rw [isSingularAt_iff_fderiv_eq_zero, and_iff_right hv]
  refine ⟨fun hne c ↦ ?_, fun hsurj hzero ↦ ?_⟩
  · have hex : ∃ w : σ → 𝕜, fderiv 𝕜 (fun y ↦ eval y p) v w ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (ContinuousLinearMap.ext h)
    obtain ⟨w, hw⟩ := hex
    exact ⟨(c * (fderiv 𝕜 (fun y ↦ eval y p) v w)⁻¹) • w, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one]⟩
  · obtain ⟨w, hw⟩ := hsurj 1
    simp [hzero] at hw

end NormedField

end MvPolynomial

/-! ### Section 2: General `(d + 1)`-Dimensional Affine Origin Blowup Charts -/

namespace AlgebraicGeometry

open CategoryTheory Matrix

section BlowupDefs

/-- The `i`-th affine origin blowup polynomial family on `𝔸^{d+1}_R`, sending coordinate `i` to
`X i` and every other coordinate `k ≠ i` to `X i * X k`. -/
noncomputable def originBlowupPoly (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    Fin (d + 1) → MvPolynomial (Fin (d + 1)) R :=
  fun k ↦ if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k

/-- Definitional unfolding of `AlgebraicGeometry.originBlowupPoly`. -/
theorem originBlowupPoly_def (R : Type*) [CommSemiring R] (d : ℕ) (i k : Fin (d + 1)) :
    originBlowupPoly R d i k =
      if k = i then MvPolynomial.X i else MvPolynomial.X i * MvPolynomial.X k := by rfl

/-- The `i`-th coordinate of `originBlowupPoly R d i` is `X i`. -/
@[simp]
theorem originBlowupPoly_self (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    originBlowupPoly R d i i = MvPolynomial.X i := by rw [originBlowupPoly_def, ite_eq_left rfl]

/-- For `k ≠ i`, the `k`-th coordinate of `originBlowupPoly R d i` is `X i * X k`. -/
@[simp]
theorem originBlowupPoly_of_ne (R : Type*) [CommSemiring R] (d : ℕ) {i k : Fin (d + 1)}
    (h : k ≠ i) :
    originBlowupPoly R d i k = MvPolynomial.X i * MvPolynomial.X k := by
  rw [originBlowupPoly_def, ite_eq_right h]

/-- The `R`-algebra endomorphism of `R[X₀, …, X_d]` corresponding to the `i`-th affine origin
blowup chart. -/
noncomputable def originBlowupEnd (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin (d + 1)) R :=
  MvPolynomial.aeval (originBlowupPoly R d i)

/-- Definitional unfolding of `AlgebraicGeometry.originBlowupEnd`. -/
theorem originBlowupEnd_def (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    originBlowupEnd R d i = MvPolynomial.aeval (originBlowupPoly R d i) := by rfl

/-- `originBlowupEnd R d i` fixes the `i`-th coordinate variable `X i`. -/
@[simp]
theorem originBlowupEnd_X_self (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    originBlowupEnd R d i (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [originBlowupEnd_def, MvPolynomial.aeval_X, originBlowupPoly_self]

/-- For `k ≠ i`, `originBlowupEnd R d i` sends `X k` to `X i * X k`. -/
@[simp]
theorem originBlowupEnd_X_of_ne (R : Type*) [CommSemiring R] (d : ℕ) {i k : Fin (d + 1)}
    (h : k ≠ i) :
    originBlowupEnd R d i (MvPolynomial.X k) = MvPolynomial.X i * MvPolynomial.X k := by
  rw [originBlowupEnd_def, MvPolynomial.aeval_X, originBlowupPoly_of_ne R d h]

/-- The point map `R^{d+1} → R^{d+1}` of the `i`-th affine origin blowup chart, keeping `u i`
fixed and scaling every coordinate `u k` (`k ≠ i`) by `u i`. -/
def originBlowupMap {R : Type*} [Mul R] (d : ℕ) (i : Fin (d + 1)) (u : Fin (d + 1) → R) :
    Fin (d + 1) → R :=
  fun k ↦ if k = i then u i else u i * u k

/-- Definitional unfolding of `AlgebraicGeometry.originBlowupMap`. -/
theorem originBlowupMap_def {R : Type*} [Mul R] (d : ℕ) (i : Fin (d + 1)) (u : Fin (d + 1) → R)
    (k : Fin (d + 1)) :
    originBlowupMap d i u k = if k = i then u i else u i * u k := by rfl

/-- The `i`-th coordinate of `originBlowupMap d i u` is `u i`. -/
@[simp]
theorem originBlowupMap_self {R : Type*} [Mul R] (d : ℕ) (i : Fin (d + 1))
    (u : Fin (d + 1) → R) :
    originBlowupMap d i u i = u i := by rw [originBlowupMap_def, ite_eq_left rfl]

/-- For `k ≠ i`, the `k`-th coordinate of `originBlowupMap d i u` is `u i * u k`. -/
@[simp]
theorem originBlowupMap_of_ne {R : Type*} [Mul R] (d : ℕ) {i k : Fin (d + 1)} (h : k ≠ i)
    (u : Fin (d + 1) → R) :
    originBlowupMap d i u k = u i * u k := by rw [originBlowupMap_def, ite_eq_right h]

/-- Evaluating `originBlowupPoly R d i k` at `u` agrees with `originBlowupMap d i u k`. -/
@[simp]
theorem eval_originBlowupPoly {R : Type*} [CommSemiring R] (d : ℕ) (i k : Fin (d + 1))
    (u : Fin (d + 1) → R) :
    MvPolynomial.eval u (originBlowupPoly R d i k) = originBlowupMap d i u k := by
  by_cases h : k = i <;> simp [h]

/-- Evaluating the pullback `originBlowupEnd R d i p` at `u` equals evaluating `p` at
`originBlowupMap d i u`. -/
@[simp]
theorem eval_originBlowupEnd {R : Type*} [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (p : MvPolynomial (Fin (d + 1)) R) (u : Fin (d + 1) → R) :
    MvPolynomial.eval u (originBlowupEnd R d i p) =
      MvPolynomial.eval (originBlowupMap d i u) p := by
  have hcomp : (MvPolynomial.aeval u).comp (originBlowupEnd R d i) =
      MvPolynomial.aeval (originBlowupMap d i u) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, originBlowupEnd_def, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact eval_originBlowupPoly d i k u
  exact AlgHom.congr_fun hcomp p

/-- On the `i`-th standard affine chart of the scheme-theoretic origin blowup `Bl₀(𝔸^{d+1}_R)`,
the projection to `𝔸^{d+1}_R` is induced by `originBlowupEnd R d i`. -/
theorem originBlowupChartι_toAffineSpace_eq_originBlowupEnd (R : Type*) [CommRing R] (d : ℕ)
    (i : Fin (d + 1)) :
    originBlowupChartι R d i ≫ originBlowupToAffineSpace R d =
      Spec.map (CommRingCat.ofHom (originBlowupEnd R d i).toRingHom) := by
  exact originBlowupChartι_toAffineSpace R d i

end BlowupDefs

/-! ### Section 3: Iterated Origin Blowup Charts, Jacobians, and Chain Rule -/

section IteratedBlowup

/-- The `m`-fold iterated `i`-th affine origin blowup polynomial family on `𝔸^{d+1}_R`, sending
coordinate `i` to `X i` and every other coordinate `k ≠ i` to `X i ^ m * X k`. -/
noncomputable def iteratedOriginBlowupPoly (R : Type*) [CommSemiring R] (d : ℕ)
    (i : Fin (d + 1)) (m : ℕ) : Fin (d + 1) → MvPolynomial (Fin (d + 1)) R :=
  fun k ↦ if k = i then MvPolynomial.X i else MvPolynomial.X i ^ m * MvPolynomial.X k

/-- Definitional unfolding of `AlgebraicGeometry.iteratedOriginBlowupPoly`. -/
theorem iteratedOriginBlowupPoly_def (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) (k : Fin (d + 1)) :
    iteratedOriginBlowupPoly R d i m k =
      if k = i then MvPolynomial.X i else MvPolynomial.X i ^ m * MvPolynomial.X k := by rfl

/-- The `i`-th coordinate of `iteratedOriginBlowupPoly R d i m` is `X i`. -/
@[simp]
theorem iteratedOriginBlowupPoly_self (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) :
    iteratedOriginBlowupPoly R d i m i = MvPolynomial.X i := by
  rw [iteratedOriginBlowupPoly_def, ite_eq_left rfl]

/-- For `k ≠ i`, the `k`-th coordinate of `iteratedOriginBlowupPoly R d i m` is
`X i ^ m * X k`. -/
@[simp]
theorem iteratedOriginBlowupPoly_of_ne (R : Type*) [CommSemiring R] (d : ℕ) {i k : Fin (d + 1)}
    (h : k ≠ i) (m : ℕ) :
    iteratedOriginBlowupPoly R d i m k = MvPolynomial.X i ^ m * MvPolynomial.X k := by
  rw [iteratedOriginBlowupPoly_def, ite_eq_right h]

/-- The `1`-fold iterated blowup polynomial family agrees with `originBlowupPoly`. -/
@[simp]
theorem iteratedOriginBlowupPoly_one (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    iteratedOriginBlowupPoly R d i 1 = originBlowupPoly R d i := by
  ext k; by_cases h : k = i <;> simp [h]

/-- The `R`-algebra endomorphism of `R[X₀, …, X_d]` induced by the `m`-fold iterated `i`-th
origin blowup chart. -/
noncomputable def iteratedOriginBlowupEnd (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) : MvPolynomial (Fin (d + 1)) R →ₐ[R] MvPolynomial (Fin (d + 1)) R :=
  MvPolynomial.aeval (iteratedOriginBlowupPoly R d i m)

/-- Definitional unfolding of `AlgebraicGeometry.iteratedOriginBlowupEnd`. -/
theorem iteratedOriginBlowupEnd_def (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) :
    iteratedOriginBlowupEnd R d i m =
      MvPolynomial.aeval (iteratedOriginBlowupPoly R d i m) := by rfl

/-- `iteratedOriginBlowupEnd R d i m` fixes `X i`. -/
@[simp]
theorem iteratedOriginBlowupEnd_X_self (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) :
    iteratedOriginBlowupEnd R d i m (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [iteratedOriginBlowupEnd_def, MvPolynomial.aeval_X, iteratedOriginBlowupPoly_self]

/-- For `k ≠ i`, `iteratedOriginBlowupEnd R d i m` sends `X k` to `X i ^ m * X k`. -/
@[simp]
theorem iteratedOriginBlowupEnd_X_of_ne (R : Type*) [CommSemiring R] (d : ℕ) {i k : Fin (d + 1)}
    (h : k ≠ i) (m : ℕ) :
    iteratedOriginBlowupEnd R d i m (MvPolynomial.X k) =
      MvPolynomial.X i ^ m * MvPolynomial.X k := by
  rw [iteratedOriginBlowupEnd_def, MvPolynomial.aeval_X, iteratedOriginBlowupPoly_of_ne R d h]

/-- The `0`-fold iterated blowup endomorphism is the identity `R`-algebra endomorphism. -/
@[simp]
theorem iteratedOriginBlowupEnd_zero (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    iteratedOriginBlowupEnd R d i 0 = AlgHom.id R (MvPolynomial (Fin (d + 1)) R) :=
  MvPolynomial.algHom_ext fun k ↦ by by_cases h : k = i <;> simp [h]

/-- The `1`-fold iterated blowup endomorphism equals `originBlowupEnd R d i`. -/
@[simp]
theorem iteratedOriginBlowupEnd_one (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1)) :
    iteratedOriginBlowupEnd R d i 1 = originBlowupEnd R d i := by
  rw [iteratedOriginBlowupEnd_def, iteratedOriginBlowupPoly_one, originBlowupEnd_def]

/-- Composing iterated blowup endomorphisms along the same chart adds their iteration counts. -/
theorem iteratedOriginBlowupEnd_add (R : Type*) [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m n : ℕ) :
    (iteratedOriginBlowupEnd R d i m).comp (iteratedOriginBlowupEnd R d i n) =
      iteratedOriginBlowupEnd R d i (m + n) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  by_cases h : k = i
  · subst h; simp
  · simp only [AlgHom.comp_apply, iteratedOriginBlowupEnd_X_of_ne R d h, map_mul, map_pow,
      iteratedOriginBlowupEnd_X_self]
    rw [← mul_assoc, ← pow_add, add_comm m n]

/-- The `m`-fold iterated point map `R^{d+1} → R^{d+1}` of the `i`-th affine origin blowup chart,
keeping `u i` fixed and scaling every coordinate `u k` (`k ≠ i`) by `u i ^ m`. -/
def iteratedOriginBlowupMap {R : Type*} [Monoid R] (d : ℕ) (i : Fin (d + 1)) (m : ℕ)
    (u : Fin (d + 1) → R) : Fin (d + 1) → R :=
  fun k ↦ if k = i then u i else u i ^ m * u k

/-- Definitional unfolding of `AlgebraicGeometry.iteratedOriginBlowupMap`. -/
theorem iteratedOriginBlowupMap_def {R : Type*} [Monoid R] (d : ℕ) (i : Fin (d + 1)) (m : ℕ)
    (u : Fin (d + 1) → R) (k : Fin (d + 1)) :
    iteratedOriginBlowupMap d i m u k = if k = i then u i else u i ^ m * u k := by rfl

/-- The `i`-th coordinate of `iteratedOriginBlowupMap d i m u` is `u i`. -/
@[simp]
theorem iteratedOriginBlowupMap_self {R : Type*} [Monoid R] (d : ℕ) (i : Fin (d + 1)) (m : ℕ)
    (u : Fin (d + 1) → R) :
    iteratedOriginBlowupMap d i m u i = u i := by rw [iteratedOriginBlowupMap_def, ite_eq_left rfl]

/-- For `k ≠ i`, the `k`-th coordinate of `iteratedOriginBlowupMap d i m u` is
`u i ^ m * u k`. -/
@[simp]
theorem iteratedOriginBlowupMap_of_ne {R : Type*} [Monoid R] (d : ℕ) {i k : Fin (d + 1)}
    (h : k ≠ i) (m : ℕ) (u : Fin (d + 1) → R) :
    iteratedOriginBlowupMap d i m u k = u i ^ m * u k := by
  rw [iteratedOriginBlowupMap_def, ite_eq_right h]

/-- The `0`-fold iterated blowup point map is the identity map. -/
@[simp]
theorem iteratedOriginBlowupMap_zero {R : Type*} [Monoid R] (d : ℕ) (i : Fin (d + 1))
    (u : Fin (d + 1) → R) :
    iteratedOriginBlowupMap d i 0 u = u := by ext k; by_cases h : k = i <;> simp [h]

/-- The `1`-fold iterated blowup point map equals `originBlowupMap d i u`. -/
@[simp]
theorem iteratedOriginBlowupMap_one {R : Type*} [Monoid R] (d : ℕ) (i : Fin (d + 1))
    (u : Fin (d + 1) → R) :
    iteratedOriginBlowupMap d i 1 u = originBlowupMap d i u := by
  ext k; by_cases h : k = i <;> simp [h]

/-- Composing iterated blowup point maps along the same chart adds their iteration counts. -/
theorem iteratedOriginBlowupMap_add {R : Type*} [Monoid R] (d : ℕ) (i : Fin (d + 1)) (m n : ℕ)
    (u : Fin (d + 1) → R) :
    iteratedOriginBlowupMap d i m (iteratedOriginBlowupMap d i n u) =
      iteratedOriginBlowupMap d i (m + n) u := by
  ext k
  by_cases h : k = i
  · subst h; simp
  · simp only [iteratedOriginBlowupMap_of_ne d h, iteratedOriginBlowupMap_self]
    rw [← mul_assoc, ← pow_add]

/-- Evaluating `iteratedOriginBlowupPoly R d i m k` at `u` agrees with
`iteratedOriginBlowupMap d i m u k`. -/
@[simp]
theorem eval_iteratedOriginBlowupPoly {R : Type*} [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) (k : Fin (d + 1)) (u : Fin (d + 1) → R) :
    MvPolynomial.eval u (iteratedOriginBlowupPoly R d i m k) =
      iteratedOriginBlowupMap d i m u k := by
  by_cases h : k = i <;> simp [h]

/-- Evaluating the pullback `iteratedOriginBlowupEnd R d i m p` at `u` equals evaluating `p` at
`iteratedOriginBlowupMap d i m u`. -/
@[simp]
theorem eval_iteratedOriginBlowupEnd {R : Type*} [CommSemiring R] (d : ℕ) (i : Fin (d + 1))
    (m : ℕ) (p : MvPolynomial (Fin (d + 1)) R) (u : Fin (d + 1) → R) :
    MvPolynomial.eval u (iteratedOriginBlowupEnd R d i m p) =
      MvPolynomial.eval (iteratedOriginBlowupMap d i m u) p := by
  have hcomp : (MvPolynomial.aeval u).comp (iteratedOriginBlowupEnd R d i m) =
      MvPolynomial.aeval (iteratedOriginBlowupMap d i m u) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, iteratedOriginBlowupEnd_def, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact eval_iteratedOriginBlowupPoly d i m k u
  exact AlgHom.congr_fun hcomp p

/-- Explicit entries of the Jacobian matrix of `iteratedOriginBlowupPoly R d i m` at `u`. -/
theorem jacobiMatrixAt_iteratedOriginBlowupPoly_apply {R : Type*} [CommSemiring R] (d : ℕ)
    (i : Fin (d + 1)) (m : ℕ) (u : Fin (d + 1) → R) (k j : Fin (d + 1)) :
    TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u k j =
      if k = i then (if j = i then 1 else 0)
      else if j = i then (m : R) * u i ^ (m - 1) * u k
      else if j = k then u i ^ m
      else 0 := by
  rw [TauCeti.jacobiMatrixAt_apply]
  by_cases hki : k = i
  · subst hki
    rw [iteratedOriginBlowupPoly_self, MvPolynomial.pderiv_X, ite_eq_left rfl]
    by_cases hji : j = k <;> simp [hji, Ne.symm]
  · rw [iteratedOriginBlowupPoly_of_ne R d hki, ite_eq_right hki, Derivation.leibniz,
      MvPolynomial.pderiv_X, Derivation.leibniz_pow, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji
      simp [Ne.symm hki, mul_comm]
    · by_cases hjk : j = k
      · subst hjk
        simp [hji, Ne.symm hji]
      · simp [hji, Ne.symm hji, hjk, Ne.symm hjk]

/-- Explicit entries of the Jacobian matrix of `originBlowupPoly R d i` at `u`. -/
theorem jacobiMatrixAt_originBlowupPoly_apply {R : Type*} [CommSemiring R] (d : ℕ)
    (i : Fin (d + 1)) (u : Fin (d + 1) → R) (k j : Fin (d + 1)) :
    TauCeti.jacobiMatrixAt (originBlowupPoly R d i) u k j =
      if k = i then (if j = i then 1 else 0)
      else if j = i then u k
      else if j = k then u i
      else 0 := by
  rw [← iteratedOriginBlowupPoly_one, jacobiMatrixAt_iteratedOriginBlowupPoly_apply]
  simp

/-- The Jacobian determinant of the `m`-fold iterated `i`-th affine origin blowup chart on
`𝔸^{d+1}_R` equals `u i ^ (m * d)`. -/
theorem det_jacobiMatrixAt_iteratedOriginBlowupPoly (R : Type*) [CommRing R] (d : ℕ)
    (i : Fin (d + 1)) (m : ℕ) (u : Fin (d + 1) → R) :
    (TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u).det = u i ^ (m * d) := by
  let e : Fin (d + 1) ≃ Fin (d + 1) := Equiv.swap (0 : Fin (d + 1)) i
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.reindex e e (TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u)
  have hdet : (TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u).det = M.det :=
    (Matrix.det_reindex_self e _).symm
  have htri : M.IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := hab
    have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab')
    have hbi : e.symm b ≠ i := fun h ↦ hb0 (by simpa [e] using congrArg e h)
    have hab_ne : e.symm b ≠ e.symm a := fun h ↦ ne_of_gt hab' (e.symm.injective h)
    change TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u (e.symm a) (e.symm b) = 0
    rw [jacobiMatrixAt_iteratedOriginBlowupPoly_apply]
    by_cases hai : e.symm a = i <;> simp [hai, hbi, hab_ne]
  rw [hdet, Matrix.det_of_isLowerTriangular M htri, Fin.prod_univ_succ]
  have h0 : M 0 0 = 1 := by
    change TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u (e.symm 0) (e.symm 0) = 1
    have he0 : e.symm 0 = i := by simp [e]
    rw [he0, jacobiMatrixAt_iteratedOriginBlowupPoly_apply]
    simp
  have hsucc : ∀ k : Fin d, M k.succ k.succ = u i ^ m := fun k ↦ by
    change TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R d i m) u
        (e.symm k.succ) (e.symm k.succ) = u i ^ m
    have hki : e.symm k.succ ≠ i :=
      fun h ↦ Fin.succ_ne_zero k (by simpa [e] using congrArg e h)
    rw [jacobiMatrixAt_iteratedOriginBlowupPoly_apply]
    simp [hki]
  simp [h0, hsucc, pow_mul]

/-- The Jacobian determinant of the `i`-th affine origin blowup chart on `𝔸^{d+1}_R` equals
`u i ^ d`. -/
theorem det_jacobiMatrixAt_originBlowupPoly (R : Type*) [CommRing R] (d : ℕ) (i : Fin (d + 1))
    (u : Fin (d + 1) → R) :
    (TauCeti.jacobiMatrixAt (originBlowupPoly R d i) u).det = u i ^ d := by
  rw [← iteratedOriginBlowupPoly_one, det_jacobiMatrixAt_iteratedOriginBlowupPoly, one_mul]

/-- Over a nontrivially normed field, the Fréchet derivative of `originBlowupMap` agrees with the
formal Jacobian matrix of `originBlowupPoly`. -/
theorem fderiv_originBlowupMap_eq_jacobiMatrixAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (d : ℕ) (i : Fin (d + 1)) (u : Fin (d + 1) → 𝕜) :
    (fderiv 𝕜 (originBlowupMap (R := 𝕜) d i) u).toLinearMap =
      (TauCeti.jacobiMatrixAt (originBlowupPoly 𝕜 d i) u).mulVecLin := by
  have hfun : originBlowupMap (R := 𝕜) d i =
      fun y k ↦ MvPolynomial.eval y (originBlowupPoly 𝕜 d i k) := by
    ext y k
    exact (eval_originBlowupPoly d i k y).symm
  rw [hfun]
  exact TauCeti.fderiv_eval_family (originBlowupPoly 𝕜 d i) u

/-- Three-dimensional specialization: the Jacobian determinant of `originBlowupPoly R 2 i` at `u`
is `u i ^ 2`. -/
theorem det_jacobiMatrixAt_originBlowupPoly_fin3 (R : Type*) [CommRing R] (i : Fin 3)
    (u : Fin 3 → R) :
    (TauCeti.jacobiMatrixAt (originBlowupPoly R 2 i) u).det = u i ^ 2 :=
  det_jacobiMatrixAt_originBlowupPoly R 2 i u

/-- Three-dimensional specialization: the Jacobian determinant of
`iteratedOriginBlowupPoly R 2 i m` at `u` is `u i ^ (2 * m)`. -/
theorem det_jacobiMatrixAt_iteratedOriginBlowupPoly_fin3 (R : Type*) [CommRing R] (i : Fin 3)
    (m : ℕ) (u : Fin 3 → R) :
    (TauCeti.jacobiMatrixAt (iteratedOriginBlowupPoly R 2 i m) u).det = u i ^ (2 * m) := by
  rw [det_jacobiMatrixAt_iteratedOriginBlowupPoly, mul_comm]

/-- **Polynomial Jacobian chain rule**: for any two polynomial families `p` and `q`, the Jacobian
matrix of the composition `r ↦ aeval q (p r)` at `u` equals the product of the Jacobian matrix of
`p` at `q(u)` and the Jacobian matrix of `q` at `u`. -/
theorem jacobiMatrixAt_aeval_comp {R σ τ ι : Type*} [CommSemiring R] [Finite σ] [Fintype τ]
    (p : ι → MvPolynomial τ R) (q : τ → MvPolynomial σ R) (u : σ → R) :
    TauCeti.jacobiMatrixAt (fun r ↦ MvPolynomial.aeval q (p r)) u =
      TauCeti.jacobiMatrixAt p (fun j ↦ MvPolynomial.eval u (q j)) *
        TauCeti.jacobiMatrixAt q u := by
  classical
  let := Fintype.ofFinite σ
  have hmulVec (w : σ → R) :
      TauCeti.jacobiMatrixAt (fun r ↦ MvPolynomial.aeval q (p r)) u *ᵥ w =
        (TauCeti.jacobiMatrixAt p (fun j ↦ MvPolynomial.eval u (q j)) *
          TauCeti.jacobiMatrixAt q u) *ᵥ w := by
    let φ : MvPolynomial σ R →ₐ[R] TrivSqZeroExt R R :=
      MvPolynomial.aeval fun k ↦ TrivSqZeroExt.inl (u k) + TrivSqZeroExt.inr (w k)
    have hcomp : φ.comp (MvPolynomial.aeval q) =
        MvPolynomial.aeval fun j ↦
          TrivSqZeroExt.inl (MvPolynomial.eval u (q j)) +
            TrivSqZeroExt.inr ((TauCeti.jacobiMatrixAt q u *ᵥ w) j) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      dsimp only [φ]
      rw [MvPolynomial.aeval_inl_add_inr]
      congr 2
      simp [Matrix.mulVec, dotProduct, mul_comm]
    ext r
    rw [← Matrix.mulVec_mulVec, TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval,
      TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
    exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hcomp (p r))
  ext r j
  simpa [Matrix.mulVec_single] using congrFun (hmulVec (Pi.single j 1)) r

/-- **Determinantal Jacobian chain rule**: for square polynomial families `p` and `q`, the
Jacobian determinant of the composition `r ↦ aeval q (p r)` at `u` is the product of the Jacobian
determinants of `p` at `q(u)` and of `q` at `u`. -/
theorem det_jacobiMatrixAt_aeval_comp {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (p q : σ → MvPolynomial σ R) (u : σ → R) :
    (TauCeti.jacobiMatrixAt (fun r ↦ MvPolynomial.aeval q (p r)) u).det =
      (TauCeti.jacobiMatrixAt p (fun j ↦ MvPolynomial.eval u (q j))).det *
        (TauCeti.jacobiMatrixAt q u).det := by
  rw [jacobiMatrixAt_aeval_comp, Matrix.det_mul]

end IteratedBlowup

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witnesses over `ℤ`: in `ℤ[X₀, X₁, X₂]`, `X₀² + X₁²` is singular at `0`, `X₀` is
nonsingular at `0`, and the Jacobian determinant of `originBlowupPoly ℤ 2 2` equals `4 ≠ 0` at
`![1, 1, 2]` and `0` at `![1, 1, 0]`. -/
theorem exists_nontrivial_blowupChart_witnesses :
    ∃ (p q : MvPolynomial (Fin 3) ℤ) (u₁ u₀ : Fin 3 → ℤ),
      p.IsSingularAt 0 ∧ ¬ q.IsSingularAt 0 ∧
        (TauCeti.jacobiMatrixAt (originBlowupPoly ℤ 2 2) u₁).det = 4 ∧
        (TauCeti.jacobiMatrixAt (originBlowupPoly ℤ 2 2) u₁).det ≠ 0 ∧
        (TauCeti.jacobiMatrixAt (originBlowupPoly ℤ 2 2) u₀).det = 0 := by
  refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 0,
    ![1, 1, 2], ![1, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp, fun i ↦ by simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X]⟩
  · intro h
    simpa [MvPolynomial.pderiv_X] using h.eval_pderiv_eq_zero 0
  · rw [det_jacobiMatrixAt_originBlowupPoly_fin3]; norm_num
  · rw [det_jacobiMatrixAt_originBlowupPoly_fin3]; norm_num
  · rw [det_jacobiMatrixAt_originBlowupPoly_fin3]; norm_num

end Witnesses

end AlgebraicGeometry
