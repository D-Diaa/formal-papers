module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Mixed Complexes, Equivariant Differentials, and Algebraic Tate Localization

Foundational algebra of mixed complexes (Kassel, J. Algebra 107 (1987); Loday, *Cyclic Homology*,
Ch. 2.5): anticommuting square-zero endomorphism pairs, equivariant `R[u]`-differentials, periodic
/ Tate `R[u, u⁻¹]`-differentials, Kassel / $\Omega$-background rescaling, Laurent inversion
duality, algebraic Tate localization and `u`-torsion vanishing, and 2-periodic complexes.

## Main declarations

- **Mixed pairs**: `LinearMap.IsMixedPair`, `LinearMap.isMixedPair_def`,
  `LinearMap.isMixedPair_iff`, `LinearMap.IsMixedPair.symm`, `LinearMap.IsMixedPair.conjRingEquiv`,
  `LinearMap.IsMixedPair.conjEquiv`, `LinearMap.IsMixedPair.neg_left`,
  `LinearMap.IsMixedPair.neg_right`, `LinearMap.IsMixedPair.smul_left`,
  `LinearMap.IsMixedPair.smul_right`, `LinearMap.IsMixedPair.baseChange`.
- **Equivariant differential**: `LinearMap.equivariantDiff`,
  `LinearMap.equivariantDiff_apply_tmul`, `LinearMap.equivariantDiff_mul_self`,
  `LinearMap.equivariantDiff_sq_eq_zero`, `LinearMap.equivariantDiff_sq_eq_zero_iff`,
  `LinearMap.evalZero`, `LinearMap.evalZero_comp_equivariantDiff`.
- **Tate differential & Kassel rescaling**: `LinearMap.tateDiff`, `LinearMap.tateDiff_apply_tmul`,
  `LinearMap.tateDiff_sq_eq_zero`, `LinearMap.tateDiff_sq_eq_zero_iff`,
  `LinearMap.toLaurentTensor`, `LinearMap.tateDiff_comp_toLaurentTensor`,
  `LinearMap.kasselRescaledDiff`, `LinearMap.kasselRescaledDiff_eq`,
  `LinearMap.kasselRescaledDiff_sq_eq_zero`, `LinearMap.kasselRescaledDiff_sq_eq_zero_iff`,
  `LinearMap.laurentInvertTensor`, `LinearMap.laurentInvertTensor_tateDiff`,
  `LinearMap.laurentInvertTensor_kasselRescaledDiff`.
- **Algebraic Tate localization**: `Polynomial.IsUTorsion`, `Polynomial.isUTorsion_def`,
  `Polynomial.isUTorsion_iff`, `Polynomial.IsUTorsion.submodule`, `Polynomial.IsUTorsion.quotient`,
  `Polynomial.IsUTorsion.linearEquiv_iff`,
  `Polynomial.subsingleton_localizedModule_iff_isUTorsion`,
  `Polynomial.localizationAwayXAlgEquivLaurent`, `Polynomial.localizationAwayXEquivLaurent`,
  `Polynomial.isUTorsion_quotient_span_X_pow`, `Polynomial.nontrivial_quotient_span_X_pow`,
  `Polynomial.not_isUTorsion_self`, `Polynomial.nontrivial_localizedModule_self`.
- **Two-periodic complexes & witnesses**: `LinearMap.tatePeriodicComplex`,
  `LinearMap.kasselPeriodicComplex`, `LinearMap.tatePeriodicComplexMap`,
  `LinearMap.exteriorMulLeft`, `LinearMap.isMixedPair_exteriorMulLeft`, `LinearMap.exteriorMulV`,
  `LinearMap.isMixedPair_exteriorMulV`, `LinearMap.exteriorMulV_ne_zero`,
  `LinearMap.exists_nontrivial_isMixedPair_both_ne_zero`, `LinearMap.not_isMixedPair_one_zero`,
  `LinearMap.not_isMixedPair_prodShift`.
-/

@[expose] public section

open scoped TensorProduct Polynomial LaurentPolynomial

universe uR uS uM uN uP

/-! ### 1. Mixed Pairs of Endomorphisms -/

namespace LinearMap

section Semiring

variable {R : Type uR} {M : Type uM} {N : Type uN}
  [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A pair `(b, B)` of `R`-linear endomorphisms on an `R`-module `M` (`[Semiring R]`,
`[AddCommMonoid M]`) is a *mixed pair* if `b * b = 0`, `B * B = 0`, and `b * B + B * b = 0`. -/
def IsMixedPair (b B : Module.End R M) : Prop :=
  b * b = 0 ∧ B * B = 0 ∧ b * B + B * b = 0

/-- Definitional equality unfolding `LinearMap.IsMixedPair`. -/
theorem isMixedPair_def (b B : Module.End R M) :
    IsMixedPair b B = (b * b = 0 ∧ B * B = 0 ∧ b * B + B * b = 0) := rfl

@[grind =]
theorem isMixedPair_iff {b B : Module.End R M} :
    IsMixedPair b B ↔ b * b = 0 ∧ B * B = 0 ∧ b * B + B * b = 0 := Iff.rfl

namespace IsMixedPair

theorem comp_self_left {b B : Module.End R M} (h : IsMixedPair b B) : b * b = 0 := h.1

theorem comp_self_right {b B : Module.End R M} (h : IsMixedPair b B) : B * B = 0 := h.2.1

theorem anticomm {b B : Module.End R M} (h : IsMixedPair b B) : b * B + B * b = 0 := h.2.2

theorem apply_left_left {b B : Module.End R M} (h : IsMixedPair b B) (x : M) : b (b x) = 0 := by
  simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using DFunLike.congr_fun h.1 x

theorem apply_right_right {b B : Module.End R M} (h : IsMixedPair b B) (x : M) : B (B x) = 0 := by
  simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using DFunLike.congr_fun h.2.1 x

theorem apply_anticomm {b B : Module.End R M} (h : IsMixedPair b B) (x : M) :
    b (B x) + B (b x) = 0 := by
  simpa only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] using
    DFunLike.congr_fun h.2.2 x

/-- Swapping the two components of a mixed pair preserves `IsMixedPair`. -/
@[symm]
theorem symm {b B : Module.End R M} (h : IsMixedPair b B) : IsMixedPair B b :=
  ⟨h.2.1, h.1, by rw [add_comm, h.2.2]⟩

/-- Every square-zero endomorphism `B` forms a mixed pair with `0` on the left. -/
theorem zero_left {B : Module.End R M} (hB : B * B = 0) : IsMixedPair (0 : Module.End R M) B :=
  ⟨by simp, hB, by simp⟩

/-- Every square-zero endomorphism `b` forms a mixed pair with `0` on the right. -/
theorem zero_right {b : Module.End R M} (hb : b * b = 0) : IsMixedPair b (0 : Module.End R M) :=
  ⟨hb, by simp, by simp⟩

/-- Conjugating a mixed pair along `LinearEquiv.conjRingEquiv` yields a mixed pair on `N`. -/
theorem conjRingEquiv (e : M ≃ₗ[R] N) {b B : Module.End R M} (h : IsMixedPair b B) :
    IsMixedPair (e.conjRingEquiv b) (e.conjRingEquiv B) :=
  ⟨by rw [← map_mul, h.1, map_zero], by rw [← map_mul, h.2.1, map_zero],
    by rw [← map_mul, ← map_mul, ← map_add, h.2.2, map_zero]⟩

end IsMixedPair

theorem isMixedPair_comm {b B : Module.End R M} : IsMixedPair b B ↔ IsMixedPair B b :=
  ⟨IsMixedPair.symm, IsMixedPair.symm⟩

@[simp, grind =]
theorem isMixedPair_zero_left_iff {B : Module.End R M} :
    IsMixedPair (0 : Module.End R M) B ↔ B * B = 0 :=
  ⟨IsMixedPair.comp_self_right, IsMixedPair.zero_left⟩

@[simp, grind =]
theorem isMixedPair_zero_right_iff {b : Module.End R M} :
    IsMixedPair b (0 : Module.End R M) ↔ b * b = 0 :=
  ⟨IsMixedPair.comp_self_left, IsMixedPair.zero_right⟩

@[simp, grind =]
theorem isMixedPair_conjRingEquiv_iff (e : M ≃ₗ[R] N) {b B : Module.End R M} :
    IsMixedPair (e.conjRingEquiv b) (e.conjRingEquiv B) ↔ IsMixedPair b B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjRingEquiv e⟩
  have hinv : ∀ f : Module.End R M, e.symm.conjRingEquiv (e.conjRingEquiv f) = f := fun f ↦ by
    ext x; simp
  have h' := h.conjRingEquiv e.symm
  rwa [hinv b, hinv B] at h'

end Semiring

section AddCommGroup

variable {R : Type uR} {M : Type uM} [Semiring R] [AddCommGroup M] [Module R M]

namespace IsMixedPair

/-- Negating the first differential preserves `IsMixedPair`. -/
theorem neg_left {b B : Module.End R M} (h : IsMixedPair b B) : IsMixedPair (-b) B :=
  ⟨by simp [h.1], h.2.1, by rw [neg_mul, mul_neg, ← neg_add, h.2.2, neg_zero]⟩

/-- Negating the second differential preserves `IsMixedPair`. -/
theorem neg_right {b B : Module.End R M} (h : IsMixedPair b B) : IsMixedPair b (-B) :=
  h.symm.neg_left.symm

/-- Over an additive commutative group, `b * B = -(B * b)`. -/
theorem mul_right_eq_neg {b B : Module.End R M} (h : IsMixedPair b B) : b * B = -(B * b) :=
  eq_neg_of_add_eq_zero_left h.2.2

end IsMixedPair

@[simp, grind =]
theorem isMixedPair_neg_left_iff {b B : Module.End R M} : IsMixedPair (-b) B ↔ IsMixedPair b B :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg_left, IsMixedPair.neg_left⟩

@[simp, grind =]
theorem isMixedPair_neg_right_iff {b B : Module.End R M} : IsMixedPair b (-B) ↔ IsMixedPair b B :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg_right, IsMixedPair.neg_right⟩

end AddCommGroup

section CommSemiring

variable {R : Type uR} {M : Type uM} {N : Type uN}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

namespace IsMixedPair

/-- Scaling the first differential by `r : R` preserves `IsMixedPair`. -/
theorem smul_left (r : R) {b B : Module.End R M} (h : IsMixedPair b B) :
    IsMixedPair (r • b) B :=
  ⟨by rw [smul_mul_assoc, mul_smul_comm, h.1, smul_zero, smul_zero], h.2.1,
    by rw [smul_mul_assoc, mul_smul_comm, ← smul_add, h.2.2, smul_zero]⟩

/-- Scaling the second differential by `r : R` preserves `IsMixedPair`. -/
theorem smul_right (r : R) {b B : Module.End R M} (h : IsMixedPair b B) :
    IsMixedPair b (r • B) := (h.symm.smul_left r).symm

/-- Conjugating a mixed pair along `LinearEquiv.conj` (`[CommSemiring R]`) yields a mixed pair. -/
theorem conjEquiv (e : M ≃ₗ[R] N) {b B : Module.End R M} (h : IsMixedPair b B) :
    IsMixedPair (e.conj b) (e.conj B) := h.conjRingEquiv e

/-- Extending scalars of `(b, B)` along any `R`-algebra `S` yields a mixed pair on `S ⊗[R] M`. -/
theorem baseChange (S : Type uS) [Semiring S] [Algebra R S] {b B : Module.End R M}
    (h : IsMixedPair b B) : IsMixedPair (b.baseChange S) (B.baseChange S) :=
  ⟨by rw [← baseChange_mul, h.1, baseChange_zero], by rw [← baseChange_mul, h.2.1, baseChange_zero],
    by rw [← baseChange_mul, ← baseChange_mul, ← baseChange_add, h.2.2, baseChange_zero]⟩

end IsMixedPair

@[simp, grind =]
theorem isMixedPair_conjEquiv_iff (e : M ≃ₗ[R] N) {b B : Module.End R M} :
    IsMixedPair (e.conj b) (e.conj B) ↔ IsMixedPair b B := isMixedPair_conjRingEquiv_iff e

private lemma add_smul_mul_self {S : Type*} [CommSemiring S] [Algebra R S]
    (u : S) (b B : Module.End R M) :
    (b.baseChange S + u • B.baseChange S) * (b.baseChange S + u • B.baseChange S) =
      (b * b).baseChange S + u • (b * B + B * b).baseChange S +
        (u * u) • (B * B).baseChange S := by
  set b' := b.baseChange S; set B' := B.baseChange S
  calc
    (b' + u • B') * (b' + u • B')
      = (b' * b' + b' * (u • B')) + ((u • B') * b' + (u • B') * (u • B')) := by
          rw [add_mul, mul_add, mul_add]
    _ = b' * b' + u • (b' * B' + B' * b') + (u * u) • (B' * B') := by
          rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
            ← add_assoc, add_assoc (b' * b'), ← smul_add]
    _ = (b * b).baseChange S + u • (b * B + B * b).baseChange S +
          (u * u) • (B * B).baseChange S := by simp [b', B', baseChange_mul, baseChange_add]

/-! ### 2. Equivariant `R[u]`-Differential -/

/-- The equivariant `R[X]`-linear differential `b + X • B` on `R[X] ⊗[R] M`. -/
noncomputable def equivariantDiff (b B : Module.End R M) : Module.End R[X] (R[X] ⊗[R] M) :=
  b.baseChange R[X] + (Polynomial.X : R[X]) • B.baseChange R[X]

/-- Definitional equality unfolding `LinearMap.equivariantDiff`. -/
theorem equivariantDiff_def (b B : Module.End R M) :
    equivariantDiff b B = b.baseChange R[X] + (Polynomial.X : R[X]) • B.baseChange R[X] := rfl

@[simp, grind =]
theorem equivariantDiff_apply_tmul (b B : Module.End R M) (p : R[X]) (m : M) :
    equivariantDiff b B (p ⊗ₜ[R] m) = p ⊗ₜ[R] b m + (Polynomial.X * p) ⊗ₜ[R] B m := by
  simp [equivariantDiff, TensorProduct.smul_tmul']

@[simp]
theorem equivariantDiff_zero_right (b : Module.End R M) :
    equivariantDiff b 0 = b.baseChange R[X] := by simp [equivariantDiff]

@[simp]
theorem equivariantDiff_zero_left (B : Module.End R M) :
    equivariantDiff 0 B = (Polynomial.X : R[X]) • B.baseChange R[X] := by simp [equivariantDiff]

/-- Exact quadratic expansion of `(b + X • B)^2` in powers of `X`. -/
theorem equivariantDiff_mul_self (b B : Module.End R M) :
    equivariantDiff b B * equivariantDiff b B =
      (b * b).baseChange R[X] + (Polynomial.X : R[X]) • (b * B + B * b).baseChange R[X] +
        ((Polynomial.X : R[X]) ^ 2) • (B * B).baseChange R[X] := by
  rw [equivariantDiff_def, add_smul_mul_self, pow_two]

/-- If `(b, B)` is a mixed pair, then `equivariantDiff b B` squares to zero. -/
theorem equivariantDiff_sq_eq_zero {b B : Module.End R M} (h : IsMixedPair b B) :
    equivariantDiff b B * equivariantDiff b B = 0 := by
  rw [equivariantDiff_mul_self, h.1, h.2.1, h.2.2]; simp

private noncomputable def polyCoeffTensor (k : ℕ) : R[X] ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ (Polynomial.lcoeff R k).rTensor M

private theorem polyCoeffTensor_tmul (k : ℕ) (p : R[X]) (m : M) :
    polyCoeffTensor (R := R) (M := M) k (p ⊗ₜ[R] m) = p.coeff k • m := rfl

/-- Over any commutative semiring `R`, `equivariantDiff b B` squares to zero iff `(b, B)` is a
mixed pair. -/
@[grind =]
theorem equivariantDiff_sq_eq_zero_iff {b B : Module.End R M} :
    equivariantDiff b B * equivariantDiff b B = 0 ↔ IsMixedPair b B := by
  refine ⟨fun h ↦ ?_, equivariantDiff_sq_eq_zero⟩
  have htmul : ∀ m : M, (1 : R[X]) ⊗ₜ[R] b (b m) +
      (Polynomial.X ⊗ₜ[R] b (B m) + Polynomial.X ⊗ₜ[R] B (b m)) +
      (Polynomial.X ^ 2 : R[X]) ⊗ₜ[R] B (B m) = 0 := fun m ↦ by
    have hm := DFunLike.congr_fun h (1 ⊗ₜ[R] m)
    rw [equivariantDiff_mul_self] at hm
    simpa [TensorProduct.smul_tmul', mul_one, baseChange_tmul, LinearMap.add_apply,
      mul_apply_eq_comp] using hm
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simpa [polyCoeffTensor_tmul, map_add, Polynomial.coeff_X_pow] using
      congrArg (polyCoeffTensor (R := R) (M := M) 0) (htmul m)
  · ext m
    simpa [polyCoeffTensor_tmul, map_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow] using congrArg (polyCoeffTensor (R := R) (M := M) 2) (htmul m)
  · ext m
    simpa [polyCoeffTensor_tmul, map_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow] using congrArg (polyCoeffTensor (R := R) (M := M) 1) (htmul m)

variable (R M) in
/-- Specialization at `u = 0` (`X ↦ 0`), sending `p ⊗ₜ m` to `(Polynomial.eval 0 p) • m`. -/
noncomputable def evalZero : R[X] ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ (Polynomial.aeval (0 : R)).toLinearMap.rTensor M

/-- Definitional equality unfolding `LinearMap.evalZero`. -/
theorem evalZero_def :
    evalZero R M =
      (TensorProduct.lid R M).toLinearMap ∘ₗ (Polynomial.aeval (0 : R)).toLinearMap.rTensor M :=
  rfl

@[simp, grind =]
theorem evalZero_apply_tmul (p : R[X]) (m : M) :
    evalZero R M (p ⊗ₜ[R] m) = (Polynomial.eval 0 p) • m := by
  simp [evalZero, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

@[grind =]
theorem evalZero_tmul_one (m : M) : evalZero R M ((1 : R[X]) ⊗ₜ[R] m) = m := by simp

/-- Specializing `equivariantDiff b B` at `u = 0` recovers the differential `b`. -/
theorem evalZero_comp_equivariantDiff (b B : Module.End R M) :
    evalZero R M ∘ₗ (equivariantDiff b B).restrictScalars R = b ∘ₗ evalZero R M := by
  apply TensorProduct.ext'; intro p m; simp [evalZero_apply_tmul, Polynomial.eval_mul]

@[simp]
theorem evalZero_equivariantDiff (b B : Module.End R M) (x : R[X] ⊗[R] M) :
    evalZero R M (equivariantDiff b B x) = b (evalZero R M x) :=
  DFunLike.congr_fun (evalZero_comp_equivariantDiff b B) x

/-! ### 3. Periodic / Tate `R[u, u⁻¹]`-Differential and Kassel Rescaling -/

/-- The periodic / Tate `R[T;T⁻¹]`-linear differential `b + T 1 • B` on `R[T;T⁻¹] ⊗[R] M`. -/
noncomputable def tateDiff (b B : Module.End R M) : Module.End R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] M) :=
  b.baseChange R[T;T⁻¹] + (LaurentPolynomial.T 1 : R[T;T⁻¹]) • B.baseChange R[T;T⁻¹]

/-- Definitional equality unfolding `LinearMap.tateDiff`. -/
theorem tateDiff_def (b B : Module.End R M) :
    tateDiff b B =
      b.baseChange R[T;T⁻¹] + (LaurentPolynomial.T 1 : R[T;T⁻¹]) • B.baseChange R[T;T⁻¹] := rfl

@[simp, grind =]
theorem tateDiff_apply_tmul (b B : Module.End R M) (f : R[T;T⁻¹]) (m : M) :
    tateDiff b B (f ⊗ₜ[R] m) = f ⊗ₜ[R] b m + (LaurentPolynomial.T 1 * f) ⊗ₜ[R] B m := by
  simp [tateDiff, TensorProduct.smul_tmul']

@[simp]
theorem tateDiff_zero_right (b : Module.End R M) :
    tateDiff b 0 = b.baseChange R[T;T⁻¹] := by simp [tateDiff]

@[simp]
theorem tateDiff_zero_left (B : Module.End R M) :
    tateDiff 0 B = (LaurentPolynomial.T 1 : R[T;T⁻¹]) • B.baseChange R[T;T⁻¹] := by
  simp [tateDiff]

/-- Exact quadratic expansion of `tateDiff b B * tateDiff b B` in Laurent powers of `T 1`. -/
theorem tateDiff_mul_self (b B : Module.End R M) :
    tateDiff b B * tateDiff b B =
      (b * b).baseChange R[T;T⁻¹] +
        (LaurentPolynomial.T 1 : R[T;T⁻¹]) • (b * B + B * b).baseChange R[T;T⁻¹] +
        (LaurentPolynomial.T 2 : R[T;T⁻¹]) • (B * B).baseChange R[T;T⁻¹] := by
  rw [tateDiff_def, add_smul_mul_self, ← LaurentPolynomial.T_add]; norm_num

/-- If `(b, B)` is a mixed pair, then `tateDiff b B` squares to zero. -/
theorem tateDiff_sq_eq_zero {b B : Module.End R M} (h : IsMixedPair b B) :
    tateDiff b B * tateDiff b B = 0 := by
  rw [tateDiff_mul_self, h.1, h.2.1, h.2.2]; simp

private noncomputable def laurentCoeffLinear (k : ℤ) : R[T;T⁻¹] →ₗ[R] R where
  toFun f := f.coeff k
  map_add' _ _ := Finsupp.add_apply _ _ k
  map_smul' _ _ := Finsupp.smul_apply _ _ k

private noncomputable def laurentCoeffTensor (k : ℤ) : R[T;T⁻¹] ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ (laurentCoeffLinear (R := R) k).rTensor M

private theorem laurentCoeffTensor_tmul (k : ℤ) (f : R[T;T⁻¹]) (m : M) :
    laurentCoeffTensor (R := R) (M := M) k (f ⊗ₜ[R] m) = f.coeff k • m := rfl

/-- Over any commutative semiring `R`, `tateDiff b B` squares to zero iff `(b, B)` is a mixed
pair. -/
@[grind =]
theorem tateDiff_sq_eq_zero_iff {b B : Module.End R M} :
    tateDiff b B * tateDiff b B = 0 ↔ IsMixedPair b B := by
  refine ⟨fun h ↦ ?_, tateDiff_sq_eq_zero⟩
  have htmul : ∀ m : M, (1 : R[T;T⁻¹]) ⊗ₜ[R] b (b m) +
      ((LaurentPolynomial.T 1 : R[T;T⁻¹]) ⊗ₜ[R] b (B m) +
        (LaurentPolynomial.T 1 : R[T;T⁻¹]) ⊗ₜ[R] B (b m)) +
      (LaurentPolynomial.T 2 : R[T;T⁻¹]) ⊗ₜ[R] B (B m) = 0 := fun m ↦ by
    have hm := DFunLike.congr_fun h (1 ⊗ₜ[R] m)
    rw [tateDiff_mul_self] at hm
    simpa [TensorProduct.smul_tmul', mul_one, baseChange_tmul, LinearMap.add_apply,
      mul_apply_eq_comp] using hm
  refine ⟨?_, ?_, ?_⟩
  · ext m
    simpa [laurentCoeffTensor_tmul, map_add, ← LaurentPolynomial.T_zero] using
      congrArg (laurentCoeffTensor (R := R) (M := M) 0) (htmul m)
  · ext m
    simpa [laurentCoeffTensor_tmul, map_add, ← LaurentPolynomial.T_zero] using
      congrArg (laurentCoeffTensor (R := R) (M := M) 2) (htmul m)
  · ext m
    simpa [laurentCoeffTensor_tmul, map_add, ← LaurentPolynomial.T_zero] using
      congrArg (laurentCoeffTensor (R := R) (M := M) 1) (htmul m)

variable (R M) in
/-- Scalar-extension map `R[X] ⊗[R] M →ₗ[R] R[T;T⁻¹] ⊗[R] M` induced by
`Polynomial.toLaurentAlg`. -/
noncomputable def toLaurentTensor : R[X] ⊗[R] M →ₗ[R] R[T;T⁻¹] ⊗[R] M :=
  Polynomial.toLaurentAlg.toLinearMap.rTensor M

/-- Definitional equality unfolding `LinearMap.toLaurentTensor`. -/
theorem toLaurentTensor_def :
    toLaurentTensor R M = Polynomial.toLaurentAlg.toLinearMap.rTensor M := rfl

@[simp, grind =]
theorem toLaurentTensor_tmul (p : R[X]) (m : M) :
    toLaurentTensor R M (p ⊗ₜ[R] m) = Polynomial.toLaurent p ⊗ₜ[R] m := rfl

/-- `toLaurentTensor` is semilinear with respect to `Polynomial.toLaurent`. -/
theorem toLaurentTensor_smul (p : R[X]) (x : R[X] ⊗[R] M) :
    toLaurentTensor R M (p • x) = Polynomial.toLaurent p • toLaurentTensor R M x := by
  induction x using TensorProduct.inductionOn with
  | tmul q m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- Scalar extension `toLaurentTensor` intertwines `equivariantDiff` with `tateDiff`. -/
theorem tateDiff_comp_toLaurentTensor (b B : Module.End R M) :
    (tateDiff b B).restrictScalars R ∘ₗ toLaurentTensor R M =
      toLaurentTensor R M ∘ₗ (equivariantDiff b B).restrictScalars R := by
  apply TensorProduct.ext'; intro p m; simp

@[simp]
theorem tateDiff_toLaurentTensor (b B : Module.End R M) (x : R[X] ⊗[R] M) :
    tateDiff b B (toLaurentTensor R M x) = toLaurentTensor R M (equivariantDiff b B x) :=
  DFunLike.congr_fun (tateDiff_comp_toLaurentTensor b B) x

/-- Kassel / $\Omega$-background rescaled differential `T (-1) • tateDiff b B`. -/
noncomputable def kasselRescaledDiff (b B : Module.End R M) :
    Module.End R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] M) :=
  (LaurentPolynomial.T (-1 : ℤ) : R[T;T⁻¹]) • tateDiff b B

/-- Definitional equality unfolding `LinearMap.kasselRescaledDiff`. -/
theorem kasselRescaledDiff_def (b B : Module.End R M) :
    kasselRescaledDiff b B = (LaurentPolynomial.T (-1 : ℤ) : R[T;T⁻¹]) • tateDiff b B := rfl

/-- Explicit expansion `kasselRescaledDiff b B = B + T (-1) • b` after rescaling by `u⁻¹`. -/
theorem kasselRescaledDiff_eq (b B : Module.End R M) :
    kasselRescaledDiff b B =
      B.baseChange R[T;T⁻¹] +
        (LaurentPolynomial.T (-1 : ℤ) : R[T;T⁻¹]) • b.baseChange R[T;T⁻¹] := by
  rw [kasselRescaledDiff_def, tateDiff_def, smul_add, smul_smul, ← LaurentPolynomial.T_add]
  simp [add_comm]

@[simp]
theorem T_one_smul_kasselRescaledDiff (b B : Module.End R M) :
    (LaurentPolynomial.T 1 : R[T;T⁻¹]) • kasselRescaledDiff b B = tateDiff b B := by
  rw [kasselRescaledDiff_def, smul_smul, ← LaurentPolynomial.T_add]; simp

@[simp, grind =]
theorem kasselRescaledDiff_apply_tmul (b B : Module.End R M) (f : R[T;T⁻¹]) (m : M) :
    kasselRescaledDiff b B (f ⊗ₜ[R] m) =
      f ⊗ₜ[R] B m + (LaurentPolynomial.T (-1 : ℤ) * f) ⊗ₜ[R] b m := by
  rw [kasselRescaledDiff_eq]; simp [TensorProduct.smul_tmul']

/-- If `(b, B)` is a mixed pair, then `kasselRescaledDiff b B` squares to zero. -/
theorem kasselRescaledDiff_sq_eq_zero {b B : Module.End R M} (h : IsMixedPair b B) :
    kasselRescaledDiff b B * kasselRescaledDiff b B = 0 := by
  rw [kasselRescaledDiff_def, smul_mul_assoc, mul_smul_comm, tateDiff_sq_eq_zero h, smul_zero,
    smul_zero]

/-- `kasselRescaledDiff b B` squares to zero iff `(b, B)` is a mixed pair. -/
@[grind =]
theorem kasselRescaledDiff_sq_eq_zero_iff {b B : Module.End R M} :
    kasselRescaledDiff b B * kasselRescaledDiff b B = 0 ↔ IsMixedPair b B := by
  refine ⟨fun h ↦ tateDiff_sq_eq_zero_iff.mp ?_, kasselRescaledDiff_sq_eq_zero⟩
  rw [← T_one_smul_kasselRescaledDiff b B, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]

variable (R M) in
/-- Involutive `R`-linear automorphism of `R[T;T⁻¹] ⊗[R] M` induced by `LaurentPolynomial.invert`
(`T n ↦ T (-n)`). -/
noncomputable def laurentInvertTensor : (R[T;T⁻¹] ⊗[R] M) ≃ₗ[R] (R[T;T⁻¹] ⊗[R] M) :=
  (LaurentPolynomial.invert (R := R)).toLinearEquiv.rTensor M

/-- Definitional equality unfolding `LinearMap.laurentInvertTensor`. -/
theorem laurentInvertTensor_def :
    laurentInvertTensor R M = (LaurentPolynomial.invert (R := R)).toLinearEquiv.rTensor M := rfl

@[simp, grind =]
theorem laurentInvertTensor_tmul (f : R[T;T⁻¹]) (m : M) :
    laurentInvertTensor R M (f ⊗ₜ[R] m) = LaurentPolynomial.invert f ⊗ₜ[R] m := rfl

@[simp]
theorem laurentInvertTensor_symm : (laurentInvertTensor R M).symm = laurentInvertTensor R M := by
  apply LinearEquiv.toLinearMap_injective; apply TensorProduct.ext'; intro _ _; rfl

/-- Semilinearity of `laurentInvertTensor` with respect to `LaurentPolynomial.invert`. -/
theorem laurentInvertTensor_smul (g : R[T;T⁻¹]) (x : R[T;T⁻¹] ⊗[R] M) :
    laurentInvertTensor R M (g • x) = LaurentPolynomial.invert g • laurentInvertTensor R M x := by
  induction x using TensorProduct.inductionOn with
  | tmul f m => simp [TensorProduct.smul_tmul', map_mul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- Laurent inversion `u ↦ u⁻¹` swaps `tateDiff b B` (`b + u B`) into `kasselRescaledDiff B b`
(`b + u⁻¹ B = u⁻¹ (B + u b)`). -/
@[simp]
theorem laurentInvertTensor_tateDiff (b B : Module.End R M) (x : R[T;T⁻¹] ⊗[R] M) :
    laurentInvertTensor R M (tateDiff b B x) =
      kasselRescaledDiff B b (laurentInvertTensor R M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f m => simp [tateDiff_apply_tmul, kasselRescaledDiff_apply_tmul, map_add, map_mul]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Laurent inversion `u ↦ u⁻¹` swaps `kasselRescaledDiff b B` into `tateDiff B b`. -/
@[simp]
theorem laurentInvertTensor_kasselRescaledDiff (b B : Module.End R M) (x : R[T;T⁻¹] ⊗[R] M) :
    laurentInvertTensor R M (kasselRescaledDiff b B x) =
      tateDiff B b (laurentInvertTensor R M x) := by
  have hinv : ∀ z : R[T;T⁻¹] ⊗[R] M,
      laurentInvertTensor R M (laurentInvertTensor R M z) = z := fun z ↦ by
    simpa [laurentInvertTensor_symm] using (laurentInvertTensor R M).apply_symm_apply z
  have h := congrArg (laurentInvertTensor R M)
    (laurentInvertTensor_tateDiff (R := R) (M := M) B b (laurentInvertTensor R M x))
  rw [hinv, hinv] at h; exact h.symm

/-- Conjugation form of the duality swapping `tateDiff b B` and `kasselRescaledDiff B b`. -/
theorem conj_laurentInvertTensor_tateDiff (b B : Module.End R M) :
    (laurentInvertTensor R M).conj ((tateDiff b B).restrictScalars R) =
      (kasselRescaledDiff B b).restrictScalars R := by
  apply TensorProduct.ext'; intro f m
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    laurentInvertTensor_symm, laurentInvertTensor_tmul, LinearMap.restrictScalars_apply,
    laurentInvertTensor_tateDiff]
  rw [LaurentPolynomial.involutive_invert f]

end CommSemiring

end LinearMap

/-! ### 4. Algebraic Tate Localization and `u`-Torsion Vanishing -/

namespace Polynomial

section UTorsionSemiring

/-- A `Polynomial R`-module `N` (`[CommSemiring R]`, `[AddCommMonoid N]`) is *`u`-torsion*
(where `u = Polynomial.X`) if every element of `N` is annihilated by some power `X ^ n`. -/
def IsUTorsion (R : Type uR) [CommSemiring R] (N : Type uN) [AddCommMonoid N]
    [Module R[X] N] : Prop :=
  ∀ x : N, ∃ n : ℕ, (X : R[X]) ^ n • x = 0

variable {R : Type uR} [CommSemiring R]

/-- Definitional equality unfolding `Polynomial.IsUTorsion`. -/
theorem isUTorsion_def (N : Type uN) [AddCommMonoid N] [Module R[X] N] :
    IsUTorsion R N = (∀ x : N, ∃ n : ℕ, (X : R[X]) ^ n • x = 0) := rfl

@[grind =]
theorem isUTorsion_iff {N : Type uN} [AddCommMonoid N] [Module R[X] N] :
    IsUTorsion R N ↔ ∀ x : N, ∃ n : ℕ, (X : R[X]) ^ n • x = 0 := Iff.rfl

/-- Every subsingleton `R[X]`-module is `u`-torsion. -/
theorem isUTorsion_of_subsingleton {N : Type uN} [AddCommMonoid N] [Module R[X] N]
    [Subsingleton N] : IsUTorsion R N := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

namespace IsUTorsion

variable {N : Type uN} {P : Type uP} [AddCommMonoid N] [Module R[X] N]
  [AddCommMonoid P] [Module R[X] P]

/-- Every submodule of a `u`-torsion `R[X]`-module is `u`-torsion. -/
theorem submodule (h : IsUTorsion R N) (p : Submodule R[X] N) : IsUTorsion R p := by
  intro ⟨x, _⟩; obtain ⟨n, hn⟩ := h x; exact ⟨n, Subtype.ext hn⟩

/-- Every surjective image of a `u`-torsion `R[X]`-module is `u`-torsion. -/
theorem of_surjective {f : N →ₗ[R[X]] P} (hf : Function.Surjective f) (h : IsUTorsion R N) :
    IsUTorsion R P := by
  intro y; obtain ⟨x, rfl⟩ := hf y; obtain ⟨n, hn⟩ := h x
  exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

/-- Any `R[X]`-module embedding into a `u`-torsion module is `u`-torsion. -/
theorem of_injective {f : N →ₗ[R[X]] P} (hf : Function.Injective f) (h : IsUTorsion R P) :
    IsUTorsion R N := by
  intro x; obtain ⟨n, hn⟩ := h (f x); exact ⟨n, hf (by rw [map_smul, hn, map_zero])⟩

/-- Binary product of `u`-torsion `R[X]`-modules is `u`-torsion. -/
theorem prod (hN : IsUTorsion R N) (hP : IsUTorsion R P) : IsUTorsion R (N × P) := by
  intro ⟨x, y⟩; obtain ⟨n, hn⟩ := hN x; obtain ⟨m, hm⟩ := hP y
  refine ⟨max n m, Prod.ext ?_ ?_⟩
  · have hle : max n m = (max n m - n) + n := (Nat.sub_add_cancel (le_max_left n m)).symm
    rw [Prod.smul_fst, Prod.fst_zero, hle, pow_add, mul_smul, hn, smul_zero]
  · have hle : max n m = (max n m - m) + m := (Nat.sub_add_cancel (le_max_right n m)).symm
    rw [Prod.smul_snd, Prod.snd_zero, hle, pow_add, mul_smul, hm, smul_zero]

/-- `IsUTorsion` is invariant under `R[X]`-linear equivalences. -/
theorem linearEquiv_iff (e : N ≃ₗ[R[X]] P) : IsUTorsion R N ↔ IsUTorsion R P :=
  ⟨of_surjective (f := e.toLinearMap) e.surjective,
    of_injective (f := e.toLinearMap) e.injective⟩

end IsUTorsion

@[simp, grind =]
theorem isUTorsion_prod_iff {N : Type uN} {P : Type uP} [AddCommMonoid N] [Module R[X] N]
    [AddCommMonoid P] [Module R[X] P] :
    IsUTorsion R (N × P) ↔ IsUTorsion R N ∧ IsUTorsion R P :=
  ⟨fun h ↦ ⟨h.of_surjective (f := LinearMap.fst R[X] N P) Prod.fst_surjective,
    h.of_surjective (f := LinearMap.snd R[X] N P) Prod.snd_surjective⟩,
    fun ⟨hN, hP⟩ ↦ hN.prod hP⟩

end UTorsionSemiring

section LocalizationAlgEquiv

variable (R : Type uR) [CommSemiring R]

/-- Canonical `R[X]`-algebra equivalence `Localization.Away (X : R[X]) ≃ₐ[R[X]] R[T;T⁻¹]`
(via Mathlib's `LaurentPolynomial.isLocalization` instance). -/
noncomputable def localizationAwayXAlgEquivLaurent :
    Localization.Away (X : R[X]) ≃ₐ[R[X]] R[T;T⁻¹] :=
  Localization.algEquiv (Submonoid.powers (X : R[X])) R[T;T⁻¹]

/-- Definitional equality unfolding `Polynomial.localizationAwayXAlgEquivLaurent`. -/
theorem localizationAwayXAlgEquivLaurent_def :
    localizationAwayXAlgEquivLaurent R =
      Localization.algEquiv (Submonoid.powers (X : R[X])) R[T;T⁻¹] := rfl

@[grind =]
theorem localizationAwayXAlgEquivLaurent_algebraMap (p : R[X]) :
    localizationAwayXAlgEquivLaurent R (algebraMap R[X] (Localization.Away (X : R[X])) p) =
      toLaurent p := by rw [localizationAwayXAlgEquivLaurent_def, AlgEquiv.commutes]; rfl

@[simp]
theorem localizationAwayXAlgEquivLaurent_mk'_one_X :
    localizationAwayXAlgEquivLaurent R
        (IsLocalization.mk' (Localization.Away (X : R[X])) 1
          (⟨X, 1, pow_one _⟩ : Submonoid.powers (X : R[X]))) =
      LaurentPolynomial.T (-1 : ℤ) := by
  rw [localizationAwayXAlgEquivLaurent_def, Localization.algEquiv_mk']
  exact LaurentPolynomial.mk'_one_X

@[simp]
theorem localizationAwayXAlgEquivLaurent_mk' (p : R[X]) (n : ℕ) :
    localizationAwayXAlgEquivLaurent R
        (IsLocalization.mk' (Localization.Away (X : R[X])) p
          (⟨X ^ n, n, rfl⟩ : Submonoid.powers (X : R[X]))) =
      toLaurent p * LaurentPolynomial.T (-n : ℤ) := by
  rw [localizationAwayXAlgEquivLaurent_def, Localization.algEquiv_mk']
  exact LaurentPolynomial.mk'_eq p n

/-- Explicit `R`-algebra structure on `Localization.Away (X : R[X])` obtained via
`R → R[X] → Localization.Away X` (kept non-instance to avoid `ℕ`/`ℤ` algebra diamonds). -/
@[instance_reducible]
noncomputable def localizationAwayXAlgebra : Algebra R (Localization.Away (X : R[X])) :=
  Algebra.compHom (Localization.Away (X : R[X])) (algebraMap R R[X])

/-- Explicit `R`-algebra equivalence `Localization.Away (X : R[X]) ≃ₐ[R] R[T;T⁻¹]` for any
`R`-algebra structure whose `algebraMap` factors through `R → R[X] → Localization.Away X`. -/
noncomputable def localizationAwayXEquivLaurent [Algebra R (Localization.Away (X : R[X]))]
    (hmap : ∀ r : R, algebraMap R (Localization.Away (X : R[X])) r =
      algebraMap R[X] (Localization.Away (X : R[X])) (C r)) :
    Localization.Away (X : R[X]) ≃ₐ[R] R[T;T⁻¹] where
  toRingEquiv := (localizationAwayXAlgEquivLaurent R).toRingEquiv
  commutes' r := by
    change localizationAwayXAlgEquivLaurent R (algebraMap R (Localization.Away (X : R[X])) r) =
      LaurentPolynomial.C r
    rw [hmap r, localizationAwayXAlgEquivLaurent_algebraMap, toLaurent_C]

@[simp]
theorem localizationAwayXEquivLaurent_apply [Algebra R (Localization.Away (X : R[X]))]
    (hmap : ∀ r : R, algebraMap R (Localization.Away (X : R[X])) r =
      algebraMap R[X] (Localization.Away (X : R[X])) (C r))
    (x : Localization.Away (X : R[X])) :
    localizationAwayXEquivLaurent R hmap x = localizationAwayXAlgEquivLaurent R x := rfl

/-- The canonical `R`-algebra structure `localizationAwayXAlgebra R` satisfies `hmap`. -/
theorem localizationAwayXAlgebra_map (r : R) :
    (localizationAwayXAlgebra R).algebraMap r =
      algebraMap R[X] (Localization.Away (X : R[X])) (C r) := rfl

/-- Concrete `R`-algebra equivalence using `localizationAwayXAlgebra R` directly. -/
noncomputable def localizationAwayXEquivLaurentOfAlgebra :
    let _ := localizationAwayXAlgebra R
    Localization.Away (X : R[X]) ≃ₐ[R] R[T;T⁻¹] :=
  let _ := localizationAwayXAlgebra R
  localizationAwayXEquivLaurent R (localizationAwayXAlgebra_map R)

end LocalizationAlgEquiv

section UTorsionRing

variable {R : Type uR} [CommRing R]

/-- Every quotient of a `u`-torsion `R[X]`-module is `u`-torsion. -/
theorem IsUTorsion.quotient {N : Type uN} [AddCommGroup N] [Module R[X] N]
    (h : IsUTorsion R N) (p : Submodule R[X] N) : IsUTorsion R (N ⧸ p) :=
  h.of_surjective (f := p.mkQ) (Submodule.mkQ_surjective p)

/-- **Algebraic Tate Vanishing Theorem**: inverting `u = X` annihilates an `R[X]`-module `N` iff
`N` is `u`-torsion. -/
theorem subsingleton_localizedModule_iff_isUTorsion (N : Type uN) [AddCommMonoid N]
    [Module R[X] N] :
    Subsingleton (LocalizedModule (Submonoid.powers (X : R[X])) N) ↔ IsUTorsion R N := by
  rw [LocalizedModule.subsingleton_iff, isUTorsion_iff]
  exact ⟨fun h x ↦ by obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h x; exact ⟨n, hn⟩,
    fun h x ↦ by obtain ⟨n, hn⟩ := h x; exact ⟨X ^ n, ⟨n, rfl⟩, hn⟩⟩

/-- Contrapositive form of algebraic Tate vanishing. -/
theorem nontrivial_localizedModule_iff_not_isUTorsion (N : Type uN) [AddCommMonoid N]
    [Module R[X] N] :
    Nontrivial (LocalizedModule (Submonoid.powers (X : R[X])) N) ↔ ¬ IsUTorsion R N := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_localizedModule_iff_isUTorsion]

/-- General `IsLocalizedModule.Away` form of the algebraic Tate vanishing theorem. -/
theorem isLocalizedModule_subsingleton_iff_isUTorsion {N : Type uN} {N' : Type uP}
    [AddCommMonoid N] [Module R[X] N] [AddCommMonoid N'] [Module R[X] N']
    (f : N →ₗ[R[X]] N') [IsLocalizedModule.Away (X : R[X]) f] :
    Subsingleton N' ↔ IsUTorsion R N := by
  rw [IsLocalizedModule.subsingleton_iff (Submonoid.powers (X : R[X])) f, isUTorsion_iff]
  exact ⟨fun h x ↦ by obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h x; exact ⟨n, hn⟩,
    fun h x ↦ by obtain ⟨n, hn⟩ := h x; exact ⟨X ^ n, ⟨n, rfl⟩, hn⟩⟩

/-- For every `n : ℕ`, the cyclic quotient `R[X] ⧸ (X ^ n)` is `u`-torsion. -/
theorem isUTorsion_quotient_span_X_pow (n : ℕ) :
    IsUTorsion R (R[X] ⧸ Ideal.span {(X : R[X]) ^ n}) := by
  intro x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; refine ⟨n, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ n}) ((X : R[X]) ^ n * p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right p _ (Ideal.subset_span (Set.mem_singleton _))

/-- Over any nontrivial commutative ring `R` and `n ≥ 1`, `R[X] ⧸ (X ^ n)` is nontrivial. -/
theorem nontrivial_quotient_span_X_pow [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (R[X] ⧸ Ideal.span {(X : R[X]) ^ n}) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have hmem : (1 : R[X]) ∈ Ideal.span {(X : R[X]) ^ n} := by rwa [← Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hev := congrArg (eval (0 : R)) hq
  simp [eval_mul, eval_pow, zero_pow (Nat.one_le_iff_ne_zero.mp hn)] at hev

/-- Over any commutative ring `R`, the Tate localization of `R[X] ⧸ (X ^ n)` vanishes. -/
theorem subsingleton_localizedModule_quotient_span_X_pow (n : ℕ) :
    Subsingleton
      (LocalizedModule (Submonoid.powers (X : R[X])) (R[X] ⧸ Ideal.span {(X : R[X]) ^ n})) :=
  (subsingleton_localizedModule_iff_isUTorsion _).mpr (isUTorsion_quotient_span_X_pow n)

/-- Over any nontrivial commutative ring `R`, the free module `R[X]` is not `u`-torsion. -/
theorem not_isUTorsion_self [Nontrivial R] : ¬ IsUTorsion R R[X] := by
  intro h; obtain ⟨n, hn⟩ := h 1; simp only [smul_eq_mul, mul_one] at hn
  have hc := congrArg (fun p : R[X] ↦ p.coeff n) hn
  simp [coeff_X_pow] at hc

/-- Over any nontrivial commutative ring `R`, the Tate localization of `R[X]` away from `X` is
nontrivial. -/
theorem nontrivial_localizedModule_self [Nontrivial R] :
    Nontrivial (LocalizedModule (Submonoid.powers (X : R[X])) R[X]) :=
  (nontrivial_localizedModule_iff_not_isUTorsion R[X]).mpr not_isUTorsion_self

end UTorsionRing

end Polynomial

/-! ### 5. Two-Periodic Complex Bridge and Exterior Algebra Witnesses -/

namespace LinearMap

section TwoPeriodicComplex

open CategoryTheory

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]

/-- The 2-periodic complex in `ModuleCat R[T;T⁻¹]` indexed by `ComplexShape.up (ZMod 2)`
associated to a mixed pair `(b, B)` on `M`, placing `R[T;T⁻¹] ⊗[R] M` in degrees `0` and `1` with
differential `tateDiff b B`. -/
noncomputable def tatePeriodicComplex {b B : Module.End R M} (h : IsMixedPair b B) :
    HomologicalComplex (ModuleCat.{max uR uM} R[T;T⁻¹]) (ComplexShape.up (ZMod 2)) where
  X _ := ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] M)
  d i j := if i + 1 = j then ModuleCat.ofHom (tateDiff b B) else 0
  shape i j hij := by simp only [ComplexShape.up_Rel] at hij; simp [hij]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk; simp only [hij, hjk, ↓reduceIte]
    exact ModuleCat.hom_ext (tateDiff_sq_eq_zero h)

@[simp]
theorem tatePeriodicComplex_X {b B : Module.End R M} (h : IsMixedPair b B) (i : ZMod 2) :
    (tatePeriodicComplex h).X i = ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] M) := rfl

@[simp]
theorem tatePeriodicComplex_d_of_eq {b B : Module.End R M} (h : IsMixedPair b B)
    {i j : ZMod 2} (hij : i + 1 = j) :
    (tatePeriodicComplex h).d i j = ModuleCat.ofHom (tateDiff b B) := by
  simp [tatePeriodicComplex, hij]

@[grind =]
theorem tatePeriodicComplex_d_zero_one {b B : Module.End R M} (h : IsMixedPair b B) :
    (tatePeriodicComplex h).d 0 1 = ModuleCat.ofHom (tateDiff b B) :=
  tatePeriodicComplex_d_of_eq h (by decide)

@[simp]
theorem tatePeriodicComplex_d_one_zero {b B : Module.End R M} (h : IsMixedPair b B) :
    (tatePeriodicComplex h).d 1 0 = ModuleCat.ofHom (tateDiff b B) :=
  tatePeriodicComplex_d_of_eq h (by decide)

@[grind =]
theorem tatePeriodicComplex_d_self {b B : Module.End R M} (h : IsMixedPair b B) (i : ZMod 2) :
    (tatePeriodicComplex h).d i i = 0 := by
  apply HomologicalComplex.shape; intro hrel; simp only [ComplexShape.up_Rel] at hrel
  exact absurd (add_left_cancel (hrel.trans (add_zero i).symm)) (by decide)

/-- The 2-periodic complex in `ModuleCat R[T;T⁻¹]` equipped with `kasselRescaledDiff b B`. -/
noncomputable def kasselPeriodicComplex {b B : Module.End R M} (h : IsMixedPair b B) :
    HomologicalComplex (ModuleCat.{max uR uM} R[T;T⁻¹]) (ComplexShape.up (ZMod 2)) where
  X _ := ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] M)
  d i j := if i + 1 = j then ModuleCat.ofHom (kasselRescaledDiff b B) else 0
  shape i j hij := by simp only [ComplexShape.up_Rel] at hij; simp [hij]
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk; simp only [hij, hjk, ↓reduceIte]
    exact ModuleCat.hom_ext (kasselRescaledDiff_sq_eq_zero h)

@[simp]
theorem kasselPeriodicComplex_d_of_eq {b B : Module.End R M} (h : IsMixedPair b B)
    {i j : ZMod 2} (hij : i + 1 = j) :
    (kasselPeriodicComplex h).d i j = ModuleCat.ofHom (kasselRescaledDiff b B) := by
  simp [kasselPeriodicComplex, hij]

/-- Functoriality of `tatePeriodicComplex` for an `R`-linear map `f : M →ₗ[R] M'` intertwining two
mixed pairs `(bM, BM)` and `(bN, BN)`. -/
noncomputable def tatePeriodicComplexMap {M' : Type uM} [AddCommGroup M'] [Module R M']
    {bM BM : Module.End R M} {bN BN : Module.End R M'}
    (hM : IsMixedPair bM BM) (hN : IsMixedPair bN BN)
    (f : M →ₗ[R] M') (hb : f ∘ₗ bM = bN ∘ₗ f) (hB : f ∘ₗ BM = BN ∘ₗ f) :
    tatePeriodicComplex hM ⟶ tatePeriodicComplex hN where
  f _ := ModuleCat.ofHom (f.baseChange R[T;T⁻¹])
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; simp only [tatePeriodicComplex_d_of_eq _ hij]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    induction x using TensorProduct.inductionOn with
    | tmul p m =>
        have hbm : f (bM m) = bN (f m) := DFunLike.congr_fun hb m
        have hBm : f (BM m) = BN (f m) := DFunLike.congr_fun hB m
        change tateDiff bN BN (f.baseChange R[T;T⁻¹] (p ⊗ₜ[R] m)) =
          f.baseChange R[T;T⁻¹] (tateDiff bM BM (p ⊗ₜ[R] m))
        simp [tateDiff_apply_tmul, map_add, hbm, hBm]
    | add x y hx hy =>
        change tateDiff bN BN (f.baseChange R[T;T⁻¹] (x + y)) =
          f.baseChange R[T;T⁻¹] (tateDiff bM BM (x + y))
        simp only [map_add]; exact congrArg₂ (· + ·) hx hy

@[simp]
theorem tatePeriodicComplexMap_f {M' : Type uM} [AddCommGroup M'] [Module R M']
    {bM BM : Module.End R M} {bN BN : Module.End R M'}
    (hM : IsMixedPair bM BM) (hN : IsMixedPair bN BN)
    (f : M →ₗ[R] M') (hb : f ∘ₗ bM = bN ∘ₗ f) (hB : f ∘ₗ BM = BN ∘ₗ f) (i : ZMod 2) :
    (tatePeriodicComplexMap hM hN f hb hB).f i = ModuleCat.ofHom (f.baseChange R[T;T⁻¹]) := rfl

end TwoPeriodicComplex

section ExteriorWitnesses

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left multiplication by the degree-1 generator `ExteriorAlgebra.ι R x` on
`ExteriorAlgebra R M`. -/
def exteriorMulLeft (x : M) : Module.End R (ExteriorAlgebra R M) :=
  LinearMap.mulLeft R (ExteriorAlgebra.ι R x)

/-- Definitional equality unfolding `LinearMap.exteriorMulLeft`. -/
theorem exteriorMulLeft_def (x : M) :
    exteriorMulLeft (R := R) x = LinearMap.mulLeft R (ExteriorAlgebra.ι R x) := rfl

@[simp, grind =]
theorem exteriorMulLeft_apply (x : M) (a : ExteriorAlgebra R M) :
    exteriorMulLeft (R := R) x a = ExteriorAlgebra.ι R x * a := rfl

theorem exteriorMulLeft_sq_eq_zero (x : M) :
    exteriorMulLeft (R := R) x * exteriorMulLeft (R := R) x = 0 := by
  ext a; simp [mul_apply_eq_comp, ← mul_assoc]

/-- Any two degree-1 generators `ι R x` and `ι R y` induce a mixed pair by left multiplication on
`ExteriorAlgebra R M`. -/
theorem isMixedPair_exteriorMulLeft (x y : M) :
    IsMixedPair (exteriorMulLeft (R := R) x) (exteriorMulLeft (R := R) y) := by
  refine ⟨exteriorMulLeft_sq_eq_zero x, exteriorMulLeft_sq_eq_zero y, ?_⟩
  ext a; simp [LinearMap.add_apply, mul_apply_eq_comp, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap]

@[simp, grind =]
theorem exteriorMulLeft_eq_zero_iff (x : M) : exteriorMulLeft (R := R) x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext a; simp⟩
  have h1 := DFunLike.congr_fun h (1 : ExteriorAlgebra R M)
  simp only [exteriorMulLeft_apply, mul_one, LinearMap.zero_apply] at h1
  exact (ExteriorAlgebra.ι_eq_zero_iff x).mp h1

variable (R) in
/-- Canonical `k[v]` differential `B = mulLeft v` on `ExteriorAlgebra R R` where
`v = ExteriorAlgebra.ι R (1 : R)`. -/
def exteriorMulV : Module.End R (ExteriorAlgebra R R) := exteriorMulLeft (R := R) (1 : R)

/-- Definitional equality unfolding `LinearMap.exteriorMulV`. -/
theorem exteriorMulV_def :
    exteriorMulV R = LinearMap.mulLeft R (ExteriorAlgebra.ι R (1 : R)) := rfl

@[simp, grind =]
theorem exteriorMulV_apply (a : ExteriorAlgebra R R) :
    exteriorMulV R a = ExteriorAlgebra.ι R (1 : R) * a := rfl

theorem exteriorMulV_sq_eq_zero : exteriorMulV R * exteriorMulV R = 0 :=
  exteriorMulLeft_sq_eq_zero (R := R) (1 : R)

/-- Canonical `k[v]` mixed-pair witness: `(0, mulLeft v)` on `ExteriorAlgebra R R`. -/
theorem isMixedPair_exteriorMulV :
    IsMixedPair (0 : Module.End R (ExteriorAlgebra R R)) (exteriorMulV R) :=
  IsMixedPair.zero_left exteriorMulV_sq_eq_zero

/-- Over any nontrivial commutative ring `R`, `exteriorMulV R` is nonzero. -/
theorem exteriorMulV_ne_zero [Nontrivial R] : exteriorMulV R ≠ 0 := by
  rw [ne_eq, exteriorMulV, exteriorMulLeft_eq_zero_iff]; exact one_ne_zero

/-- Over any nontrivial commutative ring `R`, `ExteriorAlgebra R (R × R)` carries an explicit
mixed pair `(b, B)` with both `b ≠ 0` and `B ≠ 0`. -/
theorem exists_nontrivial_isMixedPair_both_ne_zero [Nontrivial R] :
    ∃ (b B : Module.End R (ExteriorAlgebra R (R × R))),
      IsMixedPair b B ∧ b ≠ 0 ∧ B ≠ 0 := by
  refine ⟨exteriorMulLeft (1, 0), exteriorMulLeft (0, 1),
    isMixedPair_exteriorMulLeft _ _, ?_, ?_⟩
  · rw [ne_eq, exteriorMulLeft_eq_zero_iff]; exact fun h ↦ one_ne_zero (congrArg Prod.fst h)
  · rw [ne_eq, exteriorMulLeft_eq_zero_iff]; exact fun h ↦ one_ne_zero (congrArg Prod.snd h)

end ExteriorWitnesses

section NegativeWitnesses

/-- Over any nontrivial semiring `R`, `(1, 0)` on `R` fails `IsMixedPair` since `1 * 1 ≠ 0`. -/
theorem not_isMixedPair_one_zero {R : Type uR} [Semiring R] [Nontrivial R] :
    ¬ IsMixedPair (1 : Module.End R R) (0 : Module.End R R) := by
  intro h
  have h1 := DFunLike.congr_fun h.1 (1 : R)
  simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- Concrete negative witness on `ℤ`: `(1, 0)` is not a mixed pair. -/
theorem not_isMixedPair_one_zero_int :
    ¬ IsMixedPair (1 : Module.End ℤ ℤ) (0 : Module.End ℤ ℤ) := not_isMixedPair_one_zero

variable (R : Type uR) [Semiring R]

private def upperShift : Module.End R (R × R) where
  toFun p := (p.2, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def lowerShift : Module.End R (R × R) where
  toFun p := (0, p.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Sharp negative witness separating anticommutation from square-zero: over any nontrivial
semiring `R`, the upper and lower shifts on `R × R` both square to zero yet satisfy
`b * B + B * b = 1 ≠ 0`, so they fail `IsMixedPair`. -/
theorem not_isMixedPair_prodShift [Nontrivial R] :
    ∃ (b B : Module.End R (R × R)),
      b * b = 0 ∧ B * B = 0 ∧ b * B + B * b = 1 ∧ ¬ IsMixedPair b B := by
  refine ⟨upperShift R, lowerShift R, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; rintro ⟨x, y⟩; simp [upperShift]
  · apply LinearMap.ext; rintro ⟨x, y⟩; simp [lowerShift]
  · apply LinearMap.ext; rintro ⟨x, y⟩; simp [upperShift, lowerShift]
  · intro h; have h1 := DFunLike.congr_fun h.2.2 (1, 0); simp [upperShift, lowerShift] at h1

end NegativeWitnesses

end LinearMap
