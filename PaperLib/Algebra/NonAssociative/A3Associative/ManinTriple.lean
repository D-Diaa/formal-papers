module

public import PaperLib.Algebra.NonAssociative.A3Associative.Coalgebra
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quadratic $A_3$-Associative Algebras and Manin Triples

This module develops invariant bilinear forms and quadratic $A_3$-associative algebras
(`IsInvariantBilin`, `IsQuadraticA3`), the adjoint--coadjoint representation equivalence along a
quadratic bilinear form, the double quadratic $A_3$-associative algebra on the coadjoint
semi-direct product (`coadjointDoublePairing`), the tensor form of invariant bilinear forms
(`tensorAdjointOp`, `IsInvariantTensor`, `IsSymmetricTensor`, `quadraticTensor`), Manin triples of
$A_3$-associative algebras (`IsManinTriple`, `bicrossedManinPairing`), their equivalence with
coadjoint matched pairs and $A_3$-associative bialgebras (`isStandardManinTriple_iff_isMatchedPair`,
`isStandardManinTriple_dualAlgebra_iff_isBialgebra`), and concrete positive and negative witnesses
on `AdmissibleEx213 ℚ` and `NonAbelianLie2D ℚ`.

## Main declarations

- Invariant bilinear forms and quadratic $A_3$-associative algebras:
  `PaperLib.A3Associative.IsInvariantBilin`, `PaperLib.A3Associative.isInvariantBilin_def`,
  `PaperLib.A3Associative.isInvariantBilin_iff`, `PaperLib.A3Associative.isInvariantBilin_zero`,
  `PaperLib.A3Associative.IsInvariantBilin.cyclic`,
  `PaperLib.A3Associative.IsInvariantBilin.cyclic_right`, `PaperLib.A3Associative.IsQuadraticA3`,
  `PaperLib.A3Associative.isQuadraticA3_def`, `PaperLib.A3Associative.isQuadraticA3_iff`,
  `PaperLib.A3Associative.isQuadraticA3_zero`,
  `PaperLib.A3Associative.IsQuadraticA3.isRepEquiv_adjoint_coadjoint`,
  `PaperLib.A3Associative.IsQuadraticA3.isRepEquiv_coadjoint_rep`.
- Double quadratic $A_3$-associative algebra: `PaperLib.A3Associative.coadjointDoublePairing`,
  `PaperLib.A3Associative.coadjointDoublePairing_def`,
  `PaperLib.A3Associative.coadjointDoublePairing_apply`,
  `PaperLib.A3Associative.coadjointDoublePairing_isSymm`,
  `PaperLib.A3Associative.coadjointDoublePairing_isInvariantBilin`,
  `PaperLib.A3Associative.coadjointDoublePairing_nondegenerate`,
  `PaperLib.A3Associative.coadjointDoublePairing_nondegenerate_of_reflexive`,
  `PaperLib.A3Associative.coadjointDoublePairing_isQuadraticA3`,
  `PaperLib.A3Associative.coadjointDoublePairing_isQuadraticA3_of_reflexive`.
- Tensor form of invariant bilinear forms: `PaperLib.A3Associative.tensorAdjointOp`,
  `PaperLib.A3Associative.tensorAdjointOp_def`, `PaperLib.A3Associative.tensorAdjointOp_apply`,
  `PaperLib.A3Associative.tensorAdjointOp_apply_tmul`, `PaperLib.A3Associative.IsInvariantTensor`,
  `PaperLib.A3Associative.isInvariantTensor_def`, `PaperLib.A3Associative.isInvariantTensor_iff`,
  `PaperLib.A3Associative.isInvariantTensor_zero`, `PaperLib.A3Associative.IsSymmetricTensor`,
  `PaperLib.A3Associative.isSymmetricTensor_def`, `PaperLib.A3Associative.isSymmetricTensor_iff`,
  `PaperLib.A3Associative.isSymmetricTensor_zero`, `PaperLib.A3Associative.quadraticTensor`,
  `PaperLib.A3Associative.quadraticTensor_def`,
  `PaperLib.A3Associative.dualDistrib_quadraticTensor`,
  `PaperLib.A3Associative.isQuadraticA3_iff_isSymmetricTensor_and_isInvariantTensor`.
- Manin triples and equivalence with matched pairs and bialgebras:
  `PaperLib.A3Associative.IsManinTriple`, `PaperLib.A3Associative.isManinTriple_def`,
  `PaperLib.A3Associative.isManinTriple_iff`, `PaperLib.A3Associative.bicrossedManinPairing`,
  `PaperLib.A3Associative.bicrossedManinPairing_def`,
  `PaperLib.A3Associative.bicrossedManinPairing_apply`,
  `PaperLib.A3Associative.bicrossedManinPairing_isSymm`,
  `PaperLib.A3Associative.bicrossedManinPairing_nondegenerate`,
  `PaperLib.A3Associative.bicrossedManinPairing_coadjoint_isInvariantBilin`,
  `PaperLib.A3Associative.IsManinTriple.isMatchedPair_of_pairing`,
  `PaperLib.A3Associative.isStandardManinTriple_iff_isMatchedPair`,
  `PaperLib.A3Associative.isStandardManinTriple_dualAlgebra_iff_isBialgebra`.
- Concrete witnesses: `PaperLib.A3Associative.admissibleEx213InvForm`,
  `PaperLib.A3Associative.admissibleEx213_invForm_isQuadraticA3`,
  `PaperLib.A3Associative.admissibleEx213_trivial_isManinTriple`,
  `PaperLib.A3Associative.nonAbelianLie2D_skewComul_isManinTriple`,
  `PaperLib.A3Associative.admissibleEx213EuclForm`,
  `PaperLib.A3Associative.admissibleEx213_euclForm_not_isQuadraticA3`.
-/

open scoped TensorProduct

public section

namespace PaperLib.A3Associative

private lemma bilin_symm_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B : M →ₗ[R] M →ₗ[R] R} (hSymm : B.IsSymm) (x y : M) : B x y = B y x := by
  simpa only [RingHom.id_apply] using hSymm.eq x y

/-! ### 1. Invariant Bilinear Forms and Quadratic $A_3$-Associative Algebras -/

section InvariantBilin
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-bilinear form `B : A →ₗ[R] A →ₗ[R] R` on `A` is *invariant* if
`B (x * y) z = B x (y * z)` for all `x, y, z : A`. -/
@[expose] def IsInvariantBilin (B : A →ₗ[R] A →ₗ[R] R) : Prop :=
  ∀ x y z : A, B (x * y) z = B x (y * z)

/-- Definitional formula for `A3Associative.IsInvariantBilin`. -/
theorem isInvariantBilin_def (B : A →ₗ[R] A →ₗ[R] R) :
    IsInvariantBilin B = (∀ x y z : A, B (x * y) z = B x (y * z)) := rfl

@[grind =] theorem isInvariantBilin_iff {B : A →ₗ[R] A →ₗ[R] R} :
    IsInvariantBilin B ↔ ∀ x y z : A, B (x * y) z = B x (y * z) := Iff.rfl

/-- Pointwise evaluation of `IsInvariantBilin`. -/
theorem IsInvariantBilin.apply {B : A →ₗ[R] A →ₗ[R] R} (h : IsInvariantBilin B) (x y z : A) :
    B (x * y) z = B x (y * z) := h x y z

/-- The zero bilinear form is invariant. -/
theorem isInvariantBilin_zero : IsInvariantBilin (0 : A →ₗ[R] A →ₗ[R] R) := fun _ _ _ ↦ rfl

/-- Sum of invariant bilinear forms is invariant. -/
theorem IsInvariantBilin.add {B₁ B₂ : A →ₗ[R] A →ₗ[R] R} (h₁ : IsInvariantBilin B₁)
    (h₂ : IsInvariantBilin B₂) : IsInvariantBilin (B₁ + B₂) := fun x y z ↦ by
  simp only [LinearMap.add_apply, h₁ x y z, h₂ x y z]

/-- Scalar multiple of an invariant bilinear form is invariant. -/
theorem IsInvariantBilin.smul (c : R) {B : A →ₗ[R] A →ₗ[R] R} (h : IsInvariantBilin B) :
    IsInvariantBilin (c • B) := fun x y z ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, h x y z]

/-- Cyclic invariance `B (x * y) z = B (y * z) x` of a symmetric invariant bilinear form. -/
theorem IsInvariantBilin.cyclic {B : A →ₗ[R] A →ₗ[R] R} (h : IsInvariantBilin B)
    (hSymm : B.IsSymm) (x y z : A) : B (x * y) z = B (y * z) x := by
  rw [bilin_symm_eq hSymm (x * y) z, ← h z x y, bilin_symm_eq hSymm (z * x) y, ← h y z x]

/-- Right-rotated cyclic invariance `B (x * y) z = B y (z * x)` of a symmetric invariant bilinear
form. -/
theorem IsInvariantBilin.cyclic_right {B : A →ₗ[R] A →ₗ[R] R} (h : IsInvariantBilin B)
    (hSymm : B.IsSymm) (x y z : A) : B (x * y) z = B y (z * x) := by
  rw [bilin_symm_eq hSymm (x * y) z, ← h z x y, bilin_symm_eq hSymm (z * x) y]

end InvariantBilin

section QuadraticA3
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- A bilinear form `B : A →ₗ[R] A →ₗ[R] R` defines a *quadratic $A_3$-associative algebra* on
`A` if `A` is $A_3$-associative and `B` is symmetric, nondegenerate, and invariant. -/
@[expose] def IsQuadraticA3 (B : A →ₗ[R] A →ₗ[R] R) : Prop :=
  IsA3Associative A ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsInvariantBilin B

/-- Definitional formula for `A3Associative.IsQuadraticA3`. -/
theorem isQuadraticA3_def (B : A →ₗ[R] A →ₗ[R] R) :
    IsQuadraticA3 B = (IsA3Associative A ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsInvariantBilin B) := rfl

@[grind =] theorem isQuadraticA3_iff {B : A →ₗ[R] A →ₗ[R] R} :
    IsQuadraticA3 B ↔ IsA3Associative A ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsInvariantBilin B :=
  Iff.rfl

/-- Extract `IsA3Associative A` from `IsQuadraticA3 B`. -/
theorem IsQuadraticA3.isA3Associative {B : A →ₗ[R] A →ₗ[R] R} (h : IsQuadraticA3 B) :
    IsA3Associative A := h.1

/-- Extract symmetry `B.IsSymm` from `IsQuadraticA3 B`. -/
theorem IsQuadraticA3.isSymm {B : A →ₗ[R] A →ₗ[R] R} (h : IsQuadraticA3 B) : B.IsSymm := h.2.1

/-- Extract nondegeneracy `B.Nondegenerate` from `IsQuadraticA3 B`. -/
theorem IsQuadraticA3.nondegenerate {B : A →ₗ[R] A →ₗ[R] R} (h : IsQuadraticA3 B) :
    B.Nondegenerate := h.2.2.1

/-- Extract invariance `IsInvariantBilin B` from `IsQuadraticA3 B`. -/
theorem IsQuadraticA3.isInvariantBilin {B : A →ₗ[R] A →ₗ[R] R} (h : IsQuadraticA3 B) :
    IsInvariantBilin B := h.2.2.2

/-- On a subsingleton ring `A`, the zero bilinear form defines a quadratic $A_3$-associative
algebra. -/
theorem isQuadraticA3_zero [Subsingleton A] : IsQuadraticA3 (0 : A →ₗ[R] A →ₗ[R] R) :=
  ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩, ⟨fun _ _ ↦ rfl⟩,
    ⟨fun x _ ↦ Subsingleton.elim x 0, fun y _ ↦ Subsingleton.elim y 0⟩, isInvariantBilin_zero⟩

/-- **Adjoint--coadjoint equivalence**: on a quadratic $A_3$-associative algebra `(A, B)`, any
`R`-linear isomorphism `e : A ≃ₗ[R] Module.Dual R A` induced by `B` (`e x y = B x y`) intertwines
the adjoint action `(leftMul R A, rightMul R A)` with the coadjoint action
`(dualAction (rightMul R A), dualAction (leftMul R A))`. -/
theorem IsQuadraticA3.isRepEquiv_adjoint_coadjoint [IsScalarTower R A A] [SMulCommClass R A A]
    {B : A →ₗ[R] A →ₗ[R] R} (hQ : IsQuadraticA3 B) (e : A ≃ₗ[R] Module.Dual R A)
    (he : ∀ x y : A, e x y = B x y) :
    IsRepEquiv (leftMul R A) (rightMul R A)
      (dualAction (rightMul R A)) (dualAction (leftMul R A)) e := by
  rw [isRepEquiv_iff]
  intro x y
  refine ⟨LinearMap.ext fun z ↦ ?_, LinearMap.ext fun z ↦ ?_⟩
  · simp only [leftMul_apply, dualAction_apply, rightMul_apply, he]
    exact hQ.isInvariantBilin.cyclic_right hQ.isSymm x y z
  · simp only [rightMul_apply, dualAction_apply, leftMul_apply, he]
    exact hQ.isInvariantBilin y x z

/-- When `(A, B)` is an admissible quadratic $A_3$-associative algebra (`[IsAntiFlexible A]`), the
coadjoint action `(dualAction (rightMul R A), dualAction (leftMul R A))` is a representation
equivalent to the adjoint representation along `e`. -/
theorem IsQuadraticA3.isRepEquiv_coadjoint_rep [IsScalarTower R A A] [SMulCommClass R A A]
    [IsAntiFlexible A] {B : A →ₗ[R] A →ₗ[R] R} (hQ : IsQuadraticA3 B)
    (e : A ≃ₗ[R] Module.Dual R A) (he : ∀ x y : A, e x y = B x y) :
    IsRepresentation (dualAction (rightMul R A)) (dualAction (leftMul R A)) ∧
      IsRepEquiv (leftMul R A) (rightMul R A)
        (dualAction (rightMul R A)) (dualAction (leftMul R A)) e := by
  have _ : IsA3Associative A := hQ.isA3Associative
  exact ⟨(isRepresentation_adjoint R A).isRepresentation_dual (isAdmissibleRep_adjoint R A),
    hQ.isRepEquiv_adjoint_coadjoint e he⟩

end QuadraticA3

/-! ### 2. Double Quadratic $A_3$-Associative Algebra on Coadjoint Semi-Direct Product -/

section CoadjointDouble
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Canonical symmetric bilinear form `((x, a*), (y, b*)) ↦ b* x + a* y` on the coadjoint
semi-direct product `Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))`. -/
@[expose] def coadjointDoublePairing :
    Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A)) →ₗ[R]
      Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A)) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v ↦ v.snd u.fst + u.snd v.fst)
    (fun u₁ u₂ v ↦ by
      simp only [Semidirect.add_fst, Semidirect.add_snd, map_add, LinearMap.add_apply]
      abel)
    (fun c u v ↦ by
      simp only [Semidirect.smul_fst, Semidirect.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_add])
    (fun u v₁ v₂ ↦ by
      simp only [Semidirect.add_fst, Semidirect.add_snd, map_add, LinearMap.add_apply]
      abel)
    (fun c u v ↦ by
      simp only [Semidirect.smul_fst, Semidirect.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_add])

/-- Definitional formula for `A3Associative.coadjointDoublePairing`. -/
theorem coadjointDoublePairing_def :
    coadjointDoublePairing R A =
      LinearMap.mk₂ R
        (fun u v : Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A)) ↦
          v.snd u.fst + u.snd v.fst)
        (fun u₁ u₂ v ↦ by
          simp only [Semidirect.add_fst, Semidirect.add_snd, map_add, LinearMap.add_apply]
          abel)
        (fun c u v ↦ by
          simp only [Semidirect.smul_fst, Semidirect.smul_snd, map_smul, LinearMap.smul_apply,
            smul_eq_mul, mul_add])
        (fun u v₁ v₂ ↦ by
          simp only [Semidirect.add_fst, Semidirect.add_snd, map_add, LinearMap.add_apply]
          abel)
        (fun c u v ↦ by
          simp only [Semidirect.smul_fst, Semidirect.smul_snd, map_smul, LinearMap.smul_apply,
            smul_eq_mul, mul_add]) := rfl

@[simp, grind =] theorem coadjointDoublePairing_apply
    (u v : Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))) :
    coadjointDoublePairing R A u v = v.snd u.fst + u.snd v.fst := rfl

/-- `coadjointDoublePairing R A` is symmetric. -/
theorem coadjointDoublePairing_isSymm : (coadjointDoublePairing R A).IsSymm :=
  ⟨fun _ _ ↦ add_comm _ _⟩

/-- `coadjointDoublePairing R A` is invariant on
`Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))`. -/
theorem coadjointDoublePairing_isInvariantBilin :
    IsInvariantBilin (coadjointDoublePairing R A) := by
  intro u v w
  simp only [coadjointDoublePairing_apply, Semidirect.mul_fst, Semidirect.mul_snd,
    LinearMap.add_apply, dualAction_apply, rightMul_apply, leftMul_apply]
  abel

/-- `coadjointDoublePairing R A` is nondegenerate whenever `Module.Dual R A` separates points
of `A`. -/
theorem coadjointDoublePairing_nondegenerate
    (hEval : Function.Injective (Module.Dual.eval R A)) :
    (coadjointDoublePairing R A).Nondegenerate := by
  have hLeft : (coadjointDoublePairing R A).SeparatingLeft := by
    intro u hu
    apply Semidirect.ext
    · apply hEval
      ext a
      have h0 := hu (Semidirect.inr _ _ a)
      simp only [coadjointDoublePairing_apply, Semidirect.inr_fst, Semidirect.inr_snd,
        map_zero, add_zero] at h0
      simp only [Module.Dual.eval_apply, Semidirect.zero_fst, map_zero, LinearMap.zero_apply, h0]
    · ext y
      have h0 := hu (Semidirect.inl _ _ y)
      simp only [coadjointDoublePairing_apply, Semidirect.inl_fst, Semidirect.inl_snd,
        LinearMap.zero_apply, zero_add] at h0
      simp only [Semidirect.zero_snd, LinearMap.zero_apply, h0]
  refine ⟨hLeft, fun v hv ↦ hLeft v fun u ↦ ?_⟩
  rw [bilin_symm_eq (coadjointDoublePairing_isSymm R A)]
  exact hv u

/-- `coadjointDoublePairing R A` is nondegenerate whenever `A` is reflexive. -/
theorem coadjointDoublePairing_nondegenerate_of_reflexive [Module.IsReflexive R A] :
    (coadjointDoublePairing R A).Nondegenerate :=
  coadjointDoublePairing_nondegenerate R A (Module.evalEquiv R A).injective

/-- **Double quadratic $A_3$-associative algebra**: for an admissible $A_3$-associative
`R`-algebra `A` whose dual separates points,
`Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))` equipped with
`coadjointDoublePairing R A` is a quadratic $A_3$-associative algebra. -/
theorem coadjointDoublePairing_isQuadraticA3 [IsA3Associative A] [IsAntiFlexible A]
    (hEval : Function.Injective (Module.Dual.eval R A)) :
    IsQuadraticA3 (coadjointDoublePairing R A) :=
  ⟨IsA3Associative.semidirect_coadjoint R A, coadjointDoublePairing_isSymm R A,
    coadjointDoublePairing_nondegenerate R A hEval, coadjointDoublePairing_isInvariantBilin R A⟩

/-- Reflexive specialization of `coadjointDoublePairing_isQuadraticA3`. -/
theorem coadjointDoublePairing_isQuadraticA3_of_reflexive [IsA3Associative A] [IsAntiFlexible A]
    [Module.IsReflexive R A] :
    IsQuadraticA3 (coadjointDoublePairing R A) :=
  coadjointDoublePairing_isQuadraticA3 R A (Module.evalEquiv R A).injective

end CoadjointDouble

/-! ### 3. Tensor Form of Invariant Bilinear Forms -/

section TensorInvariance
variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Adjoint tensor operator `h(x) = id ⊗ L(x) - R(x) ⊗ id` on `A ⊗[R] A`. -/
@[expose] def tensorAdjointOp : A →ₗ[R] Module.End R (A ⊗[R] A) where
  toFun x := (leftMul R A x).lTensor A - (rightMul R A x).rTensor A
  map_add' x y := TensorProduct.ext' fun u v ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply, mul_add, add_mul,
      TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  map_smul' c x := TensorProduct.ext' fun u v ↦ by
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply,
      mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_sub]

/-- Definitional formula for `A3Associative.tensorAdjointOp`. -/
theorem tensorAdjointOp_def :
    tensorAdjointOp R A =
      { toFun := fun x ↦ (leftMul R A x).lTensor A - (rightMul R A x).rTensor A
        map_add' := fun x y ↦ TensorProduct.ext' fun u v ↦ by
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.lTensor_tmul,
            LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply, mul_add, add_mul,
            TensorProduct.tmul_add, TensorProduct.add_tmul]
          abel
        map_smul' := fun c x ↦ TensorProduct.ext' fun u v ↦ by
          simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply,
            mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_sub] } := rfl

@[simp, grind =] theorem tensorAdjointOp_apply (x : A) :
    (tensorAdjointOp R A x : A ⊗[R] A →ₗ[R] A ⊗[R] A) =
      (leftMul R A x).lTensor A - (rightMul R A x).rTensor A := rfl

@[simp, grind =] theorem tensorAdjointOp_apply_tmul (x u v : A) :
    tensorAdjointOp R A x (u ⊗ₜ[R] v) = u ⊗ₜ[R] (x * v) - (u * x) ⊗ₜ[R] v := by
  simp only [tensorAdjointOp_apply, LinearMap.sub_apply, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, leftMul_apply, rightMul_apply]

variable {R A}

/-- A tensor `r : A ⊗[R] A` is *invariant* on `A` if `tensorAdjointOp R A x r = 0` for all
`x : A`. -/
@[expose] def IsInvariantTensor (r : A ⊗[R] A) : Prop :=
  ∀ x : A, tensorAdjointOp R A x r = 0

/-- Definitional formula for `A3Associative.IsInvariantTensor`. -/
theorem isInvariantTensor_def (r : A ⊗[R] A) :
    IsInvariantTensor r = (∀ x : A, tensorAdjointOp R A x r = 0) := rfl

@[grind =] theorem isInvariantTensor_iff {r : A ⊗[R] A} :
    IsInvariantTensor r ↔ ∀ x : A, tensorAdjointOp R A x r = 0 := Iff.rfl

/-- The zero tensor is invariant. -/
theorem isInvariantTensor_zero : IsInvariantTensor (0 : A ⊗[R] A) := fun _ ↦ map_zero _

end TensorInvariance

section SymmetricTensor
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- A tensor `r : A ⊗[R] A` is *symmetric* if `TensorProduct.comm R A A r = r`. -/
@[expose] def IsSymmetricTensor (r : A ⊗[R] A) : Prop :=
  TensorProduct.comm R A A r = r

/-- Definitional formula for `A3Associative.IsSymmetricTensor`. -/
theorem isSymmetricTensor_def (r : A ⊗[R] A) :
    IsSymmetricTensor r = (TensorProduct.comm R A A r = r) := rfl

@[simp, grind =] theorem isSymmetricTensor_iff {r : A ⊗[R] A} :
    IsSymmetricTensor r ↔ TensorProduct.comm R A A r = r := Iff.rfl

/-- The zero tensor is symmetric. -/
theorem isSymmetricTensor_zero : IsSymmetricTensor (0 : A ⊗[R] A) := map_zero _

end SymmetricTensor

section DualDistribHelpers
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma dualDistrib_rTensor_right (f : M →ₗ[R] M) (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (f.rTensor M t) =
      TensorProduct.dualDistrib R M M ((f.dualMap a) ⊗ₜ[R] b) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualDistrib_lTensor_right (g : M →ₗ[R] M) (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (g.lTensor M t) =
      TensorProduct.dualDistrib R M M (a ⊗ₜ[R] (g.dualMap b)) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualDistrib_comm_right (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (TensorProduct.comm R M M t) =
      TensorProduct.dualDistrib R M M (b ⊗ₜ[R] a) t :=
  t.inductionOn (fun _ _ ↦ by simp [mul_comm]) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma eq_of_dualDistrib_tmul_eq [Module.Free R M] [Module.Finite R M] {t₁ t₂ : M ⊗[R] M}
    (h : ∀ a b : Module.Dual R M,
      TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t₁ =
        TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t₂) : t₁ = t₂ := by
  let e : M ⊗[R] M ≃ₗ[R] Module.Dual R (Module.Dual R M ⊗[R] Module.Dual R M) :=
    (TensorProduct.congr (Module.evalEquiv R M) (Module.evalEquiv R M)).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R M) (Module.Dual R M))
  apply e.injective
  apply LinearMap.ext
  intro z
  refine z.inductionOn (fun a b ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : M ⊗[R] M) : e t (a ⊗ₜ[R] b) = TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t :=
    t.inductionOn (fun _ _ ↦ by simp [e]; ring) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b]

end DualDistribHelpers

section QuadraticTensorCorrespondence
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

private lemma nondegenerate_of_dualEquiv {B : A →ₗ[R] A →ₗ[R] R} (hSymm : B.IsSymm)
    (e : A ≃ₗ[R] Module.Dual R A) (he : ∀ x y : A, e x y = B x y) : B.Nondegenerate := by
  have hLeft : B.SeparatingLeft := by
    intro x hx
    apply e.injective
    ext y
    rw [he, hx y, map_zero, LinearMap.zero_apply]
  refine ⟨hLeft, fun y hy ↦ hLeft y fun x ↦ ?_⟩
  rw [bilin_symm_eq hSymm]
  exact hy x

/-- Canonical tensor `r : A ⊗[R] A` dual to an `R`-linear isomorphism
`e : A ≃ₗ[R] Module.Dual R A` via `⟨r, a* ⊗ b*⟩ = b* (e.symm a*)`. -/
@[expose] noncomputable def quadraticTensor [Module.Free R A] [Module.Finite R A]
    (e : A ≃ₗ[R] Module.Dual R A) : A ⊗[R] A :=
  let φ : Module.Dual R A ⊗[R] Module.Dual R A →ₗ[R] R :=
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun a b : Module.Dual R A ↦ b (e.symm a))
        (fun a₁ a₂ b ↦ by simp)
        (fun c a b ↦ by simp)
        (fun a b₁ b₂ ↦ by simp)
        (fun c a b ↦ by simp))
  (TensorProduct.congr (Module.evalEquiv R A).symm (Module.evalEquiv R A).symm)
    ((TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A)).symm φ)

/-- Definitional formula for `A3Associative.quadraticTensor`. -/
theorem quadraticTensor_def [Module.Free R A] [Module.Finite R A]
    (e : A ≃ₗ[R] Module.Dual R A) :
    quadraticTensor e =
      let φ : Module.Dual R A ⊗[R] Module.Dual R A →ₗ[R] R :=
        TensorProduct.lift
          (LinearMap.mk₂ R
            (fun a b : Module.Dual R A ↦ b (e.symm a))
            (fun a₁ a₂ b ↦ by simp)
            (fun c a b ↦ by simp)
            (fun a b₁ b₂ ↦ by simp)
            (fun c a b ↦ by simp))
      (TensorProduct.congr (Module.evalEquiv R A).symm (Module.evalEquiv R A).symm)
        ((TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A)).symm φ) := rfl

@[simp, grind =] theorem dualDistrib_quadraticTensor [Module.Free R A] [Module.Finite R A]
    (e : A ≃ₗ[R] Module.Dual R A) (a b : Module.Dual R A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (quadraticTensor e) = b (e.symm a) := by
  let ψ : Module.Dual R (Module.Dual R A) ⊗[R] Module.Dual R (Module.Dual R A) :=
    (TensorProduct.dualDistribEquiv R (Module.Dual R A) (Module.Dual R A)).symm
      (TensorProduct.lift
        (LinearMap.mk₂ R
          (fun u v : Module.Dual R A ↦ v (e.symm u))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)))
  have h1 (t : Module.Dual R (Module.Dual R A) ⊗[R] Module.Dual R (Module.Dual R A)) :
      TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)
          (TensorProduct.congr (Module.evalEquiv R A).symm (Module.evalEquiv R A).symm t) =
        TensorProduct.dualDistrib R (Module.Dual R A) (Module.Dual R A) t (a ⊗ₜ[R] b) := by
    have hev (u : Module.Dual R A) (v : Module.Dual R (Module.Dual R A)) :
        u ((Module.evalEquiv R A).symm v) = v u := by
      have h := LinearMap.congr_fun ((Module.evalEquiv R A).apply_symm_apply v) u
      simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using h
    exact t.inductionOn
      (fun u v ↦ by simp only [TensorProduct.congr_tmul, TensorProduct.dualDistrib_apply, hev])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
  have h2 :
      TensorProduct.dualDistrib R (Module.Dual R A) (Module.Dual R A) ψ (a ⊗ₜ[R] b) =
        b (e.symm a) := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_coe]
    simp only [ψ, LinearEquiv.apply_symm_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  exact (h1 ψ).trans h2

/-- **Tensor form of invariant bilinear forms**: on a finitely generated free $A_3$-associative
`R`-algebra `A`, if `e : A ≃ₗ[R] Module.Dual R A` is induced by `B : A →ₗ[R] A →ₗ[R] R`
(`e x y = B x y`) and `r : A ⊗[R] A` satisfies `⟨r, a* ⊗ b*⟩ = b* (e.symm a*)`, then `(A, B)` is
a quadratic $A_3$-associative algebra iff `r` is both symmetric and invariant. -/
theorem isQuadraticA3_iff_isSymmetricTensor_and_isInvariantTensor [IsScalarTower R A A]
    [SMulCommClass R A A] [Module.Free R A] [Module.Finite R A] [IsA3Associative A]
    {B : A →ₗ[R] A →ₗ[R] R} (e : A ≃ₗ[R] Module.Dual R A) (he : ∀ x y : A, e x y = B x y)
    {r : A ⊗[R] A}
    (hr : ∀ a b : Module.Dual R A, TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) r = b (e.symm a)) :
    IsQuadraticA3 B ↔ IsSymmetricTensor r ∧ IsInvariantTensor r := by
  have hSymmIff : B.IsSymm ↔ IsSymmetricTensor r := by
    rw [isSymmetricTensor_iff]
    refine ⟨fun hSymm ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hComm ↦ ⟨fun x y ↦ ?_⟩⟩
    · obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      rw [dualDistrib_comm_right, hr, hr, e.symm_apply_apply, e.symm_apply_apply, he, he,
        bilin_symm_eq hSymm]
    · have h0 := congrArg (TensorProduct.dualDistrib R A A (e x ⊗ₜ[R] e y)) hComm
      rw [dualDistrib_comm_right, hr, hr, e.symm_apply_apply, e.symm_apply_apply, he, he] at h0
      exact h0
  refine ⟨fun hQ ↦ ?_, fun ⟨hSymmT, hInvT⟩ ↦ ?_⟩
  · have hSymmT : IsSymmetricTensor r := hSymmIff.mp hQ.isSymm
    refine ⟨hSymmT, fun z ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    simp only [tensorAdjointOp_apply, LinearMap.sub_apply, map_sub, map_zero,
      dualDistrib_lTensor_right, dualDistrib_rTensor_right, hr, e.symm_apply_apply]
    have h1 : ((leftMul R A z).dualMap (e y)) x = B y (z * x) := by
      simp only [LinearMap.dualMap_apply, leftMul_apply, he]
    have h2 : (e y) (e.symm ((rightMul R A z).dualMap (e x))) = B x (y * z) := by
      set w := e.symm ((rightMul R A z).dualMap (e x))
      have hw : B w y = B x (y * z) := by
        have hew : e w y = ((rightMul R A z).dualMap (e x)) y := by
          simp only [w, e.apply_symm_apply]
        simpa only [he, LinearMap.dualMap_apply, rightMul_apply] using hew
      rw [he, bilin_symm_eq hQ.isSymm y w, hw]
    rw [h1, h2, ← hQ.isInvariantBilin.cyclic_right hQ.isSymm x y z,
      hQ.isInvariantBilin x y z, sub_self]
  · have hSymm : B.IsSymm := hSymmIff.mpr hSymmT
    have hNondeg : B.Nondegenerate := nondegenerate_of_dualEquiv hSymm e he
    refine ⟨inferInstance, hSymm, hNondeg, fun x y z ↦ ?_⟩
    have hrot (u v w : A) : B (u * v) w = B (w * u) v := by
      have h' := congrArg (TensorProduct.dualDistrib R A A (e v ⊗ₜ[R] e w)) (hInvT u)
      simp only [tensorAdjointOp_apply, LinearMap.sub_apply, map_sub, map_zero,
        dualDistrib_lTensor_right, dualDistrib_rTensor_right, hr, e.symm_apply_apply] at h'
      have ha : ((leftMul R A u).dualMap (e w)) v = B w (u * v) := by
        simp only [LinearMap.dualMap_apply, leftMul_apply, he]
      have hb : (e w) (e.symm ((rightMul R A u).dualMap (e v))) = B v (w * u) := by
        set t := e.symm ((rightMul R A u).dualMap (e v))
        have het : B t w = B v (w * u) := by
          have het' : e t w = ((rightMul R A u).dualMap (e v)) w := by
            simp only [t, e.apply_symm_apply]
          simpa only [he, LinearMap.dualMap_apply, rightMul_apply] using het'
        rw [he, bilin_symm_eq hSymm w t, het]
      rw [ha, hb, sub_eq_zero, ← bilin_symm_eq hSymm (u * v) w,
        ← bilin_symm_eq hSymm (w * u) v] at h'
      exact h'
    rw [hrot x y z, hrot z x y, bilin_symm_eq hSymm (y * z) x]

end QuadraticTensorCorrespondence

/-! ### 4. Manin Triples of $A_3$-Associative Algebras and Equivalence with Matched Pairs -/

section ManinTripleDefs
variable {R D A B : Type*} [CommRing R] [NonUnitalNonAssocRing D] [Module R D]
  [NonUnitalNonAssocRing A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]

/-- A tuple `(D, BD, iA, iB)` forms a *Manin triple of $A_3$-associative algebras* if `(D, BD)` is
a quadratic $A_3$-associative algebra, `iA : A →ₙₐ[R] D` and `iB : B →ₙₐ[R] D` are injective
non-unital `R`-algebra homomorphisms whose ranges decompose `D` as a direct sum of `R`-submodules,
and both subalgebras are isotropic with respect to `BD`. -/
@[expose] def IsManinTriple (BD : D →ₗ[R] D →ₗ[R] R) (iA : A →ₙₐ[R] D) (iB : B →ₙₐ[R] D) : Prop :=
  IsQuadraticA3 BD ∧
    Function.Injective iA ∧
    Function.Injective iB ∧
    IsCompl (NonUnitalAlgHom.range iA).toSubmodule (NonUnitalAlgHom.range iB).toSubmodule ∧
    (∀ x y : A, BD (iA x) (iA y) = 0) ∧
    (∀ a b : B, BD (iB a) (iB b) = 0)

/-- Definitional formula for `A3Associative.IsManinTriple`. -/
theorem isManinTriple_def (BD : D →ₗ[R] D →ₗ[R] R) (iA : A →ₙₐ[R] D) (iB : B →ₙₐ[R] D) :
    IsManinTriple BD iA iB =
      (IsQuadraticA3 BD ∧
        Function.Injective iA ∧
        Function.Injective iB ∧
        IsCompl (NonUnitalAlgHom.range iA).toSubmodule (NonUnitalAlgHom.range iB).toSubmodule ∧
        (∀ x y : A, BD (iA x) (iA y) = 0) ∧
        (∀ a b : B, BD (iB a) (iB b) = 0)) := rfl

@[grind =] theorem isManinTriple_iff {BD : D →ₗ[R] D →ₗ[R] R} {iA : A →ₙₐ[R] D}
    {iB : B →ₙₐ[R] D} :
    IsManinTriple BD iA iB ↔
      IsQuadraticA3 BD ∧
        Function.Injective iA ∧
        Function.Injective iB ∧
        IsCompl (NonUnitalAlgHom.range iA).toSubmodule (NonUnitalAlgHom.range iB).toSubmodule ∧
        (∀ x y : A, BD (iA x) (iA y) = 0) ∧
        (∀ a b : B, BD (iB a) (iB b) = 0) := Iff.rfl

end ManinTripleDefs

section BicrossedPairing
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [NonUnitalNonAssocRing B] [Module R B]

/-- Canonical symmetric bilinear form `((x, a), (y, b)) ↦ e b x + e a y` on a bicrossed product
`Bicrossed lA rA lB rB` induced by `e : B ≃ₗ[R] Module.Dual R A`. -/
@[expose] def bicrossedManinPairing (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) (e : B ≃ₗ[R] Module.Dual R A) :
    Bicrossed lA rA lB rB →ₗ[R] Bicrossed lA rA lB rB →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v ↦ e v.snd u.fst + e u.snd v.fst)
    (fun u₁ u₂ v ↦ by
      simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add, LinearMap.add_apply]
      abel)
    (fun c u v ↦ by
      simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_add])
    (fun u v₁ v₂ ↦ by
      simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add, LinearMap.add_apply]
      abel)
    (fun c u v ↦ by
      simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_add])

/-- Definitional formula for `A3Associative.bicrossedManinPairing`. -/
theorem bicrossedManinPairing_def (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) (e : B ≃ₗ[R] Module.Dual R A) :
    bicrossedManinPairing lA rA lB rB e =
      LinearMap.mk₂ R
        (fun u v : Bicrossed lA rA lB rB ↦ e v.snd u.fst + e u.snd v.fst)
        (fun u₁ u₂ v ↦ by
          simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add, LinearMap.add_apply]
          abel)
        (fun c u v ↦ by
          simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul, LinearMap.smul_apply,
            smul_eq_mul, mul_add])
        (fun u v₁ v₂ ↦ by
          simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add, LinearMap.add_apply]
          abel)
        (fun c u v ↦ by
          simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul, LinearMap.smul_apply,
            smul_eq_mul, mul_add]) := rfl

@[simp, grind =] theorem bicrossedManinPairing_apply (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) (e : B ≃ₗ[R] Module.Dual R A)
    (u v : Bicrossed lA rA lB rB) :
    bicrossedManinPairing lA rA lB rB e u v = e v.snd u.fst + e u.snd v.fst := rfl

/-- `bicrossedManinPairing` is symmetric. -/
theorem bicrossedManinPairing_isSymm (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) (e : B ≃ₗ[R] Module.Dual R A) :
    (bicrossedManinPairing lA rA lB rB e).IsSymm :=
  ⟨fun _ _ ↦ add_comm _ _⟩

/-- `bicrossedManinPairing` is nondegenerate whenever `Module.Dual R A` separates points of `A`. -/
theorem bicrossedManinPairing_nondegenerate (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) (e : B ≃ₗ[R] Module.Dual R A)
    (hEval : Function.Injective (Module.Dual.eval R A)) :
    (bicrossedManinPairing lA rA lB rB e).Nondegenerate := by
  have hLeft : (bicrossedManinPairing lA rA lB rB e).SeparatingLeft := by
    intro u hu
    apply Bicrossed.ext
    · apply hEval
      ext a
      have h0 := hu (Bicrossed.inr lA rA lB rB (e.symm a))
      simp only [bicrossedManinPairing_apply, Bicrossed.inr_fst, Bicrossed.inr_snd,
        e.apply_symm_apply, map_zero, add_zero] at h0
      simp only [Module.Dual.eval_apply, Bicrossed.zero_fst, map_zero, LinearMap.zero_apply, h0]
    · apply e.injective
      ext y
      have h0 := hu (Bicrossed.inl lA rA lB rB y)
      simp only [bicrossedManinPairing_apply, Bicrossed.inl_fst, Bicrossed.inl_snd,
        map_zero, LinearMap.zero_apply, zero_add] at h0
      simp only [Bicrossed.zero_snd, map_zero, LinearMap.zero_apply, h0]
  refine ⟨hLeft, fun v hv ↦ hLeft v fun u ↦ ?_⟩
  rw [bilin_symm_eq (bicrossedManinPairing_isSymm lA rA lB rB e)]
  exact hv u

/-- For coadjoint actions `(dualActionOn e (rightMul R A), dualActionOn e (leftMul R A))` and
`(evalDualActionOn e (rightMul R B), evalDualActionOn e (leftMul R B))`, `bicrossedManinPairing` is
invariant. -/
theorem bicrossedManinPairing_coadjoint_isInvariantBilin [IsScalarTower R A A]
    [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B] [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) :
    IsInvariantBilin
      (bicrossedManinPairing (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
        (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) e) := by
  intro u v w
  simp only [bicrossedManinPairing_apply, Bicrossed.mul_fst, Bicrossed.mul_snd, map_add,
    LinearMap.add_apply, apply_evalDualActionOn, apply_dualActionOn, rightMul_apply,
    leftMul_apply]
  abel

end BicrossedPairing

section ManinTripleMatchedPair
variable {R D A B : Type*} [CommRing R] [NonUnitalNonAssocRing D] [Module R D]
  [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

omit [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B] in
private lemma range_inlHom_eq_range_inl (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) :
    (NonUnitalAlgHom.range (Bicrossed.inlHom lA rA lB rB)).toSubmodule =
      LinearMap.range (Bicrossed.inl lA rA lB rB) := by
  ext u
  rfl

omit [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B] in
private lemma range_inrHom_eq_range_inr (lA rA : A →ₗ[R] Module.End R B)
    (lB rB : B →ₗ[R] Module.End R A) :
    (NonUnitalAlgHom.range (Bicrossed.inrHom lA rA lB rB)).toSubmodule =
      LinearMap.range (Bicrossed.inr lA rA lB rB) := by
  ext u
  rfl

/-- **Extraction of a matched pair from any Manin triple**: if `(D, BD, iA, iB)` is a Manin
triple of $A_3$-associative algebras over a reflexive `R`-module `A` and `BD (iA x) (iB b) = e b x`
for an `R`-linear equivalence `e : B ≃ₗ[R] Module.Dual R A`, then the coadjoint actions of `A` and
`B` form a matched pair of $A_3$-associative algebras. -/
theorem IsManinTriple.isMatchedPair_of_pairing [Module.IsReflexive R A]
    {BD : D →ₗ[R] D →ₗ[R] R} {iA : A →ₙₐ[R] D} {iB : B →ₙₐ[R] D}
    (hMT : IsManinTriple BD iA iB) (e : B ≃ₗ[R] Module.Dual R A)
    (hPair : ∀ (x : A) (b : B), BD (iA x) (iB b) = e b x) :
    IsMatchedPair (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
      (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) := by
  obtain ⟨hQ, hiA, hiB, hCompl, hIsoA, hIsoB⟩ := hMT
  have hPairSymm (x : A) (b : B) : BD (iB b) (iA x) = e b x := by
    rw [bilin_symm_eq hQ.isSymm, hPair]
  have hDecomp (d : D) : ∃ (u : A) (c : B), d = iA u + iB c := by
    have htop : d ∈ (NonUnitalAlgHom.range iA).toSubmodule ⊔
        (NonUnitalAlgHom.range iB).toSubmodule := by
      rw [hCompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨b, rfl⟩, hEq⟩ := Submodule.mem_sup.mp htop
    exact ⟨x, b, hEq.symm⟩
  have hMulAB (x : A) (b : B) :
      iA x * iB b =
        iA (evalDualActionOn e (leftMul R B) b x) +
          iB (dualActionOn e (rightMul R A) x b) := by
    obtain ⟨u, c, huc⟩ := hDecomp (iA x * iB b)
    have hc : c = dualActionOn e (rightMul R A) x b := by
      apply e.injective
      ext y
      have h1 : BD (iA x * iB b) (iA y) = e c y := by
        rw [huc, map_add, LinearMap.add_apply, hIsoA u y, zero_add, hPairSymm]
      have h2 : BD (iA x * iB b) (iA y) = e (dualActionOn e (rightMul R A) x b) y := by
        rw [hQ.isInvariantBilin.cyclic_right hQ.isSymm (iA x) (iB b) (iA y), ← map_mul iA,
          hPairSymm (y * x) b, apply_dualActionOn, rightMul_apply]
      exact h1.symm.trans h2
    have hu : u = evalDualActionOn e (leftMul R B) b x := by
      apply (Module.evalEquiv R A).injective
      ext ψ
      obtain ⟨a, rfl⟩ := e.surjective ψ
      have h1 : BD (iA x * iB b) (iB a) = e a u := by
        rw [huc, map_add, LinearMap.add_apply, hPair u a, hIsoB c a, add_zero]
      have h2 : BD (iA x * iB b) (iB a) = e a (evalDualActionOn e (leftMul R B) b x) := by
        rw [hQ.isInvariantBilin (iA x) (iB b) (iB a), ← map_mul iB, hPair x (b * a),
          apply_evalDualActionOn, leftMul_apply]
      simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using h1.symm.trans h2
    rw [huc, hu, hc]
  have hMulBA (a : B) (y : A) :
      iB a * iA y =
        iA (evalDualActionOn e (rightMul R B) a y) +
          iB (dualActionOn e (leftMul R A) y a) := by
    obtain ⟨u, c, huc⟩ := hDecomp (iB a * iA y)
    have hc : c = dualActionOn e (leftMul R A) y a := by
      apply e.injective
      ext x
      have h1 : BD (iB a * iA y) (iA x) = e c x := by
        rw [huc, map_add, LinearMap.add_apply, hIsoA u x, zero_add, hPairSymm]
      have h2 : BD (iB a * iA y) (iA x) = e (dualActionOn e (leftMul R A) y a) x := by
        rw [hQ.isInvariantBilin (iB a) (iA y) (iA x), ← map_mul iA, hPairSymm (y * x) a,
          apply_dualActionOn, leftMul_apply]
      exact h1.symm.trans h2
    have hu : u = evalDualActionOn e (rightMul R B) a y := by
      apply (Module.evalEquiv R A).injective
      ext ψ
      obtain ⟨b, rfl⟩ := e.surjective ψ
      have h1 : BD (iB a * iA y) (iB b) = e b u := by
        rw [huc, map_add, LinearMap.add_apply, hPair u b, hIsoB c b, add_zero]
      have h2 : BD (iB a * iA y) (iB b) = e b (evalDualActionOn e (rightMul R B) a y) := by
        rw [hQ.isInvariantBilin.cyclic_right hQ.isSymm (iB a) (iA y) (iB b), ← map_mul iB,
          hPair y (b * a), apply_evalDualActionOn, rightMul_apply]
      simpa only [Module.evalEquiv_apply, Module.Dual.eval_apply] using h1.symm.trans h2
    rw [huc, hu, hc]
  let φ : Bicrossed (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
      (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) →ₙₐ[R] D :=
    { toFun := fun w ↦ iA w.fst + iB w.snd
      map_zero' := by simp
      map_add' := fun w₁ w₂ ↦ by
        simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add]
        abel
      map_smul' := fun r w ↦ by
        simp only [MonoidHom.id_apply, Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul,
          smul_add]
      map_mul' := fun w₁ w₂ ↦ by
        simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, map_add, map_mul, add_mul, mul_add,
          hMulAB, hMulBA]
        abel }
  have hInj : Function.Injective φ := by
    intro w₁ w₂ hEq
    have hdiff : iA (w₁.fst - w₂.fst) = iB (w₂.snd - w₁.snd) := by
      simp only [map_sub]
      apply eq_of_sub_eq_zero
      have hsub : iA w₁.fst + iB w₁.snd - (iA w₂.fst + iB w₂.snd) = 0 := sub_eq_zero.mpr hEq
      rw [← hsub]
      abel
    have hmem : iA (w₁.fst - w₂.fst) ∈
        (NonUnitalAlgHom.range iA).toSubmodule ⊓ (NonUnitalAlgHom.range iB).toSubmodule :=
      ⟨⟨w₁.fst - w₂.fst, rfl⟩, ⟨w₂.snd - w₁.snd, hdiff.symm⟩⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hfst : w₁.fst = w₂.fst := sub_eq_zero.mp (hiA (hmem.trans (map_zero iA).symm))
    have hsnd : w₁.snd = w₂.snd := by
      have h0 : iB (w₂.snd - w₁.snd) = 0 := hdiff.symm.trans hmem
      exact (sub_eq_zero.mp (hiB (h0.trans (map_zero iB).symm))).symm
    exact Bicrossed.ext hfst hsnd
  have hBicA3 : IsA3Associative
      (Bicrossed (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
        (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B))) :=
    ⟨fun u v w ↦ hInj <| by
      have h := hQ.isA3Associative.a3_assoc (φ u) (φ v) (φ w)
      simpa only [associator_apply, map_add, map_sub, map_mul, map_zero] using h⟩
  exact (isA3Associative_bicrossed_iff.mp hBicA3).2.2

/-- **Manin triple ↔ matched pair equivalence**: for $A_3$-associative `R`-algebras `A` and `B`
with `A` reflexive and `e : B ≃ₗ[R] Module.Dual R A`, `(Bicrossed ..., bicrossedManinPairing ...,
inlHom, inrHom)` is a Manin triple of $A_3$-associative algebras iff the coadjoint actions of `A`
and `B` form a matched pair. -/
theorem isStandardManinTriple_iff_isMatchedPair [IsA3Associative A] [IsA3Associative B]
    [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    IsManinTriple
        (bicrossedManinPairing (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
          (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) e)
        (Bicrossed.inlHom (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
          (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)))
        (Bicrossed.inrHom (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
          (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B))) ↔
      IsMatchedPair (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
        (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) := by
  refine ⟨fun hMT ↦ hMT.isMatchedPair_of_pairing e fun x b ↦ ?_, fun hMP ↦ ?_⟩
  · simp only [bicrossedManinPairing_apply, Bicrossed.inlHom_apply, Bicrossed.inrHom_apply,
      Bicrossed.inl_fst, Bicrossed.inl_snd, Bicrossed.inr_fst, Bicrossed.inr_snd,
      map_zero, add_zero]
  · refine ⟨⟨isMatchedPair_iff_isA3Associative_bicrossed.mp hMP,
        bicrossedManinPairing_isSymm _ _ _ _ e,
        bicrossedManinPairing_nondegenerate _ _ _ _ e (Module.evalEquiv R A).injective,
        bicrossedManinPairing_coadjoint_isInvariantBilin e⟩,
      fun x y h ↦ congrArg Bicrossed.fst h,
      fun a b h ↦ congrArg Bicrossed.snd h, ?_, fun x y ↦ ?_, fun a b ↦ ?_⟩
    · rw [range_inlHom_eq_range_inl, range_inrHom_eq_range_inr]
      exact Bicrossed.isCompl_range_inl_range_inr
    · simp only [bicrossedManinPairing_apply, Bicrossed.inlHom_apply, Bicrossed.inl_fst,
        Bicrossed.inl_snd, map_zero, LinearMap.zero_apply, add_zero]
    · simp only [bicrossedManinPairing_apply, Bicrossed.inrHom_apply, Bicrossed.inr_fst,
        Bicrossed.inr_snd, map_zero, add_zero]

/-- **Manin triple ↔ $A_3$-associative bialgebra equivalence**: on a finitely generated free
admissible $A_3$-associative `R`-algebra `A` with `Δ : A →ₗ[R] A ⊗[R] A` such that
`DualAlgebra Δ` is anti-flexible, `(A, DualAlgebra Δ)` forms a standard Manin triple iff
`(A, Δ)` is an $A_3$-associative bialgebra. -/
theorem isStandardManinTriple_dualAlgebra_iff_isBialgebra [Module.Free R A] [Module.Finite R A]
    [IsA3Associative A] [IsAntiFlexible A] (Δ : A →ₗ[R] A ⊗[R] A)
    [IsAntiFlexible (DualAlgebra Δ)] :
    IsManinTriple
        (bicrossedManinPairing
          (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R A))
          (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R A))
          (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R (DualAlgebra Δ)))
          (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R (DualAlgebra Δ)))
          (DualAlgebra.toDualEquiv Δ))
        (Bicrossed.inlHom
          (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R A))
          (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R A))
          (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R (DualAlgebra Δ)))
          (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R (DualAlgebra Δ))))
        (Bicrossed.inrHom
          (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R A))
          (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R A))
          (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R (DualAlgebra Δ)))
          (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R (DualAlgebra Δ)))) ↔
      IsBialgebra Δ := by
  refine ⟨fun hMT ↦ ?_, fun hBi ↦ ?_⟩
  · have hMP := hMT.isMatchedPair_of_pairing (DualAlgebra.toDualEquiv Δ) fun x b ↦ by
      simp only [bicrossedManinPairing_apply, Bicrossed.inlHom_apply, Bicrossed.inrHom_apply,
        Bicrossed.inl_fst, Bicrossed.inl_snd, Bicrossed.inr_fst, Bicrossed.inr_snd,
        map_zero, add_zero]
    exact (isMatchedPair_coadjoint_dualAlgebra_iff_isBialgebra Δ).mp hMP
  · have hMP := (isMatchedPair_coadjoint_dualAlgebra_iff_isBialgebra Δ).mpr hBi
    have _ : IsA3Associative (DualAlgebra Δ) :=
      (isCoalgebra_iff_isA3Associative_dualAlgebra Δ).mp hBi.isCoalgebra
    exact (isStandardManinTriple_iff_isMatchedPair (DualAlgebra.toDualEquiv Δ)).mpr hMP

end ManinTripleMatchedPair

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Invariant symmetric bilinear form `B(x, y) = x₀ y₀ - x₀ y₁ - x₁ y₀` on
`AdmissibleEx213 ℚ`. -/
@[expose] def admissibleEx213InvForm : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ x.val 0 * y.val 0 - x.val 0 * y.val 1 - x.val 1 * y.val 0)
    (fun x₁ x₂ y ↦ by simp only [AdmissibleEx213.add_val]; ring)
    (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [AdmissibleEx213.add_val]; ring)
    (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring)

/-- Definitional formula for `A3Associative.admissibleEx213InvForm`. -/
theorem admissibleEx213InvForm_def :
    admissibleEx213InvForm =
      LinearMap.mk₂ ℚ
        (fun x y : AdmissibleEx213 ℚ ↦
          x.val 0 * y.val 0 - x.val 0 * y.val 1 - x.val 1 * y.val 0)
        (fun x₁ x₂ y ↦ by simp only [AdmissibleEx213.add_val]; ring)
        (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [AdmissibleEx213.add_val]; ring)
        (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring) := rfl

@[simp, grind =] theorem admissibleEx213InvForm_apply (x y : AdmissibleEx213 ℚ) :
    admissibleEx213InvForm x y =
      x.val 0 * y.val 0 - x.val 0 * y.val 1 - x.val 1 * y.val 0 := rfl

/-- Positive quadratic $A_3$-associative witness: `(AdmissibleEx213 ℚ, admissibleEx213InvForm)`
is a non-associative quadratic $A_3$-associative `ℚ`-algebra. -/
theorem admissibleEx213_invForm_isQuadraticA3 :
    IsQuadraticA3 admissibleEx213InvForm := by
  have hSymm : admissibleEx213InvForm.IsSymm := ⟨fun x y ↦ by
    simp only [RingHom.id_apply, admissibleEx213InvForm_apply]; ring⟩
  have hLeft : admissibleEx213InvForm.SeparatingLeft := fun x hx ↦ by
    have h1 := hx AdmissibleEx213.e₁
    have h0 := hx AdmissibleEx213.e₀
    simp only [admissibleEx213InvForm_apply, AdmissibleEx213.e₁_val_zero,
      AdmissibleEx213.e₁_val_one, AdmissibleEx213.e₀_val_zero, AdmissibleEx213.e₀_val_one] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  have hNondeg : admissibleEx213InvForm.Nondegenerate :=
    ⟨hLeft, fun y hy ↦ hLeft y fun x ↦ by rw [bilin_symm_eq hSymm]; exact hy x⟩
  have hInv : IsInvariantBilin admissibleEx213InvForm := fun x y z ↦ by
    simp only [admissibleEx213InvForm_apply, AdmissibleEx213.mul_val_zero,
      AdmissibleEx213.mul_val_one]
    ring
  exact ⟨inferInstance, hSymm, hNondeg, hInv⟩

/-- Positive witness for the double quadratic $A_3$-associative algebra construction
`coadjointDoublePairing` on both `AdmissibleEx213 ℚ` and `NonAbelianLie2D ℚ`. -/
private theorem coadjointDouble_quadraticA3_witnesses :
    IsQuadraticA3 (coadjointDoublePairing ℚ (AdmissibleEx213 ℚ)) ∧
      IsQuadraticA3 (coadjointDoublePairing ℚ (NonAbelianLie2D ℚ)) :=
  ⟨coadjointDoublePairing_isQuadraticA3_of_reflexive ℚ (AdmissibleEx213 ℚ),
    coadjointDoublePairing_isQuadraticA3_of_reflexive ℚ (NonAbelianLie2D ℚ)⟩

/-- Positive Manin triple witness on `AdmissibleEx213 ℚ` with zero comultiplication. -/
theorem admissibleEx213_trivial_isManinTriple :
    let Δ : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ ⊗[ℚ] AdmissibleEx213 ℚ := 0
    have _ : IsAntiFlexible (DualAlgebra Δ) :=
      ((isAdmissibleCoalgebra_iff_dualAlgebra Δ).mp isAdmissibleCoalgebra_zero).2
    IsManinTriple
      (bicrossedManinPairing
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul ℚ (AdmissibleEx213 ℚ)))
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul ℚ (AdmissibleEx213 ℚ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul ℚ (DualAlgebra Δ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul ℚ (DualAlgebra Δ)))
        (DualAlgebra.toDualEquiv Δ))
      (Bicrossed.inlHom
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul ℚ (AdmissibleEx213 ℚ)))
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul ℚ (AdmissibleEx213 ℚ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul ℚ (DualAlgebra Δ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul ℚ (DualAlgebra Δ))))
      (Bicrossed.inrHom
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul ℚ (AdmissibleEx213 ℚ)))
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul ℚ (AdmissibleEx213 ℚ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul ℚ (DualAlgebra Δ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul ℚ (DualAlgebra Δ)))) := by
  intro Δ
  have _ : IsAntiFlexible (DualAlgebra Δ) :=
    ((isAdmissibleCoalgebra_iff_dualAlgebra Δ).mp isAdmissibleCoalgebra_zero).2
  exact (isStandardManinTriple_dualAlgebra_iff_isBialgebra Δ).mpr isBialgebra_zero

/-- Non-trivial, non-symmetric Manin triple witness associated to `(NonAbelianLie2D ℚ,
nonAbelianLie2DSkewComul)`. -/
theorem nonAbelianLie2D_skewComul_isManinTriple :
    have _ : IsAntiFlexible (DualAlgebra nonAbelianLie2DSkewComul) :=
      ((isAdmissibleCoalgebra_iff_dualAlgebra nonAbelianLie2DSkewComul).mp
        nonAbelianLie2D_skewComul_isBialgebra.2.1).2
    IsManinTriple
      (bicrossedManinPairing
        (dualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (rightMul ℚ (NonAbelianLie2D ℚ)))
        (dualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (leftMul ℚ (NonAbelianLie2D ℚ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (rightMul ℚ (DualAlgebra nonAbelianLie2DSkewComul)))
        (evalDualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (leftMul ℚ (DualAlgebra nonAbelianLie2DSkewComul)))
        (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul))
      (Bicrossed.inlHom
        (dualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (rightMul ℚ (NonAbelianLie2D ℚ)))
        (dualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (leftMul ℚ (NonAbelianLie2D ℚ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (rightMul ℚ (DualAlgebra nonAbelianLie2DSkewComul)))
        (evalDualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (leftMul ℚ (DualAlgebra nonAbelianLie2DSkewComul))))
      (Bicrossed.inrHom
        (dualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (rightMul ℚ (NonAbelianLie2D ℚ)))
        (dualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (leftMul ℚ (NonAbelianLie2D ℚ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (rightMul ℚ (DualAlgebra nonAbelianLie2DSkewComul)))
        (evalDualActionOn (DualAlgebra.toDualEquiv nonAbelianLie2DSkewComul)
          (leftMul ℚ (DualAlgebra nonAbelianLie2DSkewComul)))) := by
  have _ : IsAntiFlexible (DualAlgebra nonAbelianLie2DSkewComul) :=
    ((isAdmissibleCoalgebra_iff_dualAlgebra nonAbelianLie2DSkewComul).mp
      nonAbelianLie2D_skewComul_isBialgebra.2.1).2
  exact (isStandardManinTriple_dualAlgebra_iff_isBialgebra nonAbelianLie2DSkewComul).mpr
    nonAbelianLie2D_skewComul_isBialgebra.2.2

/-- Standard Euclidean bilinear form `B_eucl(x, y) = x₀ y₀ + x₁ y₁` on `AdmissibleEx213 ℚ`. -/
@[expose] def admissibleEx213EuclForm : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ x.val 0 * y.val 0 + x.val 1 * y.val 1)
    (fun x₁ x₂ y ↦ by simp only [AdmissibleEx213.add_val]; ring)
    (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [AdmissibleEx213.add_val]; ring)
    (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring)

/-- Definitional formula for `A3Associative.admissibleEx213EuclForm`. -/
theorem admissibleEx213EuclForm_def :
    admissibleEx213EuclForm =
      LinearMap.mk₂ ℚ
        (fun x y : AdmissibleEx213 ℚ ↦ x.val 0 * y.val 0 + x.val 1 * y.val 1)
        (fun x₁ x₂ y ↦ by simp only [AdmissibleEx213.add_val]; ring)
        (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [AdmissibleEx213.add_val]; ring)
        (fun c x y ↦ by simp only [AdmissibleEx213.smul_val, smul_eq_mul]; ring) := rfl

@[simp, grind =] theorem admissibleEx213EuclForm_apply (x y : AdmissibleEx213 ℚ) :
    admissibleEx213EuclForm x y = x.val 0 * y.val 0 + x.val 1 * y.val 1 := rfl

/-- Negative witness on `AdmissibleEx213 ℚ`: `admissibleEx213EuclForm` is symmetric and
nondegenerate, yet fails `IsInvariantBilin` (and hence fails `IsQuadraticA3`). -/
theorem admissibleEx213_euclForm_not_isQuadraticA3 :
    admissibleEx213EuclForm.IsSymm ∧
      admissibleEx213EuclForm.Nondegenerate ∧
      ¬ IsInvariantBilin admissibleEx213EuclForm ∧
      ¬ IsQuadraticA3 admissibleEx213EuclForm := by
  have hSymm : admissibleEx213EuclForm.IsSymm := ⟨fun x y ↦ by
    simp only [RingHom.id_apply, admissibleEx213EuclForm_apply]; ring⟩
  have hLeft : admissibleEx213EuclForm.SeparatingLeft := fun x hx ↦ by
    have h0 := hx AdmissibleEx213.e₀
    have h1 := hx AdmissibleEx213.e₁
    simp only [admissibleEx213EuclForm_apply, AdmissibleEx213.e₀_val_zero,
      AdmissibleEx213.e₀_val_one, AdmissibleEx213.e₁_val_zero, AdmissibleEx213.e₁_val_one] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  have hNondeg : admissibleEx213EuclForm.Nondegenerate :=
    ⟨hLeft, fun y hy ↦ hLeft y fun x ↦ by rw [bilin_symm_eq hSymm]; exact hy x⟩
  have hNotInv : ¬ IsInvariantBilin admissibleEx213EuclForm := fun hInv ↦ by
    have h0 := hInv AdmissibleEx213.e₁ AdmissibleEx213.e₁ AdmissibleEx213.e₀
    simp at h0
  exact ⟨hSymm, hNondeg, hNotInv, fun hQ ↦ hNotInv hQ.isInvariantBilin⟩

end Witnesses

end PaperLib.A3Associative
