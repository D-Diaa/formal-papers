module

public import PaperLib.LinearAlgebra.CliffordAlgebra.Grade
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.EvenUnitary
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Circle
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpecialOrthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Interoperability between Clifford Grades, Spin Adjoint Actions, and `Spinᶜ` Exact Sequences

This module bridges the Spin and `Spinᶜ` orthogonal-action APIs with the exterior-grade
decomposition of a Clifford algebra away from characteristic `2`, together with the central
order-two element of the even unitary group and the three canonical exact sequences governing
`Spinᶜ(Q)`. All results are proved from standard Lean axioms.

## Main declarations

* `LinearAlgebra.SpinCCartanInterop.spinAdjointAlgEquiv`,
  `LinearAlgebra.SpinCCartanInterop.spinAdjointAlgEquiv_apply`,
  `LinearAlgebra.SpinCCartanInterop.spinAdjointAlgEquivHom`: the `R`-algebra automorphism of
  `CliffordAlgebra Q` induced by `CliffordAlgebra.spinToOrthogonal Q s`, coinciding with twisted
  adjoint conjugation `x ↦ s * x * star s`.
* `LinearAlgebra.SpinCCartanInterop.spinConj_involute`,
  `LinearAlgebra.SpinCCartanInterop.spinConj_reverse`,
  `LinearAlgebra.SpinCCartanInterop.spinConj_star`,
  `LinearAlgebra.SpinCCartanInterop.map_spinConj`,
  `LinearAlgebra.SpinCCartanInterop.spinConj_mem_evenOdd_iff`,
  `LinearAlgebra.SpinCCartanInterop.spinConj_mem_even_iff`: characteristic-free commutation with
  involution, reversion, Clifford conjugation `star`, isometry naturality, and parity invariance.
* `LinearAlgebra.SpinCCartanInterop.spinVectorAction_preserves_gradeOne`,
  `LinearAlgebra.SpinCCartanInterop.spinConj_mem_gradeSubmodule_iff`,
  `LinearAlgebra.SpinCCartanInterop.spinConj_gradeProj`,
  `LinearAlgebra.SpinCCartanInterop.gradeDecomposeEquiv_spinConj`: preservation of fixed-grade
  submodules and commutation with grade projections and direct-sum decomposition.
* `LinearAlgebra.SpinCCartanInterop.spinAdjointGradeEquiv`,
  `LinearAlgebra.SpinCCartanInterop.exteriorPowerOrthogonalEquiv`,
  `LinearAlgebra.SpinCCartanInterop.spinVectorAction_gradeSubmodule_equiv`: intertwining of the
  restricted Spin adjoint action on `gradeSubmodule Q k` with `⋀^k (spinVectorAction Q s)`.
* `LinearAlgebra.SpinCCartanInterop.evenUnitary_negOne_central_orderTwo`: centrality and exact
  order `2` of `CliffordAlgebra.evenUnitaryGroup.negOne Q` when `2` is invertible and `R` is
  nontrivial.
* `LinearAlgebra.SpinCCartanInterop.spinCKernelInclusion`,
  `LinearAlgebra.SpinCCartanInterop.spinCKernelEquivZModTwo`,
  `LinearAlgebra.SpinCCartanInterop.spinCGroup_shortExact_spin_circle`,
  `LinearAlgebra.SpinCCartanInterop.spinCGroup_shortExact_ofSpin_det`,
  `LinearAlgebra.SpinCCartanInterop.spinCGroup_shortExact_ofCircle_toSpecialOrthogonal`,
  `LinearAlgebra.SpinCCartanInterop.spinCAdjointAlgEquiv`: exactness of the central
  `ℤ/2ℤ`-quotient sequence and companion sequences for `Spinᶜ(Q)` and the induced grade-preserving
  adjoint action on `CliffordAlgebra Q`.
* `LinearAlgebra.SpinCCartanInterop.euclideanPlaneForm` and concrete non-vacuity witnesses on
  `Fin 2 → ℝ`.
-/

public section

universe u v w

open scoped DirectSum

namespace LinearAlgebra.SpinCCartanInterop

/-! ### Characteristic-free Spin conjugation, involutions, and parity invariance -/

section SpinConjugation

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

private lemma spinGroup_reverse_coe (Q : QuadraticForm R M) (s : spinGroup Q) :
    CliffordAlgebra.reverse (s : CliffordAlgebra Q) = star (s : CliffordAlgebra Q) := by
  simpa [CliffordAlgebra.coe_spinGroupToEven_apply] using
    CliffordAlgebra.reverse_eq_star_of_mem_even (Q := Q) (CliffordAlgebra.spinGroupToEven Q s)

private lemma spinGroup_star_mul_self (Q : QuadraticForm R M) (s : spinGroup Q) :
    star (s : CliffordAlgebra Q) * (s : CliffordAlgebra Q) = 1 := by
  have hunit := CliffordAlgebra.evenUnitaryGroup.reverse_mul_self Q
    (CliffordAlgebra.spinGroupToEvenUnitary Q s)
  simp only [CliffordAlgebra.coe_spinGroupToEvenUnitary_apply] at hunit
  rw [← spinGroup_reverse_coe]
  exact hunit

private lemma spinGroup_self_mul_star (Q : QuadraticForm R M) (s : spinGroup Q) :
    (s : CliffordAlgebra Q) * star (s : CliffordAlgebra Q) = 1 := by
  have hunit := CliffordAlgebra.evenUnitaryGroup.self_mul_reverse Q
    (CliffordAlgebra.spinGroupToEvenUnitary Q s)
  simp only [CliffordAlgebra.coe_spinGroupToEvenUnitary_apply] at hunit
  rw [← spinGroup_reverse_coe]
  exact hunit

private lemma spinGroup_coe_mem_evenOdd_zero (Q : QuadraticForm R M) (s : spinGroup Q) :
    (s : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q 0 := by
  simpa [CliffordAlgebra.coe_spinGroupToEvenUnitary_apply] using
    CliffordAlgebra.evenUnitaryGroup.coe_mem_evenOdd_zero Q
      (CliffordAlgebra.spinGroupToEvenUnitary Q s).2

private lemma spinGroup_star_coe_mem_evenOdd_zero (Q : QuadraticForm R M) (s : spinGroup Q) :
    star (s : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q 0 := by
  rw [← spinGroup_reverse_coe]
  have hinv := CliffordAlgebra.evenUnitaryGroup.reverse_eq_inv Q
    (CliffordAlgebra.spinGroupToEvenUnitary Q s)
  simp only [CliffordAlgebra.coe_spinGroupToEvenUnitary_apply] at hinv
  rw [show CliffordAlgebra.reverse (s : CliffordAlgebra Q) = ↑(spinGroup.toUnits s)⁻¹ from hinv]
  have hmem : spinGroup.toUnits s ∈ CliffordAlgebra.evenUnitaryGroup Q := by
    simpa [CliffordAlgebra.coe_spinGroupToEvenUnitary_apply] using
      (CliffordAlgebra.spinGroupToEvenUnitary Q s).2
  exact CliffordAlgebra.evenUnitaryGroup.coe_mem_evenOdd_zero Q
    ((CliffordAlgebra.evenUnitaryGroup Q).inv_mem hmem)

private lemma spinGroup_involute_coe (Q : QuadraticForm R M) (s : spinGroup Q) :
    CliffordAlgebra.involute (s : CliffordAlgebra Q) = (s : CliffordAlgebra Q) :=
  CliffordAlgebra.involute_eq_of_mem_even (spinGroup_coe_mem_evenOdd_zero Q s)

private def spinConjAlgHom (Q : QuadraticForm R M) (s : spinGroup Q) :
    CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q where
  toFun x := (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)
  map_one' := by rw [mul_one, spinGroup_self_mul_star]
  map_mul' x y := by
    calc (s : CliffordAlgebra Q) * (x * y) * star (s : CliffordAlgebra Q)
        = (s : CliffordAlgebra Q) * x * (1 * y) * star (s : CliffordAlgebra Q) := by
            simp only [one_mul, mul_assoc]
      _ = (s : CliffordAlgebra Q) * x *
            (star (s : CliffordAlgebra Q) * (s : CliffordAlgebra Q) * y) *
            star (s : CliffordAlgebra Q) := by rw [spinGroup_star_mul_self]
      _ = ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) *
            ((s : CliffordAlgebra Q) * y * star (s : CliffordAlgebra Q)) := by
            simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, spinGroup_self_mul_star, mul_one]

/-- Twisted adjoint conjugation commutes with `CliffordAlgebra.involute`, independently of
characteristic. -/
theorem spinConj_involute (Q : QuadraticForm R M) (s : spinGroup Q) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * CliffordAlgebra.involute x * star (s : CliffordAlgebra Q) =
      CliffordAlgebra.involute ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) := by
  have hstar : CliffordAlgebra.involute (star (s : CliffordAlgebra Q)) =
      star (s : CliffordAlgebra Q) := by
    rw [← spinGroup_reverse_coe, ← CliffordAlgebra.reverse_involute, spinGroup_involute_coe]
  rw [map_mul, map_mul, spinGroup_involute_coe, hstar]

/-- Twisted adjoint conjugation commutes with `CliffordAlgebra.reverse`, independently of
characteristic. -/
theorem spinConj_reverse (Q : QuadraticForm R M) (s : spinGroup Q) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * CliffordAlgebra.reverse x * star (s : CliffordAlgebra Q) =
      CliffordAlgebra.reverse ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) := by
  rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul, ← spinGroup_reverse_coe,
    CliffordAlgebra.reverse_reverse, mul_assoc]

/-- Twisted adjoint conjugation commutes with `star`, independently of characteristic. -/
theorem spinConj_star (Q : QuadraticForm R M) (s : spinGroup Q) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * star x * star (s : CliffordAlgebra Q) =
      star ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) := by
  rw [star_mul, star_mul, star_star, mul_assoc]

/-- Naturality of twisted adjoint conjugation under an isometry `f : Q₁ →qᵢ Q₂`, independently of
characteristic. -/
theorem map_spinConj {N : Type w} [AddCommGroup N] [Module R N]
    {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N} (f : Q₁ →qᵢ Q₂)
    (s : spinGroup Q₁) (x : CliffordAlgebra Q₁) :
    CliffordAlgebra.map f ((s : CliffordAlgebra Q₁) * x * star (s : CliffordAlgebra Q₁)) =
      (f.spinGroupMap s : CliffordAlgebra Q₂) * CliffordAlgebra.map f x *
        star (f.spinGroupMap s : CliffordAlgebra Q₂) := by
  rw [map_mul, map_mul, CliffordAlgebra.map_star, QuadraticMap.Isometry.coe_spinGroupMap_apply]

private lemma spinConj_mem_evenOdd (Q : QuadraticForm R M) (s : spinGroup Q) (p : ZMod 2)
    {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.evenOdd Q p) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q p := by
  have h1 := SetLike.mul_mem_graded (spinGroup_coe_mem_evenOdd_zero Q s) hx
  have h2 := SetLike.mul_mem_graded h1 (spinGroup_star_coe_mem_evenOdd_zero Q s)
  simpa using h2

/-- Twisted adjoint Spin conjugation preserves `CliffordAlgebra.evenOdd Q p` for all `p : ZMod 2`,
without requiring `2` to be invertible. -/
theorem spinConj_mem_evenOdd_iff (Q : QuadraticForm R M) (s : spinGroup Q)
    (p : ZMod 2) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈ CliffordAlgebra.evenOdd Q p ↔
      x ∈ CliffordAlgebra.evenOdd Q p := by
  refine ⟨fun hx ↦ ?_, spinConj_mem_evenOdd Q s p⟩
  have hback := spinConj_mem_evenOdd Q s⁻¹ p hx
  have hinv : ((s⁻¹ : spinGroup Q) : CliffordAlgebra Q) = star (s : CliffordAlgebra Q) := by
    have hcoe : ((s⁻¹ : spinGroup Q) : CliffordAlgebra Q) * (s : CliffordAlgebra Q) = 1 :=
      congrArg Subtype.val (inv_mul_cancel s)
    calc ((s⁻¹ : spinGroup Q) : CliffordAlgebra Q)
        = ((s⁻¹ : spinGroup Q) : CliffordAlgebra Q) *
            ((s : CliffordAlgebra Q) * star (s : CliffordAlgebra Q)) := by
            rw [spinGroup_self_mul_star, mul_one]
      _ = (((s⁻¹ : spinGroup Q) : CliffordAlgebra Q) * (s : CliffordAlgebra Q)) *
            star (s : CliffordAlgebra Q) := (mul_assoc _ _ _).symm
      _ = star (s : CliffordAlgebra Q) := by rw [hcoe, one_mul]
  rw [hinv, star_star] at hback
  have hcancel : star (s : CliffordAlgebra Q) *
      ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) *
      (s : CliffordAlgebra Q) = x := by
    calc star (s : CliffordAlgebra Q) *
          ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) * (s : CliffordAlgebra Q)
        = (star (s : CliffordAlgebra Q) * (s : CliffordAlgebra Q)) * x *
          (star (s : CliffordAlgebra Q) * (s : CliffordAlgebra Q)) := by simp only [mul_assoc]
      _ = x := by rw [spinGroup_star_mul_self, one_mul, mul_one]
  rwa [hcancel] at hback

/-- Twisted adjoint Spin conjugation preserves the even subalgebra `CliffordAlgebra.even Q`,
without requiring `2` to be invertible. -/
theorem spinConj_mem_even_iff (Q : QuadraticForm R M) (s : spinGroup Q) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈ CliffordAlgebra.even Q ↔
      x ∈ CliffordAlgebra.even Q := by
  have heq : ∀ y : CliffordAlgebra Q,
      y ∈ CliffordAlgebra.even Q ↔ y ∈ CliffordAlgebra.evenOdd Q 0 := fun y ↦ by
    rw [← CliffordAlgebra.even_toSubmodule Q]; rfl
  rw [heq, heq]
  exact spinConj_mem_evenOdd_iff Q s 0 x

private lemma exteriorAlgebra_map_mem_exteriorPower (f : M →ₗ[R] M) {k : ℕ}
    {y : ExteriorAlgebra R M} (hy : y ∈ ⋀[R]^k M) :
    ExteriorAlgebra.map f y ∈ ⋀[R]^k M := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    change ExteriorAlgebra.map f (algebraMap R (ExteriorAlgebra R M) r) ∈
      LinearMap.range (ExteriorAlgebra.ι R) ^ 0
    rw [AlgHom.commutes, pow_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  | add x y _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul m hm j x _ hx =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, ExteriorAlgebra.map_apply_ι]
    change ExteriorAlgebra.ι R (f v) * ExteriorAlgebra.map f x ∈
      LinearMap.range (ExteriorAlgebra.ι R) ^ (j + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (f v)) hx

end SpinConjugation

/-! ### Twisted adjoint Spin algebra automorphism and exterior-grade preservation -/

section SpinAdjoint

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)]

/-- The `R`-algebra automorphism of `CliffordAlgebra Q` induced by the orthogonal transformation
`CliffordAlgebra.spinToOrthogonal Q s` via `CliffordAlgebra.equivOfIsometry`. -/
noncomputable def spinAdjointAlgEquiv (Q : QuadraticForm R M) (s : spinGroup Q) :
    CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q :=
  CliffordAlgebra.equivOfIsometry
    (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
      (CliffordAlgebra.spinToOrthogonal Q s))

/-- Definitional unfolding of `spinAdjointAlgEquiv`. -/
theorem spinAdjointAlgEquiv_def (Q : QuadraticForm R M) (s : spinGroup Q) :
    spinAdjointAlgEquiv Q s =
      CliffordAlgebra.equivOfIsometry
        (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
          (CliffordAlgebra.spinToOrthogonal Q s)) := by rfl

/-- Action of `spinAdjointAlgEquiv` on Clifford generators `ι Q m`. -/
@[simp]
theorem spinAdjointAlgEquiv_ι (Q : QuadraticForm R M) (s : spinGroup Q) (m : M) :
    spinAdjointAlgEquiv Q s (CliffordAlgebra.ι Q m) =
      CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q s m) := by
  rw [spinAdjointAlgEquiv_def, CliffordAlgebra.equivOfIsometry_apply]
  have hcomp := LinearMap.congr_fun
    (CliffordAlgebra.map_comp_ι
      (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
        (CliffordAlgebra.spinToOrthogonal Q s)).toIsometry) m
  change CliffordAlgebra.map _ (CliffordAlgebra.ι Q m) = _
  rw [show CliffordAlgebra.map
      (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
        (CliffordAlgebra.spinToOrthogonal Q s)).toIsometry (CliffordAlgebra.ι Q m) =
      CliffordAlgebra.ι Q
        ((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
          (CliffordAlgebra.spinToOrthogonal Q s)) m) from hcomp]
  congr 1
  rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
    CliffordAlgebra.coe_spinToOrthogonal_apply]

/-- Exact twisted-adjoint conjugation formula for `spinAdjointAlgEquiv`: for every `s ∈ Spin(Q)`
and `x ∈ Cl(Q)`, `spinAdjointAlgEquiv Q s x = s * x * star s`. -/
theorem spinAdjointAlgEquiv_apply (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s x = (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) := by
  have h : (spinAdjointAlgEquiv Q s).toAlgHom = spinConjAlgHom Q s := by
    apply CliffordAlgebra.hom_ext
    ext m
    change spinAdjointAlgEquiv Q s (CliffordAlgebra.ι Q m) =
      (s : CliffordAlgebra Q) * CliffordAlgebra.ι Q m * star (s : CliffordAlgebra Q)
    rw [spinAdjointAlgEquiv_ι, CliffordAlgebra.ι_spinVectorAction_apply]
  exact AlgHom.congr_fun h x

/-- Twisted adjoint conjugation of a generator `ι Q m` recovers `ι Q (spinVectorAction Q s m)`. -/
theorem spinConj_ι (Q : QuadraticForm R M) (s : spinGroup Q) (m : M) :
    (s : CliffordAlgebra Q) * CliffordAlgebra.ι Q m * star (s : CliffordAlgebra Q) =
      CliffordAlgebra.ι Q (CliffordAlgebra.spinVectorAction Q s m) :=
  (CliffordAlgebra.ι_spinVectorAction_apply Q s m).symm

/-- The identity element of `Spin(Q)` acts trivially by `spinAdjointAlgEquiv`. -/
@[simp]
theorem spinAdjointAlgEquiv_one (Q : QuadraticForm R M) :
    spinAdjointAlgEquiv Q 1 = AlgEquiv.refl := by
  ext x; rw [spinAdjointAlgEquiv_apply]; simp

/-- `spinAdjointAlgEquiv` is multiplicative in the `Spin(Q)` argument. -/
@[simp]
theorem spinAdjointAlgEquiv_mul (Q : QuadraticForm R M) (s t : spinGroup Q) :
    spinAdjointAlgEquiv Q (s * t) = spinAdjointAlgEquiv Q s * spinAdjointAlgEquiv Q t := by
  ext x
  change spinAdjointAlgEquiv Q (s * t) x = spinAdjointAlgEquiv Q s (spinAdjointAlgEquiv Q t x)
  rw [spinAdjointAlgEquiv_apply, spinAdjointAlgEquiv_apply, spinAdjointAlgEquiv_apply]
  have hmul : ((s * t : spinGroup Q) : CliffordAlgebra Q) =
      (s : CliffordAlgebra Q) * (t : CliffordAlgebra Q) := rfl
  rw [hmul, star_mul]
  simp only [mul_assoc]

/-- Composition form of multiplicativity for `spinAdjointAlgEquiv`. -/
theorem spinAdjointAlgEquiv_mul_eq_trans (Q : QuadraticForm R M) (s t : spinGroup Q) :
    spinAdjointAlgEquiv Q (s * t) =
      (spinAdjointAlgEquiv Q t).trans (spinAdjointAlgEquiv Q s) := by
  ext x
  change spinAdjointAlgEquiv Q (s * t) x = spinAdjointAlgEquiv Q s (spinAdjointAlgEquiv Q t x)
  rw [spinAdjointAlgEquiv_mul]; rfl

/-- Inverse compatibility of `spinAdjointAlgEquiv` in the automorphism group. -/
theorem spinAdjointAlgEquiv_inv (Q : QuadraticForm R M) (s : spinGroup Q) :
    spinAdjointAlgEquiv Q s⁻¹ = (spinAdjointAlgEquiv Q s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← spinAdjointAlgEquiv_mul, inv_mul_cancel, spinAdjointAlgEquiv_one]; rfl

/-- Symmetry compatibility of `spinAdjointAlgEquiv`. -/
@[simp]
theorem spinAdjointAlgEquiv_symm (Q : QuadraticForm R M) (s : spinGroup Q) :
    (spinAdjointAlgEquiv Q s).symm = spinAdjointAlgEquiv Q s⁻¹ :=
  (spinAdjointAlgEquiv_inv Q s).symm

/-- The group homomorphism `Spin(Q) →* Aut_{R-Alg}(Cl(Q))` sending `s` to
`spinAdjointAlgEquiv Q s`. -/
noncomputable def spinAdjointAlgEquivHom (Q : QuadraticForm R M) :
    spinGroup Q →* (CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q) where
  toFun := spinAdjointAlgEquiv Q
  map_one' := spinAdjointAlgEquiv_one Q
  map_mul' := spinAdjointAlgEquiv_mul Q

/-- Evaluation of `spinAdjointAlgEquivHom`. -/
@[simp]
theorem spinAdjointAlgEquivHom_apply (Q : QuadraticForm R M) (s : spinGroup Q) :
    spinAdjointAlgEquivHom Q s = spinAdjointAlgEquiv Q s := by rfl

/-- `spinAdjointAlgEquiv` commutes with the grade involution `CliffordAlgebra.involute`. -/
theorem spinAdjointAlgEquiv_involute (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s (CliffordAlgebra.involute x) =
      CliffordAlgebra.involute (spinAdjointAlgEquiv Q s x) := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.map_involute _ x

/-- `spinAdjointAlgEquiv` commutes with reversion `CliffordAlgebra.reverse`. -/
theorem spinAdjointAlgEquiv_reverse (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s (CliffordAlgebra.reverse x) =
      CliffordAlgebra.reverse (spinAdjointAlgEquiv Q s x) := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.map_reverse _ x

/-- `spinAdjointAlgEquiv` commutes with Clifford conjugation `star`. -/
theorem spinAdjointAlgEquiv_star (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s (star x) = star (spinAdjointAlgEquiv Q s x) := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.map_star _ x

/-- Naturality of `spinAdjointAlgEquiv` under an isometry `f : Q₁ →qᵢ Q₂`. -/
theorem map_spinAdjointAlgEquiv {N : Type w} [AddCommGroup N] [Module R N]
    {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N} (f : Q₁ →qᵢ Q₂)
    (s : spinGroup Q₁) (x : CliffordAlgebra Q₁) :
    CliffordAlgebra.map f (spinAdjointAlgEquiv Q₁ s x) =
      spinAdjointAlgEquiv Q₂ (f.spinGroupMap s) (CliffordAlgebra.map f x) := by
  rw [spinAdjointAlgEquiv_apply, spinAdjointAlgEquiv_apply]
  exact map_spinConj f s x

/-- `spinAdjointAlgEquiv` preserves each parity component `CliffordAlgebra.evenOdd Q p`. -/
theorem spinAdjointAlgEquiv_mem_evenOdd_iff (Q : QuadraticForm R M) (s : spinGroup Q)
    (p : ZMod 2) (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s x ∈ CliffordAlgebra.evenOdd Q p ↔ x ∈ CliffordAlgebra.evenOdd Q p := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.equivOfIsometry_mem_evenOdd_iff _

/-- The image of `CliffordAlgebra.evenOdd Q p` under `spinAdjointAlgEquiv Q s` equals
`CliffordAlgebra.evenOdd Q p`. -/
theorem spinAdjointAlgEquiv_map_evenOdd (Q : QuadraticForm R M) (s : spinGroup Q) (p : ZMod 2) :
    (CliffordAlgebra.evenOdd Q p).map (spinAdjointAlgEquiv Q s).toLinearMap =
      CliffordAlgebra.evenOdd Q p := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.map_evenOdd_equivOfIsometry _ p

/-! ### Exterior-grade preservation and intertwining with `⋀^k (spinVectorAction Q s)` -/

/-- The linear automorphism of the `k`-th exterior power `⋀[R]^k M` induced functorially by the
orthogonal transformation `CliffordAlgebra.spinVectorAction Q s`. -/
noncomputable def exteriorPowerOrthogonalEquiv (Q : QuadraticForm R M) (s : spinGroup Q) (k : ℕ) :
    (⋀[R]^k M) ≃ₗ[R] (⋀[R]^k M) where
  toFun y := ⟨ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s).toLinearMap y.1,
    exteriorAlgebra_map_mem_exteriorPower _ y.2⟩
  invFun y := ⟨ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s⁻¹).toLinearMap y.1,
    exteriorAlgebra_map_mem_exteriorPower _ y.2⟩
  map_add' y₁ y₂ := by ext; exact map_add _ y₁.1 y₂.1
  map_smul' r y := by ext; exact map_smul _ r y.1
  left_inv y := by
    ext
    change ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s⁻¹).toLinearMap
        (ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s).toLinearMap y.1) = y.1
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hcomp : (CliffordAlgebra.spinVectorAction Q s⁻¹).toLinearMap.comp
        (CliffordAlgebra.spinVectorAction Q s).toLinearMap = LinearMap.id := by
      ext m
      have hmul := CliffordAlgebra.spinVectorAction_mul Q s⁻¹ s
      rw [inv_mul_cancel, CliffordAlgebra.spinVectorAction_one] at hmul
      exact LinearEquiv.congr_fun hmul.symm m
    rw [hcomp, ExteriorAlgebra.map_id]; rfl
  right_inv y := by
    ext
    change ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s).toLinearMap
        (ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s⁻¹).toLinearMap y.1) = y.1
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have hcomp : (CliffordAlgebra.spinVectorAction Q s).toLinearMap.comp
        (CliffordAlgebra.spinVectorAction Q s⁻¹).toLinearMap = LinearMap.id := by
      ext m
      have hmul := CliffordAlgebra.spinVectorAction_mul Q s s⁻¹
      rw [mul_inv_cancel, CliffordAlgebra.spinVectorAction_one] at hmul
      exact LinearEquiv.congr_fun hmul.symm m
    rw [hcomp, ExteriorAlgebra.map_id]; rfl

/-- Coercion of `exteriorPowerOrthogonalEquiv Q s k` to `ExteriorAlgebra R M`. -/
@[simp]
theorem coe_exteriorPowerOrthogonalEquiv_apply (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (y : ⋀[R]^k M) :
    (exteriorPowerOrthogonalEquiv Q s k y : ExteriorAlgebra R M) =
      ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s).toLinearMap y := by rfl

/-- `exteriorPowerOrthogonalEquiv` at `1 ∈ Spin(Q)` is the identity linear equivalence. -/
@[simp]
theorem exteriorPowerOrthogonalEquiv_one (Q : QuadraticForm R M) (k : ℕ) :
    exteriorPowerOrthogonalEquiv Q 1 k = LinearEquiv.refl R _ := by
  ext y
  rw [coe_exteriorPowerOrthogonalEquiv_apply, CliffordAlgebra.spinVectorAction_one]
  change ExteriorAlgebra.map LinearMap.id y.1 = y.1
  rw [ExteriorAlgebra.map_id]; rfl

/-- Multiplicativity of `exteriorPowerOrthogonalEquiv` in `Spin(Q)`. -/
theorem exteriorPowerOrthogonalEquiv_mul (Q : QuadraticForm R M) (s t : spinGroup Q) (k : ℕ) :
    exteriorPowerOrthogonalEquiv Q (s * t) k =
      (exteriorPowerOrthogonalEquiv Q t k).trans (exteriorPowerOrthogonalEquiv Q s k) := by
  ext y
  change ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q (s * t)).toLinearMap y.1 =
    ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s).toLinearMap
      (ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q t).toLinearMap y.1)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hlin : (CliffordAlgebra.spinVectorAction Q (s * t)).toLinearMap =
      (CliffordAlgebra.spinVectorAction Q s).toLinearMap.comp
        (CliffordAlgebra.spinVectorAction Q t).toLinearMap := by
    ext m
    change CliffordAlgebra.spinVectorAction Q (s * t) m =
      CliffordAlgebra.spinVectorAction Q s (CliffordAlgebra.spinVectorAction Q t m)
    rw [CliffordAlgebra.spinVectorAction_mul]; rfl
  rw [hlin]

/-- Symmetry of `exteriorPowerOrthogonalEquiv`. -/
@[simp]
theorem exteriorPowerOrthogonalEquiv_symm (Q : QuadraticForm R M) (s : spinGroup Q) (k : ℕ) :
    (exteriorPowerOrthogonalEquiv Q s k).symm = exteriorPowerOrthogonalEquiv Q s⁻¹ k := by
  ext y; rfl

/-- `spinAdjointAlgEquiv` maps `gradeSubmodule Q k` into itself for every `k : ℕ`. -/
theorem spinAdjointAlgEquiv_mem_gradeSubmodule (Q : QuadraticForm R M) (s : spinGroup Q)
    {k : ℕ} {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.gradeSubmodule Q k) :
    spinAdjointAlgEquiv Q s x ∈ CliffordAlgebra.gradeSubmodule Q k := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.map_mem_gradeSubmodule _ hx

/-- `spinAdjointAlgEquiv` preserves `gradeSubmodule Q k` bijectively for every `k : ℕ`. -/
theorem spinAdjointAlgEquiv_mem_gradeSubmodule_iff (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s x ∈ CliffordAlgebra.gradeSubmodule Q k ↔
      x ∈ CliffordAlgebra.gradeSubmodule Q k := by
  refine ⟨fun hx ↦ ?_, spinAdjointAlgEquiv_mem_gradeSubmodule Q s⟩
  have hback := spinAdjointAlgEquiv_mem_gradeSubmodule Q s⁻¹ hx
  rwa [← spinAdjointAlgEquiv_symm, AlgEquiv.symm_apply_apply] at hback

/-- Twisted adjoint Spin conjugation maps `gradeSubmodule Q k` into itself. -/
theorem spinConj_mem_gradeSubmodule (Q : QuadraticForm R M) (s : spinGroup Q)
    {k : ℕ} {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.gradeSubmodule Q k) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈
      CliffordAlgebra.gradeSubmodule Q k := by
  rw [← spinAdjointAlgEquiv_apply]; exact spinAdjointAlgEquiv_mem_gradeSubmodule Q s hx

/-- Twisted adjoint Spin conjugation preserves `gradeSubmodule Q k` for every degree `k : ℕ`. -/
theorem spinConj_mem_gradeSubmodule_iff (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈
        CliffordAlgebra.gradeSubmodule Q k ↔
      x ∈ CliffordAlgebra.gradeSubmodule Q k := by
  rw [← spinAdjointAlgEquiv_apply]; exact spinAdjointAlgEquiv_mem_gradeSubmodule_iff Q s k x

/-- Twisted adjoint Spin conjugation preserves the grade-`1` subspace
`CliffordAlgebra.gradeSubmodule Q 1`. -/
theorem spinVectorAction_preserves_gradeOne (Q : QuadraticForm R M) (s : spinGroup Q)
    {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.gradeSubmodule Q 1) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈
      CliffordAlgebra.gradeSubmodule Q 1 :=
  spinConj_mem_gradeSubmodule Q s hx

/-- Bidirectional preservation of the grade-`1` subspace `CliffordAlgebra.gradeSubmodule Q 1`
under twisted adjoint Spin conjugation. -/
theorem spinVectorAction_preserves_gradeOne_iff (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) ∈
        CliffordAlgebra.gradeSubmodule Q 1 ↔
      x ∈ CliffordAlgebra.gradeSubmodule Q 1 :=
  spinConj_mem_gradeSubmodule_iff Q s 1 x

/-- `spinAdjointAlgEquiv` commutes with every grade projection `CliffordAlgebra.gradeProj Q k`. -/
theorem spinAdjointAlgEquiv_gradeProj (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra Q) :
    spinAdjointAlgEquiv Q s (CliffordAlgebra.gradeProj Q k x) =
      CliffordAlgebra.gradeProj Q k (spinAdjointAlgEquiv Q s x) := by
  rw [spinAdjointAlgEquiv_def]; exact CliffordAlgebra.map_gradeProj _ k x

/-- Twisted adjoint Spin conjugation commutes with every grade projection
`CliffordAlgebra.gradeProj Q k`. -/
theorem spinConj_gradeProj (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra Q) :
    (s : CliffordAlgebra Q) * CliffordAlgebra.gradeProj Q k x * star (s : CliffordAlgebra Q) =
      CliffordAlgebra.gradeProj Q k
        ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) := by
  rw [← spinAdjointAlgEquiv_apply, ← spinAdjointAlgEquiv_apply, spinAdjointAlgEquiv_gradeProj]

/-- Compatibility of `spinAdjointAlgEquiv` with the grade decomposition of `evenOdd Q p` as the
supremum of matching-parity `gradeSubmodule Q k` components. -/
theorem spinAdjointAlgEquiv_map_iSup_gradeSubmodule (Q : QuadraticForm R M) (s : spinGroup Q)
    (p : ZMod 2) :
    (⨆ k : {k : ℕ // (k : ZMod 2) = p}, CliffordAlgebra.gradeSubmodule Q k.1).map
        (spinAdjointAlgEquiv Q s).toLinearMap =
      CliffordAlgebra.evenOdd Q p := by
  rw [← CliffordAlgebra.evenOdd_eq_iSup_gradeSubmodule Q p]
  exact spinAdjointAlgEquiv_map_evenOdd Q s p

/-- Restriction of `spinAdjointAlgEquiv Q s` to the fixed-grade submodule
`CliffordAlgebra.gradeSubmodule Q k`. -/
noncomputable def spinAdjointGradeEquiv (Q : QuadraticForm R M) (s : spinGroup Q) (k : ℕ) :
    CliffordAlgebra.gradeSubmodule Q k ≃ₗ[R] CliffordAlgebra.gradeSubmodule Q k where
  toFun x := ⟨spinAdjointAlgEquiv Q s x.1, spinAdjointAlgEquiv_mem_gradeSubmodule Q s x.2⟩
  invFun x := ⟨spinAdjointAlgEquiv Q s⁻¹ x.1, spinAdjointAlgEquiv_mem_gradeSubmodule Q s⁻¹ x.2⟩
  map_add' x y := by ext; exact map_add (spinAdjointAlgEquiv Q s) x.1 y.1
  map_smul' r x := by ext; exact map_smul (spinAdjointAlgEquiv Q s) r x.1
  left_inv x := by
    ext; change spinAdjointAlgEquiv Q s⁻¹ (spinAdjointAlgEquiv Q s x.1) = x.1
    rw [← spinAdjointAlgEquiv_symm, AlgEquiv.symm_apply_apply]
  right_inv x := by
    ext; change spinAdjointAlgEquiv Q s (spinAdjointAlgEquiv Q s⁻¹ x.1) = x.1
    rw [← spinAdjointAlgEquiv_symm, AlgEquiv.apply_symm_apply]

/-- Coercion of `spinAdjointGradeEquiv Q s k` to `CliffordAlgebra Q`. -/
@[simp]
theorem coe_spinAdjointGradeEquiv_apply (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra.gradeSubmodule Q k) :
    (spinAdjointGradeEquiv Q s k x : CliffordAlgebra Q) = spinAdjointAlgEquiv Q s x := by rfl

/-- Explicit conjugation formula for `spinAdjointGradeEquiv Q s k`. -/
theorem coe_spinAdjointGradeEquiv_apply_eq_conj (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra.gradeSubmodule Q k) :
    (spinAdjointGradeEquiv Q s k x : CliffordAlgebra Q) =
      (s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q) :=
  spinAdjointAlgEquiv_apply Q s x.1

/-- `spinAdjointGradeEquiv` at `1 ∈ Spin(Q)` is the identity linear equivalence. -/
@[simp]
theorem spinAdjointGradeEquiv_one (Q : QuadraticForm R M) (k : ℕ) :
    spinAdjointGradeEquiv Q 1 k = LinearEquiv.refl R _ := by ext x; simp

/-- Multiplicativity of `spinAdjointGradeEquiv` in `Spin(Q)`. -/
theorem spinAdjointGradeEquiv_mul (Q : QuadraticForm R M) (s t : spinGroup Q) (k : ℕ) :
    spinAdjointGradeEquiv Q (s * t) k =
      (spinAdjointGradeEquiv Q t k).trans (spinAdjointGradeEquiv Q s k) := by
  ext x
  change spinAdjointAlgEquiv Q (s * t) x.1 =
    spinAdjointAlgEquiv Q s (spinAdjointAlgEquiv Q t x.1)
  rw [spinAdjointAlgEquiv_mul]; rfl

/-- Symmetry of `spinAdjointGradeEquiv`. -/
@[simp]
theorem spinAdjointGradeEquiv_symm (Q : QuadraticForm R M) (s : spinGroup Q) (k : ℕ) :
    (spinAdjointGradeEquiv Q s k).symm = spinAdjointGradeEquiv Q s⁻¹ k := by ext x; rfl

/-- `spinAdjointAlgEquiv` intertwines `CliffordAlgebra.gradeDecomposeEquiv Q` componentwise via
`spinAdjointGradeEquiv`. -/
theorem gradeDecomposeEquiv_spinAdjointAlgEquiv (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) (k : ℕ) :
    CliffordAlgebra.gradeDecomposeEquiv Q (spinAdjointAlgEquiv Q s x) k =
      spinAdjointGradeEquiv Q s k (CliffordAlgebra.gradeDecomposeEquiv Q x k) := by
  ext
  rw [CliffordAlgebra.coe_gradeDecomposeEquiv_apply, coe_spinAdjointGradeEquiv_apply,
    CliffordAlgebra.coe_gradeDecomposeEquiv_apply, spinAdjointAlgEquiv_gradeProj]

/-- Twisted adjoint Spin conjugation intertwines `CliffordAlgebra.gradeDecomposeEquiv Q`
componentwise via `spinAdjointGradeEquiv`. -/
theorem gradeDecomposeEquiv_spinConj (Q : QuadraticForm R M) (s : spinGroup Q)
    (x : CliffordAlgebra Q) (k : ℕ) :
    CliffordAlgebra.gradeDecomposeEquiv Q
        ((s : CliffordAlgebra Q) * x * star (s : CliffordAlgebra Q)) k =
      spinAdjointGradeEquiv Q s k (CliffordAlgebra.gradeDecomposeEquiv Q x k) := by
  rw [← spinAdjointAlgEquiv_apply]; exact gradeDecomposeEquiv_spinAdjointAlgEquiv Q s x k

/-- Under `CliffordAlgebra.gradeSubmoduleEquiv Q k`, the restricted Spin adjoint action
`spinAdjointGradeEquiv Q s k` intertwines with the induced `k`-th exterior power action
`exteriorPowerOrthogonalEquiv Q s k`. -/
theorem spinVectorAction_gradeSubmodule_equiv (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) (x : CliffordAlgebra.gradeSubmodule Q k) :
    CliffordAlgebra.gradeSubmoduleEquiv Q k (spinAdjointGradeEquiv Q s k x) =
      exteriorPowerOrthogonalEquiv Q s k (CliffordAlgebra.gradeSubmoduleEquiv Q k x) := by
  ext
  rw [CliffordAlgebra.gradeSubmoduleEquiv_apply, coe_spinAdjointGradeEquiv_apply,
    coe_exteriorPowerOrthogonalEquiv_apply, CliffordAlgebra.gradeSubmoduleEquiv_apply,
    spinAdjointAlgEquiv_def]
  change CliffordAlgebra.equivExterior Q
      (CliffordAlgebra.map
        (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
          (CliffordAlgebra.spinToOrthogonal Q s)).toIsometry x.1) =
    ExteriorAlgebra.map (CliffordAlgebra.spinVectorAction Q s).toLinearMap
      (CliffordAlgebra.equivExterior Q x.1)
  rw [CliffordAlgebra.equivExterior_map]
  have hlin : (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
      (CliffordAlgebra.spinToOrthogonal Q s)).toIsometry.toLinearMap =
      (CliffordAlgebra.spinVectorAction Q s).toLinearMap := by
    ext m
    change (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
        (CliffordAlgebra.spinToOrthogonal Q s)) m = CliffordAlgebra.spinVectorAction Q s m
    rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
      CliffordAlgebra.coe_spinToOrthogonal_apply]
  rw [hlin]

/-- Conjugating `exteriorPowerOrthogonalEquiv Q s k` by `CliffordAlgebra.gradeSubmoduleEquiv Q k`
recovers `spinAdjointGradeEquiv Q s k` as a linear equivalence. -/
theorem spinVectorAction_gradeSubmodule_equiv_trans (Q : QuadraticForm R M) (s : spinGroup Q)
    (k : ℕ) :
    (CliffordAlgebra.gradeSubmoduleEquiv Q k).trans
        ((exteriorPowerOrthogonalEquiv Q s k).trans
          (CliffordAlgebra.gradeSubmoduleEquiv Q k).symm) =
      spinAdjointGradeEquiv Q s k := by
  ext x
  simp only [LinearEquiv.trans_apply]
  rw [← spinVectorAction_gradeSubmodule_equiv Q s k x, LinearEquiv.symm_apply_apply]

end SpinAdjoint

/-! ### Central order-two element of the even unitary group and Spin inclusion -/

section EvenUnitaryCenter

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- When `2` is invertible in `R`, the canonical structure map `algebraMap R (CliffordAlgebra Q)`
is injective (retracted through `CliffordAlgebra.equivExterior` and
`ExteriorAlgebra.algebraMapInv`). -/
theorem algebraMap_injective_of_invertible_two (Q : QuadraticForm R M) [Invertible (2 : R)] :
    Function.Injective (algebraMap R (CliffordAlgebra Q)) := by
  intro r₁ r₂ h
  have h' := congrArg (fun z ↦ ExteriorAlgebra.algebraMapInv (CliffordAlgebra.equivExterior Q z)) h
  simpa [CliffordAlgebra.equivExterior_algebraMap, ExteriorAlgebra.algebraMap_leftInverse M r₁,
    ExteriorAlgebra.algebraMap_leftInverse M r₂] using h'

/-- The element `-1` in `CliffordAlgebra.evenUnitaryGroup Q` is central. -/
theorem evenUnitary_negOne_mem_center (Q : QuadraticForm R M) :
    CliffordAlgebra.evenUnitaryGroup.negOne Q ∈
      Subgroup.center (CliffordAlgebra.evenUnitaryGroup Q) := by
  rw [Subgroup.mem_center_iff]
  intro g; apply Subtype.ext; apply Units.ext
  simp [CliffordAlgebra.evenUnitaryGroup.coe_negOne]

/-- The element `-1` in `CliffordAlgebra.evenUnitaryGroup Q` squares to `1`. -/
@[simp]
theorem evenUnitary_negOne_mul_self (Q : QuadraticForm R M) :
    CliffordAlgebra.evenUnitaryGroup.negOne Q * CliffordAlgebra.evenUnitaryGroup.negOne Q = 1 := by
  apply Subtype.ext; apply Units.ext; simp [CliffordAlgebra.evenUnitaryGroup.coe_negOne]

/-- When `2` is invertible in a nontrivial commutative ring `R`, the element `-1` in
`CliffordAlgebra.evenUnitaryGroup Q` is distinct from `1`. -/
theorem evenUnitary_negOne_ne_one (Q : QuadraticForm R M) [Invertible (2 : R)] [Nontrivial R] :
    CliffordAlgebra.evenUnitaryGroup.negOne Q ≠ 1 := by
  intro h
  have hval : (-1 : CliffordAlgebra Q) = 1 := by
    have hu := congrArg (fun u : CliffordAlgebra.evenUnitaryGroup Q ↦
      ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) h
    simpa [CliffordAlgebra.evenUnitaryGroup.coe_negOne] using hu
  have h1 : (-1 : R) = 1 := algebraMap_injective_of_invertible_two Q (by simpa using hval)
  have htwo : (2 : R) = 0 := by
    calc (2 : R) = (1 : R) + 1 := one_add_one_eq_two.symm
      _ = (-1 : R) + 1 := by rw [h1]
      _ = 0 := by ring
  have hmul : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  have h0 : (2 : R) * ⅟(2 : R) = 0 := (congrArg (· * ⅟(2 : R)) htwo).trans (zero_mul _)
  exact one_ne_zero (hmul.symm.trans h0)

/-- When `2` is invertible in a nontrivial commutative ring `R`, the element `-1` in
`CliffordAlgebra.evenUnitaryGroup Q` has exact multiplicative order `2`. -/
theorem evenUnitary_negOne_orderOf (Q : QuadraticForm R M) [Invertible (2 : R)] [Nontrivial R] :
    orderOf (CliffordAlgebra.evenUnitaryGroup.negOne Q) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [sq, evenUnitary_negOne_mul_self]) (evenUnitary_negOne_ne_one Q)

/-- Combined centrality and exact order-two theorem for
`CliffordAlgebra.evenUnitaryGroup.negOne`. -/
theorem evenUnitary_negOne_central_orderTwo (Q : QuadraticForm R M) [Invertible (2 : R)]
    [Nontrivial R] :
    CliffordAlgebra.evenUnitaryGroup.negOne Q ∈
        Subgroup.center (CliffordAlgebra.evenUnitaryGroup Q) ∧
      orderOf (CliffordAlgebra.evenUnitaryGroup.negOne Q) = 2 :=
  ⟨evenUnitary_negOne_mem_center Q, evenUnitary_negOne_orderOf Q⟩

/-- The canonical inclusion `Spin(Q) →* evenUnitaryGroup Q` sends `spinGroup.negOne` to
`evenUnitaryGroup.negOne`. -/
theorem spinGroupToEvenUnitary_negOne {K : Type u} [Field K] [Module K M]
    (Q : QuadraticForm K M) (hQ : Q ≠ 0) :
    CliffordAlgebra.spinGroupToEvenUnitary Q (CliffordAlgebra.spinGroup.negOne Q hQ) =
      CliffordAlgebra.evenUnitaryGroup.negOne Q := by
  apply Subtype.ext; apply Units.ext
  rw [CliffordAlgebra.coe_spinGroupToEvenUnitary_apply,
    CliffordAlgebra.evenUnitaryGroup.coe_negOne]
  exact CliffordAlgebra.spinGroup.coe_negOne Q hQ

private lemma evenUnitary_conj_mem_evenOdd (Q : QuadraticForm R M)
    (u : CliffordAlgebra.evenUnitaryGroup Q) (p : ZMod 2) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.evenOdd Q p) :
    ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
        ((((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∈
      CliffordAlgebra.evenOdd Q p := by
  have hu := CliffordAlgebra.evenUnitaryGroup.coe_mem_evenOdd_zero Q u.2
  have huinv := CliffordAlgebra.evenUnitaryGroup.coe_mem_evenOdd_zero Q
    ((CliffordAlgebra.evenUnitaryGroup Q).inv_mem u.2)
  simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded hu hx) huinv

/-- Conjugation by any element of `CliffordAlgebra.evenUnitaryGroup Q` preserves every parity
component `CliffordAlgebra.evenOdd Q p`. -/
theorem evenUnitary_conj_mem_evenOdd_iff (Q : QuadraticForm R M)
    (u : CliffordAlgebra.evenUnitaryGroup Q) (p : ZMod 2) (x : CliffordAlgebra Q) :
    ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
        ((((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∈
        CliffordAlgebra.evenOdd Q p ↔
      x ∈ CliffordAlgebra.evenOdd Q p := by
  refine ⟨fun hx ↦ ?_, evenUnitary_conj_mem_evenOdd Q u p⟩
  have hback := evenUnitary_conj_mem_evenOdd Q u⁻¹ p hx
  have h1 : (((u⁻¹ : CliffordAlgebra.evenUnitaryGroup Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) = (((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) := rfl
  have h2 : (((((u⁻¹ : CliffordAlgebra.evenUnitaryGroup Q) : (CliffordAlgebra Q)ˣ)⁻¹ :
      (CliffordAlgebra Q)ˣ)) : CliffordAlgebra Q) =
      ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
    change ((((u : (CliffordAlgebra Q)ˣ)⁻¹)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = _
    rw [inv_inv]
  rw [h1, h2] at hback
  have hcancel :
      (((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
        (((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
          (((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) *
        ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = x := by
    calc _ = ((((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) * x *
          ((((u : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
            ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) := by simp only [mul_assoc]
      _ = x := by rw [Units.inv_mul, one_mul, mul_one]
  rwa [hcancel] at hback

/-- Conjugation by `CliffordAlgebra.evenUnitaryGroup.negOne Q` acts as the identity on
`CliffordAlgebra Q`. -/
theorem evenUnitary_negOne_conj_eq_self (Q : QuadraticForm R M) (x : CliffordAlgebra Q) :
    (((CliffordAlgebra.evenUnitaryGroup.negOne Q : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * x *
      ((((CliffordAlgebra.evenUnitaryGroup.negOne Q : (CliffordAlgebra Q)ˣ)⁻¹ :
        (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) = x := by
  have hneg : ((CliffordAlgebra.evenUnitaryGroup.negOne Q : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) = -1 := by
    rw [CliffordAlgebra.evenUnitaryGroup.coe_negOne]; rfl
  have hinv : (((CliffordAlgebra.evenUnitaryGroup.negOne Q : (CliffordAlgebra Q)ˣ)⁻¹ :
      (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = -1 := by
    rw [CliffordAlgebra.evenUnitaryGroup.coe_negOne, inv_neg, inv_one]; rfl
  rw [hneg, hinv]; simp

end EvenUnitaryCenter

/-! ### Central `ℤ/2ℤ`-quotient exactness and adjoint action for `Spinᶜ(Q)` -/

section SpinCExactness

variable {M : Type v} [AddCommGroup M] [Module ℝ M]

/-- The central `ℤ/2ℤ` inclusion `Multiplicative (ZMod 2) →* Spin(Q) × U(1)` sending the
generator `ofAdd 1` to `(spinGroup.negOne Q hQ, -1)`. -/
noncomputable def spinCKernelInclusion (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    Multiplicative (ZMod 2) →* spinGroup Q × Circle where
  toFun z := if z = Multiplicative.ofAdd 0 then 1 else (CliffordAlgebra.spinGroup.negOne Q hQ, -1)
  map_one' := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  map_mul' a b := by
    induction a using Multiplicative.rec with
    | ofAdd a =>
      induction b using Multiplicative.rec with
      | ofAdd b =>
        fin_cases a <;> fin_cases b
        · change (if Multiplicative.ofAdd (0 + 0 : ZMod 2) = Multiplicative.ofAdd 0 then
              (1 : spinGroup Q × Circle) else _) =
            (if Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _) *
            (if Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _)
          simp
        · change (if Multiplicative.ofAdd (0 + 1 : ZMod 2) = Multiplicative.ofAdd 0 then
              (1 : spinGroup Q × Circle) else _) =
            (if Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _) *
            (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _)
          simp
        · change (if Multiplicative.ofAdd (1 + 0 : ZMod 2) = Multiplicative.ofAdd 0 then
              (1 : spinGroup Q × Circle) else _) =
            (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _) *
            (if Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _)
          simp
        · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
          change (if Multiplicative.ofAdd (1 + 1 : ZMod 2) = Multiplicative.ofAdd 0 then
              (1 : spinGroup Q × Circle) else _) =
            (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _) *
            (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then 1 else _)
          rw [h11]
          have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd 0 := by decide
          simp only [ite_true, h10, ite_false]
          ext <;> simp [CliffordAlgebra.spinGroup.negOne_mul_self]

/-- `spinCKernelInclusion` maps `Multiplicative.ofAdd 0` to `1`. -/
theorem spinCKernelInclusion_ofAdd_zero (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    spinCKernelInclusion Q hQ (Multiplicative.ofAdd 0) = 1 :=
  map_one (spinCKernelInclusion Q hQ)

/-- `spinCKernelInclusion` maps `Multiplicative.ofAdd 1` to `(spinGroup.negOne Q hQ, -1)`. -/
@[simp]
theorem spinCKernelInclusion_ofAdd_one (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    spinCKernelInclusion Q hQ (Multiplicative.ofAdd 1) =
      (CliffordAlgebra.spinGroup.negOne Q hQ, -1) := by
  change (if Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 then
      (1 : spinGroup Q × Circle) else (CliffordAlgebra.spinGroup.negOne Q hQ, -1)) = _
  simp

private lemma circle_neg_one_ne_one : (-1 : Circle) ≠ 1 := by
  intro h
  have hc : (-1 : ℂ) = 1 := by simpa using congrArg ((↑) : Circle → ℂ) h
  norm_num at hc

/-- The central `ℤ/2ℤ` inclusion into `Spin(Q) × U(1)` is injective. -/
theorem spinCKernelInclusion_injective (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    Function.Injective (spinCKernelInclusion Q hQ) := by
  intro a b hab
  induction a using Multiplicative.rec with
  | ofAdd a =>
    induction b using Multiplicative.rec with
    | ofAdd b =>
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        change spinCKernelInclusion Q hQ (Multiplicative.ofAdd 0) =
          spinCKernelInclusion Q hQ (Multiplicative.ofAdd 1) at hab
        rw [spinCKernelInclusion_ofAdd_zero, spinCKernelInclusion_ofAdd_one] at hab
        exact circle_neg_one_ne_one (congrArg Prod.snd hab).symm
      · exfalso
        change spinCKernelInclusion Q hQ (Multiplicative.ofAdd 1) =
          spinCKernelInclusion Q hQ (Multiplicative.ofAdd 0) at hab
        rw [spinCKernelInclusion_ofAdd_one, spinCKernelInclusion_ofAdd_zero] at hab
        exact circle_neg_one_ne_one (congrArg Prod.snd hab)
      · rfl

/-- The range of `spinCKernelInclusion Q hQ` is precisely `CliffordAlgebra.spinCKernel Q hQ`. -/
theorem range_spinCKernelInclusion (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    (spinCKernelInclusion Q hQ).range = CliffordAlgebra.spinCKernel Q hQ := by
  ext p
  rw [MonoidHom.mem_range, CliffordAlgebra.mem_spinCKernel_iff]
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Multiplicative.rec with
    | ofAdd a =>
      fin_cases a
      · exact Or.inl (spinCKernelInclusion_ofAdd_zero Q hQ)
      · exact Or.inr (spinCKernelInclusion_ofAdd_one Q hQ)
  · rintro (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd 0, spinCKernelInclusion_ofAdd_zero Q hQ⟩
    · exact ⟨Multiplicative.ofAdd 1, spinCKernelInclusion_ofAdd_one Q hQ⟩

private lemma spinCKernelInclusion_mem (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0)
    (z : Multiplicative (ZMod 2)) :
    spinCKernelInclusion Q hQ z ∈ CliffordAlgebra.spinCKernel Q hQ := by
  rw [← range_spinCKernelInclusion Q hQ]; exact ⟨z, rfl⟩

/-- The canonical group isomorphism
`Multiplicative (ZMod 2) ≃* CliffordAlgebra.spinCKernel Q hQ`. -/
noncomputable def spinCKernelEquivZModTwo (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    Multiplicative (ZMod 2) ≃* CliffordAlgebra.spinCKernel Q hQ :=
  MulEquiv.ofBijective
    ((spinCKernelInclusion Q hQ).codRestrict (CliffordAlgebra.spinCKernel Q hQ)
      (spinCKernelInclusion_mem Q hQ))
    ⟨fun _ _ h ↦ spinCKernelInclusion_injective Q hQ (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
      rw [← range_spinCKernelInclusion Q hQ, MonoidHom.mem_range] at hp
      obtain ⟨z, hz⟩ := hp
      exact ⟨z, Subtype.ext hz⟩⟩

/-- Coercion of `spinCKernelEquivZModTwo` to `Spin(Q) × U(1)`. -/
@[simp]
theorem coe_spinCKernelEquivZModTwo_apply (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0)
    (z : Multiplicative (ZMod 2)) :
    (spinCKernelEquivZModTwo Q hQ z : spinGroup Q × Circle) =
      spinCKernelInclusion Q hQ z := by rfl

/-- Evaluation of `spinCKernelEquivZModTwo` at `Multiplicative.ofAdd 0`. -/
theorem spinCKernelEquivZModTwo_apply_ofAdd_zero (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    (spinCKernelEquivZModTwo Q hQ (Multiplicative.ofAdd 0) : spinGroup Q × Circle) = 1 :=
  spinCKernelInclusion_ofAdd_zero Q hQ

/-- Evaluation of `spinCKernelEquivZModTwo` at `Multiplicative.ofAdd 1`. -/
theorem spinCKernelEquivZModTwo_apply_ofAdd_one (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    (spinCKernelEquivZModTwo Q hQ (Multiplicative.ofAdd 1) : spinGroup Q × Circle) =
      (CliffordAlgebra.spinGroup.negOne Q hQ, -1) :=
  spinCKernelInclusion_ofAdd_one Q hQ

/-- Exactness of the central `ℤ/2ℤ`-quotient short exact sequence
`1 → ℤ/2ℤ → Spin(Q) × U(1) → Spinᶜ(Q) → 1`. -/
theorem spinCGroup_shortExact_spin_circle (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    Function.Injective (spinCKernelInclusion Q hQ) ∧
      (spinCKernelInclusion Q hQ).range = (CliffordAlgebra.spinCGroup.mk Q hQ).ker ∧
      (spinCKernelInclusion Q hQ).range ≤ Subgroup.center (spinGroup Q × Circle) ∧
      Function.Surjective (CliffordAlgebra.spinCGroup.mk Q hQ) := by
  refine ⟨spinCKernelInclusion_injective Q hQ, ?_, ?_,
    CliffordAlgebra.spinCGroup.mk_surjective Q hQ⟩
  · rw [range_spinCKernelInclusion, CliffordAlgebra.spinCGroup.ker_mk]
  · rw [range_spinCKernelInclusion]; exact CliffordAlgebra.spinCKernel_le_center Q hQ

/-- Exactness of the determinant short exact sequence
`1 → Spin(Q) → Spinᶜ(Q) → U(1) → 1`. -/
theorem spinCGroup_shortExact_ofSpin_det (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    Function.Injective (CliffordAlgebra.spinCGroup.ofSpin Q hQ) ∧
      (CliffordAlgebra.spinCGroup.ofSpin Q hQ).range = (CliffordAlgebra.spinCGroup.det Q hQ).ker ∧
      Function.Surjective (CliffordAlgebra.spinCGroup.det Q hQ) := by
  refine ⟨CliffordAlgebra.spinCGroup.ofSpin_injective Q hQ, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨s, rfl⟩; exact CliffordAlgebra.spinCGroup.det_ofSpin Q hQ s
    · intro hdet
      obtain ⟨⟨s, z⟩, rfl⟩ := CliffordAlgebra.spinCGroup.mk_surjective Q hQ x
      rw [CliffordAlgebra.spinCGroup.det_mk] at hdet
      have hz : z = 1 ∨ z = -1 := by
        have hc : (z : ℂ) ^ 2 = 1 := by simpa using congrArg ((↑) : Circle → ℂ) hdet
        rw [sq, mul_self_eq_one_iff] at hc
        exact hc.imp (fun h ↦ Circle.ext (by simpa using h))
          (fun h ↦ Circle.ext (by simpa using h))
      rcases hz with rfl | rfl
      · exact ⟨s, CliffordAlgebra.spinCGroup.ofSpin_apply Q hQ s⟩
      · refine ⟨s * CliffordAlgebra.spinGroup.negOne Q hQ, ?_⟩
        rw [map_mul, CliffordAlgebra.spinCGroup.ofSpin_negOne,
          CliffordAlgebra.spinCGroup.ofSpin_mul_ofCircle]
  · intro w
    obtain ⟨z, hz⟩ := Circle.exists_pow_nat_eq w (by norm_num : (2 : ℕ) ≠ 0)
    exact ⟨CliffordAlgebra.spinCGroup.ofCircle Q hQ z, by
      rw [CliffordAlgebra.spinCGroup.det_ofCircle, hz]⟩

/-- Exactness at `Spinᶜ(Q)` of the central circle extension
`1 → U(1) → Spinᶜ(Q) → SO(Q)` for a finite-dimensional nondegenerate real quadratic form. -/
theorem spinCGroup_shortExact_ofCircle_toSpecialOrthogonal [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) (hQn : Q.Nondegenerate) :
    Function.Injective (CliffordAlgebra.spinCGroup.ofCircle Q hQ) ∧
      (CliffordAlgebra.spinCGroup.ofCircle Q hQ).range =
        (CliffordAlgebra.spinCGroup.toSpecialOrthogonal Q hQ).ker := by
  have : Nontrivial M := QuadraticMap.nontrivial_of_ne_zero hQ
  refine ⟨CliffordAlgebra.spinCGroup.ofCircle_injective Q hQ, ?_⟩
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨z, rfl⟩; exact CliffordAlgebra.spinCGroup.toSpecialOrthogonal_ofCircle Q hQ z
  · intro hso
    obtain ⟨⟨s, z⟩, rfl⟩ := CliffordAlgebra.spinCGroup.mk_surjective Q hQ x
    rw [CliffordAlgebra.spinCGroup.toSpecialOrthogonal_mk] at hso
    have hker : s ∈ MonoidHom.ker (CliffordAlgebra.spinToSpecialOrthogonal Q) := hso
    rcases (CliffordAlgebra.mem_ker_spinToSpecialOrthogonal_iff Q hQn s).mp hker with rfl | rfl
    · exact ⟨z, CliffordAlgebra.spinCGroup.ofCircle_apply Q hQ z⟩
    · refine ⟨-z, ?_⟩
      have hneg : (-1 : Circle) * z = -z := Circle.ext (by simp)
      rw [← hneg, map_mul, ← CliffordAlgebra.spinCGroup.ofSpin_negOne Q hQ,
        CliffordAlgebra.spinCGroup.ofSpin_mul_ofCircle]

/-- The `Spinᶜ(Q)` adjoint representation `Spinᶜ(Q) →* Aut_{ℝ-Alg}(Cl(Q))`, descending from
`spinAdjointAlgEquiv` on the `Spin(Q)` factor and trivial on the central circle `U(1)`. -/
noncomputable def spinCAdjointAlgEquiv (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) :
    CliffordAlgebra.spinCGroup Q hQ →* (CliffordAlgebra Q ≃ₐ[ℝ] CliffordAlgebra Q) :=
  CliffordAlgebra.spinCGroup.lift Q hQ
    ((spinAdjointAlgEquivHom Q).comp (MonoidHom.fst _ _))
    (by
      ext x
      change spinAdjointAlgEquiv Q (CliffordAlgebra.spinGroup.negOne Q hQ) x = x
      rw [spinAdjointAlgEquiv_apply, CliffordAlgebra.spinGroup.coe_negOne]; simp)

/-- Evaluation of `spinCAdjointAlgEquiv` on a quotient class `mk Q hQ p`. -/
@[simp]
theorem spinCAdjointAlgEquiv_mk (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) (p : spinGroup Q × Circle) :
    spinCAdjointAlgEquiv Q hQ (CliffordAlgebra.spinCGroup.mk Q hQ p) =
      spinAdjointAlgEquiv Q p.1 := by simp [spinCAdjointAlgEquiv]

/-- `spinCAdjointAlgEquiv` factors `spinAdjointAlgEquiv` through `spinCGroup.ofSpin`. -/
@[simp]
theorem spinCAdjointAlgEquiv_ofSpin (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) (s : spinGroup Q) :
    spinCAdjointAlgEquiv Q hQ (CliffordAlgebra.spinCGroup.ofSpin Q hQ s) =
      spinAdjointAlgEquiv Q s := by
  rw [CliffordAlgebra.spinCGroup.ofSpin_apply, spinCAdjointAlgEquiv_mk]

/-- The central circle `U(1) ↪ Spinᶜ(Q)` acts trivially under `spinCAdjointAlgEquiv`. -/
@[simp]
theorem spinCAdjointAlgEquiv_ofCircle (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0) (z : Circle) :
    spinCAdjointAlgEquiv Q hQ (CliffordAlgebra.spinCGroup.ofCircle Q hQ z) = 1 := by
  rw [CliffordAlgebra.spinCGroup.ofCircle_apply, spinCAdjointAlgEquiv_mk,
    spinAdjointAlgEquiv_one]; rfl

/-- `spinCAdjointAlgEquiv` preserves every fixed-grade subspace
`CliffordAlgebra.gradeSubmodule Q k`. -/
theorem spinCAdjointAlgEquiv_mem_gradeSubmodule_iff (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0)
    (g : CliffordAlgebra.spinCGroup Q hQ) (k : ℕ) (x : CliffordAlgebra Q) :
    spinCAdjointAlgEquiv Q hQ g x ∈ CliffordAlgebra.gradeSubmodule Q k ↔
      x ∈ CliffordAlgebra.gradeSubmodule Q k := by
  obtain ⟨⟨s, z⟩, rfl⟩ := CliffordAlgebra.spinCGroup.mk_surjective Q hQ g
  rw [spinCAdjointAlgEquiv_mk]
  exact spinAdjointAlgEquiv_mem_gradeSubmodule_iff Q s k x

/-- `spinCAdjointAlgEquiv` commutes with every grade projection
`CliffordAlgebra.gradeProj Q k`. -/
theorem spinCAdjointAlgEquiv_gradeProj (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0)
    (g : CliffordAlgebra.spinCGroup Q hQ) (k : ℕ) (x : CliffordAlgebra Q) :
    spinCAdjointAlgEquiv Q hQ g (CliffordAlgebra.gradeProj Q k x) =
      CliffordAlgebra.gradeProj Q k (spinCAdjointAlgEquiv Q hQ g x) := by
  obtain ⟨⟨s, z⟩, rfl⟩ := CliffordAlgebra.spinCGroup.mk_surjective Q hQ g
  rw [spinCAdjointAlgEquiv_mk]
  exact spinAdjointAlgEquiv_gradeProj Q s k x

/-- `spinCAdjointAlgEquiv` preserves both parity components `CliffordAlgebra.evenOdd Q p`. -/
theorem spinCAdjointAlgEquiv_mem_evenOdd_iff (Q : QuadraticForm ℝ M) (hQ : Q ≠ 0)
    (g : CliffordAlgebra.spinCGroup Q hQ) (p : ZMod 2) (x : CliffordAlgebra Q) :
    spinCAdjointAlgEquiv Q hQ g x ∈ CliffordAlgebra.evenOdd Q p ↔
      x ∈ CliffordAlgebra.evenOdd Q p := by
  obtain ⟨⟨s, z⟩, rfl⟩ := CliffordAlgebra.spinCGroup.mk_surjective Q hQ g
  rw [spinCAdjointAlgEquiv_mk]
  exact spinAdjointAlgEquiv_mem_evenOdd_iff Q s p x

end SpinCExactness

/-! ### Concrete non-vacuity witnesses on the Euclidean plane `Fin 2 → ℝ` -/

section NonVacuity

/-- The standard Euclidean quadratic form `x ↦ (x 0)^2 + (x 1)^2` on `Fin 2 → ℝ`. -/
def euclideanPlaneForm : QuadraticForm ℝ (Fin 2 → ℝ) :=
  (QuadraticMap.sq (R := ℝ)).comp (LinearMap.proj (0 : Fin 2)) +
    (QuadraticMap.sq (R := ℝ)).comp (LinearMap.proj (1 : Fin 2))

/-- Evaluation formula for `euclideanPlaneForm`. -/
@[simp]
theorem euclideanPlaneForm_apply (x : Fin 2 → ℝ) :
    euclideanPlaneForm x = x 0 * x 0 + x 1 * x 1 := by simp [euclideanPlaneForm]

/-- The Euclidean plane quadratic form is nonzero. -/
theorem euclideanPlaneForm_ne_zero : euclideanPlaneForm ≠ 0 := by
  intro h
  have h0 := congrArg (fun q : QuadraticForm ℝ (Fin 2 → ℝ) ↦ q (Pi.single 0 1)) h
  simp at h0

/-- The Euclidean plane quadratic form is nondegenerate. -/
theorem euclideanPlaneForm_nondegenerate : euclideanPlaneForm.Nondegenerate := by
  rw [← QuadraticMap.nondegenerate_polar_iff]
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩ <;> ext i <;> fin_cases i
  · have h0 := hx (Pi.single 0 1); simp [QuadraticMap.polar] at h0
    change x 0 = 0; linarith
  · have h1 := hx (Pi.single 1 1); simp [QuadraticMap.polar] at h1
    change x 1 = 0; linarith
  · have h0 := hy (Pi.single 0 1); simp [QuadraticMap.polar] at h0
    change y 0 = 0; linarith
  · have h1 := hy (Pi.single 1 1); simp [QuadraticMap.polar] at h1
    change y 1 = 0; linarith

private lemma euclideanPlane_e0_ne_zero :
    CliffordAlgebra.ι euclideanPlaneForm (Pi.single 0 (1 : ℝ)) ≠ 0 := by
  intro h
  have hsq : CliffordAlgebra.ι euclideanPlaneForm (Pi.single 0 (1 : ℝ)) *
      CliffordAlgebra.ι euclideanPlaneForm (Pi.single 0 (1 : ℝ)) = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar]; simp
  rw [h, zero_mul] at hsq
  exact zero_ne_one (algebraMap_injective_of_invertible_two euclideanPlaneForm (by simp [hsq]))

private lemma euclideanPlane_e0_mul_e1_anticomm :
    CliffordAlgebra.ι euclideanPlaneForm (Pi.single 0 (1 : ℝ)) *
      CliffordAlgebra.ι euclideanPlaneForm (Pi.single 1 (1 : ℝ)) =
    -(CliffordAlgebra.ι euclideanPlaneForm (Pi.single 1 (1 : ℝ)) *
      CliffordAlgebra.ι euclideanPlaneForm (Pi.single 0 (1 : ℝ))) := by
  have hadd := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanPlaneForm)
    (Pi.single 0 (1 : ℝ)) (Pi.single 1 (1 : ℝ))
  have hpol : QuadraticMap.polar euclideanPlaneForm
      (Pi.single 0 (1 : ℝ)) (Pi.single 1 (1 : ℝ)) = 0 := by simp [QuadraticMap.polar]
  rw [hpol, map_zero] at hadd
  exact eq_neg_of_add_eq_zero_left hadd

private lemma eq_zero_of_eq_neg_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : E} (hx : x = -x) : x = 0 := by
  have h2x : (2 : ℝ) • x = 0 := by
    simpa [two_smul] using eq_neg_iff_add_eq_zero.mp hx
  simpa [smul_smul] using congrArg (fun z ↦ (⅟(2 : ℝ)) • z) h2x

/-- Non-vacuity witness for the Spin adjoint action on `gradeSubmodule Q 1`: on the Euclidean plane
`Fin 2 → ℝ`, the product `ι e₀ * ι e₁` lies in `Spin(Q) \ {1, -1}`, preserves
`gradeSubmodule Q 1`, and negates the nonzero grade-`1` generator `ι e₀`. -/
theorem exists_nontrivial_spinGroup_gradeOne_action :
    ∃ (s : spinGroup euclideanPlaneForm) (x : CliffordAlgebra euclideanPlaneForm),
      s ≠ 1 ∧
      s ≠ CliffordAlgebra.spinGroup.negOne euclideanPlaneForm euclideanPlaneForm_ne_zero ∧
      x ∈ CliffordAlgebra.gradeSubmodule euclideanPlaneForm 1 ∧
      x ≠ 0 ∧
      spinAdjointAlgEquiv euclideanPlaneForm s x = -x ∧
      spinAdjointAlgEquiv euclideanPlaneForm s x ∈
        CliffordAlgebra.gradeSubmodule euclideanPlaneForm 1 := by
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  have hmem : CliffordAlgebra.ι euclideanPlaneForm e0 *
      CliffordAlgebra.ι euclideanPlaneForm e1 ∈ spinGroup euclideanPlaneForm :=
    CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one e0 e1 (by simp [e0, e1])
  let s : spinGroup euclideanPlaneForm := ⟨_, hmem⟩
  let x : CliffordAlgebra euclideanPlaneForm := CliffordAlgebra.ι euclideanPlaneForm e0
  have hx1 : x ∈ CliffordAlgebra.gradeSubmodule euclideanPlaneForm 1 := by
    rw [CliffordAlgebra.gradeSubmodule_one]; exact LinearMap.mem_range_self _ e0
  have hact : spinAdjointAlgEquiv euclideanPlaneForm s x = -x := by
    rw [spinAdjointAlgEquiv_apply]
    have hstar : star (s : CliffordAlgebra euclideanPlaneForm) =
        CliffordAlgebra.ι euclideanPlaneForm e1 * CliffordAlgebra.ι euclideanPlaneForm e0 := by
      change star (CliffordAlgebra.ι euclideanPlaneForm e0 *
          CliffordAlgebra.ι euclideanPlaneForm e1) = _
      rw [star_mul, CliffordAlgebra.star_ι, CliffordAlgebra.star_ι, neg_mul_neg]
    have hsq0 : CliffordAlgebra.ι euclideanPlaneForm e0 *
        CliffordAlgebra.ι euclideanPlaneForm e0 = 1 := by
      rw [CliffordAlgebra.ι_sq_scalar]; simp [e0]
    have hsq1 : CliffordAlgebra.ι euclideanPlaneForm e1 *
        CliffordAlgebra.ι euclideanPlaneForm e1 = 1 := by
      rw [CliffordAlgebra.ι_sq_scalar]; simp [e1]
    have hsval : (s : CliffordAlgebra euclideanPlaneForm) =
        CliffordAlgebra.ι euclideanPlaneForm e0 * CliffordAlgebra.ι euclideanPlaneForm e1 := rfl
    rw [hsval, hstar]
    calc CliffordAlgebra.ι euclideanPlaneForm e0 * CliffordAlgebra.ι euclideanPlaneForm e1 *
          CliffordAlgebra.ι euclideanPlaneForm e0 *
          (CliffordAlgebra.ι euclideanPlaneForm e1 * CliffordAlgebra.ι euclideanPlaneForm e0)
        = (CliffordAlgebra.ι euclideanPlaneForm e0 * CliffordAlgebra.ι euclideanPlaneForm e1) *
          (CliffordAlgebra.ι euclideanPlaneForm e0 * CliffordAlgebra.ι euclideanPlaneForm e1) *
          CliffordAlgebra.ι euclideanPlaneForm e0 := by simp only [mul_assoc]
      _ = (-(CliffordAlgebra.ι euclideanPlaneForm e1 * CliffordAlgebra.ι euclideanPlaneForm e0)) *
          (CliffordAlgebra.ι euclideanPlaneForm e0 * CliffordAlgebra.ι euclideanPlaneForm e1) *
          CliffordAlgebra.ι euclideanPlaneForm e0 := by rw [← euclideanPlane_e0_mul_e1_anticomm]
      _ = -(CliffordAlgebra.ι euclideanPlaneForm e1 *
            (CliffordAlgebra.ι euclideanPlaneForm e0 * CliffordAlgebra.ι euclideanPlaneForm e0) *
            CliffordAlgebra.ι euclideanPlaneForm e1) *
          CliffordAlgebra.ι euclideanPlaneForm e0 := by simp only [neg_mul, mul_assoc]
      _ = -(CliffordAlgebra.ι euclideanPlaneForm e1 * CliffordAlgebra.ι euclideanPlaneForm e1) *
          CliffordAlgebra.ι euclideanPlaneForm e0 := by rw [hsq0, mul_one]
      _ = -x := by rw [hsq1, neg_one_mul]
  have hs_ne_one : s ≠ 1 := fun h ↦ by
    rw [h, spinAdjointAlgEquiv_one] at hact
    exact euclideanPlane_e0_ne_zero (eq_zero_of_eq_neg_real hact)
  have hs_ne_negOne :
      s ≠ CliffordAlgebra.spinGroup.negOne euclideanPlaneForm euclideanPlaneForm_ne_zero := by
    intro h; rw [h] at hact
    have htriv : spinAdjointAlgEquiv euclideanPlaneForm
        (CliffordAlgebra.spinGroup.negOne euclideanPlaneForm euclideanPlaneForm_ne_zero) x = x := by
      rw [spinAdjointAlgEquiv_apply, CliffordAlgebra.spinGroup.coe_negOne]; simp
    rw [htriv] at hact
    exact euclideanPlane_e0_ne_zero (eq_zero_of_eq_neg_real hact)
  exact ⟨s, x, hs_ne_one, hs_ne_negOne, hx1, euclideanPlane_e0_ne_zero, hact,
    spinAdjointAlgEquiv_mem_gradeSubmodule euclideanPlaneForm s hx1⟩

/-- Concrete non-vacuity witness for centrality and order `2` of `evenUnitaryGroup.negOne` on the
Euclidean plane. -/
theorem euclideanPlane_evenUnitary_negOne_witness :
    CliffordAlgebra.evenUnitaryGroup.negOne euclideanPlaneForm ∈
        Subgroup.center (CliffordAlgebra.evenUnitaryGroup euclideanPlaneForm) ∧
      orderOf (CliffordAlgebra.evenUnitaryGroup.negOne euclideanPlaneForm) = 2 :=
  evenUnitary_negOne_central_orderTwo euclideanPlaneForm

/-- Concrete non-vacuity witness instantiating all three `Spinᶜ` exact sequences and a nontrivial
`spinCAdjointAlgEquiv` action on `gradeSubmodule Q 1` for the Euclidean plane. -/
theorem euclideanPlane_spinCGroup_exact_witness :
    (Function.Injective (spinCKernelInclusion euclideanPlaneForm euclideanPlaneForm_ne_zero) ∧
      (spinCKernelInclusion euclideanPlaneForm euclideanPlaneForm_ne_zero).range =
        (CliffordAlgebra.spinCGroup.mk euclideanPlaneForm euclideanPlaneForm_ne_zero).ker ∧
      (spinCKernelInclusion euclideanPlaneForm euclideanPlaneForm_ne_zero).range ≤
        Subgroup.center (spinGroup euclideanPlaneForm × Circle) ∧
      Function.Surjective
        (CliffordAlgebra.spinCGroup.mk euclideanPlaneForm euclideanPlaneForm_ne_zero)) ∧
    (Function.Injective
        (CliffordAlgebra.spinCGroup.ofSpin euclideanPlaneForm euclideanPlaneForm_ne_zero) ∧
      (CliffordAlgebra.spinCGroup.ofSpin euclideanPlaneForm euclideanPlaneForm_ne_zero).range =
        (CliffordAlgebra.spinCGroup.det euclideanPlaneForm euclideanPlaneForm_ne_zero).ker ∧
      Function.Surjective
        (CliffordAlgebra.spinCGroup.det euclideanPlaneForm euclideanPlaneForm_ne_zero)) ∧
    (Function.Injective
        (CliffordAlgebra.spinCGroup.ofCircle euclideanPlaneForm euclideanPlaneForm_ne_zero) ∧
      (CliffordAlgebra.spinCGroup.ofCircle euclideanPlaneForm euclideanPlaneForm_ne_zero).range =
        (CliffordAlgebra.spinCGroup.toSpecialOrthogonal
          euclideanPlaneForm euclideanPlaneForm_ne_zero).ker) ∧
    ∃ (g : CliffordAlgebra.spinCGroup euclideanPlaneForm euclideanPlaneForm_ne_zero)
      (x : CliffordAlgebra euclideanPlaneForm),
      x ∈ CliffordAlgebra.gradeSubmodule euclideanPlaneForm 1 ∧
      x ≠ 0 ∧
      spinCAdjointAlgEquiv euclideanPlaneForm euclideanPlaneForm_ne_zero g x = -x := by
  refine ⟨spinCGroup_shortExact_spin_circle euclideanPlaneForm euclideanPlaneForm_ne_zero,
    spinCGroup_shortExact_ofSpin_det euclideanPlaneForm euclideanPlaneForm_ne_zero,
    spinCGroup_shortExact_ofCircle_toSpecialOrthogonal euclideanPlaneForm
      euclideanPlaneForm_ne_zero euclideanPlaneForm_nondegenerate, ?_⟩
  obtain ⟨s, x, _, _, hx1, hxne, hact, _⟩ := exists_nontrivial_spinGroup_gradeOne_action
  exact ⟨CliffordAlgebra.spinCGroup.ofSpin euclideanPlaneForm euclideanPlaneForm_ne_zero s,
    x, hx1, hxne, by rw [spinCAdjointAlgEquiv_ofSpin, hact]⟩

end NonVacuity

end LinearAlgebra.SpinCCartanInterop
