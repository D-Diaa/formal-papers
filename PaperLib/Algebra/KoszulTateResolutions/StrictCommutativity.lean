module

public import PaperLib.Algebra.DifferentialGraded.SemifreeDifferential
public import PaperLib.Algebra.DifferentialGraded.Commutative
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.RingTheory.DividedPowerAlgebra.Grading

import Mathlib.Algebra.MonoidAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Strict Graded-Commutativity and Scaled Degree Gradings

This module develops strict graded-commutativity, nonpositive gradings, scaled integer gradings on
exterior and divided power algebras, graded-derivation square laws, and degreewise exactness and
quasi-isomorphism criteria for differential graded algebras over an arbitrary commutative ring `R`.

## Main declarations

- `TauCeti.IsGradedCommutative`, `TauCeti.IsStrictlyGradedCommutative`,
  `TauCeti.IsNonpositivelyGraded`: graded-commutativity, strict graded-commutativity, and
  nonpositive grading predicates.
- `TauCeti.isStrictlyGradedCommutative_iff_isGradedCommutative_of_isUnit_two`,
  `TauCeti.exists_nontrivial_isStrictlyGradedCommutative_int`,
  `TauCeti.exists_isGradedCommutative_and_not_isStrictlyGradedCommutative`: invertible-`2`
  equivalence, nontrivial integral witness, and characteristic-`2` separation on `(ZMod 2)[X]`.
- `TauCeti.sq_leibniz_of_graded_leibniz`, `TauCeti.sq_map_one_eq_zero_of_graded_leibniz`,
  `TauCeti.sq_map_algebraMap_eq_zero_of_graded_leibniz`: ordinary Leibniz and scalar-vanishing
  identities for the square of an odd graded derivation.
- `TauCeti.natScaleAddMonoidHom`, `TauCeti.exteriorScaledGrading`,
  `TauCeti.dividedPowerScaledGrading`: degree-scaling homomorphism and coarsened `ℤ`-gradings on
  exterior and divided power algebras.
- `TauCeti.IsStrictlyGradedCommutative.gradedTensor`, `TauCeti.IsNonpositivelyGraded.gradedTensor`,
  `TauCeti.injective_gradedTensorIncludeLeft_of_retraction`,
  `TauCeti.gradedTensorGrading_eq_map_includeLeft`,
  `TauCeti.IsDGAlgebra.isStrictlyGradedCommutative_cohomologyGrading`,
  `TauCeti.IsDGAlgebra.isNonpositivelyGraded_cohomologyGrading`: permanence and factor-inclusion
  properties for graded tensor products and DG cohomology.
- `TauCeti.IsDGAlgebra.ExactAt`, `TauCeti.DGAlgHom.isQuasiIso_iff_homogeneous`,
  `TauCeti.DGAlgHom.isQuasiIso_to_trivialGrading_iff`: degreewise exactness and homogeneous
  quasi-isomorphism characterizations.
-/

@[expose] public section

open scoped DirectSum TensorProduct
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti
section GradedCommutativity
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
/-- Koszul commutation of two homogeneous elements under `IsGradedCommutative`. -/
theorem IsGradedCommutative.mul_comm_of_mem {𝒜 : ℤ → Submodule R A}
    (h : IsGradedCommutative 𝒜) {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a * b = (p * q).negOnePow • (b * a) := h.mul_comm_koszul ha hb

/-- Strict graded-commutativity: graded-commutativity with odd-degree elements squaring to `0`. -/
def IsStrictlyGradedCommutative (𝒜 : ℤ → Submodule R A) : Prop :=
  IsGradedCommutative 𝒜 ∧ ∀ ⦃p : ℤ⦄ ⦃a : A⦄, Odd p → a ∈ 𝒜 p → a * a = 0

/-- Definitional unfolding of `IsStrictlyGradedCommutative`. -/
theorem isStrictlyGradedCommutative_def (𝒜 : ℤ → Submodule R A) : IsStrictlyGradedCommutative 𝒜 =
    (IsGradedCommutative 𝒜 ∧ ∀ ⦃p : ℤ⦄ ⦃a : A⦄, Odd p → a ∈ 𝒜 p → a * a = 0) := rfl

/-- Characterization of `IsStrictlyGradedCommutative` by graded-commutativity and vanishing squares
in odd degrees. -/
@[simp, grind =] theorem isStrictlyGradedCommutative_iff {𝒜 : ℤ → Submodule R A} :
    IsStrictlyGradedCommutative 𝒜 ↔
      IsGradedCommutative 𝒜 ∧ ∀ ⦃p : ℤ⦄ ⦃a : A⦄, Odd p → a ∈ 𝒜 p → a * a = 0 := Iff.rfl

/-- Every strictly graded-commutative family is graded-commutative. -/
theorem IsStrictlyGradedCommutative.toIsGradedCommutative {𝒜 : ℤ → Submodule R A}
    (h : IsStrictlyGradedCommutative 𝒜) : IsGradedCommutative 𝒜 := h.1

/-- Koszul commutation of two homogeneous elements under `IsStrictlyGradedCommutative`. -/
theorem IsStrictlyGradedCommutative.mul_comm_of_mem {𝒜 : ℤ → Submodule R A}
    (h : IsStrictlyGradedCommutative 𝒜) {p q : ℤ} {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a * b = (p * q).negOnePow • (b * a) := h.1.mul_comm_koszul ha hb

/-- Every odd-degree homogeneous element of a strictly graded-commutative family squares to `0`. -/
theorem IsStrictlyGradedCommutative.mul_self_eq_zero_of_odd {𝒜 : ℤ → Submodule R A}
    (h : IsStrictlyGradedCommutative 𝒜) {p : ℤ} {a : A} (hp : Odd p) (ha : a ∈ 𝒜 p) :
    a * a = 0 := h.2 hp ha

/-- Odd-degree homogeneous elements of a strictly graded-commutative family anticommute. -/
theorem IsStrictlyGradedCommutative.add_mul_comm_of_odd {𝒜 : ℤ → Submodule R A}
    (h : IsStrictlyGradedCommutative 𝒜) {p q : ℤ} {a b : A}
    (hp : Odd p) (hq : Odd q) (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a * b + b * a = 0 := by
  have hcomm := h.mul_comm_of_mem ha hb
  rw [Int.negOnePow_odd _ (hp.mul hq), Units.neg_smul, one_smul] at hcomm
  rw [hcomm, neg_add_cancel]

private theorem odd_of_intCast_zmod_two_eq_one {n : ℤ} (hn : (n : ZMod 2) = 1) : Odd n := by
  obtain ⟨k, hk⟩ : 2 ∣ n - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [hn, sub_self])
  exact ⟨k, eq_add_of_sub_eq hk⟩

/-- Every element in the total odd submodule `parityGrading 𝒜 1 = ⨆ k, 𝒜 (2 * k + 1)` of a
strictly graded-commutative family squares to `0`. -/
theorem IsStrictlyGradedCommutative.mul_self_eq_zero_of_mem_parityGrading_one
    {𝒜 : ℤ → Submodule R A} (h : IsStrictlyGradedCommutative 𝒜) {x : A}
    (hx : x ∈ parityGrading 𝒜 1) : x * x = 0 := by
  have hanti : ∀ {u v : A},
      u ∈ parityGrading 𝒜 1 → v ∈ parityGrading 𝒜 1 → u * v + v * u = 0 := by
    intro u v hu hv
    refine coarsenGrading_induction (motive := fun u' ↦ u' * v + v * u' = 0) hu
      (fun p hp a ha ↦ ?_) (by simp) fun y z hy hz ↦ by
        rw [add_mul, mul_add, add_add_add_comm, hy, hz, add_zero]
    refine coarsenGrading_induction (motive := fun v' ↦ a * v' + v' * a = 0) hv
      (fun q hq b hb ↦ h.add_mul_comm_of_odd (odd_of_intCast_zmod_two_eq_one hp)
        (odd_of_intCast_zmod_two_eq_one hq) ha hb)
      (by simp) (fun y z hy hz ↦ by rw [mul_add, add_mul, add_add_add_comm, hy, hz, add_zero])
  have hpair : x ∈ parityGrading 𝒜 1 ∧ x * x = 0 := by
    refine coarsenGrading_induction (motive := fun y ↦ y ∈ parityGrading 𝒜 1 ∧ y * y = 0) hx
      (fun p hp a ha ↦ ⟨hp ▸ mem_parityGrading_of_mem ha,
        h.mul_self_eq_zero_of_odd (odd_of_intCast_zmod_two_eq_one hp) ha⟩)
      ⟨zero_mem _, mul_zero 0⟩ fun y z hy hz ↦ ⟨add_mem hy.1 hz.1, ?_⟩
    rw [add_mul, mul_add, mul_add, hy.2, hz.2, zero_add, add_zero]
    exact hanti hy.1 hz.1
  exact hpair.2

/-- When `2` is a unit in `R`, strict graded-commutativity equals graded-commutativity. -/
theorem isStrictlyGradedCommutative_iff_isGradedCommutative_of_isUnit_two
    {𝒜 : ℤ → Submodule R A} (h2 : IsUnit (2 : R)) :
    IsStrictlyGradedCommutative 𝒜 ↔ IsGradedCommutative 𝒜 := by
  refine ⟨IsStrictlyGradedCommutative.toIsGradedCommutative, fun hgc ↦ ⟨hgc, fun p a hp ha ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := h2
  have hcomm := hgc.mul_comm_koszul ha ha
  rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul] at hcomm
  have htwo : (2 : R) • (a * a) = 0 := (two_smul R (a * a)).trans (eq_neg_iff_add_eq_zero.mp hcomm)
  calc
    a * a = ((u⁻¹ : Rˣ) : R) • ((u : R) • (a * a)) := by rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [hu, htwo, smul_zero]
end GradedCommutativity
section CharTwoSeparation
private noncomputable def zmodTwoPolyInternalNat :
    InternalGrading (ZMod 2) (Polynomial (ZMod 2)) ℕ :=
  InternalGrading.ofDecomposition (AddMonoidAlgebra.gradeBy (ZMod 2) (AddMonoidHom.id ℕ))

private noncomputable instance instGradedMonoidZModTwoPolyNat :
    SetLike.GradedMonoid zmodTwoPolyInternalNat.piece where
  one_mem := by
    rw [zmodTwoPolyInternalNat, InternalGrading.ofDecomposition_piece]
    exact SetLike.one_mem_graded _
  mul_mem _ _ _ _ ha hb := by
    rw [zmodTwoPolyInternalNat, InternalGrading.ofDecomposition_piece] at ha hb ⊢
    exact SetLike.mul_mem_graded ha hb

private noncomputable instance instGradedAlgebraZModTwoPolyNat :
    GradedAlgebra zmodTwoPolyInternalNat.piece :=
  zmodTwoPolyInternalNat.isInternal.gradedAlgebra

private noncomputable def zmodTwoPolyDegreeGrading : ℤ → Submodule (ZMod 2) (Polynomial (ZMod 2)) :=
  Graded.extendByZero zmodTwoPolyInternalNat.piece

@[instance_reducible]
private noncomputable def instGradedAlgebraZModTwoPolyDegreeGrading :
    GradedAlgebra zmodTwoPolyDegreeGrading :=
  Graded.gradedAlgebraExtendByZero zmodTwoPolyInternalNat.piece

/-- Characteristic-`2` separation: `(ZMod 2)[X]` is graded-commutative by degree but not strictly
graded-commutative since `Polynomial.X` has odd degree `1` with `X * X ≠ 0`. -/
theorem exists_isGradedCommutative_and_not_isStrictlyGradedCommutative :
    ∃ (𝒜 : ℤ → Submodule (ZMod 2) (Polynomial (ZMod 2))),
      Nonempty (GradedAlgebra 𝒜) ∧ Nontrivial (Polynomial (ZMod 2)) ∧
        Polynomial.X ∈ 𝒜 1 ∧ IsGradedCommutative 𝒜 ∧ ¬ IsStrictlyGradedCommutative 𝒜 := by
  have hX : (Polynomial.X : Polynomial (ZMod 2)) ∈ zmodTwoPolyDegreeGrading 1 := by
    rw [zmodTwoPolyDegreeGrading, ← Nat.cast_one, Graded.extendByZero_natCast,
      zmodTwoPolyInternalNat, InternalGrading.ofDecomposition_piece, Polynomial.X_eq_single]
    exact AddMonoidAlgebra.single_mem_gradeBy _ 1 1
  have hgc : IsGradedCommutative zmodTwoPolyDegreeGrading := ⟨fun p q a b _ _ ↦ by
    rcases Int.units_eq_one_or (p * q).negOnePow with hs | hs
    · rw [hs, one_smul, mul_comm]
    · rw [hs, Units.neg_smul, one_smul, mul_comm]
      have htwo : (2 : ZMod 2) • (b * a) = 0 := by
        rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
      exact eq_neg_of_add_eq_zero_left ((two_smul _ _).symm.trans htwo)⟩
  have hnot_strict : ¬ IsStrictlyGradedCommutative zmodTwoPolyDegreeGrading := fun hs ↦ by
    have hcoeff := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 2)
      (hs.mul_self_eq_zero_of_odd odd_one hX)
    simp [← sq] at hcoeff
  exact ⟨zmodTwoPolyDegreeGrading, ⟨instGradedAlgebraZModTwoPolyDegreeGrading⟩, inferInstance,
    hX, hgc, hnot_strict⟩
end CharTwoSeparation
section NonpositivelyGraded
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A `ℤ`-grading `ℳ` is **nonpositively graded** if `ℳ p = ⊥` for all `0 < p`. -/
def IsNonpositivelyGraded (ℳ : ℤ → Submodule R M) : Prop := ∀ ⦃p : ℤ⦄, 0 < p → ℳ p = ⊥

/-- Definitional unfolding of `IsNonpositivelyGraded`. -/
theorem isNonpositivelyGraded_def (ℳ : ℤ → Submodule R M) :
    IsNonpositivelyGraded ℳ = ∀ ⦃p : ℤ⦄, 0 < p → ℳ p = ⊥ := rfl

/-- Characterization of `IsNonpositivelyGraded` by vanishing of all strictly positive pieces. -/
@[simp, grind =] theorem isNonpositivelyGraded_iff {ℳ : ℤ → Submodule R M} :
    IsNonpositivelyGraded ℳ ↔ ∀ ⦃p : ℤ⦄, 0 < p → ℳ p = ⊥ := Iff.rfl

/-- In a nonpositively graded family, every strictly positive homogeneous piece is `⊥`. -/
theorem IsNonpositivelyGraded.eq_bot_of_pos {ℳ : ℤ → Submodule R M}
    (h : IsNonpositivelyGraded ℳ) {p : ℤ} (hp : 0 < p) : ℳ p = ⊥ := h hp

/-- Elements of strictly positive degree in a nonpositively graded family vanish. -/
theorem IsNonpositivelyGraded.eq_zero_of_mem_pos {ℳ : ℤ → Submodule R M}
    (h : IsNonpositivelyGraded ℳ) {p : ℤ} (hp : 0 < p) {x : M} (hx : x ∈ ℳ p) : x = 0 := by
  rwa [h.eq_bot_of_pos hp, Submodule.mem_bot] at hx

/-- Nontrivial positive witness for `IsNonpositivelyGraded`: `trivialGrading ℤ ℤ` on `ℤ`. -/
theorem exists_nontrivial_isNonpositivelyGraded :
    ∃ ℳ : ℤ → Submodule ℤ ℤ, Nontrivial ℤ ∧ IsNonpositivelyGraded ℳ :=
  ⟨trivialGrading ℤ ℤ, inferInstance, fun _ hp ↦ trivialGrading_eq_bot ℤ ℤ hp.ne'⟩

/-- Negative witness for `IsNonpositivelyGraded` on `ExteriorAlgebra.integerGrading ℤ ℤ`. -/
theorem exists_nontrivial_not_isNonpositivelyGraded :
    ∃ ℳ : ℤ → Submodule ℤ (_root_.ExteriorAlgebra ℤ ℤ),
      Nontrivial (_root_.ExteriorAlgebra ℤ ℤ) ∧ ¬ IsNonpositivelyGraded ℳ := by
  refine ⟨ExteriorAlgebra.integerGrading ℤ ℤ, inferInstance, fun hnp ↦ ?_⟩
  have hinv := congrArg (_root_.ExteriorAlgebra.ιInv (R := ℤ) (M := ℤ))
    (hnp.eq_zero_of_mem_pos Int.zero_lt_one
      (ExteriorAlgebra.ι_mem_integerGrading_one (R := ℤ) (1 : ℤ)))
  rw [_root_.ExteriorAlgebra.ι_leftInverse, map_zero] at hinv
  exact one_ne_zero hinv
end NonpositivelyGraded
section SquareOfGradedDerivation
/-- The square of a degree-`+1` linear map satisfying the odd graded Leibniz rule satisfies the
ordinary unsigned Leibniz rule `d (d (x * y)) = d (d x) * y + x * d (d y)`. -/
theorem sq_leibniz_of_graded_leibniz {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {d : A →ₗ[R] A}
    (hdeg : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1))
    (hleib : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b))
    (x y : A) :
    d (d (x * y)) = d (d x) * y + x * d (d y) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add u v ihu ihv => simp only [add_mul, map_add, ihu, ihv]; abel
  | @homogeneous p x =>
    obtain ⟨a, ha⟩ := x
    change d (d (a * y)) = d (d a) * y + a * d (d y)
    rw [hleib ha y, map_add, Units.smul_def, map_zsmul, ← Units.smul_def,
      hleib (hdeg ha) y, hleib ha (d y), smul_add, smul_smul,
      Int.negOnePow_succ, Int.units_mul_self, one_smul, Units.neg_smul]
    abel

/-- Under the graded Leibniz rule on a unital graded algebra, `d (d 1) = 0`. -/
theorem sq_map_one_eq_zero_of_graded_leibniz {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hleib : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b)) :
    d (d 1) = 0 := by
  rw [show d 1 = 0 from map_one_eq_zero_of_leibniz (𝒜 := 𝒜) fun ha b ↦ hleib ha b, map_zero]

/-- Under the graded Leibniz rule on a unital graded `R`-algebra, `d (d (algebraMap R A r)) = 0`. -/
theorem sq_map_algebraMap_eq_zero_of_graded_leibniz {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hleib : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b))
    (r : R) :
    d (d (algebraMap R A r)) = 0 := by
  rw [show d (algebraMap R A r) = 0 from
    map_algebraMap_of_leibniz (𝒜 := 𝒜) (fun ha b ↦ hleib ha b) r, map_zero]

/-- The kernel `{x : A | d (d x) = 0}` of the square of a degree-`+1` graded derivation on a
unital graded `R`-algebra forms an `R`-subalgebra of `A`. -/
def kerSqSubalgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] (d : A →ₗ[R] A)
    (hdeg : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1))
    (hleib : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b)) :
    Subalgebra R A where
  carrier := {x | d (d x) = 0}
  mul_mem' {x y} hx hy := by
    change d (d (x * y)) = 0
    rw [sq_leibniz_of_graded_leibniz hdeg hleib x y, hx, hy, zero_mul, mul_zero, add_zero]
  one_mem' := sq_map_one_eq_zero_of_graded_leibniz hleib
  add_mem' {x y} hx hy := by change d (d (x + y)) = 0; rw [map_add, map_add, hx, hy, add_zero]
  zero_mem' := by change d (d 0) = 0; rw [map_zero, map_zero]
  algebraMap_mem' r := sq_map_algebraMap_eq_zero_of_graded_leibniz hleib r

/-- Membership in `kerSqSubalgebra d hdeg hleib` is equivalent to `d (d x) = 0`. -/
@[simp, grind =] theorem mem_kerSqSubalgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hdeg : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → d a ∈ 𝒜 (p + 1))
    (hleib : ∀ ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → ∀ b : A,
      d (a * b) = d a * b + p.negOnePow • (a * d b))
    {x : A} : x ∈ kerSqSubalgebra d hdeg hleib ↔ d (d x) = 0 := Iff.rfl
end SquareOfGradedDerivation

/-- The additive monoid homomorphism `ℕ →+ ℤ` sending `n ↦ (n : ℤ) * q`. -/
def natScaleAddMonoidHom (q : ℤ) : ℕ →+ ℤ where
  toFun n := (n : ℤ) * q
  map_zero' := zero_mul q
  map_add' m n := by push_cast; exact add_mul (m : ℤ) (n : ℤ) q

/-- Evaluation of `natScaleAddMonoidHom q` on `n : ℕ`. -/
@[simp, grind =] theorem natScaleAddMonoidHom_apply (q : ℤ) (n : ℕ) :
    natScaleAddMonoidHom q n = (n : ℤ) * q := rfl

private theorem coarsenGrading_natScale_mul_of_ne_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ℕ → Submodule R M) {q : ℤ} (hq : q ≠ 0) (n : ℕ) :
    coarsenGrading ℳ (natScaleAddMonoidHom q) ((n : ℤ) * q) = ℳ n := by
  refine le_antisymm (coarsenGrading_le_iff.mpr fun i hi ↦ ?_)
    (by simpa only [natScaleAddMonoidHom_apply] using
      le_coarsenGrading ℳ (natScaleAddMonoidHom q) n)
  exact Nat.cast_injective (mul_right_cancel₀ hq hi) ▸ le_rfl

private theorem coarsenGrading_natScale_eq_bot_of_not_dvd {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (ℳ : ℕ → Submodule R M) {q p : ℤ} (hndvd : ¬ q ∣ p) :
    coarsenGrading ℳ (natScaleAddMonoidHom q) p = ⊥ :=
  eq_bot_iff.mpr <| coarsenGrading_le_iff.mpr fun n hn ↦
    absurd ⟨(n : ℤ), by rw [← hn, natScaleAddMonoidHom_apply, mul_comm]⟩ hndvd

private theorem coarsenGrading_natScale_eq_bot_of_forall_ne {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (ℳ : ℕ → Submodule R M) {q p : ℤ}
    (hne : ∀ n : ℕ, (n : ℤ) * q ≠ p) :
    coarsenGrading ℳ (natScaleAddMonoidHom q) p = ⊥ :=
  eq_bot_iff.mpr <| coarsenGrading_le_iff.mpr fun n hn ↦ absurd hn (hne n)

/-- Any `ℕ`-graded family scaled along `n ↦ n * q` with `q ≤ 0` is nonpositively graded. -/
theorem isNonpositivelyGraded_coarsenGrading_natScale {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (ℳ : ℕ → Submodule R M) {q : ℤ} (hq : q ≤ 0) :
    IsNonpositivelyGraded (coarsenGrading ℳ (natScaleAddMonoidHom q)) := fun _ hp ↦
  coarsenGrading_natScale_eq_bot_of_forall_ne ℳ fun n hn ↦
    not_le_of_gt hp (hn ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hq)

private theorem coarsenGrading_natScale_eq_bot_of_neg_of_pos {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (ℳ : ℕ → Submodule R M) {q p : ℤ} (hq : q < 0) (hp : 0 < p) :
    coarsenGrading ℳ (natScaleAddMonoidHom q) p = ⊥ :=
  eq_bot_iff.mpr <| coarsenGrading_le_iff.mpr fun n hn ↦ by
    have hle : (n : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hq.le
    rw [natScaleAddMonoidHom_apply] at hn; omega

private theorem coarsenGrading_natScale_eq_bot_of_gt_of_neg {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (ℳ : ℕ → Submodule R M) {q p : ℤ}
    (hq : q < 0) (hqp : q < p) (hp : p < 0) :
    coarsenGrading ℳ (natScaleAddMonoidHom q) p = ⊥ :=
  eq_bot_iff.mpr <| coarsenGrading_le_iff.mpr fun n hn ↦ by
    rw [natScaleAddMonoidHom_apply] at hn
    rcases n with _ | n
    · simp only [Nat.cast_zero, zero_mul] at hn; omega
    · have hle : ((n + 1 : ℕ) : ℤ) * q ≤ (1 : ℤ) * q :=
        mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.succ_pos n) hq.le
      omega

/-- The `ℤ`-grading on `ExteriorAlgebra R M` placing `⋀[R]^n M` in degree `n * q`. -/
def exteriorScaledGrading (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (q : ℤ) :
    ℤ → Submodule R (_root_.ExteriorAlgebra R M) :=
  coarsenGrading (fun n : ℕ ↦ ⋀[R]^n M) (natScaleAddMonoidHom q)

/-- Definitional unfolding of `exteriorScaledGrading`. -/
theorem exteriorScaledGrading_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (q : ℤ) : exteriorScaledGrading R M q =
      coarsenGrading (fun n : ℕ ↦ ⋀[R]^n M) (natScaleAddMonoidHom q) := rfl

/-- `GradedAlgebra` instance on `ExteriorAlgebra R M` for `exteriorScaledGrading R M q`. -/
noncomputable instance instGradedAlgebraExteriorScaledGrading (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (q : ℤ) : GradedAlgebra (exteriorScaledGrading R M q) :=
  inferInstanceAs <|
    GradedAlgebra (coarsenGrading (fun n : ℕ ↦ ⋀[R]^n M) (natScaleAddMonoidHom q))
section ExteriorPieces
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The `n`-th exterior power `⋀[R]^n M` sits inside `exteriorScaledGrading R M q (n * q)`. -/
theorem exteriorPower_le_exteriorScaledGrading (q : ℤ) (n : ℕ) :
    ⋀[R]^n M ≤ exteriorScaledGrading R M q ((n : ℤ) * q) := by
  simpa only [exteriorScaledGrading_def, natScaleAddMonoidHom_apply] using
    le_coarsenGrading (fun k : ℕ ↦ ⋀[R]^k M) (natScaleAddMonoidHom q) n

/-- Every generator `ExteriorAlgebra.ι R m` has degree `q` in `exteriorScaledGrading R M q`. -/
theorem ι_mem_exteriorScaledGrading (q : ℤ) (m : M) :
    _root_.ExteriorAlgebra.ι R m ∈ exteriorScaledGrading R M q q := by
  simpa only [Nat.cast_one, one_mul] using exteriorPower_le_exteriorScaledGrading (R := R) (M := M)
    q 1 (ExteriorAlgebra.ι_mem_exteriorPower_one m)

/-- When `q ≠ 0`, `exteriorScaledGrading R M q (n * q) = ⋀[R]^n M`. -/
theorem exteriorScaledGrading_mul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (n : ℕ) :
    exteriorScaledGrading R M q ((n : ℤ) * q) = ⋀[R]^n M :=
  coarsenGrading_natScale_mul_of_ne_zero (fun k : ℕ ↦ ⋀[R]^k M) hq n

/-- When `q ≠ 0`, `exteriorScaledGrading R M q 0 = ⋀[R]^0 M`. -/
theorem exteriorScaledGrading_zero_of_ne_zero {q : ℤ} (hq : q ≠ 0) :
    exteriorScaledGrading R M q 0 = ⋀[R]^0 M := by
  simpa only [Nat.cast_zero, zero_mul] using exteriorScaledGrading_mul_of_ne_zero hq 0

/-- When `q ≠ 0`, `exteriorScaledGrading R M q q = ⋀[R]^1 M`. -/
theorem exteriorScaledGrading_self_of_ne_zero {q : ℤ} (hq : q ≠ 0) :
    exteriorScaledGrading R M q q = ⋀[R]^1 M := by
  simpa only [Nat.cast_one, one_mul] using exteriorScaledGrading_mul_of_ne_zero hq 1

/-- If `p ≠ n * q` for every `n : ℕ`, then `exteriorScaledGrading R M q p = ⊥`. -/
theorem exteriorScaledGrading_eq_bot_of_forall_ne {q p : ℤ} (hne : ∀ n : ℕ, (n : ℤ) * q ≠ p) :
    exteriorScaledGrading R M q p = ⊥ := coarsenGrading_natScale_eq_bot_of_forall_ne _ hne

/-- If `q` does not divide `p`, then `exteriorScaledGrading R M q p = ⊥`. -/
theorem exteriorScaledGrading_eq_bot_of_not_dvd {q p : ℤ} (hndvd : ¬ q ∣ p) :
    exteriorScaledGrading R M q p = ⊥ := coarsenGrading_natScale_eq_bot_of_not_dvd _ hndvd

/-- When `q < 0`, `exteriorScaledGrading R M q` vanishes in all strictly positive degrees. -/
theorem exteriorScaledGrading_eq_bot_of_neg_of_pos {q p : ℤ} (hq : q < 0) (hp : 0 < p) :
    exteriorScaledGrading R M q p = ⊥ := coarsenGrading_natScale_eq_bot_of_neg_of_pos _ hq hp

/-- When `q < 0`, `exteriorScaledGrading R M q` vanishes for `q < p < 0`. -/
theorem exteriorScaledGrading_eq_bot_of_gt_of_neg {q p : ℤ} (hq : q < 0) (hqp : q < p)
    (hp : p < 0) : exteriorScaledGrading R M q p = ⊥ :=
  coarsenGrading_natScale_eq_bot_of_gt_of_neg _ hq hqp hp
end ExteriorPieces

/-- The `ℤ`-grading on `DividedPowerAlgebra R V` placing `Γ^n_R(V)` in degree `n * q`. -/
noncomputable def dividedPowerScaledGrading (R V : Type*) [CommRing R] [AddCommGroup V]
    [Module R V] (q : ℤ) : ℤ → Submodule R (DividedPowerAlgebra R V) :=
  coarsenGrading (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V))
    (natScaleAddMonoidHom q)

/-- Definitional unfolding of `dividedPowerScaledGrading`. -/
theorem dividedPowerScaledGrading_def (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    (q : ℤ) : dividedPowerScaledGrading R V q =
      coarsenGrading (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V))
        (natScaleAddMonoidHom q) := rfl

/-- `GradedAlgebra` instance on `DividedPowerAlgebra R V` for `dividedPowerScaledGrading R V q`. -/
noncomputable instance instGradedAlgebraDividedPowerScaledGrading (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] (q : ℤ) : GradedAlgebra (dividedPowerScaledGrading R V q) :=
  inferInstanceAs <| GradedAlgebra
    (coarsenGrading (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V))
      (natScaleAddMonoidHom q))
section DividedPowerPieces
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `DividedPowerAlgebra.homogeneousSubmodule n` lies in degree `n * q` of the scaled grading. -/
theorem homogeneousSubmodule_le_dividedPowerScaledGrading (q : ℤ) (n : ℕ) :
    DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V) n ≤
      dividedPowerScaledGrading R V q ((n : ℤ) * q) := by
  simpa only [dividedPowerScaledGrading_def, natScaleAddMonoidHom_apply] using
    le_coarsenGrading (DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V))
      (natScaleAddMonoidHom q) n

/-- Every generator `DividedPowerAlgebra.dp R n v` has degree `n * q` in the scaled grading. -/
theorem dp_mem_dividedPowerScaledGrading (q : ℤ) (n : ℕ) (v : V) :
    DividedPowerAlgebra.dp R n v ∈ dividedPowerScaledGrading R V q ((n : ℤ) * q) :=
  homogeneousSubmodule_le_dividedPowerScaledGrading q n
    (DividedPowerAlgebra.dp_mem_homogeneousSubmodule n v)

/-- When `q ≠ 0`, `dividedPowerScaledGrading R V q (n * q)` is `homogeneousSubmodule n`. -/
theorem dividedPowerScaledGrading_mul_of_ne_zero {q : ℤ} (hq : q ≠ 0) (n : ℕ) :
    dividedPowerScaledGrading R V q ((n : ℤ) * q) =
      DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V) n :=
  coarsenGrading_natScale_mul_of_ne_zero _ hq n

/-- When `q ≠ 0`, `dividedPowerScaledGrading R V q 0` is `homogeneousSubmodule 0`. -/
theorem dividedPowerScaledGrading_zero_of_ne_zero {q : ℤ} (hq : q ≠ 0) :
    dividedPowerScaledGrading R V q 0 =
      DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V) 0 := by
  simpa only [Nat.cast_zero, zero_mul] using dividedPowerScaledGrading_mul_of_ne_zero hq 0

/-- When `q ≠ 0`, `dividedPowerScaledGrading R V q q` is `homogeneousSubmodule 1`. -/
theorem dividedPowerScaledGrading_self_of_ne_zero {q : ℤ} (hq : q ≠ 0) :
    dividedPowerScaledGrading R V q q =
      DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V) 1 := by
  simpa only [Nat.cast_one, one_mul] using dividedPowerScaledGrading_mul_of_ne_zero hq 1

/-- If `p ≠ n * q` for every `n : ℕ`, then `dividedPowerScaledGrading R V q p = ⊥`. -/
theorem dividedPowerScaledGrading_eq_bot_of_forall_ne {q p : ℤ} (hne : ∀ n : ℕ, (n : ℤ) * q ≠ p) :
    dividedPowerScaledGrading R V q p = ⊥ := coarsenGrading_natScale_eq_bot_of_forall_ne _ hne

/-- If `q` does not divide `p`, then `dividedPowerScaledGrading R V q p = ⊥`. -/
theorem dividedPowerScaledGrading_eq_bot_of_not_dvd {q p : ℤ} (hndvd : ¬ q ∣ p) :
    dividedPowerScaledGrading R V q p = ⊥ := coarsenGrading_natScale_eq_bot_of_not_dvd _ hndvd

/-- When `q < 0`, `dividedPowerScaledGrading R V q` vanishes in all strictly positive degrees. -/
theorem dividedPowerScaledGrading_eq_bot_of_neg_of_pos {q p : ℤ} (hq : q < 0) (hp : 0 < p) :
    dividedPowerScaledGrading R V q p = ⊥ := coarsenGrading_natScale_eq_bot_of_neg_of_pos _ hq hp

/-- When `q < 0`, `dividedPowerScaledGrading R V q` vanishes for `q < p < 0`. -/
theorem dividedPowerScaledGrading_eq_bot_of_gt_of_neg {q p : ℤ} (hq : q < 0) (hqp : q < p)
    (hp : p < 0) : dividedPowerScaledGrading R V q p = ⊥ :=
  coarsenGrading_natScale_eq_bot_of_gt_of_neg _ hq hqp hp
end DividedPowerPieces

/-- Any commutative `R`-algebra `A` with `trivialGrading R A` is strictly graded-commutative. -/
theorem isStrictlyGradedCommutative_trivialGrading (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] : IsStrictlyGradedCommutative (trivialGrading R A) := by
  refine ⟨⟨fun p q a b ha hb ↦ ?_⟩, fun p a hp ha ↦ ?_⟩
  · rcases (mem_trivialGrading_iff R A).mp ha with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul, mul_comm]
    · simp
  · rcases (mem_trivialGrading_iff R A).mp ha with rfl | rfl
    · exact absurd hp (by decide)
    · exact mul_zero 0

/-- The trivial grading `trivialGrading R M` on any `R`-module `M` is nonpositively graded. -/
theorem isNonpositivelyGraded_trivialGrading (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] : IsNonpositivelyGraded (trivialGrading R M) :=
  fun _ hp ↦ trivialGrading_eq_bot R M hp.ne'

private theorem exteriorPower_mul_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {i j : ℕ} {a b : _root_.ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^i M) (hb : b ∈ ⋀[R]^j M) :
    a * b = ((i : ℤ) * (j : ℤ)).negOnePow • (b * a) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [Nat.cast_zero, zero_mul, Int.negOnePow_zero, one_smul, Algebra.commutes]
  | add x y k _ _ ihx ihy => rw [add_mul, ihx, ihy, mul_add, smul_add]
  | mem_mul m hm k x _ ih =>
    obtain ⟨v, rfl⟩ := hm
    have hv : _root_.ExteriorAlgebra.ι R v * b =
        (j : ℤ).negOnePow • (b * _root_.ExteriorAlgebra.ι R v) := by
      have hbj : b ∈ ExteriorAlgebra.integerGrading R M j := by
        rwa [ExteriorAlgebra.integerGrading_natCast]
      rw [_root_.ExteriorAlgebra.ι_mul_eq_involute_mul,
        ExteriorAlgebra.involute_of_mem_integerGrading hbj, smul_mul_assoc]
    calc
      _root_.ExteriorAlgebra.ι R v * x * b
          = ((k : ℤ) * (j : ℤ)).negOnePow • ((_root_.ExteriorAlgebra.ι R v * b) * x) := by
            rw [mul_assoc, ih, mul_smul_comm, mul_assoc]
      _ = (((k + 1 : ℕ) : ℤ) * (j : ℤ)).negOnePow •
            (b * (_root_.ExteriorAlgebra.ι R v * x)) := by
            rw [hv, smul_mul_assoc, smul_smul, mul_assoc, Nat.cast_add, Nat.cast_one, add_mul,
              one_mul, Int.negOnePow_add]

private theorem ιMulti_succ_mul_self_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (v : Fin (n + 1) → M) :
    _root_.ExteriorAlgebra.ιMulti R (n + 1) v * _root_.ExteriorAlgebra.ιMulti R (n + 1) v = 0 := by
  let x := _root_.ExteriorAlgebra.ιMulti R n (Matrix.vecTail v)
  have hx : x ∈ ⋀[R]^n M := _root_.ExteriorAlgebra.ιMulti_range R n ⟨Matrix.vecTail v, rfl⟩
  have hv : _root_.ExteriorAlgebra.ι R (v 0) * x =
      (n : ℤ).negOnePow • (x * _root_.ExteriorAlgebra.ι R (v 0)) := by
    simpa only [Nat.cast_one, one_mul] using
      exteriorPower_mul_comm (ExteriorAlgebra.ι_mem_exteriorPower_one (v 0)) hx
  rw [_root_.ExteriorAlgebra.ιMulti_succ_apply]
  change (_root_.ExteriorAlgebra.ι R (v 0) * x) * (_root_.ExteriorAlgebra.ι R (v 0) * x) = 0
  rw [hv, smul_mul_assoc, mul_smul_comm, smul_smul, Int.units_mul_self, one_smul,
    mul_assoc x (_root_.ExteriorAlgebra.ι R (v 0)) (x * _root_.ExteriorAlgebra.ι R (v 0)),
    ← mul_assoc (_root_.ExteriorAlgebra.ι R (v 0)) x (_root_.ExteriorAlgebra.ι R (v 0)),
    hv, smul_mul_assoc, mul_smul_comm,
    mul_assoc x (_root_.ExteriorAlgebra.ι R (v 0)) (_root_.ExteriorAlgebra.ι R (v 0)),
    _root_.ExteriorAlgebra.ι_sq_zero, mul_zero, mul_zero, smul_zero]

private theorem exteriorPower_mul_self_eq_zero_of_odd {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (hn : Odd n) {a : _root_.ExteriorAlgebra R M} (ha : a ∈ ⋀[R]^n M) :
    a * a = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← exteriorPower.ιMulti_span_fixedDegree] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact ιMulti_succ_mul_self_eq_zero v
  | zero => simp
  | smul r x _ ih => rw [smul_mul_smul_comm, ih, smul_zero]
  | add x y hx hy ihx ihy =>
    rw [exteriorPower.ιMulti_span_fixedDegree] at hx hy
    have hodd : Odd (((2 * k + 1 : ℕ) : ℤ) * ((2 * k + 1 : ℕ) : ℤ)) :=
      Odd.mul ⟨k, by push_cast; ring⟩ ⟨k, by push_cast; ring⟩
    have hcomm := (exteriorPower_mul_comm hx hy).trans
      (congrArg (· • (y * x)) (Int.negOnePow_odd _ hodd))
    rw [add_mul, mul_add, mul_add, ihx, ihy, zero_add, add_zero, hcomm, Units.neg_smul, one_smul,
      neg_add_cancel]

/-- For odd `q : ℤ`, `exteriorScaledGrading R M q` is strictly graded-commutative over any `R`. -/
theorem isStrictlyGradedCommutative_exteriorScaledGrading (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] {q : ℤ} (hq : Odd q) :
    IsStrictlyGradedCommutative (exteriorScaledGrading R M q) := by
  have hq0 : q ≠ 0 := by rintro rfl; exact absurd hq (by decide)
  have hgc : IsGradedCommutative (exteriorScaledGrading R M q) := ⟨fun k l a b ha hb ↦ by
    rw [exteriorScaledGrading_def] at ha hb
    refine coarsenGrading_induction (motive := fun a' ↦ a' * b = (k * l).negOnePow • (b * a')) ha
      (fun i hi a' ha' ↦ ?_) (by simp) (fun x y hx hy ↦ by rw [add_mul, mul_add, hx, hy, smul_add])
    refine coarsenGrading_induction (motive := fun b' ↦ a' * b' = (k * l).negOnePow • (b' * a')) hb
      (fun j hj b' hb' ↦ ?_) (by simp) (fun x y hx hy ↦ by rw [mul_add, add_mul, hx, hy, smul_add])
    rw [natScaleAddMonoidHom_apply] at hi hj
    obtain ⟨m, rfl⟩ := hq
    rw [exteriorPower_mul_comm ha' hb', (Int.negOnePow_eq_iff _ (k * l)).mpr
      ⟨-((i : ℤ) * (j : ℤ) * (2 * m * m + 2 * m)), by rw [← hi, ← hj]; ring⟩]⟩
  refine ⟨hgc, fun p a hp ha ↦ ?_⟩
  by_cases hdvd : q ∣ p
  · obtain ⟨m, hm⟩ := hdvd
    rcases lt_or_ge m 0 with hm_neg | hm_nonneg
    · have hbot : exteriorScaledGrading R M q p = ⊥ :=
        eq_bot_iff.mpr <| coarsenGrading_le_iff.mpr fun n hn ↦ by
          have hnm : (n : ℤ) = m := mul_right_cancel₀ hq0
            ((natScaleAddMonoidHom_apply q n).symm.trans (hn.trans (hm.trans (mul_comm q m))))
          have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
          omega
      rw [hbot, Submodule.mem_bot] at ha; rw [ha, mul_zero]
    · lift m to ℕ using hm_nonneg
      have hmodd : Odd m := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hmodd
        · exfalso; obtain ⟨s, rfl⟩ := hp
          have : 2 * s + 1 = 2 * ((r : ℤ) * q) := hm.trans (by push_cast; ring)
          omega
        · exact hmodd
      rw [hm, mul_comm, exteriorScaledGrading_mul_of_ne_zero hq0 m] at ha
      exact exteriorPower_mul_self_eq_zero_of_odd hmodd ha
  · rw [exteriorScaledGrading_eq_bot_of_not_dvd hdvd, Submodule.mem_bot] at ha; rw [ha, mul_zero]

/-- Whenever `q ≤ 0`, `exteriorScaledGrading R M q` is nonpositively graded. -/
theorem isNonpositivelyGraded_exteriorScaledGrading (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] {q : ℤ} (hq : q ≤ 0) :
    IsNonpositivelyGraded (exteriorScaledGrading R M q) := fun _ hp ↦
  hq.lt_or_eq.elim (fun hlt ↦ exteriorScaledGrading_eq_bot_of_neg_of_pos hlt hp) fun h0 ↦
    h0 ▸ exteriorScaledGrading_eq_bot_of_not_dvd fun hdvd ↦ hp.ne' (zero_dvd_iff.mp hdvd)

/-- Nontrivial positive witness for `IsStrictlyGradedCommutative`: the rank-one exterior algebra
over `ℤ` with generator in degree `-1` is strictly graded-commutative, nonpositively graded, and
has nonzero odd generator `ι ℤ 1` squaring to `0`. -/
theorem exists_nontrivial_isStrictlyGradedCommutative_int :
    ∃ (𝒜 : ℤ → Submodule ℤ (_root_.ExteriorAlgebra ℤ ℤ)),
      Nonempty (GradedAlgebra 𝒜) ∧ Nontrivial (_root_.ExteriorAlgebra ℤ ℤ) ∧
        _root_.ExteriorAlgebra.ι ℤ (1 : ℤ) ∈ 𝒜 (-1) ∧
        _root_.ExteriorAlgebra.ι ℤ (1 : ℤ) ≠ 0 ∧
        _root_.ExteriorAlgebra.ι ℤ (1 : ℤ) * _root_.ExteriorAlgebra.ι ℤ (1 : ℤ) = 0 ∧
        IsStrictlyGradedCommutative 𝒜 ∧ IsNonpositivelyGraded 𝒜 := by
  refine ⟨exteriorScaledGrading ℤ ℤ (-1), ⟨inferInstance⟩, inferInstance,
    ι_mem_exteriorScaledGrading (-1) (1 : ℤ), ?_, _root_.ExteriorAlgebra.ι_sq_zero 1,
    isStrictlyGradedCommutative_exteriorScaledGrading ℤ ℤ ⟨-1, by decide⟩,
    isNonpositivelyGraded_exteriorScaledGrading ℤ ℤ (by decide)⟩
  intro h0
  have h1 := congrArg (_root_.ExteriorAlgebra.ιInv (R := ℤ) (M := ℤ)) h0
  rw [_root_.ExteriorAlgebra.ι_leftInverse, map_zero] at h1
  exact one_ne_zero h1

/-- For even `q`, `dividedPowerScaledGrading R V q` is strictly graded-commutative. -/
theorem isStrictlyGradedCommutative_dividedPowerScaledGrading (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] {q : ℤ} (hq : Even q) :
    IsStrictlyGradedCommutative (dividedPowerScaledGrading R V q) := by
  have hbot_odd : ∀ {p : ℤ}, Odd p → dividedPowerScaledGrading R V q p = ⊥ := fun hp ↦
    dividedPowerScaledGrading_eq_bot_of_not_dvd fun ⟨k, hk⟩ ↦ by
      obtain ⟨r, rfl⟩ := hq; obtain ⟨s, hs⟩ := hp
      have : 2 * s + 1 = 2 * (r * k) := hs.symm.trans (hk.trans (by ring))
      omega
  refine ⟨⟨fun k l a b ha hb ↦ ?_⟩, fun p a hp ha ↦ ?_⟩
  · rcases Int.even_or_odd k with hk | hk
    · rw [Int.negOnePow_even _ (hk.mul_right l), one_smul, mul_comm]
    · rw [hbot_odd hk, Submodule.mem_bot] at ha; simp [ha]
  · rw [hbot_odd hp, Submodule.mem_bot] at ha; rw [ha, mul_zero]

/-- Whenever `q ≤ 0`, `dividedPowerScaledGrading R V q` is nonpositively graded. -/
theorem isNonpositivelyGraded_dividedPowerScaledGrading (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] {q : ℤ} (hq : q ≤ 0) :
    IsNonpositivelyGraded (dividedPowerScaledGrading R V q) := fun _ hp ↦
  hq.lt_or_eq.elim (fun hlt ↦ dividedPowerScaledGrading_eq_bot_of_neg_of_pos hlt hp) fun h0 ↦
    h0 ▸ dividedPowerScaledGrading_eq_bot_of_not_dvd fun hdvd ↦ hp.ne' (zero_dvd_iff.mp hdvd)
section GradedTensor
variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
private theorem gradedTensor_eq_of_tmul_eq {m : ℤ} {x : 𝒜 ᵍ⊗[R] ℬ}
    (hx : x ∈ gradedTensorGrading 𝒜 ℬ m) {f g : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)}
    (h : ∀ {i : ℤ} {a : A} {b : B}, a ∈ 𝒜 i → b ∈ ℬ (m - i) → f (a ᵍ⊗ₜ[R] b) = g (a ᵍ⊗ₜ[R] b)) :
    f x = g x :=
  sub_eq_zero.mp <| LinearMap.mem_ker.mp <|
    gradedTensorGrading_le 𝒜 ℬ (C := LinearMap.ker (f - g)) (fun _ _ ha _ hb ↦
      LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h ha hb))) hx

/-- Permanence of `IsGradedCommutative` under `gradedTensorGrading 𝒜 ℬ`. -/
theorem IsGradedCommutative.gradedTensor
    (hA : IsGradedCommutative 𝒜) (hB : IsGradedCommutative ℬ) :
    IsGradedCommutative (gradedTensorGrading 𝒜 ℬ) := ⟨fun m n x y hx hy ↦ by
  have htmul : ∀ {i : ℤ} {a₁ : A} {b₁ : B} (ha₁ : a₁ ∈ 𝒜 i) (hb₁ : b₁ ∈ ℬ (m - i))
      {j : ℤ} {a₂ : A} {b₂ : B} (ha₂ : a₂ ∈ 𝒜 j) (hb₂ : b₂ ∈ ℬ (n - j)),
      ((a₁ ᵍ⊗ₜ[R] b₁ : 𝒜 ᵍ⊗[R] ℬ) * (a₂ ᵍ⊗ₜ[R] b₂)) =
        (m * n).negOnePow • ((a₂ ᵍ⊗ₜ[R] b₂ : 𝒜 ᵍ⊗[R] ℬ) * (a₁ ᵍ⊗ₜ[R] b₁)) := by
    intro i a₁ b₁ ha₁ hb₁ j a₂ b₂ ha₂ hb₂
    rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a₁ ⟨b₁, hb₁⟩ ⟨a₂, ha₂⟩ b₂,
      GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a₂ ⟨b₂, hb₂⟩ ⟨a₁, ha₁⟩ b₁,
      hA.mul_comm_koszul ha₁ ha₂, hB.mul_comm_koszul hb₁ hb₂, ← Int.negOnePow_def,
      ← Int.negOnePow_def]
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul R, gradedTensor_smul_tmul,
      gradedTensor_tmul_smul, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    exact congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R) • ((a₂ * a₁) ᵍ⊗ₜ[R] (b₂ * b₁) : 𝒜 ᵍ⊗[R] ℬ))
      ((Int.negOnePow_eq_iff _ _).mpr ⟨i * j - i * n, by ring⟩)
  have hstep := gradedTensor_eq_of_tmul_eq hx
    (f := (GradedTensorProduct.mulHom 𝒜 ℬ).flip y)
    (g := ((m * n).negOnePow : ℤ) • GradedTensorProduct.mulHom 𝒜 ℬ y)
    fun {i a₁ b₁} ha₁ hb₁ ↦ by
      simpa only [LinearMap.flip_apply, LinearMap.smul_apply, ← GradedTensorProduct.mul_def,
        Units.smul_def] using
        gradedTensor_eq_of_tmul_eq hy
          (f := GradedTensorProduct.mulHom 𝒜 ℬ (a₁ ᵍ⊗ₜ[R] b₁))
          (g := ((m * n).negOnePow : ℤ) • (GradedTensorProduct.mulHom 𝒜 ℬ).flip (a₁ ᵍ⊗ₜ[R] b₁))
          fun ha₂ hb₂ ↦ (htmul ha₁ hb₁ ha₂ hb₂).trans (Units.smul_def _ _)
  simpa only [LinearMap.flip_apply, LinearMap.smul_apply, ← GradedTensorProduct.mul_def,
    ← Units.smul_def] using hstep⟩

/-- Permanence of `IsStrictlyGradedCommutative` under `gradedTensorGrading 𝒜 ℬ`. -/
theorem IsStrictlyGradedCommutative.gradedTensor
    (hA : IsStrictlyGradedCommutative 𝒜) (hB : IsStrictlyGradedCommutative ℬ) :
    IsStrictlyGradedCommutative (gradedTensorGrading 𝒜 ℬ) := by
  have hgc := hA.toIsGradedCommutative.gradedTensor hB.toIsGradedCommutative
  refine ⟨hgc, fun p x hp hx ↦ ?_⟩
  let hsub : Submodule R (𝒜 ᵍ⊗[R] ℬ) := {
    carrier := {z | z ∈ gradedTensorGrading 𝒜 ℬ p ∧ z * z = 0}
    zero_mem' := ⟨zero_mem _, mul_zero 0⟩
    smul_mem' r {z} hz := ⟨Submodule.smul_mem _ r hz.1, by
      rw [Algebra.smul_def r z, mul_assoc, ← mul_assoc z _ z, ← Algebra.commutes r z, mul_assoc,
        hz.2, mul_zero, mul_zero]⟩
    add_mem' {y z} hy hz := ⟨add_mem hy.1 hz.1, by
      have hcomm := hgc.mul_comm_koszul hy.1 hz.1
      rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul] at hcomm
      rw [add_mul, mul_add, mul_add, hy.2, hz.2, zero_add, add_zero, hcomm, neg_add_cancel]⟩
  }
  refine (gradedTensorGrading_le 𝒜 ℬ (C := hsub) (fun i a ha b hb ↦ ?_) hx).2
  change a ᵍ⊗ₜ[R] b ∈ gradedTensorGrading 𝒜 ℬ p ∧
    (a ᵍ⊗ₜ[R] b : 𝒜 ᵍ⊗[R] ℬ) * (a ᵍ⊗ₜ[R] b) = 0
  refine ⟨by simpa only [add_sub_cancel] using tmul_mem_gradedTensorGrading 𝒜 ℬ ha hb, ?_⟩
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨b, hb⟩ ⟨a, ha⟩ b]
  rcases Int.even_or_odd i with ⟨l, rfl⟩ | hi
  · obtain ⟨k, hpk⟩ := hp
    rw [hB.mul_self_eq_zero_of_odd ⟨k - l, by omega⟩ hb, gradedTensor_tmul_zero, smul_zero]
  · rw [hA.mul_self_eq_zero_of_odd hi ha, gradedTensor_zero_tmul, smul_zero]

/-- Permanence of `IsNonpositivelyGraded` under `gradedTensorGrading 𝒜 ℬ`. -/
theorem IsNonpositivelyGraded.gradedTensor
    (hA : IsNonpositivelyGraded 𝒜) (hB : IsNonpositivelyGraded ℬ) :
    IsNonpositivelyGraded (gradedTensorGrading 𝒜 ℬ) := fun p hp ↦
  eq_bot_iff.mpr <| gradedTensorGrading_le 𝒜 ℬ fun i a ha b hb ↦ by
    rcases lt_or_ge 0 i with hi | hi
    · rw [hA.eq_zero_of_mem_pos hi ha, gradedTensor_zero_tmul]; exact zero_mem _
    · rw [hB.eq_zero_of_mem_pos (by omega : 0 < p - i) hb, gradedTensor_tmul_zero]; exact zero_mem _

/-- Any `R`-algebra map `B →ₐ[R] R` makes `GradedTensorProduct.includeLeft` injective. -/
theorem injective_gradedTensorIncludeLeft_of_retraction (ε : B →ₐ[R] R) :
    Function.Injective (GradedTensorProduct.includeLeft 𝒜 ℬ) := by
  let r : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] A :=
    (Algebra.TensorProduct.rid R R A).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id ε.toLinearMap ∘ₗ
      (GradedTensorProduct.of R 𝒜 ℬ).symm.toLinearMap
  refine Function.LeftInverse.injective (g := r) fun a ↦ ?_
  change (Algebra.TensorProduct.rid R R A) (a ⊗ₜ[R] ε 1) = a
  rw [map_one, Algebra.TensorProduct.rid_tmul, one_smul]

/-- Identification of `gradedTensorGrading 𝒜 ℬ p` with `(𝒜 p).map includeLeft` when `j ≠ 0` pieces
vanish and `ℬ 0` is spanned by `1`. -/
theorem gradedTensorGrading_eq_map_includeLeft
    (hℬ0 : ∀ b ∈ ℬ 0, ∃ r : R, b = algebraMap R B r) {p : ℤ}
    (hvan : ∀ i j : ℤ, i + j = p → j ≠ 0 → 𝒜 i = ⊥ ∨ ℬ j = ⊥) :
    gradedTensorGrading 𝒜 ℬ p =
      (𝒜 p).map (GradedTensorProduct.includeLeft 𝒜 ℬ).toLinearMap := by
  refine le_antisymm (gradedTensorGrading_le 𝒜 ℬ fun i a ha b hb ↦ ?_) ?_
  · rcases eq_or_ne (p - i) 0 with hpi | hpi
    · obtain rfl : i = p := by omega
      rw [sub_self] at hb; obtain ⟨r, rfl⟩ := hℬ0 b hb
      refine ⟨r • a, Submodule.smul_mem _ r ha, ?_⟩
      change (r • a) ᵍ⊗ₜ[R] (1 : B) = a ᵍ⊗ₜ[R] algebraMap R B r
      rw [Algebra.algebraMap_eq_smul_one, gradedTensor_tmul_smul, gradedTensor_smul_tmul]
    · rcases hvan i (p - i) (by ring) hpi with hAi | hBj
      · rw [hAi, Submodule.mem_bot] at ha; rw [ha, gradedTensor_zero_tmul]; exact zero_mem _
      · rw [hBj, Submodule.mem_bot] at hb; rw [hb, gradedTensor_tmul_zero]; exact zero_mem _
  · rw [Submodule.map_le_iff_le_comap]; intro a ha
    change a ᵍ⊗ₜ[R] (1 : B) ∈ gradedTensorGrading 𝒜 ℬ p
    rw [← gradedTensorIncludeLeft_apply 𝒜 ℬ a]; exact (gradedTensorIncludeLeft 𝒜 ℬ).map_mem ha
end GradedTensor
section CohomologyPermanence
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

/-- Permanence of `IsGradedCommutative` on the cohomology algebra `hA.cohomologyGrading`. -/
theorem IsDGAlgebra.isGradedCommutative_cohomologyGrading (hA : IsDGAlgebra 𝒜 dA)
    (hgc : IsGradedCommutative 𝒜) : IsGradedCommutative hA.cohomologyGrading :=
  ⟨fun p q x y hx hy ↦ by
    obtain ⟨za, hza, rfl⟩ := hA.mem_cohomologyGrading.mp hx
    obtain ⟨zb, hzb, rfl⟩ := hA.mem_cohomologyGrading.mp hy
    rw [← map_mul, ← map_mul, Units.smul_def, ← map_zsmul, ← Units.smul_def]
    exact congrArg (Ideal.Quotient.mk hA.boundaries.asIdeal)
      (Subtype.ext (hgc.mul_comm_koszul hza hzb))⟩

/-- Permanence of `IsStrictlyGradedCommutative` on the cohomology algebra `hA.cohomologyGrading`. -/
theorem IsDGAlgebra.isStrictlyGradedCommutative_cohomologyGrading (hA : IsDGAlgebra 𝒜 dA)
    (hstrict : IsStrictlyGradedCommutative 𝒜) :
    IsStrictlyGradedCommutative hA.cohomologyGrading := by
  refine ⟨hA.isGradedCommutative_cohomologyGrading hstrict.toIsGradedCommutative,
    fun p x hp hx ↦ ?_⟩
  obtain ⟨za, hza, rfl⟩ := hA.mem_cohomologyGrading.mp hx
  rw [← map_mul, show za * za = 0 from Subtype.ext (hstrict.mul_self_eq_zero_of_odd hp hza),
    map_zero]

/-- Permanence of `IsNonpositivelyGraded` on the cohomology algebra `hA.cohomologyGrading`. -/
theorem IsDGAlgebra.isNonpositivelyGraded_cohomologyGrading (hA : IsDGAlgebra 𝒜 dA)
    (hnp : IsNonpositivelyGraded 𝒜) : IsNonpositivelyGraded hA.cohomologyGrading := fun _ hp ↦
  eq_bot_iff.mpr fun _ hx ↦ by
    obtain ⟨za, hza, rfl⟩ := hA.mem_cohomologyGrading.mp hx
    rw [show za = 0 from Subtype.ext (hnp.eq_zero_of_mem_pos hp hza), map_zero]
    exact zero_mem _
end CohomologyPermanence
section ExactAt
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

/-- Exactness of `hA : IsDGAlgebra 𝒜 dA` at degree `p`: every homogeneous cycle in `𝒜 p` bounds. -/
def IsDGAlgebra.ExactAt (hA : IsDGAlgebra 𝒜 dA) (p : ℤ) : Prop :=
  ∀ ⦃z : A⦄, z ∈ 𝒜 p → z ∈ hA.cycles → z ∈ LinearMap.range dA

/-- Definitional unfolding of `IsDGAlgebra.ExactAt`. -/
theorem IsDGAlgebra.exactAt_def (hA : IsDGAlgebra 𝒜 dA) (p : ℤ) :
    hA.ExactAt p = ∀ ⦃z : A⦄, z ∈ 𝒜 p → z ∈ hA.cycles → z ∈ LinearMap.range dA := rfl

/-- Characterization of `IsDGAlgebra.ExactAt` in terms of `dA z = 0` and `LinearMap.range dA`. -/
@[simp, grind =] theorem IsDGAlgebra.exactAt_iff {hA : IsDGAlgebra 𝒜 dA} {p : ℤ} :
    hA.ExactAt p ↔ ∀ ⦃z : A⦄, z ∈ 𝒜 p → dA z = 0 → z ∈ LinearMap.range dA := by
  simp only [exactAt_def, hA.mem_cycles]

/-- `hA.ExactAt p` holds iff every homogeneous degree-`p` cycle bounds some `w ∈ 𝒜 (p - 1)`. -/
theorem IsDGAlgebra.exactAt_iff_exists_mem (hA : IsDGAlgebra 𝒜 dA) (p : ℤ) :
    hA.ExactAt p ↔ ∀ ⦃z : A⦄, z ∈ 𝒜 p → dA z = 0 → ∃ w ∈ 𝒜 (p - 1), dA w = z := by
  rw [exactAt_iff]
  refine ⟨fun h z hz hdz ↦ ?_, fun h z hz hdz ↦ ?_⟩
  · obtain ⟨w₀, rfl⟩ := h hz hdz
    refine ⟨(DirectSum.decompose 𝒜 w₀ (p - 1) : A), (DirectSum.decompose 𝒜 w₀ (p - 1)).2, ?_⟩
    rw [hA.toIsNonUnitalDGAlgebra.map_decompose (p - 1) w₀, sub_add_cancel,
      DirectSum.decompose_of_mem_same 𝒜 hz]
  · obtain ⟨w, -, hw⟩ := h hz hdz; exact ⟨w, hw⟩

/-- `hA.ExactAt p` holds iff homogeneous degree-`p` cocycles equal homogeneous coboundaries
`d(𝒜 (p - 1))`. -/
theorem IsDGAlgebra.exactAt_iff_inf_ker_eq_map (hA : IsDGAlgebra 𝒜 dA) (p : ℤ) :
    hA.ExactAt p ↔ 𝒜 p ⊓ LinearMap.ker dA = (𝒜 (p - 1)).map dA := by
  rw [hA.exactAt_iff_exists_mem]
  refine ⟨fun h ↦ le_antisymm (fun z ⟨hz, hdz⟩ ↦ h hz hdz) ?_,
    fun h z hz hdz ↦ h.le ⟨hz, hdz⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨sub_add_cancel p 1 ▸ hA.map_mem hw, hA.sq_zero w⟩

/-- `hA.ExactAt p` holds if and only if `hA.cohomologyGrading p = ⊥`. -/
theorem IsDGAlgebra.exactAt_iff_cohomologyGrading_eq_bot (hA : IsDGAlgebra 𝒜 dA) (p : ℤ) :
    hA.ExactAt p ↔ hA.cohomologyGrading p = ⊥ := by
  rw [exactAt_iff, Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h z hz hdz ↦ ?_⟩
  · obtain ⟨zc, hzc, rfl⟩ := hA.mem_cohomologyGrading.mp hx
    exact hA.quotientMk_eq_zero_iff.mpr (hA.mem_boundaries.mpr (h hzc (hA.mem_cycles.mp zc.2)))
  · exact hA.mem_boundaries.mp (hA.quotientMk_eq_zero_iff.mp
      (h _ (hA.mem_cohomologyGrading.mpr ⟨⟨z, hA.mem_cycles.mpr hdz⟩, hz, rfl⟩)))

/-- Any nonpositively graded differential graded algebra is exact at every positive degree. -/
theorem IsDGAlgebra.exactAt_of_pos {hA : IsDGAlgebra 𝒜 dA} (hnp : IsNonpositivelyGraded 𝒜)
    {p : ℤ} (hp : 0 < p) : hA.ExactAt p :=
  (hA.exactAt_iff_cohomologyGrading_eq_bot p).mpr
    ((hA.isNonpositivelyGraded_cohomologyGrading hnp).eq_bot_of_pos hp)
end ExactAt
section QuasiIsoCriteria
variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- Homogeneous degreewise cycle-and-boundary criterion for `DGAlgHom.IsQuasiIso`. -/
theorem DGAlgHom.isQuasiIso_iff_homogeneous {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
    (p : DGAlgHom hA hB) :
    DGAlgHom.IsQuasiIso p ↔
      (∀ n : ℤ, ∀ z ∈ ℬ n, dB z = 0 → ∃ a ∈ 𝒜 n, dA a = 0 ∧ p a - z ∈ LinearMap.range dB) ∧
        (∀ n : ℤ, ∀ a ∈ 𝒜 n, dA a = 0 → p a ∈ LinearMap.range dB → a ∈ LinearMap.range dA) := by
  rw [DGAlgHom.isQuasiIso_iff]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun n z hz hdz ↦ ?_, fun n a _ hda hpa ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk hB.boundaries.asIdeal ⟨z, hB.mem_cycles.mpr hdz⟩)
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [DGAlgHom.cohomologyMap_mk, Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal,
        hB.mem_boundaries] at hc
      have hsub : p (w : A) - z ∈ LinearMap.range dB := by
        simpa only [Subalgebra.coe_sub, DGAlgHom.cyclesMap_apply_coe] using hc
      refine ⟨(DirectSum.decompose 𝒜 (w : A) n : A), (DirectSum.decompose 𝒜 (w : A) n).2, ?_, ?_⟩
      · rw [hA.toIsNonUnitalDGAlgebra.map_decompose n (w : A), hA.mem_cycles.mp w.2,
          DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
      · have hproj := hB.isDGLeftModule.decompose_mem_range hsub n
        rwa [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
          ← DGAlgHom.map_decompose p n (w : A), DirectSum.decompose_of_mem_same ℬ hz] at hproj
    · have h0 : p.cohomologyMap (Ideal.Quotient.mk hA.boundaries.asIdeal
          ⟨a, hA.mem_cycles.mpr hda⟩) = p.cohomologyMap 0 := by
        rw [map_zero, DGAlgHom.cohomologyMap_mk, hB.quotientMk_eq_zero_iff, hB.mem_boundaries,
          DGAlgHom.cyclesMap_apply_coe]
        exact hpa
      exact hA.mem_boundaries.mp (hA.quotientMk_eq_zero_iff.mp (hinj h0))
  · rintro ⟨hsurj_hom, hinj_hom⟩
    constructor
    · classical
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [← DirectSum.sum_support_decompose hA.cohomologyGrading x]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      obtain ⟨zc, hzc, hmk⟩ := hA.mem_cohomologyGrading.mp
        (DirectSum.decompose hA.cohomologyGrading x n).2
      have hmap_comp : p.cohomologyMap
          ((DirectSum.decompose hA.cohomologyGrading x n : hA.cohomologyGrading n) :
            hA.Cohomology) =
          (DirectSum.decompose hB.cohomologyGrading (p.cohomologyMap x) n : hB.Cohomology) :=
        DirectSum.map_decompose_shift hA.cohomologyGrading hB.cohomologyGrading
          p.cohomologyMap.toAlgHom.toAddMonoidHom _root_.id Function.injective_id
          (fun _ _ hy ↦ p.cohomologyMap.map_mem hy) n x
      rw [hx, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero, ← hmk,
        DGAlgHom.cohomologyMap_mk, hB.quotientMk_eq_zero_iff, hB.mem_boundaries,
        DGAlgHom.cyclesMap_apply_coe] at hmap_comp
      rw [← hmk, hA.quotientMk_eq_zero_iff, hA.mem_boundaries]
      exact hinj_hom n (zc : A) hzc (hA.mem_cycles.mp zc.2) hmap_comp
    · intro y
      induction y using DirectSum.Decomposition.inductionOn hB.cohomologyGrading with
      | zero => exact ⟨0, map_zero _⟩
      | @homogeneous n y =>
        obtain ⟨zc, hzc, hmk⟩ := hB.mem_cohomologyGrading.mp y.2
        obtain ⟨a, _, hda, hsub⟩ := hsurj_hom n (zc : B) hzc (hB.mem_cycles.mp zc.2)
        refine ⟨Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr hda⟩, ?_⟩
        rw [← hmk, DGAlgHom.cohomologyMap_mk, Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal,
          hB.mem_boundaries]
        simpa only [Subalgebra.coe_sub, DGAlgHom.cyclesMap_apply_coe] using hsub
      | add x y ihx ihy =>
        obtain ⟨cx, rfl⟩ := ihx; obtain ⟨cy, rfl⟩ := ihy
        exact ⟨cx + cy, map_add _ _ _⟩

/-- A morphism of differential graded `R`-algebras is a quasi-isomorphism if and only if its
restriction to each homogeneous cohomology piece `H^n(A) → H^n(B)` is bijective. -/
theorem DGAlgHom.isQuasiIso_iff_bijective_cohomologyGrading {hA : IsDGAlgebra 𝒜 dA}
    {hB : IsDGAlgebra ℬ dB} (p : DGAlgHom hA hB) :
    DGAlgHom.IsQuasiIso p ↔ ∀ n : ℤ, Function.Bijective
      (fun z : hA.cohomologyGrading n ↦
        (⟨p.cohomologyMap z.1, p.cohomologyMap.map_mem z.2⟩ : hB.cohomologyGrading n)) := by
  rw [DGAlgHom.isQuasiIso_iff]
  constructor
  · rintro ⟨hinj, hsurj⟩ n
    refine ⟨fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨DirectSum.decompose hA.cohomologyGrading x n, Subtype.ext ?_⟩
    exact DirectSum.map_decompose_shift hA.cohomologyGrading hB.cohomologyGrading
      p.cohomologyMap.toAlgHom.toAddMonoidHom _root_.id Function.injective_id
      (fun _ _ hz ↦ p.cohomologyMap.map_mem hz) n x |>.trans
      (DirectSum.decompose_of_mem_same hB.cohomologyGrading hy)
  · intro hbij
    constructor
    · classical
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [← DirectSum.sum_support_decompose hA.cohomologyGrading x]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hcomp : p.cohomologyMap
          ((DirectSum.decompose hA.cohomologyGrading x n : hA.cohomologyGrading n) :
            hA.Cohomology) = 0 := by
        refine (DirectSum.map_decompose_shift hA.cohomologyGrading hB.cohomologyGrading
          p.cohomologyMap.toAlgHom.toAddMonoidHom _root_.id Function.injective_id
          (fun _ _ hz ↦ p.cohomologyMap.map_mem hz) n x).trans ?_
        change (DirectSum.decompose hB.cohomologyGrading (p.cohomologyMap x) n :
          hB.Cohomology) = 0
        rw [hx, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
      have hz0 : DirectSum.decompose hA.cohomologyGrading x n = 0 :=
        (hbij n).1 (Subtype.ext (hcomp.trans (map_zero p.cohomologyMap).symm))
      rw [hz0, Submodule.coe_zero]
    · intro y
      induction y using DirectSum.Decomposition.inductionOn hB.cohomologyGrading with
      | zero => exact ⟨0, map_zero _⟩
      | @homogeneous n y =>
        obtain ⟨x, hx⟩ := (hbij n).2 y
        exact ⟨x.1, congrArg Subtype.val hx⟩
      | add x y ihx ihy =>
        obtain ⟨cx, rfl⟩ := ihx; obtain ⟨cy, rfl⟩ := ihy
        exact ⟨cx + cy, map_add _ _ _⟩
end QuasiIsoCriteria
section TrivialGradingQuasiIso
/-- Augmentation quasi-isomorphism criterion for a morphism `p : DGAlgHom hA (isDGAlgebra_zero
(trivialGrading R S))` into a commutative `R`-algebra `S` concentrated in degree `0`. -/
theorem DGAlgHom.isQuasiIso_to_trivialGrading_iff {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA}
    (p : DGAlgHom hA (isDGAlgebra_zero (trivialGrading R S))) :
    DGAlgHom.IsQuasiIso p ↔
      (∀ n : ℤ, n ≠ 0 → hA.ExactAt n) ∧
        (∀ s : S, ∃ a ∈ 𝒜 0, dA a = 0 ∧ p a = s) ∧
        (∀ a ∈ 𝒜 0, dA a = 0 → p a = 0 → a ∈ LinearMap.range dA) := by
  rw [p.isQuasiIso_iff_homogeneous]
  simp only [LinearMap.range_zero, Submodule.mem_bot, LinearMap.zero_apply, sub_eq_zero,
    forall_true_left, hA.exactAt_iff]
  refine ⟨fun ⟨hsurj, hinj⟩ ↦ ⟨fun n hn z hz hdz ↦ hinj n z hz hdz
      (((mem_trivialGrading_iff R S).mp (GradedFunLike.map_mem p hz)).resolve_left hn),
    fun s ↦ hsurj 0 s (by simp), fun a ha hda hp0 ↦ hinj 0 a ha hda hp0⟩,
    fun ⟨hexact, hsurj0, hinj0⟩ ↦ ⟨fun n z hz ↦ ?_, fun n a ha hda hp0 ↦ ?_⟩⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact hsurj0 z
    · exact ⟨0, zero_mem _, map_zero dA, by
        rw [map_zero, ((mem_trivialGrading_iff R S).mp hz).resolve_left hn]⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · exact hinj0 a ha hda hp0
    · exact hexact n hn ha hda
end TrivialGradingQuasiIso

end TauCeti
