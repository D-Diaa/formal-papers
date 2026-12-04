module

public import PaperLib.RingTheory.ReesAlgebra.AssociatedGraded
public import PaperLib.RingTheory.ReesAlgebra.LinearType
public import TauCeti.AlgebraicGeometry.Blowup.Exceptional
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import PaperLib.RingTheory.ReesAlgebra.RegularSequence
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Projective Normal Cones, Exceptional Divisors, and Linear-Type Centers

Equips `I.AssociatedGraded` with its canonical `(R ⧸ I)`-grading, builds the surjective graded
projection `reesAlgebra.toAssociatedGradedGradedHom I` with kernel `I.map (algebraMap R _)`, and
defines the projective normal cone `I.projectiveNormalCone = Proj (AssociatedGraded.grade I)`.
Identifies `I.projectiveNormalConeι` with the exceptional Cartier divisor subscheme over both
`Proj (reesAlgebra.grade I)` and `Spec (R ⧸ I)` via a cartesian square, proves the
symmetric-algebra presentations for ideals of linear type, and constructs explicit witnesses over
`ℚ[X]` and `ℚ[X₀, X₁]`.

## Main declarations

* `Ideal.AssociatedGraded.grade`, `Ideal.AssociatedGraded.gradedAlgebra`,
  `reesAlgebra.toAssociatedGradedGradedHom`, `reesAlgebra.ker_toAssociatedGradedGradedHom`:
  `(R ⧸ I)`-grading on `I.AssociatedGraded` and graded projection from `reesAlgebra I`.
* `Ideal.projectiveNormalCone`, `Ideal.projectiveNormalConeToSpecQuotient`,
  `Ideal.projectiveNormalConeι`, `Ideal.ker_projectiveNormalConeι`,
  `Ideal.isPullback_projectiveNormalCone`, `Ideal.affineBlowupExceptionalToSpecQuotient`,
  `Ideal.projectiveNormalConeIsoExceptional`: projective normal cone, cartesian identification,
  and isomorphism with the exceptional divisor subscheme.
* `Ideal.IsLinearType.projReesIsoSymmetric`,
  `Ideal.IsLinearType.projectiveNormalConeIsoProjSymmetric`: symmetric-algebra presentations for
  ideals of linear type.
* `Ideal.NormalConeWitnesses`: witnesses over `ℚ[X]` and `ℚ[X₀, X₁]` for linear type,
  `Proj (gr_{(X)}(ℚ[X])) ≅ Spec ℚ`, `Proj (gr_{(X₀, X₁)}(ℚ[X₀, X₁])) ≅ ℙ¹_ℚ`, and `[𝒪(1)] ≠ 1`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace DirectSum Polynomial AlgebraicGeometry
open scoped TensorProduct

universe u

/-! ### 1. Associated graded `(R ⧸ I)`-grading and the projective normal cone -/

namespace Ideal.AssociatedGraded

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Multiplication agreement on `I.AssociatedGraded` (`DirectSum.commRing` vs `semiring`). -/
theorem mul_eq_semiring_mul (a b : I.AssociatedGraded) :
    (DirectSum.commRing I.GradedPiece).mul a b = (DirectSum.semiring I.GradedPiece).mul a b := by
  let s₁ := (DirectSum.commRing I.GradedPiece).toSemiring
  let s₂ := DirectSum.semiring I.GradedPiece
  induction a using DirectSum.induction_on with
  | zero => exact (s₁.zero_mul b).trans (s₂.zero_mul b).symm
  | add x y hx hy =>
    exact (s₁.right_distrib x y b).trans
      ((congrArg₂ (· + ·) hx hy).trans (s₂.right_distrib x y b).symm)
  | of m xm =>
    induction b using DirectSum.induction_on with
    | zero => exact (s₁.mul_zero _).trans (s₂.mul_zero _).symm
    | add x y hx hy =>
      exact (s₁.left_distrib _ x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (s₂.left_distrib _ x y).symm)
    | of n xn =>
      exact (@DirectSum.of_mul_of ℕ inferInstance I.GradedPiece inferInstance
        (fun i ↦ (inferInstance : AddCommGroup (I.GradedPiece i)).toAddCommMonoid)
        (Ideal.gradedGCommRing (I := I)).toGRing.toGSemiring.toGNonUnitalNonAssocSemiring
        m n xm xn).trans (@DirectSum.of_mul_of ℕ inferInstance I.GradedPiece inferInstance
          inferInstance (Ideal.gradedGSemiring (I := I)).toGNonUnitalNonAssocSemiring
          m n xm xn).symm

/-- `R`-algebra structure on `I.AssociatedGraded` over `DirectSum.commRing`. -/
noncomputable instance (priority := high) instAlgebraCommRing :
    @Algebra R I.AssociatedGraded _ (DirectSum.commRing I.GradedPiece).toCommSemiring.toSemiring :=
  let f := @algebraMap R I.AssociatedGraded _ _ (DirectSum.instAlgebra R I.GradedPiece)
  @RingHom.toAlgebra R I.AssociatedGraded _ (DirectSum.commRing I.GradedPiece).toCommSemiring
    ⟨⟨⟨f, map_one f⟩, fun r s ↦ (map_mul f r s).trans (mul_eq_semiring_mul I _ _).symm⟩,
      map_zero f, map_add f⟩

/-- `(R ⧸ I)`-algebra structure on `I.AssociatedGraded` over `DirectSum.commRing`. -/
noncomputable instance (priority := high) instAlgebraQuotientCommRing :
    @Algebra (R ⧸ I) I.AssociatedGraded (Ideal.Quotient.commRing I).toCommSemiring
      (DirectSum.commRing I.GradedPiece).toCommSemiring.toSemiring :=
  let f := @algebraMap (R ⧸ I) I.AssociatedGraded _ _ Ideal.AssociatedGraded.instAlgebraQuotient
  @RingHom.toAlgebra (R ⧸ I) I.AssociatedGraded (Ideal.Quotient.commRing I).toCommSemiring
    (DirectSum.commRing I.GradedPiece).toCommSemiring
    ⟨⟨⟨f, map_one f⟩, fun q₁ q₂ ↦ (map_mul f q₁ q₂).trans (mul_eq_semiring_mul I _ _).symm⟩,
      map_zero f, map_add f⟩

/-- `AddSubgroupClass` for `(R ⧸ I)`-submodules of `I.AssociatedGraded`. -/
@[expose] instance (priority := high) instAddSubgroupClassSubmoduleQuotient :
    @AddSubgroupClass (@Submodule (R ⧸ I) I.AssociatedGraded _
        (DirectSum.commRing I.GradedPiece).toCommSemiring.toAddCommMonoid
        (@Algebra.toModule _ _ _ _ (instAlgebraQuotientCommRing I)))
      I.AssociatedGraded (DirectSum.commRing I.GradedPiece).toAddCommGroup.toSubNegMonoid _ :=
  @Submodule.addSubgroupClass (R ⧸ I) I.AssociatedGraded _
    (DirectSum.commRing I.GradedPiece).toAddCommGroup
    (@Algebra.toModule _ _ _ _ (instAlgebraQuotientCommRing I))

/-- Scalar-tower compatibility `IsScalarTower R (R ⧸ I) I.AssociatedGraded`. -/
@[expose] instance (priority := high) instIsScalarTowerCommRing :
    @IsScalarTower R (R ⧸ I) I.AssociatedGraded _
      (@Algebra.toSMul _ _ _ _ (instAlgebraQuotientCommRing I))
      (@Algebra.toSMul _ _ _ _ (instAlgebraCommRing I)) :=
  @IsScalarTower.of_algebraMap_eq R (R ⧸ I) I.AssociatedGraded _ _ _ _
    (instAlgebraQuotientCommRing I) (instAlgebraCommRing I) fun r ↦
      (algebraMap_quotient_mk (I := I) r).symm

/-- The canonical `(R ⧸ I)`-submodule of homogeneous degree-`n` elements in `I.AssociatedGraded`,
given by the `n`-th direct-sum summand `I ^ n ⧸ I ^ (n + 1)`. -/
@[expose] noncomputable def grade (n : ℕ) :
    @Submodule (R ⧸ I) I.AssociatedGraded _
      (DirectSum.commRing I.GradedPiece).toCommSemiring.toAddCommMonoid
      (@Algebra.toModule _ _ _ _ (instAlgebraQuotientCommRing I)) where
  carrier := DirectSum.summand R I.GradedPiece n
  add_mem' {a b} ha hb := (DirectSum.summand R I.GradedPiece n).add_mem (x := a) (y := b) ha hb
  zero_mem' := (DirectSum.summand R I.GradedPiece n).zero_mem
  smul_mem' q x hx := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hsmul : @HSMul.hSMul (R ⧸ I) I.AssociatedGraded I.AssociatedGraded
        (@instHSMul _ _ (@Algebra.toSMul _ _ _ _ (instAlgebraQuotientCommRing I)))
        (Ideal.Quotient.mk I r) x =
        @HSMul.hSMul R I.AssociatedGraded I.AssociatedGraded
          (@instHSMul _ _ (@Algebra.toSMul _ _ _ (DirectSum.semiring I.GradedPiece)
            (DirectSum.instAlgebra R I.GradedPiece))) r x :=
      (mul_eq_semiring_mul I _ x).trans (@Algebra.smul_def R I.AssociatedGraded _
        (DirectSum.semiring I.GradedPiece) (DirectSum.instAlgebra R I.GradedPiece) r x).symm
    rw [hsmul]; exact (DirectSum.summand R I.GradedPiece n).smul_mem r hx

/-- The underlying set of `Ideal.AssociatedGraded.grade I n` is the `n`-th direct-sum summand. -/
theorem grade_def (n : ℕ) :
    (grade I n : Set I.AssociatedGraded) = DirectSum.summand R I.GradedPiece n := (rfl)

/-- Membership in `Ideal.AssociatedGraded.grade I n` coincides with the `n`-th summand. -/
@[grind =]
theorem mem_grade_iff {n : ℕ} {x : I.AssociatedGraded} :
    x ∈ grade I n ↔ ∃ m : I.GradedPiece n, DirectSum.of I.GradedPiece n m = x :=
  DirectSum.mem_summand

/-- Every homogeneous class `Ideal.AssociatedGraded.mk I n a` (`a ∈ I ^ n`) has degree `n`. -/
theorem mk_mem_grade (n : ℕ) (a : ↥(I ^ n)) : mk I n a ∈ grade I n := by
  rw [mk_apply, mem_grade_iff]; exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- Multiplicative grading law for `Ideal.AssociatedGraded.grade`. -/
@[expose] instance instGradedMonoidGrade :
    @SetLike.GradedMonoid ℕ I.AssociatedGraded _ _
      (DirectSum.commRing I.GradedPiece).toMonoid _ (grade I) where
  one_mem := (DirectSum.instGradedMonoidSummand (R := R) (M := I.GradedPiece)).one_mem
  mul_mem {_ _ x y} hx hy := by
    change (DirectSum.commRing I.GradedPiece).mul x y ∈ grade I _
    rw [mul_eq_semiring_mul I x y]
    exact (DirectSum.instGradedMonoidSummand (R := R) (M := I.GradedPiece)).mul_mem hx hy

/-- Direct-sum decomposition instance for `Ideal.AssociatedGraded.grade`. -/
noncomputable instance instDecompositionGrade :
    @DirectSum.Decomposition ℕ I.AssociatedGraded _ _
      (DirectSum.commRing I.GradedPiece).toCommSemiring.toAddCommMonoid _ _ (grade I) where
  decompose' := DFinsupp.mapRange.addMonoidHom fun n ↦
    { toFun := fun m ↦ ⟨DirectSum.of I.GradedPiece n m, (mem_grade_iff I).mpr ⟨m, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | of n m =>
      rw [show (DFinsupp.mapRange.addMonoidHom fun k ↦
          { toFun := fun m ↦ ⟨DirectSum.of I.GradedPiece k m, (mem_grade_iff I).mpr ⟨m, rfl⟩⟩
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) })
          (DirectSum.of I.GradedPiece n m) = DirectSum.of (fun i ↦ ↥(grade I i)) n
            ⟨DirectSum.of I.GradedPiece n m, (mem_grade_iff I).mpr ⟨m, rfl⟩⟩ from
          DFinsupp.mapRange_single (hf := fun _ ↦ Subtype.ext (map_zero _)),
        DirectSum.coeAddMonoidHom_of]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | of n s =>
      obtain ⟨m, hm⟩ := (mem_grade_iff I).mp s.2
      rw [show s = ⟨DirectSum.of I.GradedPiece n m, (mem_grade_iff I).mpr ⟨m, rfl⟩⟩ from
        Subtype.ext hm.symm, DirectSum.coeAddMonoidHom_of]
      exact DFinsupp.mapRange_single (hf := fun _ ↦ Subtype.ext (map_zero _))

/-- `I.AssociatedGraded` is an internally `ℕ`-graded `(R ⧸ I)`-algebra via `grade I`. -/
noncomputable instance gradedAlgebra :
    @GradedAlgebra ℕ (R ⧸ I) I.AssociatedGraded _ _ (Ideal.Quotient.commRing I).toCommSemiring
      (DirectSum.commRing I.GradedPiece).toCommSemiring.toSemiring
      (instAlgebraQuotientCommRing I) (grade I) :=
  { instGradedMonoidGrade I, instDecompositionGrade I with }

/-- The `n`-th homogeneous component of `x : I.AssociatedGraded` under `grade I` is the `n`-th
direct-sum coordinate `DirectSum.of I.GradedPiece n (x n)`. -/
@[simp]
theorem coe_decompose_grade (x : I.AssociatedGraded) (n : ℕ) :
    (DirectSum.decompose (grade I) x n : I.AssociatedGraded) = DirectSum.of I.GradedPiece n (x n) :=
  rfl

end Ideal.AssociatedGraded

namespace reesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- `reesAlgebra.toAssociatedGraded I` preserves homogeneous degrees. -/
theorem toAssociatedGraded_mem_grade {n : ℕ} {f : reesAlgebra I} (hf : f ∈ grade I n) :
    toAssociatedGraded I f ∈ Ideal.AssociatedGraded.grade I n := by
  obtain ⟨r, hr, hrf⟩ := mem_grade_iff.mp hf
  have hfeq : f = ⟨monomial n r, monomial_mem.mpr hr⟩ := Subtype.ext hrf.symm
  rw [hfeq, toAssociatedGraded_monomial]; exact Ideal.AssociatedGraded.mk_mem_grade I n ⟨r, hr⟩

/-- Surjective `ℕ`-graded projection `reesAlgebra I →+*ᵍ I.AssociatedGraded`. -/
noncomputable def toAssociatedGradedGradedHom :
    @GradedRingHom ℕ (reesAlgebra I) I.AssociatedGraded _ _ _
      (DirectSum.commRing I.GradedPiece).toCommSemiring.toSemiring _ _
      (grade I) (Ideal.AssociatedGraded.grade I) where
  toFun := toAssociatedGraded I
  map_one' := map_one _; map_zero' := map_zero _; map_add' := map_add _
  map_mul' f g := (map_mul (toAssociatedGraded I) f g).trans
    (Ideal.AssociatedGraded.mul_eq_semiring_mul I _ _).symm
  map_mem hf := toAssociatedGraded_mem_grade I hf

/-- Evaluating `reesAlgebra.toAssociatedGradedGradedHom I` agrees with `toAssociatedGraded I`. -/
@[simp, grind =]
theorem toAssociatedGradedGradedHom_apply (f : reesAlgebra I) :
    toAssociatedGradedGradedHom I f = toAssociatedGraded I f := (rfl)

/-- `reesAlgebra.toAssociatedGradedGradedHom I` is surjective. -/
theorem toAssociatedGradedGradedHom_surjective :
    Function.Surjective (toAssociatedGradedGradedHom I) := toAssociatedGraded_surjective I

/-- The kernel of `reesAlgebra.toAssociatedGradedGradedHom I` is `I.map (algebraMap R _)`. -/
@[simp]
theorem ker_toAssociatedGradedGradedHom :
    RingHom.ker (toAssociatedGradedGradedHom I).toRingHom =
      I.map (algebraMap R (reesAlgebra I)) := ker_toAssociatedGraded I

end reesAlgebra

namespace Ideal

open TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- The **projective normal cone** `Proj (gr_I R)` of the closed subscheme `V(I) ⊆ Spec R`. -/
@[expose] noncomputable def projectiveNormalCone (I : Ideal R) : Scheme.{u} :=
  Proj (AssociatedGraded.grade I)

/-- Definitional unfolding of `Ideal.projectiveNormalCone`. -/
theorem projectiveNormalCone_def (I : Ideal R) :
    I.projectiveNormalCone = Proj (AssociatedGraded.grade I) := (rfl)

/-- The canonical structure morphism `Proj (gr_I R) ⟶ Spec (R ⧸ I)`. -/
noncomputable def projectiveNormalConeToSpecQuotient (I : Ideal R) :
    I.projectiveNormalCone ⟶ Spec (.of (R ⧸ I)) := Proj.toSpecCoeff (AssociatedGraded.grade I)

/-- Definitional unfolding of `Ideal.projectiveNormalConeToSpecQuotient`. -/
theorem projectiveNormalConeToSpecQuotient_def (I : Ideal R) :
    I.projectiveNormalConeToSpecQuotient = Proj.toSpecCoeff (AssociatedGraded.grade I) := (rfl)

/-- Canonical closed immersion `Proj (gr_I R) ⟶ Proj (reesAlgebra.grade I)`. -/
noncomputable def projectiveNormalConeι (I : Ideal R) :
    I.projectiveNormalCone ⟶ Proj (reesAlgebra.grade I) :=
  Proj.map (reesAlgebra.toAssociatedGradedGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (reesAlgebra.toAssociatedGradedGradedHom_surjective I))

/-- Definitional unfolding of `Ideal.projectiveNormalConeι`. -/
theorem projectiveNormalConeι_def (I : Ideal R) :
    I.projectiveNormalConeι = Proj.map (reesAlgebra.toAssociatedGradedGradedHom I)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (reesAlgebra.toAssociatedGradedGradedHom_surjective I)) := (rfl)

/-- The canonical embedding `Ideal.projectiveNormalConeι I` is a closed immersion. -/
instance isClosedImmersion_projectiveNormalConeι (I : Ideal R) :
    IsClosedImmersion I.projectiveNormalConeι :=
  Proj.isClosedImmersion_map _ _ (reesAlgebra.toAssociatedGradedGradedHom_surjective I)

/-- **Cartesian identification of the projective normal cone**: `I.projectiveNormalCone` is the
fiber product of `Proj (reesAlgebra.grade I) ⟶ Spec R` along `Spec (R ⧸ I) ⟶ Spec R`. -/
theorem isPullback_projectiveNormalCone (I : Ideal R) :
    IsPullback I.projectiveNormalConeι I.projectiveNormalConeToSpecQuotient
      (Proj.toSpecCoeff (reesAlgebra.grade I))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  let sC := (DirectSum.commRing I.GradedPiece).toCommSemiring.toSemiring
  let mR := @Algebra.toModule _ _ _ sC (AssociatedGraded.instAlgebraCommRing I)
  let mQ := @Algebra.toModule _ _ _ sC (AssociatedGraded.instAlgebraQuotientCommRing I)
  have hcomm : ∀ r : R,
      reesAlgebra.toAssociatedGradedGradedHom I (algebraMap R (reesAlgebra I) r) =
        @algebraMap R I.AssociatedGraded _ sC (AssociatedGraded.instAlgebraCommRing I) r :=
    fun r ↦ @AlgHom.commutes R (reesAlgebra I) I.AssociatedGraded _ _
      (DirectSum.semiring I.GradedPiece) _ (DirectSum.instAlgebra R I.GradedPiece)
      (reesAlgebra.toAssociatedGraded I) r
  let φlin := @AlgHom.toLinearMap R (reesAlgebra I) I.AssociatedGraded _ _ sC _
    (AssociatedGraded.instAlgebraCommRing I)
    (@AlgHom.mk R (reesAlgebra I) I.AssociatedGraded _ _ sC _
      (AssociatedGraded.instAlgebraCommRing I)
      (reesAlgebra.toAssociatedGradedGradedHom I).toRingHom hcomm)
  have hbc : @IsBaseChange R (reesAlgebra I) I.AssociatedGraded (R ⧸ I) _ sC.toAddCommMonoid _
      (Ideal.Quotient.commRing I).toCommSemiring _ _ mR mQ
      (AssociatedGraded.instIsScalarTowerCommRing I) φlin := by
    let e : @LinearEquiv (R ⧸ I) (R ⧸ I) _ _ (RingHom.id (R ⧸ I)) (RingHom.id (R ⧸ I)) _ _
        ((R ⧸ I) ⊗[R] reesAlgebra I) I.AssociatedGraded _ sC.toAddCommMonoid _ mQ :=
      { (reesAlgebra.tensorQuotientEquivAssociatedGraded I).toAddEquiv with
        map_smul' q z := ((reesAlgebra.tensorQuotientEquivAssociatedGraded I).toLinearEquiv.map_smul
          q z).trans ((@Algebra.smul_def (R ⧸ I) I.AssociatedGraded _
            (DirectSum.semiring I.GradedPiece) Ideal.AssociatedGraded.instAlgebraQuotient q
            (reesAlgebra.tensorQuotientEquivAssociatedGraded I z)).trans
            (AssociatedGraded.mul_eq_semiring_mul I _ _).symm) }
    refine @IsBaseChange.of_equiv R (reesAlgebra I) I.AssociatedGraded (R ⧸ I) _ sC.toAddCommMonoid
      _ (Ideal.Quotient.commRing I).toCommSemiring _ _ mR mQ
      (AssociatedGraded.instIsScalarTowerCommRing I) φlin e fun f ↦ ?_
    change reesAlgebra.tensorQuotientEquivAssociatedGraded I (1 ⊗ₜ[R] f) =
      reesAlgebra.toAssociatedGraded I f
    rw [reesAlgebra.tensorQuotientEquivAssociatedGraded_tmul]
    exact (@Algebra.toModule _ _ _ (DirectSum.semiring I.GradedPiece)
      Ideal.AssociatedGraded.instAlgebraQuotient).one_smul _
  have hp := Proj.isPullback_map_of_isBaseChange (reesAlgebra.grade I) (S := R ⧸ I)
    (ℬ := AssociatedGraded.grade I) (reesAlgebra.toAssociatedGradedGradedHom I) hcomm hbc
  rwa [show Proj.map (reesAlgebra.toAssociatedGradedGradedHom I)
      (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (reesAlgebra.grade I)
        (reesAlgebra.toAssociatedGradedGradedHom I) hcomm hbc) = I.projectiveNormalConeι from
      Proj.map_congr rfl _ _] at hp

/-- `Ideal.projectiveNormalConeι` commutes with the projections over `Spec (R ⧸ I) ⟶ Spec R`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeι_toSpecCoeff (I : Ideal R) :
    I.projectiveNormalConeι ≫ Proj.toSpecCoeff (reesAlgebra.grade I) =
      I.projectiveNormalConeToSpecQuotient ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  (I.isPullback_projectiveNormalCone).w

private lemma isClosedImmersion_specQuotient (I : Ideal R) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The kernel ideal sheaf of `I.projectiveNormalConeι` is `affineBlowupExceptionalIdeal R I`. -/
@[simp]
theorem ker_projectiveNormalConeι (I : Ideal R) :
    I.projectiveNormalConeι.ker = affineBlowupExceptionalIdeal R I := by
  have := isClosedImmersion_specQuotient I
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) I.isPullback_projectiveNormalCone,
    Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker, toSpecCoeff_reesAlgebra,
    affineBlowupExceptionalIdeal_def]

/-- Induced projection `(affineBlowupExceptionalIdeal R I).subscheme ⟶ Spec (R ⧸ I)`. -/
noncomputable def affineBlowupExceptionalToSpecQuotient (I : Ideal R) :
    (affineBlowupExceptionalIdeal R I).subscheme ⟶ Spec (.of (R ⧸ I)) :=
  have := isClosedImmersion_specQuotient I
  IsClosedImmersion.lift (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    ((affineBlowupExceptionalIdeal R I).subschemeι ≫ Proj.toSpecCoeff (reesAlgebra.grade I)) (by
      rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
        Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.Hom.ker_Spec_map,
        CommRingCat.hom_ofHom, Ideal.mk_ker, toSpecCoeff_reesAlgebra,
        affineBlowupExceptionalIdeal_def])

/-- Characterization of `Ideal.affineBlowupExceptionalToSpecQuotient` as the closed-immersion
lift of the blowup projection from the exceptional subscheme. -/
theorem affineBlowupExceptionalToSpecQuotient_def (I : Ideal R)
    (hclosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
    (hker : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker ≤
      ((affineBlowupExceptionalIdeal R I).subschemeι ≫
        Proj.toSpecCoeff (reesAlgebra.grade I)).ker) :
    I.affineBlowupExceptionalToSpecQuotient =
      IsClosedImmersion.lift (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
        ((affineBlowupExceptionalIdeal R I).subschemeι ≫ Proj.toSpecCoeff (reesAlgebra.grade I))
        hker := by
  change IsClosedImmersion.lift _ _ _ = _; congr!

/-- `affineBlowupExceptionalToSpecQuotient` lies over the blowup projection to `Spec R`. -/
@[reassoc (attr := simp)]
theorem affineBlowupExceptionalToSpecQuotient_specMap (I : Ideal R) :
    I.affineBlowupExceptionalToSpecQuotient ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      (affineBlowupExceptionalIdeal R I).subschemeι ≫ Proj.toSpecCoeff (reesAlgebra.grade I) := by
  have := isClosedImmersion_specQuotient I; exact IsClosedImmersion.lift_fac _ _ _

private noncomputable def projectiveNormalConeToExceptional (I : Ideal R) :
    I.projectiveNormalCone ⟶ (affineBlowupExceptionalIdeal R I).subscheme :=
  IsClosedImmersion.lift (affineBlowupExceptionalIdeal R I).subschemeι I.projectiveNormalConeι
    (by rw [Scheme.IdealSheafData.ker_subschemeι, I.ker_projectiveNormalConeι])

private instance isIso_projectiveNormalConeToExceptional (I : Ideal R) :
    IsIso (projectiveNormalConeToExceptional I) :=
  IsClosedImmersion.isIso_lift (affineBlowupExceptionalIdeal R I).subschemeι I.projectiveNormalConeι
    ((Scheme.IdealSheafData.ker_subschemeι _).trans I.ker_projectiveNormalConeι.symm)

/-- Canonical scheme isomorphism between `I.projectiveNormalCone` and the exceptional subscheme
over both `Proj (reesAlgebra.grade I)` and `Spec (R ⧸ I)`. -/
noncomputable def projectiveNormalConeIsoExceptional (I : Ideal R) :
    I.projectiveNormalCone ≅ (affineBlowupExceptionalIdeal R I).subscheme :=
  asIso (projectiveNormalConeToExceptional I)

/-- Definitional unfolding of `Ideal.projectiveNormalConeIsoExceptional.hom`. -/
theorem projectiveNormalConeIsoExceptional_def (I : Ideal R) :
    I.projectiveNormalConeIsoExceptional.hom =
      IsClosedImmersion.lift (affineBlowupExceptionalIdeal R I).subschemeι I.projectiveNormalConeι
        (by rw [Scheme.IdealSheafData.ker_subschemeι, I.ker_projectiveNormalConeι]) := (rfl)

/-- `projectiveNormalConeIsoExceptional` commutes with the immersions into the blowup. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoExceptional_hom_subschemeι (I : Ideal R) :
    I.projectiveNormalConeIsoExceptional.hom ≫ (affineBlowupExceptionalIdeal R I).subschemeι =
      I.projectiveNormalConeι := IsClosedImmersion.lift_fac _ _ _

/-- Inverse compatibility of `projectiveNormalConeIsoExceptional` over the affine blowup. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoExceptional_inv_projectiveNormalConeι (I : Ideal R) :
    I.projectiveNormalConeIsoExceptional.inv ≫ I.projectiveNormalConeι =
      (affineBlowupExceptionalIdeal R I).subschemeι := by
  rw [← I.projectiveNormalConeIsoExceptional_hom_subschemeι, Iso.inv_hom_id_assoc]

/-- `Ideal.projectiveNormalConeIsoExceptional` commutes with the projections to `Spec (R ⧸ I)`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoExceptional_hom_toSpecQuotient (I : Ideal R) :
    I.projectiveNormalConeIsoExceptional.hom ≫ I.affineBlowupExceptionalToSpecQuotient =
      I.projectiveNormalConeToSpecQuotient := by
  have := isClosedImmersion_specQuotient I
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))), Category.assoc,
    I.affineBlowupExceptionalToSpecQuotient_specMap,
    I.projectiveNormalConeIsoExceptional_hom_subschemeι_assoc, I.projectiveNormalConeι_toSpecCoeff]

/-- The inverse of `Ideal.projectiveNormalConeIsoExceptional` commutes with `Spec (R ⧸ I)`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoExceptional_inv_toSpecQuotient (I : Ideal R) :
    I.projectiveNormalConeIsoExceptional.inv ≫ I.projectiveNormalConeToSpecQuotient =
      I.affineBlowupExceptionalToSpecQuotient := by
  rw [← I.projectiveNormalConeIsoExceptional_hom_toSpecQuotient, Iso.inv_hom_id_assoc]

end Ideal

/-! ### 2. Symmetric-algebra presentation for ideals of linear type -/

namespace reesAlgebra

variable {R : Type*} [CommRing R]

/-- Inverse `ℕ`-graded homomorphism `reesAlgebra I →+*ᵍ SymmetricAlgebra R I` for linear type. -/
noncomputable def toSymmetricAlgebraGraded (I : Ideal R) [I.IsLinearType] :
    grade I →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule R I where
  __ := (equivOfIsLinearType I).symm.toRingHom
  map_mem {n f} hf := by
    let z := (equivOfIsLinearType I).symm f
    have hz : fromSymmetricAlgebraGraded I
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z n) =
          fromSymmetricAlgebraGraded I z := by
      rw [GradedRingHom.map_directSumDecompose, fromSymmetricAlgebraGraded_apply,
        ← equivOfIsLinearType_def, AlgEquiv.apply_symm_apply,
        DirectSum.decompose_of_mem_same (grade I) hf]
    have heq : (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) z n :
        SymmetricAlgebra R I) = z :=
      (Ideal.isLinearType_iff.mp ‹I.IsLinearType›) <| by
        simpa only [fromSymmetricAlgebraGraded_apply] using hz
    change z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R I n
    rw [← heq]; exact SetLike.coe_mem _

/-- The underlying ring homomorphism of `reesAlgebra.toSymmetricAlgebraGraded I` is
`(equivOfIsLinearType I).symm.toRingHom`. -/
theorem toSymmetricAlgebraGraded_def (I : Ideal R) [I.IsLinearType] :
    (toSymmetricAlgebraGraded I).toRingHom = (equivOfIsLinearType I).symm.toRingHom := (rfl)

/-- Evaluating `reesAlgebra.toSymmetricAlgebraGraded I` agrees with
`(equivOfIsLinearType I).symm`. -/
@[simp, grind =]
theorem toSymmetricAlgebraGraded_apply (I : Ideal R) [I.IsLinearType] (f : reesAlgebra I) :
    toSymmetricAlgebraGraded I f = (equivOfIsLinearType I).symm f := (rfl)

end reesAlgebra

namespace Ideal.IsLinearType

variable {R : Type u} [CommRing R] {I : Ideal R}

/-- **Symmetric-algebra presentation of the blowup**: when `I : Ideal R` is of linear type, the
canonical graded isomorphism `SymmetricAlgebra R I ≃+*ᵍ reesAlgebra I` induces a canonical
`Spec R`-scheme isomorphism `Proj (reesAlgebra.grade I) ≅ Proj (Sym_R I)`. -/
noncomputable def projReesIsoSymmetric (hI : I.IsLinearType) :
    Proj (reesAlgebra.grade I) ≅ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I) :=
  have := hI
  Proj.mapIso (reesAlgebra.fromSymmetricAlgebraGraded I) (reesAlgebra.toSymmetricAlgebraGraded I)
    (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])
    (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])

/-- Definitional unfolding of `Ideal.IsLinearType.projReesIsoSymmetric`. -/
theorem projReesIsoSymmetric_def (hI : I.IsLinearType) :
    hI.projReesIsoSymmetric = (have := hI; Proj.mapIso (reesAlgebra.fromSymmetricAlgebraGraded I)
      (reesAlgebra.toSymmetricAlgebraGraded I)
      (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])
      (fun _ ↦ by simp [← reesAlgebra.equivOfIsLinearType_def])) := (rfl)

/-- `Ideal.IsLinearType.projReesIsoSymmetric` commutes with the projections to `Spec R`. -/
@[reassoc (attr := simp)]
theorem projReesIsoSymmetric_hom_projToSpec (hI : I.IsLinearType) :
    hI.projReesIsoSymmetric.hom ≫ TauCeti.SymmetricAlgebra.projToSpec R I =
      Proj.toSpecCoeff (reesAlgebra.grade I) := by
  have := hI
  rw [projReesIsoSymmetric_def, Proj.mapIso_hom, ← Proj.toSpecCoeff_homogeneousSubmodule]
  refine Proj.map_toSpecCoeff _ _ _ fun r ↦ ?_
  rw [reesAlgebra.fromSymmetricAlgebraGraded_def]
  exact SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R (reesAlgebra.grade I)
    (reesAlgebra.degreeOneToGrade I) r

/-- The inverse of `Ideal.IsLinearType.projReesIsoSymmetric` commutes with `Spec R`. -/
@[reassoc (attr := simp)]
theorem projReesIsoSymmetric_inv_toSpecCoeff (hI : I.IsLinearType) :
    hI.projReesIsoSymmetric.inv ≫ Proj.toSpecCoeff (reesAlgebra.grade I) =
      TauCeti.SymmetricAlgebra.projToSpec R I := by
  rw [← hI.projReesIsoSymmetric_hom_projToSpec, Iso.inv_hom_id_assoc]

/-- Transport of the projective normal cone pullback square along `projReesIsoSymmetric`. -/
theorem isPullback_projectiveNormalCone_projSymmetric (hI : I.IsLinearType) :
    IsPullback (I.projectiveNormalConeι ≫ hI.projReesIsoSymmetric.hom)
      I.projectiveNormalConeToSpecQuotient
      (Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R I))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  (I.isPullback_projectiveNormalCone).of_iso (Iso.refl _) hI.projReesIsoSymmetric
    (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by simp [Proj.toSpecCoeff_homogeneousSubmodule])
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- For an ideal `I : Ideal R` of linear type, `I.projectiveNormalCone` is canonically isomorphic
over `Spec (R ⧸ I)` to `Proj (Sym_{R ⧸ I} ((R ⧸ I) ⊗[R] I))`. -/
noncomputable def projectiveNormalConeIsoProjSymmetric (hI : I.IsLinearType) :
    I.projectiveNormalCone ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule (R ⧸ I) ((R ⧸ I) ⊗[R] I)) :=
  (hI.isPullback_projectiveNormalCone_projSymmetric).isoPullback ≪≫
    (Proj.symmetricAlgebraBaseChangeIso R (R ⧸ I) I).symm

/-- Definitional unfolding of `Ideal.IsLinearType.projectiveNormalConeIsoProjSymmetric`. -/
theorem projectiveNormalConeIsoProjSymmetric_def (hI : I.IsLinearType) :
    hI.projectiveNormalConeIsoProjSymmetric =
      ((hI.isPullback_projectiveNormalCone_projSymmetric).isoPullback ≪≫
        (Proj.symmetricAlgebraBaseChangeIso R (R ⧸ I) I).symm) := (rfl)

/-- `Ideal.IsLinearType.projectiveNormalConeIsoProjSymmetric` commutes with `Spec (R ⧸ I)`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoProjSymmetric_hom_projToSpec (hI : I.IsLinearType) :
    hI.projectiveNormalConeIsoProjSymmetric.hom ≫
        TauCeti.SymmetricAlgebra.projToSpec (R ⧸ I) ((R ⧸ I) ⊗[R] I) =
      I.projectiveNormalConeToSpecQuotient := by
  rw [projectiveNormalConeIsoProjSymmetric_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← Proj.toSpecCoeff_homogeneousSubmodule, Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff,
    IsPullback.isoPullback_hom_snd]

/-- Inverse compatibility of `projectiveNormalConeIsoProjSymmetric` over `Spec (R ⧸ I)`. -/
@[reassoc (attr := simp)]
theorem projectiveNormalConeIsoProjSymmetric_inv_toSpecQuotient (hI : I.IsLinearType) :
    hI.projectiveNormalConeIsoProjSymmetric.inv ≫ I.projectiveNormalConeToSpecQuotient =
      TauCeti.SymmetricAlgebra.projToSpec (R ⧸ I) ((R ⧸ I) ⊗[R] I) := by
  rw [← hI.projectiveNormalConeIsoProjSymmetric_hom_projToSpec, Iso.inv_hom_id_assoc]

end Ideal.IsLinearType

/-! ### 3. Normal-cone and linear-type witnesses over `ℚ[X]` and `ℚ[X₀, X₁]` -/

namespace Ideal.NormalConeWitnesses

open TauCeti.AlgebraicGeometry

/-- The principal ideal `(X)` in `ℚ[X]` is of linear type. -/
theorem isLinearType_span_X_rat : (Ideal.span {(Polynomial.X : ℚ[X])}).IsLinearType :=
  Ideal.isLinearType_span_singleton_of_mul_injective (mul_right_injective₀ Polynomial.X_ne_zero)

private noncomputable def quotSpanXRatEquiv :
    (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])}) ≃+* ℚ := by
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) = Ideal.span {(Polynomial.X : ℚ[X])} :=
    Ideal.ext fun p ↦ by
      rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      rfl
  exact (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩)

private lemma isIso_projectiveNormalConeToSpecQuotient_span_X_rat :
    IsIso (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalConeToSpecQuotient := by
  have : IsIso (Proj.toSpecCoeff (reesAlgebra.grade (Ideal.span {(Polynomial.X : ℚ[X])}))) := by
    rw [toSpecCoeff_reesAlgebra]
    exact isIso_toSpecZero_reesAlgebra_span_singleton fun _ _ h ↦
      mul_left_cancel₀ Polynomial.X_ne_zero h
  exact IsPullback.isIso_snd_of_isIso
    (Ideal.span {(Polynomial.X : ℚ[X])}).isPullback_projectiveNormalCone

/-- Canonical scheme isomorphism `Proj (gr_{(X)}(ℚ[X])) ≅ Spec ℚ`. -/
noncomputable def projectiveNormalConeSpanXRatIsoSpec :
    (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalCone ≅ Spec (.of ℚ) :=
  have := isIso_projectiveNormalConeToSpecQuotient_span_X_rat
  asIso (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalConeToSpecQuotient ≪≫
    Scheme.Spec.mapIso quotSpanXRatEquiv.symm.toCommRingCatIso.op

/-- Compatibility of `projectiveNormalConeSpanXRatIsoSpec` with the projections to
`Spec (.of ℚ[X])`. -/
theorem projectiveNormalConeSpanXRatIsoSpec_hom_specMap :
    projectiveNormalConeSpanXRatIsoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) =
      (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalConeι ≫
        Proj.toSpecCoeff (reesAlgebra.grade (Ideal.span {(Polynomial.X : ℚ[X])})) := by
  have := isIso_projectiveNormalConeToSpecQuotient_span_X_rat
  rw [projectiveNormalConeSpanXRatIsoSpec, Iso.trans_hom, asIso_hom, Category.assoc,
    Scheme.Spec.mapIso_hom, Ideal.projectiveNormalConeι_toSpecCoeff]
  congr 1
  change Spec.map (CommRingCat.ofHom quotSpanXRatEquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p ↦ quotSpanXRatEquiv.injective
    (RingEquiv.apply_symm_apply quotSpanXRatEquiv (Polynomial.eval 0 p))))

/-- The projective normal cone `Proj (gr_{(X)}(ℚ[X]))` is nonempty. -/
theorem nonempty_projectiveNormalConeSpanXRat :
    Nonempty (Ideal.span {(Polynomial.X : ℚ[X])}).projectiveNormalCone :=
  have hspec : Nonempty (Spec (.of ℚ)) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ))
  ⟨projectiveNormalConeSpanXRatIsoSpec.inv hspec.some⟩

/-- The maximal ideal `(X₀, X₁)` of the origin in `ℚ[X₀, X₁]`. -/
noncomputable def mvPolySpanPairRat : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Definitional unfolding of `Ideal.NormalConeWitnesses.mvPolySpanPairRat`. -/
theorem mvPolySpanPairRat_def :
    mvPolySpanPairRat = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} := (rfl)

/-- The ideal `(X₀, X₁)` in `ℚ[X₀, X₁]` equals `Ideal.span (Set.range MvPolynomial.X)`. -/
theorem span_pair_rat_eq_span_range_X :
    mvPolySpanPairRat =
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℚ)) := by
  rw [mvPolySpanPairRat_def]; congr 1; ext p
  exact ⟨by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩],
    by rintro ⟨i, rfl⟩; fin_cases i; exacts [Or.inl rfl, Or.inr rfl]⟩

private lemma mem_pow_mvPolySpanPairRat_iff (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ mvPolySpanPairRat ^ n ↔ ∀ e : Fin 2 →₀ ℕ, e.degree < n → p.coeff e = 0 := by
  have h : mvPolySpanPairRat = MvPolynomial.idealOfVars (Fin 2) ℚ := span_pair_rat_eq_span_range_X
  rw [h, MvPolynomial.mem_pow_idealOfVars_iff']

/-- The maximal ideal `(X₀, X₁)` in `ℚ[X₀, X₁]` is of linear type. -/
theorem isLinearType_span_pair_rat : mvPolySpanPairRat.IsLinearType := by
  rw [mvPolySpanPairRat_def]
  refine Ideal.isLinearType_span_pair_of_regular
    (mul_right_injective₀ (MvPolynomial.X_ne_zero (0 : Fin 2))) fun q₁ q₂ hq ↦ ?_
  let e := MvPolynomial.finSuccEquiv ℚ 1
  let φ : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
    (Polynomial.evalRingHom 0).comp e.toRingHom
  have hker (p : MvPolynomial (Fin 2) ℚ) :
      p ∈ Ideal.span {MvPolynomial.X (0 : Fin 2)} ↔ φ p = 0 := by
    rw [Ideal.mem_span_singleton]
    have hX0 : e (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hdvd : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ p ↔ Polynomial.X ∣ e p :=
      ⟨fun ⟨q, hq⟩ ↦ ⟨e q, by rw [hq, map_mul, hX0]⟩, fun ⟨q, hq⟩ ↦ ⟨e.symm q,
        e.injective (by rw [map_mul, hX0, AlgEquiv.apply_symm_apply]; exact hq)⟩⟩
    rw [hdvd, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; rfl
  have hφ1 : φ (MvPolynomial.X 1) = MvPolynomial.X 0 := by
    change Polynomial.eval 0 (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ 0))) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C]
  induction q₁ using Quotient.inductionOn' with | _ p₁ =>
  induction q₂ using Quotient.inductionOn' with | _ p₂ =>
  have h0 : MvPolynomial.X (0 : Fin 1) * φ (p₁ - p₂) = 0 := by
    rw [← hφ1, ← map_mul]; exact (hker _).mp (by rw [mul_sub, ← Ideal.Quotient.eq]; exact hq)
  exact Ideal.Quotient.eq.mpr ((hker _).mpr
    ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero (0 : Fin 1))))

private noncomputable def reesGradeRat (n : ℕ) : Submodule ℚ (reesAlgebra mvPolySpanPairRat) :=
  (reesAlgebra.grade mvPolySpanPairRat n).restrictScalars ℚ

private instance : SetLike.GradedMonoid reesGradeRat where
  one_mem := SetLike.GradedOne.one_mem (A := reesAlgebra.grade mvPolySpanPairRat)
  mul_mem _ _ _ _ hf hg := SetLike.mul_mem_graded (A := reesAlgebra.grade mvPolySpanPairRat) hf hg

private noncomputable def symLinearToRees : (Fin 2 → ℚ) →ₗ[ℚ] ↥(reesGradeRat 1) :=
  (Pi.basisFun ℚ (Fin 2)).constr ℚ fun i ↦ Subtype.mk (reesAlgebra.monomialDegreeOne
    (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩ :
      MvPolynomial.X i ∈ mvPolySpanPairRat)) (reesAlgebra.monomialDegreeOne_mem_grade _)

private noncomputable def symToReesGraded :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) →+*ᵍ
      reesAlgebra.grade mvPolySpanPairRat where
  __ := (SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees).toRingHom
  map_mem hx := Graded.map_mem (SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees) hx

private noncomputable def symToAssociatedGraded :
    @GradedRingHom ℕ (SymmetricAlgebra ℚ (Fin 2 → ℚ)) mvPolySpanPairRat.AssociatedGraded _ _ _
      (DirectSum.commRing mvPolySpanPairRat.GradedPiece).toCommSemiring.toSemiring _ _
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ))
      (Ideal.AssociatedGraded.grade mvPolySpanPairRat) :=
  (reesAlgebra.toAssociatedGradedGradedHom mvPolySpanPairRat).comp symToReesGraded

private lemma symToAssociatedGraded_decompose (x : SymmetricAlgebra ℚ (Fin 2 → ℚ)) (n : ℕ) :
    symToAssociatedGraded
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) x n) =
      (DirectSum.decompose (Ideal.AssociatedGraded.grade mvPolySpanPairRat)
        (symToAssociatedGraded x) n : mvPolySpanPairRat.AssociatedGraded) :=
  @GradedRingHom.map_directSumDecompose ℕ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Ideal.AssociatedGraded.gradedAlgebra mvPolySpanPairRat) symToAssociatedGraded x n

private lemma evalOne_symToReesGraded (z : SymmetricAlgebra ℚ (Fin 2 → ℚ)) :
    reesAlgebra.evalOne mvPolySpanPairRat (symToReesGraded z) =
      SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z := by
  let lhs : SymmetricAlgebra ℚ (Fin 2 → ℚ) →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    ((reesAlgebra.evalOne mvPolySpanPairRat).restrictScalars ℚ).comp
      (SymmetricAlgebra.lift ((reesGradeRat 1).subtype ∘ₗ symLinearToRees))
  have hlhs : lhs = (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2))).toAlgHom := by
    refine SymmetricAlgebra.algHom_ext ((Pi.basisFun ℚ (Fin 2)).ext fun i ↦ ?_)
    change reesAlgebra.evalOne mvPolySpanPairRat ((SymmetricAlgebra.lift
      ((reesGradeRat 1).subtype ∘ₗ symLinearToRees))
      (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.basisFun ℚ (Fin 2) i))) = _
    rw [← SymmetricAlgebra.gradedLift_apply, SymmetricAlgebra.gradedLift_ι]; simp [symLinearToRees]
  change reesAlgebra.evalOne mvPolySpanPairRat
    ((SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees) z) = _
  rw [SymmetricAlgebra.gradedLift_apply]; exact DFunLike.congr_fun hlhs z

private lemma symToAssociatedGraded_of_mem {n : ℕ} {z : SymmetricAlgebra ℚ (Fin 2 → ℚ)}
    (hz : z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) n) :
    ∃ hmem : SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z ∈ mvPolySpanPairRat ^ n,
      symToAssociatedGraded z = Ideal.AssociatedGraded.mk mvPolySpanPairRat n ⟨_, hmem⟩ := by
  obtain ⟨r, hr, hrf⟩ := reesAlgebra.mem_grade_iff.mp (symToReesGraded.map_mem hz)
  have hreq : r = SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z := by
    have hev : reesAlgebra.evalOne mvPolySpanPairRat (symToReesGraded z) =
        (Polynomial.monomial n r).eval 1 := by
      rw [reesAlgebra.evalOne_apply]; exact congrArg (Polynomial.eval 1) hrf.symm
    rw [evalOne_symToReesGraded, Polynomial.eval_monomial, one_pow, mul_one] at hev; exact hev.symm
  subst hreq; refine ⟨hr, ?_⟩
  have hfeq : symToReesGraded z =
      ⟨Polynomial.monomial n (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) z),
        reesAlgebra.monomial_mem.mpr hr⟩ := Subtype.ext hrf.symm
  change reesAlgebra.toAssociatedGraded mvPolySpanPairRat (symToReesGraded z) = _
  rw [hfeq, reesAlgebra.toAssociatedGraded_monomial]

private lemma symToAssociatedGraded_bijective : Function.Bijective symToAssociatedGraded := by
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · classical
    have hsub : symToAssociatedGraded (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    rw [← DirectSum.sum_support_decompose 𝒜 (x - y)]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    let z : SymmetricAlgebra ℚ (Fin 2 → ℚ) := DirectSum.decompose 𝒜 (x - y) n
    have hzn : symToAssociatedGraded z = 0 := by
      rw [symToAssociatedGraded_decompose, hsub, Ideal.AssociatedGraded.coe_decompose_grade,
        DirectSum.zero_apply, map_zero]
    obtain ⟨hmem, hmk⟩ := symToAssociatedGraded_of_mem (SetLike.coe_mem _)
    have hpow : e z ∈ mvPolySpanPairRat ^ (n + 1) :=
      (Ideal.AssociatedGraded.mk_eq_zero_iff ⟨e z, hmem⟩).mp (hmk.symm.trans hzn)
    have hp_hom : (e z).IsHomogeneous n :=
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℚ (Fin 2 → ℚ)
        (Pi.basisFun ℚ (Fin 2)) n z).mpr (SetLike.coe_mem _)
    refine e.injective ((MvPolynomial.ext _ _ fun d ↦ ?_).trans (map_zero e).symm)
    change (e z).coeff d = 0
    by_cases hne : (e z).coeff d = 0
    · exact hne
    · have hd : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hp_hom hne
      exact (mem_pow_mvPolySpanPairRat_iff (n + 1) (e z)).mp hpow d (by omega)
  · induction w using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ ha hb =>
      obtain ⟨xa, rfl⟩ := ha; obtain ⟨xb, rfl⟩ := hb; exact ⟨xa + xb, map_add _ _ _⟩
    | of n q =>
      induction q using Submodule.Quotient.induction_on with | _ x =>
      let p := MvPolynomial.homogeneousComponent n x.1
      have hz_mem : e.symm p ∈ 𝒜 n := by
        rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℚ (Fin 2 → ℚ)
          (Pi.basisFun ℚ (Fin 2)) n (e.symm p)]
        simpa only [e, AlgEquiv.apply_symm_apply] using
          MvPolynomial.homogeneousComponent_isHomogeneous n x.1
      obtain ⟨_, hmk⟩ := symToAssociatedGraded_of_mem hz_mem
      have hp_sub : p - x.1 ∈ mvPolySpanPairRat ^ (n + 1) := by
        rw [mem_pow_mvPolySpanPairRat_iff]; intro d hd
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hdn
        · exact sub_self _
        · rw [(mem_pow_mvPolySpanPairRat_iff n x.1).mp x.2 d (by omega), sub_zero]
      refine ⟨e.symm p, ?_⟩
      rw [hmk, ← Ideal.AssociatedGraded.mk_apply]
      refine (Ideal.AssociatedGraded.mk_eq_mk_iff _ x).mpr ?_
      have heeq : SymmetricAlgebra.equivMvPolynomial (Pi.basisFun ℚ (Fin 2)) (e.symm p) = p :=
        e.apply_symm_apply p
      simpa only [heeq] using hp_sub

private noncomputable def associatedGradedToSym :
    @GradedRingHom ℕ mvPolySpanPairRat.AssociatedGraded (SymmetricAlgebra ℚ (Fin 2 → ℚ)) _ _
      (DirectSum.commRing mvPolySpanPairRat.GradedPiece).toCommSemiring.toSemiring _ _ _
      (Ideal.AssociatedGraded.grade mvPolySpanPairRat)
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) :=
  let eqv := Equiv.ofBijective symToAssociatedGraded symToAssociatedGraded_bijective
  let hinj := symToAssociatedGraded_bijective.injective
  have hinv : ∀ w, symToAssociatedGraded (eqv.symm w) = w := eqv.apply_symm_apply
  { toFun := eqv.symm
    map_one' := hinj (by rw [hinv, map_one]), map_zero' := hinj (by rw [hinv, map_zero])
    map_add' a b := hinj (by rw [hinv, map_add, hinv, hinv])
    map_mul' a b := hinj (by
      change symToAssociatedGraded (eqv.symm ((DirectSum.commRing _).mul a b)) =
        symToAssociatedGraded (eqv.symm a * eqv.symm b)
      rw [hinv, map_mul, hinv, hinv]
      exact Ideal.AssociatedGraded.mul_eq_semiring_mul mvPolySpanPairRat a b)
    map_mem {n w} hw := by
      let z := eqv.symm w
      have hz : symToAssociatedGraded
          (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) z n) =
            symToAssociatedGraded z := by
        rw [symToAssociatedGraded_decompose, hinv w,
          DirectSum.decompose_of_mem_same (Ideal.AssociatedGraded.grade mvPolySpanPairRat) hw]
      change z ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) n
      rw [← hinj hz]; exact SetLike.coe_mem _ }

private lemma symToGr_rightInv :
    Function.RightInverse associatedGradedToSym symToAssociatedGraded :=
  (Equiv.ofBijective symToAssociatedGraded symToAssociatedGraded_bijective).apply_symm_apply

private lemma symToGr_leftInv :
    Function.LeftInverse associatedGradedToSym symToAssociatedGraded :=
  (Equiv.ofBijective symToAssociatedGraded symToAssociatedGraded_bijective).symm_apply_apply

/-- Canonical scheme isomorphism `Proj (gr_{(X₀, X₁)}(ℚ[X₀, X₁])) ≅ ℙ¹_ℚ`. -/
noncomputable def projectiveNormalConeSpanPairRatIsoProjectiveLine :
    mvPolySpanPairRat.projectiveNormalCone ≅ projectiveLine ℚ :=
  Proj.mapIso symToAssociatedGraded associatedGradedToSym symToGr_rightInv symToGr_leftInv

/-- Compatibility of `projectiveNormalConeSpanPairRatIsoProjectiveLine` with the
projections to `Spec (.of ℚ)`. -/
theorem projectiveNormalConeSpanPairRatIsoProjectiveLine_hom_toSpecCoeff :
    projectiveNormalConeSpanPairRatIsoProjectiveLine.hom ≫
        Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) =
      mvPolySpanPairRat.projectiveNormalConeToSpecQuotient ≫
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk mvPolySpanPairRat).comp (MvPolynomial.C (σ := Fin 2) (R := ℚ)))) := by
  change (Proj.mapIso symToAssociatedGraded associatedGradedToSym
      symToGr_rightInv symToGr_leftInv).hom ≫
      Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) =
    Proj.toSpecCoeff (Ideal.AssociatedGraded.grade mvPolySpanPairRat) ≫ _
  rw [Proj.mapIso_hom, Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc,
    Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  refine congrArg _ (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun q ↦ Subtype.ext ?_)))
  change reesAlgebra.toAssociatedGraded mvPolySpanPairRat
    ((SymmetricAlgebra.gradedLift ℚ reesGradeRat symLinearToRees) (algebraMap ℚ _ q)) =
      (@algebraMap (MvPolynomial (Fin 2) ℚ ⧸ mvPolySpanPairRat) mvPolySpanPairRat.AssociatedGraded
        _ _ (Ideal.AssociatedGraded.instAlgebraQuotientCommRing mvPolySpanPairRat))
        (Ideal.Quotient.mk mvPolySpanPairRat (MvPolynomial.C q))
  rw [SymmetricAlgebra.gradedLift_apply, AlgHom.commutes]
  have hrees : algebraMap ℚ (reesAlgebra mvPolySpanPairRat) q =
      algebraMap (MvPolynomial (Fin 2) ℚ) (reesAlgebra mvPolySpanPairRat) (MvPolynomial.C q) := rfl
  rw [hrees]
  exact (@AlgHom.commutes (MvPolynomial (Fin 2) ℚ) (reesAlgebra mvPolySpanPairRat)
    mvPolySpanPairRat.AssociatedGraded _ _ (DirectSum.semiring mvPolySpanPairRat.GradedPiece) _
    (DirectSum.instAlgebra _ mvPolySpanPairRat.GradedPiece)
    (reesAlgebra.toAssociatedGraded mvPolySpanPairRat) (MvPolynomial.C q)).trans
    (Ideal.AssociatedGraded.algebraMap_quotient_mk (I := mvPolySpanPairRat)
      (MvPolynomial.C q)).symm

/-- The projective normal cone `Proj (gr_{(X₀, X₁)}(ℚ[X₀, X₁]))` is nontrivial. -/
scoped instance instNontrivialProjectiveNormalConeSpanPairRat :
    Nontrivial mvPolySpanPairRat.projectiveNormalCone := by
  let e := projectiveNormalConeSpanPairRatIsoProjectiveLine
  have hq0 : Nonempty (Spec (.of ℚ[X])) := inferInstanceAs (Nonempty (PrimeSpectrum ℚ[X]))
  refine ⟨⟨e.inv (projectiveLine.polynomialChartι ℚ 0 hq0.some), e.inv (projectiveLine.infinity ℚ),
    fun h ↦ projectiveLine.infinity_notMem_range_polynomialChartι ℚ ⟨hq0.some, ?_⟩⟩⟩
  have hcancel (y : projectiveLine ℚ) : e.hom (e.inv y) = y := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  simpa only [hcancel] using congrArg e.hom h

private lemma iSup_basicOpen_reesAlgebra_span_pair_eq_top :
    (⨆ i : Fin 2, Proj.basicOpen (reesAlgebra.grade mvPolySpanPairRat)
      (reesAlgebra.monomialDegreeOne
        (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩ :
          MvPolynomial.X i ∈ mvPolySpanPairRat))) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _
    (reesAlgebra.irrelevant_eq_span_monomialDegreeOne span_pair_rat_eq_span_range_X.symm).le

/-- The twisting sheaf `𝒪(1)` on `Proj (reesAlgebra.grade (X₀, X₁))` is invertible. -/
theorem isInvertible_twistingOne_span_pair_rat :
    SheafOfModules.isInvertible (Proj (reesAlgebra.grade mvPolySpanPairRat))
      (Proj.twistingSheaf (reesAlgebra.grade mvPolySpanPairRat) 1) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun i : Fin 2 ↦ reesAlgebra.monomialDegreeOne
      (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩))
    (fun _ ↦ reesAlgebra.monomialDegreeOne_mem_grade _)
    iSup_basicOpen_reesAlgebra_span_pair_eq_top 1

/-- `[𝒪(1)]` is nontrivial in `Pic (Proj (reesAlgebra.grade (X₀, X₁)))`. -/
theorem lineBundleClass_twistingOne_span_pair_ne_one :
    LineBundleClass.mk
      ⟨Proj.twistingSheaf (reesAlgebra.grade mvPolySpanPairRat) 1,
        isInvertible_twistingOne_span_pair_rat⟩ ≠ 1 := by
  intro h1
  let γ : reesAlgebra.grade mvPolySpanPairRat →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ) :=
    associatedGradedToSym.comp (reesAlgebra.toAssociatedGradedGradedHom mvPolySpanPairRat)
  have hγ_irr : HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) ≤
      (HomogeneousIdeal.irrelevant (reesAlgebra.grade mvPolySpanPairRat)).map γ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective γ fun z ↦
      ⟨symToReesGraded z, symToGr_leftInv z⟩
  let ιP : projectiveLine ℚ ⟶ Proj (reesAlgebra.grade mvPolySpanPairRat) := Proj.map γ hγ_irr
  let L_P1 : InvertibleSheaf (projectiveLine ℚ) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
      inferInstance⟩
  have hiso : ((InvertibleSheaf.pullback ιP).obj
      ⟨Proj.twistingSheaf (reesAlgebra.grade mvPolySpanPairRat) 1,
        isInvertible_twistingOne_span_pair_rat⟩).obj ≅ L_P1.obj :=
    Proj.pullbackTwistingSheafIso γ hγ_irr
      (fun i : Fin 2 ↦ reesAlgebra.monomialDegreeOne
        (span_pair_rat_eq_span_range_X.symm ▸ Ideal.subset_span ⟨i, rfl⟩))
      (fun _ ↦ reesAlgebra.monomialDegreeOne_mem_grade _)
      iSup_basicOpen_reesAlgebra_span_pair_eq_top 1
  have hLP1_one : LineBundleClass.mk L_P1 = 1 := by
    rw [← LineBundleClass.pullback_one ιP, ← h1, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨hiso.symm⟩
  have hdeg0 : LineBundleClass.eulerDegree ℚ (LineBundleClass.mk L_P1) = 0 := by
    rw [hLP1_one, LineBundleClass.eulerDegree_one]
  have hdeg1 : LineBundleClass.eulerDegree ℚ (LineBundleClass.mk L_P1) = 1 := by
    rw [LineBundleClass.eulerDegree_mk]; exact projectiveLine.eulerDegree_twistingSheaf ℚ 1
  omega

end Ideal.NormalConeWitnesses
