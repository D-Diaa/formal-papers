module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Orientation

import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Ray

/-!
# Orientation-Preserving Equivalences, Affine Torsors, and Positive Cones of Oriented Lines

This module develops the intrinsic transformation geometry of oriented modules, affine torsors over
oriented modules, and rank-one oriented vector spaces:

1. **Orientation-preserving and orientation-reversing linear equivalences**: predicates
   `PaperLib.LinearEquiv.PreservesOrientation` and `PaperLib.LinearEquiv.ReversesOrientation`,
   identity/inverse/trans calculus, mutual exclusivity over integral domains, non-degeneracy
   witnesses over `ℤ`, and the subgroup `PaperLib.LinearEquiv.orientationPreservingSubgroup`.
2. **Intrinsic determinant criterion, dichotomy, sign character, and central inversion parity**:
   characterizations `PaperLib.Orientation.map_eq_self_iff_det_pos`,
   `PaperLib.Orientation.map_eq_neg_self_iff_det_neg`,
   `PaperLib.LinearEquiv.preservesOrientation_iff_det_pos`, and
   `PaperLib.LinearEquiv.reversesOrientation_iff_det_neg` showing independence of the chosen
   orientation on free modules; exhaustive dichotomy between oriented free modules; the group
   homomorphism `PaperLib.LinearEquiv.orientationSignHom` with kernel
   `PaperLib.LinearEquiv.orientationPreservingSubgroup` (hence normal); and parity of
   `LinearEquiv.neg`.
3. **Affine orientation geometry**: `PaperLib.AffineEquiv.PreservesOrientation` and
   `PaperLib.AffineEquiv.ReversesOrientation` via linear parts, invariance under translations and
   basepoint charts, composition laws, `PaperLib.AffineEquiv.orientationPreservingSubgroup`, and
   parity of `AffineEquiv.pointReflection`.
4. **Positive pointed cone of an oriented line**: `PaperLib.Orientation.positivePointedCone` over a
   linearly ordered field for a singleton index type `[Unique ι]`, salience, negation
   compatibility, single-generator cone-hull description, total half-line decomposition, and
   characterization of orientation preservation and reversal via cone pushforwards.

## Main declarations

* `PaperLib.LinearEquiv.PreservesOrientation`, `PaperLib.LinearEquiv.ReversesOrientation`
* `PaperLib.LinearEquiv.orientationPreservingSubgroup`,
  `PaperLib.LinearEquiv.orientationSignHom`
* `PaperLib.Orientation.map_eq_self_iff_det_pos`, `PaperLib.Orientation.map_eq_neg_self_iff_det_neg`
* `PaperLib.LinearEquiv.preservesOrientation_iff_det_pos`,
  `PaperLib.LinearEquiv.reversesOrientation_iff_det_neg`
* `PaperLib.LinearEquiv.preservesOrientation_or_reversesOrientation`
* `PaperLib.LinearEquiv.preservesOrientation_neg_iff_even`,
  `PaperLib.LinearEquiv.reversesOrientation_neg_iff_odd`
* `PaperLib.AffineEquiv.PreservesOrientation`, `PaperLib.AffineEquiv.ReversesOrientation`
* `PaperLib.AffineEquiv.orientationPreservingSubgroup`
* `PaperLib.AffineEquiv.preservesOrientation_pointReflection_iff_even`,
  `PaperLib.AffineEquiv.reversesOrientation_pointReflection_iff_odd`
* `PaperLib.Orientation.positivePointedCone`, `PaperLib.Orientation.salient_positivePointedCone`
* `PaperLib.Orientation.positivePointedCone_eq_hull_of_orientation_eq`
* `PaperLib.Orientation.map_positivePointedCone_eq_self_iff`,
  `PaperLib.Orientation.map_positivePointedCone_eq_neg_iff`
-/

public section

open Module
open scoped Pointwise

/-! ### 1. Orientation-preserving and orientation-reversing linear equivalences -/

namespace PaperLib.LinearEquiv

section OrderedCommSemiring

variable {R M N P : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- A linear equivalence `e : M ≃ₗ[R] N` between `ι`-oriented `R`-modules is orientation-preserving
if pushing forward the positive orientation of `M` along `e` yields the positive orientation of
`N`. -/
@[expose] def PreservesOrientation (ι : Type*) [Module.Oriented R M ι] [Module.Oriented R N ι]
    (e : M ≃ₗ[R] N) : Prop :=
  _root_.Orientation.map ι e positiveOrientation = positiveOrientation

/-- Unfolded characterization of `PaperLib.LinearEquiv.PreservesOrientation` via
`Orientation.map`. -/
theorem preservesOrientation_def {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    (e : M ≃ₗ[R] N) :
    PreservesOrientation ι e ↔
      _root_.Orientation.map ι e positiveOrientation = positiveOrientation :=
  Iff.rfl

/-- Characterization of `PaperLib.LinearEquiv.PreservesOrientation` via `Orientation.map`. -/
@[grind =]
theorem preservesOrientation_iff {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    {e : M ≃ₗ[R] N} :
    PreservesOrientation ι e ↔
      _root_.Orientation.map ι e positiveOrientation = positiveOrientation :=
  Iff.rfl

/-- The identity linear equivalence on an oriented module preserves orientation. -/
@[simp]
theorem preservesOrientation_refl (ι : Type*) [Module.Oriented R M ι] :
    PreservesOrientation ι (_root_.LinearEquiv.refl R M) := by
  simp [PreservesOrientation]

/-- The inverse of a linear equivalence preserves orientation if and only if the equivalence itself
preserves orientation. -/
@[simp]
theorem preservesOrientation_symm_iff {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    {e : M ≃ₗ[R] N} :
    PreservesOrientation ι e.symm ↔ PreservesOrientation ι e := by
  rw [preservesOrientation_iff, preservesOrientation_iff, ← _root_.Orientation.map_symm,
    Equiv.symm_apply_eq, eq_comm]

/-- If `e` preserves orientation, then `e.symm` preserves orientation. -/
theorem PreservesOrientation.symm {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    {e : M ≃ₗ[R] N} (he : PreservesOrientation ι e) :
    PreservesOrientation ι e.symm :=
  preservesOrientation_symm_iff.mpr he

/-- The composite `e.trans f` of two orientation-preserving linear equivalences preserves
orientation. -/
theorem PreservesOrientation.trans {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    [Module.Oriented R P ι] {e : M ≃ₗ[R] N} {f : N ≃ₗ[R] P}
    (he : PreservesOrientation ι e) (hf : PreservesOrientation ι f) :
    PreservesOrientation ι (e.trans f) := by
  rw [preservesOrientation_iff, _root_.Orientation.map_trans, he, hf]

variable (R M) in
/-- The subgroup of `R`-linear automorphisms of an `ι`-oriented module `M` that preserve the chosen
orientation, under automorphism multiplication `(f * g) x = f (g x)`. -/
@[expose] def orientationPreservingSubgroup (ι : Type*) [Module.Oriented R M ι] :
    Subgroup (M ≃ₗ[R] M) where
  carrier := {f : M ≃ₗ[R] M | PreservesOrientation ι f}
  one_mem' := preservesOrientation_refl ι
  mul_mem' hf hg := hg.trans hf
  inv_mem' hf := hf.symm

/-- An automorphism belongs to `PaperLib.LinearEquiv.orientationPreservingSubgroup` iff it
preserves orientation. -/
@[simp, grind =]
theorem mem_orientationPreservingSubgroup_iff {ι : Type*} [Module.Oriented R M ι]
    {f : M ≃ₗ[R] M} :
    f ∈ orientationPreservingSubgroup R M ι ↔ PreservesOrientation ι f :=
  Iff.rfl

end OrderedCommSemiring

section OrderedCommRing

variable {R M N P : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A linear equivalence `e : M ≃ₗ[R] N` between `ι`-oriented `R`-modules over a strictly ordered
commutative ring is orientation-reversing if pushing forward the positive orientation of `M` along
`e` yields the opposite of the positive orientation of `N`. -/
@[expose] def ReversesOrientation (ι : Type*) [Module.Oriented R M ι] [Module.Oriented R N ι]
    (e : M ≃ₗ[R] N) : Prop :=
  _root_.Orientation.map ι e positiveOrientation = -positiveOrientation

/-- Unfolded characterization of `PaperLib.LinearEquiv.ReversesOrientation` via
`Orientation.map`. -/
theorem reversesOrientation_def {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    (e : M ≃ₗ[R] N) :
    ReversesOrientation ι e ↔
      _root_.Orientation.map ι e positiveOrientation = -positiveOrientation :=
  Iff.rfl

/-- Characterization of `PaperLib.LinearEquiv.ReversesOrientation` via `Orientation.map`. -/
@[grind =]
theorem reversesOrientation_iff {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    {e : M ≃ₗ[R] N} :
    ReversesOrientation ι e ↔
      _root_.Orientation.map ι e positiveOrientation = -positiveOrientation :=
  Iff.rfl

/-- The inverse of a linear equivalence reverses orientation if and only if the equivalence itself
reverses orientation. -/
@[simp]
theorem reversesOrientation_symm_iff {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    {e : M ≃ₗ[R] N} :
    ReversesOrientation ι e.symm ↔ ReversesOrientation ι e := by
  rw [reversesOrientation_iff, reversesOrientation_iff, ← _root_.Orientation.map_symm,
    Equiv.symm_apply_eq, _root_.Orientation.map_neg]
  exact ⟨fun h ↦ by rw [h, Module.Ray.neg_neg], fun h ↦ by rw [h, Module.Ray.neg_neg]⟩

/-- If `e` reverses orientation, then `e.symm` reverses orientation. -/
theorem ReversesOrientation.symm {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    {e : M ≃ₗ[R] N} (he : ReversesOrientation ι e) :
    ReversesOrientation ι e.symm :=
  reversesOrientation_symm_iff.mpr he

/-- The composite of two orientation-reversing linear equivalences is orientation-preserving. -/
theorem ReversesOrientation.trans {ι : Type*} [Module.Oriented R M ι] [Module.Oriented R N ι]
    [Module.Oriented R P ι] {e : M ≃ₗ[R] N} {f : N ≃ₗ[R] P}
    (he : ReversesOrientation ι e) (hf : ReversesOrientation ι f) :
    PreservesOrientation ι (e.trans f) := by
  rw [preservesOrientation_iff, _root_.Orientation.map_trans, he, _root_.Orientation.map_neg, hf,
    Module.Ray.neg_neg]

/-- An orientation-preserving linear equivalence followed by an orientation-reversing linear
equivalence is orientation-reversing. -/
theorem PreservesOrientation.trans_reversesOrientation {ι : Type*} [Module.Oriented R M ι]
    [Module.Oriented R N ι] [Module.Oriented R P ι] {e : M ≃ₗ[R] N} {f : N ≃ₗ[R] P}
    (he : PreservesOrientation ι e) (hf : ReversesOrientation ι f) :
    ReversesOrientation ι (e.trans f) := by
  rw [reversesOrientation_iff, _root_.Orientation.map_trans, he, hf]

/-- An orientation-reversing linear equivalence followed by an orientation-preserving linear
equivalence is orientation-reversing. -/
theorem ReversesOrientation.trans_preservesOrientation {ι : Type*} [Module.Oriented R M ι]
    [Module.Oriented R N ι] [Module.Oriented R P ι] {e : M ≃ₗ[R] N} {f : N ≃ₗ[R] P}
    (he : ReversesOrientation ι e) (hf : PreservesOrientation ι f) :
    ReversesOrientation ι (e.trans f) := by
  rw [reversesOrientation_iff, _root_.Orientation.map_trans, he, _root_.Orientation.map_neg, hf]

/-- Over a strictly ordered integral domain, an orientation-preserving linear equivalence is not
orientation-reversing. -/
theorem PreservesOrientation.not_reversesOrientation [IsDomain R] {ι : Type*}
    [Module.Oriented R M ι] [Module.Oriented R N ι] {e : M ≃ₗ[R] N}
    (he : PreservesOrientation ι e) :
    ¬ ReversesOrientation ι e := by
  rw [reversesOrientation_iff, he]
  exact Module.Ray.ne_neg_self (positiveOrientation : _root_.Orientation R N ι)

/-- Over a strictly ordered integral domain, no linear equivalence is simultaneously
orientation-preserving and orientation-reversing. -/
theorem not_preservesOrientation_and_reversesOrientation [IsDomain R] {ι : Type*}
    [Module.Oriented R M ι] [Module.Oriented R N ι] (e : M ≃ₗ[R] N) :
    ¬ (PreservesOrientation ι e ∧ ReversesOrientation ι e) :=
  fun ⟨hp, hr⟩ ↦ hp.not_reversesOrientation hr

end OrderedCommRing

end PaperLib.LinearEquiv

/-! ### 2. Intrinsic determinant criterion, dichotomy, sign character, and parity -/

namespace PaperLib.Orientation

section LinearOrderedCommRing

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [Finite ι]

/-- On a module admitting a finite `ι`-indexed basis `b`, a linear automorphism `f : M ≃ₗ[R] M`
fixes an orientation `o` if and only if its determinant is strictly positive in `R`. -/
theorem map_eq_self_iff_det_pos (b : Module.Basis ι R M) (f : M ≃ₗ[R] M)
    (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι f o = o ↔ 0 < (_root_.LinearEquiv.det f : R) := by
  rw [b.map_orientation_eq_det_inv_smul, units_inv_smul, units_smul_eq_self_iff]

/-- On a module admitting a finite `ι`-indexed basis `b`, a linear automorphism `f : M ≃ₗ[R] M`
sends an orientation `o` to `-o` if and only if its determinant is strictly negative in `R`. -/
theorem map_eq_neg_self_iff_det_neg (b : Module.Basis ι R M) (f : M ≃ₗ[R] M)
    (o : _root_.Orientation R M ι) :
    _root_.Orientation.map ι f o = -o ↔ (_root_.LinearEquiv.det f : R) < 0 := by
  rw [b.map_orientation_eq_det_inv_smul, units_inv_smul, units_smul_eq_neg_iff]

end LinearOrderedCommRing

end PaperLib.Orientation

namespace PaperLib.LinearEquiv

section DeterminantCriterion

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [Finite ι] [Module.Oriented R M ι]

/-- On an oriented module admitting a finite `ι`-indexed basis `b`, a linear automorphism preserves
orientation if and only if its determinant is strictly positive, independently of the chosen
orientation on `M`. -/
theorem preservesOrientation_iff_det_pos (b : Module.Basis ι R M) (f : M ≃ₗ[R] M) :
    PreservesOrientation ι f ↔ 0 < (_root_.LinearEquiv.det f : R) :=
  PaperLib.Orientation.map_eq_self_iff_det_pos b f positiveOrientation

/-- On an oriented module admitting a finite `ι`-indexed basis `b`, a linear automorphism reverses
orientation if and only if its determinant is strictly negative, independently of the chosen
orientation on `M`. -/
theorem reversesOrientation_iff_det_neg (b : Module.Basis ι R M) (f : M ≃ₗ[R] M) :
    ReversesOrientation ι f ↔ (_root_.LinearEquiv.det f : R) < 0 :=
  PaperLib.Orientation.map_eq_neg_self_iff_det_neg b f positiveOrientation

end DeterminantCriterion

section NegDet

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

private lemma det_neg_eq_neg_one_pow (b : Module.Basis ι R M) :
    (_root_.LinearEquiv.det (_root_.LinearEquiv.neg R : M ≃ₗ[R] M) : R) =
      (-1 : R) ^ Fintype.card ι := by
  classical
  have hneg :
      ((_root_.LinearEquiv.neg R : M ≃ₗ[R] M) : M →ₗ[R] M) = (-1 : R) • LinearMap.id := by
    ext x
    simp
  rw [_root_.LinearEquiv.coe_det, hneg, ← LinearMap.det_toMatrix b, map_smul,
    LinearMap.toMatrix_id, Matrix.det_smul, Matrix.det_one, mul_one]

end NegDet

section DichotomyAndSign

variable {R M N ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Finite ι]

/-- Every linear equivalence into an `ι`-oriented module `N` admitting a finite `ι`-indexed basis
`bN` is either orientation-preserving or orientation-reversing. -/
theorem preservesOrientation_or_reversesOrientation [Module.Oriented R M ι] [Module.Oriented R N ι]
    (bN : Module.Basis ι R N) (e : M ≃ₗ[R] N) :
    PreservesOrientation ι e ∨ ReversesOrientation ι e := by
  cases nonempty_fintype ι
  classical
  rcases bN.orientation_eq_or_eq_neg (_root_.Orientation.map ι e positiveOrientation) with
      he | he <;>
    rcases bN.orientation_eq_or_eq_neg (positiveOrientation : _root_.Orientation R N ι) with
      hN | hN
  · exact Or.inl (he.trans hN.symm)
  · exact Or.inr (by rw [ReversesOrientation, he, hN, Module.Ray.neg_neg])
  · exact Or.inr (by rw [ReversesOrientation, he, hN])
  · exact Or.inl (he.trans hN.symm)

/-- When the target module `N` admits a finite `ι`-indexed basis `bN`, a linear equivalence fails to
be orientation-preserving if and only if it is orientation-reversing. -/
theorem not_preservesOrientation_iff_reversesOrientation [Module.Oriented R M ι]
    [Module.Oriented R N ι] (bN : Module.Basis ι R N) (e : M ≃ₗ[R] N) :
    ¬ PreservesOrientation ι e ↔ ReversesOrientation ι e :=
  ⟨fun h ↦ (preservesOrientation_or_reversesOrientation bN e).resolve_left h,
    fun hr hp ↦ hp.not_reversesOrientation hr⟩

/-- When the target module `N` admits a finite `ι`-indexed basis `bN`, a linear equivalence fails to
be orientation-reversing if and only if it is orientation-preserving. -/
theorem not_reversesOrientation_iff_preservesOrientation [Module.Oriented R M ι]
    [Module.Oriented R N ι] (bN : Module.Basis ι R N) (e : M ≃ₗ[R] N) :
    ¬ ReversesOrientation ι e ↔ PreservesOrientation ι e :=
  ⟨fun h ↦ (preservesOrientation_or_reversesOrientation bN e).resolve_right h,
    fun hp ↦ hp.not_reversesOrientation⟩

/-- The orientation sign homomorphism `GL_R(M) →* ℤˣ` on an `ι`-oriented free module with finite
`ι`-indexed basis `b`, sending orientation-preserving automorphisms to `1` and
orientation-reversing automorphisms to `-1`. -/
@[expose] noncomputable def orientationSignHom [Module.Oriented R M ι] (b : Module.Basis ι R M) :
    (M ≃ₗ[R] M) →* ℤˣ where
  toFun f := by
    classical
    exact if PreservesOrientation ι f then 1 else -1
  map_one' := by
    classical
    change (if PreservesOrientation ι (_root_.LinearEquiv.refl R M) then (1 : ℤˣ) else -1) = 1
    rw [ite_eq_left (preservesOrientation_refl ι)]
  map_mul' f g := by
    classical
    change (if PreservesOrientation ι (g.trans f) then (1 : ℤˣ) else -1) =
      (if PreservesOrientation ι f then 1 else -1) *
        if PreservesOrientation ι g then 1 else -1
    rcases preservesOrientation_or_reversesOrientation b f with hf | hf <;>
      rcases preservesOrientation_or_reversesOrientation b g with hg | hg
    · rw [ite_eq_left (hg.trans hf), ite_eq_left hf, ite_eq_left hg, mul_one]
    · have hng : ¬ PreservesOrientation ι g :=
        (not_preservesOrientation_iff_reversesOrientation b g).mpr hg
      have hngf : ¬ PreservesOrientation ι (g.trans f) :=
        (not_preservesOrientation_iff_reversesOrientation b (g.trans f)).mpr
          (hg.trans_preservesOrientation hf)
      rw [ite_eq_right hngf, ite_eq_left hf, ite_eq_right hng, one_mul]
    · have hnf : ¬ PreservesOrientation ι f :=
        (not_preservesOrientation_iff_reversesOrientation b f).mpr hf
      have hngf : ¬ PreservesOrientation ι (g.trans f) :=
        (not_preservesOrientation_iff_reversesOrientation b (g.trans f)).mpr
          (hg.trans_reversesOrientation hf)
      rw [ite_eq_right hngf, ite_eq_right hnf, ite_eq_left hg, mul_one]
    · have hnf : ¬ PreservesOrientation ι f :=
        (not_preservesOrientation_iff_reversesOrientation b f).mpr hf
      have hng : ¬ PreservesOrientation ι g :=
        (not_preservesOrientation_iff_reversesOrientation b g).mpr hg
      rw [ite_eq_left (hg.trans hf), ite_eq_right hnf, ite_eq_right hng, neg_mul_neg, one_mul]

/-- Evaluation of `orientationSignHom` as an explicit conditional expression in `ℤˣ`. -/
theorem orientationSignHom_apply [Module.Oriented R M ι] (b : Module.Basis ι R M)
    (f : M ≃ₗ[R] M) [Decidable (PreservesOrientation ι f)] :
    orientationSignHom b f = if PreservesOrientation ι f then 1 else -1 := by
  dsimp [orientationSignHom]
  split_ifs <;> rfl

/-- `orientationSignHom b f` equals `1` if and only if `f` preserves orientation. -/
@[simp, grind =]
theorem orientationSignHom_eq_one_iff [Module.Oriented R M ι] (b : Module.Basis ι R M)
    {f : M ≃ₗ[R] M} :
    orientationSignHom b f = 1 ↔ PreservesOrientation ι f := by
  classical
  rw [orientationSignHom_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `orientationSignHom b f` equals `-1` if and only if `f` reverses orientation. -/
@[simp, grind =]
theorem orientationSignHom_eq_neg_one_iff [Module.Oriented R M ι] (b : Module.Basis ι R M)
    {f : M ≃ₗ[R] M} :
    orientationSignHom b f = -1 ↔ ReversesOrientation ι f := by
  classical
  rw [orientationSignHom_apply, ← not_preservesOrientation_iff_reversesOrientation b f]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The kernel of `orientationSignHom b` is `orientationPreservingSubgroup R M ι`. -/
@[simp]
theorem ker_orientationSignHom [Module.Oriented R M ι] (b : Module.Basis ι R M) :
    MonoidHom.ker (orientationSignHom b) = orientationPreservingSubgroup R M ι := by
  ext f
  simp

/-- On an oriented module admitting a finite `ι`-indexed basis `b`, the orientation-preserving
automorphisms form a normal subgroup of `M ≃ₗ[R] M`. -/
theorem normal_orientationPreservingSubgroup [Module.Oriented R M ι] (b : Module.Basis ι R M) :
    (orientationPreservingSubgroup R M ι).Normal :=
  ker_orientationSignHom b ▸ MonoidHom.normal_ker (orientationSignHom b)

end DichotomyAndSign

section CentralInversionParity

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [Fintype ι] [Module.Oriented R M ι]

/-- Central inversion `x ↦ -x` on an `ι`-oriented module with finite `ι`-indexed basis `b` preserves
orientation if and only if `Fintype.card ι` is even. -/
theorem preservesOrientation_neg_iff_even (b : Module.Basis ι R M) :
    PreservesOrientation ι (_root_.LinearEquiv.neg R : M ≃ₗ[R] M) ↔ Even (Fintype.card ι) := by
  rw [preservesOrientation_iff_det_pos b, det_neg_eq_neg_one_pow b]
  refine ⟨fun hpos ↦ ?_, fun heven ↦ ?_⟩
  · by_contra hne
    rw [(Nat.not_even_iff_odd.mp hne).neg_one_pow] at hpos
    exact absurd hpos (not_lt.mpr (le_of_lt neg_one_lt_zero))
  · rw [heven.neg_one_pow]
    exact zero_lt_one

/-- Central inversion `x ↦ -x` on an `ι`-oriented module with finite `ι`-indexed basis `b` reverses
orientation if and only if `Fintype.card ι` is odd. -/
theorem reversesOrientation_neg_iff_odd (b : Module.Basis ι R M) :
    ReversesOrientation ι (_root_.LinearEquiv.neg R : M ≃ₗ[R] M) ↔ Odd (Fintype.card ι) := by
  rw [← not_preservesOrientation_iff_reversesOrientation b, preservesOrientation_neg_iff_even b,
    Nat.not_even_iff_odd]

end CentralInversionParity

section IntWitnesses

/-- Non-vacuity and non-degeneracy witness over `ℤ`: with `ℤ` oriented by its standard singleton
`Fin 1`-basis, there exists a `ℤ`-linear automorphism (`LinearEquiv.refl ℤ ℤ`) that preserves
orientation and does not reverse orientation. -/
theorem exists_preservesOrientation_and_not_reversesOrientation_int :
    ∃ e : ℤ ≃ₗ[ℤ] ℤ,
      @PreservesOrientation ℤ ℤ ℤ _ _ _ _ _ _ _ (Fin 1)
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩ e ∧
      ¬ @ReversesOrientation ℤ ℤ ℤ _ _ _ _ _ _ _ (Fin 1)
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩ e := by
  let inst : Module.Oriented ℤ ℤ (Fin 1) := ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩
  exact ⟨_root_.LinearEquiv.refl ℤ ℤ, preservesOrientation_refl (Fin 1),
    (preservesOrientation_refl (Fin 1)).not_reversesOrientation⟩

/-- Non-vacuity and non-degeneracy witness over `ℤ`: with `ℤ` oriented by its standard singleton
`Fin 1`-basis, there exists a `ℤ`-linear automorphism (`LinearEquiv.neg ℤ`) that reverses
orientation and does not preserve orientation. -/
theorem exists_reversesOrientation_and_not_preservesOrientation_int :
    ∃ e : ℤ ≃ₗ[ℤ] ℤ,
      @ReversesOrientation ℤ ℤ ℤ _ _ _ _ _ _ _ (Fin 1)
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩ e ∧
      ¬ @PreservesOrientation ℤ ℤ ℤ _ _ _ _ _ _ _ (Fin 1)
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩
        ⟨(Module.Basis.singleton (Fin 1) ℤ).orientation⟩ e := by
  let b : Module.Basis (Fin 1) ℤ ℤ := Module.Basis.singleton (Fin 1) ℤ
  let inst : Module.Oriented ℤ ℤ (Fin 1) := ⟨b.orientation⟩
  have hrev : ReversesOrientation (Fin 1) (_root_.LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ) := by
    rw [reversesOrientation_neg_iff_odd b, Fintype.card_fin]
    exact odd_one
  exact ⟨_root_.LinearEquiv.neg ℤ, hrev, fun hp ↦ hp.not_reversesOrientation hrev⟩

end IntWitnesses

end PaperLib.LinearEquiv

/-! ### 3. Intrinsic affine orientation geometry -/

namespace PaperLib.AffineEquiv

section OrderedCommRing

variable {R V₁ P₁ V₂ P₂ V₃ P₃ : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V₁] [Module R V₁] [AddTorsor V₁ P₁]
  [AddCommGroup V₂] [Module R V₂] [AddTorsor V₂ P₂]
  [AddCommGroup V₃] [Module R V₃] [AddTorsor V₃ P₃]

/-- An affine equivalence `φ : P₁ ≃ᵃ[R] P₂` between affine torsors over `ι`-oriented `R`-modules is
orientation-preserving if its linear part `φ.linear : V₁ ≃ₗ[R] V₂` is orientation-preserving. -/
@[expose] def PreservesOrientation (ι : Type*) [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    (φ : P₁ ≃ᵃ[R] P₂) : Prop :=
  PaperLib.LinearEquiv.PreservesOrientation ι φ.linear

/-- Unfolded characterization of `PaperLib.AffineEquiv.PreservesOrientation` via the linear
part. -/
theorem preservesOrientation_def {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    (φ : P₁ ≃ᵃ[R] P₂) :
    PreservesOrientation ι φ ↔ PaperLib.LinearEquiv.PreservesOrientation ι φ.linear :=
  Iff.rfl

/-- Characterization of `PaperLib.AffineEquiv.PreservesOrientation` via `φ.linear`. -/
@[grind =]
theorem preservesOrientation_iff {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    {φ : P₁ ≃ᵃ[R] P₂} :
    PreservesOrientation ι φ ↔ PaperLib.LinearEquiv.PreservesOrientation ι φ.linear :=
  Iff.rfl

/-- An affine equivalence `φ : P₁ ≃ᵃ[R] P₂` between affine torsors over `ι`-oriented `R`-modules is
orientation-reversing if its linear part `φ.linear : V₁ ≃ₗ[R] V₂` is orientation-reversing. -/
@[expose] def ReversesOrientation (ι : Type*) [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    (φ : P₁ ≃ᵃ[R] P₂) : Prop :=
  PaperLib.LinearEquiv.ReversesOrientation ι φ.linear

/-- Unfolded characterization of `PaperLib.AffineEquiv.ReversesOrientation` via the linear
part. -/
theorem reversesOrientation_def {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    (φ : P₁ ≃ᵃ[R] P₂) :
    ReversesOrientation ι φ ↔ PaperLib.LinearEquiv.ReversesOrientation ι φ.linear :=
  Iff.rfl

/-- Characterization of `PaperLib.AffineEquiv.ReversesOrientation` via `φ.linear`. -/
@[grind =]
theorem reversesOrientation_iff {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    {φ : P₁ ≃ᵃ[R] P₂} :
    ReversesOrientation ι φ ↔ PaperLib.LinearEquiv.ReversesOrientation ι φ.linear :=
  Iff.rfl

/-- The identity affine equivalence preserves orientation. -/
@[simp]
theorem preservesOrientation_refl (ι : Type*) [Module.Oriented R V₁ ι] :
    PreservesOrientation ι (_root_.AffineEquiv.refl R P₁) := by
  simp [PreservesOrientation]

/-- Every translation `x ↦ v +ᵥ x` on an affine torsor over an oriented module preserves
orientation. -/
@[simp]
theorem preservesOrientation_constVAdd (ι : Type*) [Module.Oriented R V₁ ι] (v : V₁) :
    PreservesOrientation ι (_root_.AffineEquiv.constVAdd R P₁ v) := by
  simp [PreservesOrientation]

/-- Every basepoint chart `v ↦ v +ᵥ p` from an oriented module to an affine torsor preserves
orientation. -/
@[simp]
theorem preservesOrientation_vaddConst (ι : Type*) [Module.Oriented R V₁ ι] (p : P₁) :
    PreservesOrientation ι (_root_.AffineEquiv.vaddConst R p) := by
  simp [PreservesOrientation]

/-- The inverse of an affine equivalence preserves orientation if and only if the equivalence itself
preserves orientation. -/
@[simp]
theorem preservesOrientation_symm_iff {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    {φ : P₁ ≃ᵃ[R] P₂} :
    PreservesOrientation ι φ.symm ↔ PreservesOrientation ι φ := by
  rw [preservesOrientation_iff, preservesOrientation_iff, _root_.AffineEquiv.linear_symm,
    PaperLib.LinearEquiv.preservesOrientation_symm_iff]

/-- If `φ` preserves orientation, then `φ.symm` preserves orientation. -/
theorem PreservesOrientation.symm {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    {φ : P₁ ≃ᵃ[R] P₂} (hφ : PreservesOrientation ι φ) :
    PreservesOrientation ι φ.symm :=
  preservesOrientation_symm_iff.mpr hφ

/-- The inverse of an affine equivalence reverses orientation if and only if the equivalence itself
reverses orientation. -/
@[simp]
theorem reversesOrientation_symm_iff {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    {φ : P₁ ≃ᵃ[R] P₂} :
    ReversesOrientation ι φ.symm ↔ ReversesOrientation ι φ := by
  rw [reversesOrientation_iff, reversesOrientation_iff, _root_.AffineEquiv.linear_symm,
    PaperLib.LinearEquiv.reversesOrientation_symm_iff]

/-- If `φ` reverses orientation, then `φ.symm` reverses orientation. -/
theorem ReversesOrientation.symm {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    {φ : P₁ ≃ᵃ[R] P₂} (hφ : ReversesOrientation ι φ) :
    ReversesOrientation ι φ.symm :=
  reversesOrientation_symm_iff.mpr hφ

/-- The composite of two orientation-preserving affine equivalences preserves orientation. -/
theorem PreservesOrientation.trans {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    [Module.Oriented R V₃ ι] {φ : P₁ ≃ᵃ[R] P₂} {ψ : P₂ ≃ᵃ[R] P₃}
    (hφ : PreservesOrientation ι φ) (hψ : PreservesOrientation ι ψ) :
    PreservesOrientation ι (φ.trans ψ) :=
  PaperLib.LinearEquiv.PreservesOrientation.trans hφ hψ

/-- The composite of two orientation-reversing affine equivalences preserves orientation. -/
theorem ReversesOrientation.trans {ι : Type*} [Module.Oriented R V₁ ι] [Module.Oriented R V₂ ι]
    [Module.Oriented R V₃ ι] {φ : P₁ ≃ᵃ[R] P₂} {ψ : P₂ ≃ᵃ[R] P₃}
    (hφ : ReversesOrientation ι φ) (hψ : ReversesOrientation ι ψ) :
    PreservesOrientation ι (φ.trans ψ) :=
  PaperLib.LinearEquiv.ReversesOrientation.trans hφ hψ

/-- An orientation-preserving affine equivalence followed by an orientation-reversing affine
equivalence reverses orientation. -/
theorem PreservesOrientation.trans_reversesOrientation {ι : Type*} [Module.Oriented R V₁ ι]
    [Module.Oriented R V₂ ι] [Module.Oriented R V₃ ι] {φ : P₁ ≃ᵃ[R] P₂} {ψ : P₂ ≃ᵃ[R] P₃}
    (hφ : PreservesOrientation ι φ) (hψ : ReversesOrientation ι ψ) :
    ReversesOrientation ι (φ.trans ψ) :=
  PaperLib.LinearEquiv.PreservesOrientation.trans_reversesOrientation hφ hψ

/-- An orientation-reversing affine equivalence followed by an orientation-preserving affine
equivalence reverses orientation. -/
theorem ReversesOrientation.trans_preservesOrientation {ι : Type*} [Module.Oriented R V₁ ι]
    [Module.Oriented R V₂ ι] [Module.Oriented R V₃ ι] {φ : P₁ ≃ᵃ[R] P₂} {ψ : P₂ ≃ᵃ[R] P₃}
    (hφ : ReversesOrientation ι φ) (hψ : PreservesOrientation ι ψ) :
    ReversesOrientation ι (φ.trans ψ) :=
  PaperLib.LinearEquiv.ReversesOrientation.trans_preservesOrientation hφ hψ

variable (R V₁ P₁) in
/-- The subgroup of orientation-preserving affine self-equivalences of `P₁` over an `ι`-oriented
translation module `V₁`. -/
@[expose] def orientationPreservingSubgroup (ι : Type*) [Module.Oriented R V₁ ι] :
    Subgroup (P₁ ≃ᵃ[R] P₁) :=
  (PaperLib.LinearEquiv.orientationPreservingSubgroup R V₁ ι).comap _root_.AffineEquiv.linearHom

/-- An affine self-equivalence belongs to `PaperLib.AffineEquiv.orientationPreservingSubgroup` iff
it preserves orientation. -/
@[simp, grind =]
theorem mem_orientationPreservingSubgroup_iff {ι : Type*} [Module.Oriented R V₁ ι]
    {φ : P₁ ≃ᵃ[R] P₁} :
    φ ∈ orientationPreservingSubgroup R V₁ P₁ ι ↔ PreservesOrientation ι φ :=
  Iff.rfl

end OrderedCommRing

section LinearPointReflection

variable {R V₁ P₁ : Type*} [CommRing R] [AddCommGroup V₁] [Module R V₁] [AddTorsor V₁ P₁]

private lemma linear_pointReflection (p : P₁) :
    (_root_.AffineEquiv.pointReflection R p).linear =
      (_root_.LinearEquiv.neg R : V₁ ≃ₗ[R] V₁) := by
  ext v
  simp [_root_.AffineEquiv.pointReflection, _root_.AffineEquiv.trans]

end LinearPointReflection

section PointReflection

variable {R V₁ P₁ ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V₁] [Module R V₁] [AddTorsor V₁ P₁]
  [Fintype ι] [Module.Oriented R V₁ ι]

/-- Point reflection `q ↦ (p -ᵥ q) +ᵥ p` at `p : P₁` preserves orientation if and only if
`Fintype.card ι` is even, whenever the translation module `V₁` admits an `ι`-indexed basis `b`. -/
theorem preservesOrientation_pointReflection_iff_even (b : Module.Basis ι R V₁) (p : P₁) :
    PreservesOrientation ι (_root_.AffineEquiv.pointReflection R p) ↔
      Even (Fintype.card ι) := by
  rw [preservesOrientation_iff, linear_pointReflection,
    PaperLib.LinearEquiv.preservesOrientation_neg_iff_even b]

/-- Point reflection `q ↦ (p -ᵥ q) +ᵥ p` at `p : P₁` reverses orientation if and only if
`Fintype.card ι` is odd, whenever the translation module `V₁` admits an `ι`-indexed basis `b`. -/
theorem reversesOrientation_pointReflection_iff_odd (b : Module.Basis ι R V₁) (p : P₁) :
    ReversesOrientation ι (_root_.AffineEquiv.pointReflection R p) ↔
      Odd (Fintype.card ι) := by
  rw [reversesOrientation_iff, linear_pointReflection,
    PaperLib.LinearEquiv.reversesOrientation_neg_iff_odd b]

end PointReflection

end PaperLib.AffineEquiv

/-! ### 4. Positive pointed cone of an oriented line -/

namespace PaperLib.Orientation

section BasisUnique

variable {R E ι : Type*} [Field R] [AddCommGroup E] [Module R E] [Unique ι]

private lemma basis_apply_unique_eq_det_smul (β β' : Module.Basis ι R E) :
    β' default = β.det β' • β default := by
  rw [Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply]
  simpa using (β.sum_repr (β' default)).symm

end BasisUnique

section OrientedLine

variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Unique ι]

/-- For an orientation `o` of an `R`-vector space `E` indexed by a singleton type `ι`, the positive
pointed cone `positivePointedCone o` consists of `0` together with all vectors `v` that form a
singleton `ι`-basis of `E` with orientation `o`. -/
@[expose] noncomputable def positivePointedCone (o : _root_.Orientation R E ι) :
    PointedCone R E where
  carrier := {v : E | v = 0 ∨ ∃ β : Module.Basis ι R E, β default = v ∧ β.orientation = o}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    rcases hx with rfl | ⟨β, rfl, hβ⟩
    · simpa using hy
    rcases hy with rfl | ⟨β', rfl, hβ'⟩
    · exact Or.inr ⟨β, by simp, hβ⟩
    have hc : 0 < β.det β' := (β.orientation_eq_iff_det_pos β').mp (hβ.trans hβ'.symm)
    have hk : 0 < 1 + β.det β' := add_pos zero_lt_one hc
    refine Or.inr ⟨β.isUnitSMul (w := fun _ ↦ 1 + β.det β') fun _ ↦ hk.ne'.isUnit, ?_, ?_⟩
    · rw [Module.Basis.isUnitSMul_apply, basis_apply_unique_eq_det_smul β β', add_smul, one_smul]
    · rw [Module.Basis.isUnitSMul, Module.Basis.orientation_unitsSMul, Fintype.prod_unique, ← hβ]
      exact Module.Ray.units_smul_of_pos _ (by simpa using hk) _
  smul_mem' c {x} hx := by
    rcases c.property.eq_or_lt with hc0 | hcpos
    · left
      change (c : R) • x = 0
      rw [← hc0, zero_smul]
    rcases hx with rfl | ⟨β, rfl, hβ⟩
    · exact Or.inl (smul_zero c)
    refine Or.inr ⟨β.isUnitSMul (w := fun _ ↦ (c : R)) fun _ ↦ hcpos.ne'.isUnit, ?_, ?_⟩
    · rw [Module.Basis.isUnitSMul_apply]
      rfl
    · rw [Module.Basis.isUnitSMul, Module.Basis.orientation_unitsSMul, Fintype.prod_unique, ← hβ]
      exact Module.Ray.units_smul_of_pos _ (by simpa using hcpos) _

/-- Membership in `positivePointedCone o` holds iff the vector is `0` or the unique vector of an
`ι`-basis with orientation `o`. -/
@[grind =]
theorem mem_positivePointedCone_iff {o : _root_.Orientation R E ι} {v : E} :
    v ∈ positivePointedCone o ↔
      v = 0 ∨ ∃ β : Module.Basis ι R E, β default = v ∧ β.orientation = o :=
  Iff.rfl

/-- Explicit carrier description of `PaperLib.Orientation.positivePointedCone` as a subset of
`E`. -/
theorem positivePointedCone_def (o : _root_.Orientation R E ι) :
    (positivePointedCone o : Set E) =
      {v : E | v = 0 ∨ ∃ β : Module.Basis ι R E, β default = v ∧ β.orientation = o} := by
  ext v
  exact mem_positivePointedCone_iff

/-- The positive pointed cone of an orientation indexed by a singleton type is salient: it contains
no nonzero vector together with its negation. -/
theorem salient_positivePointedCone (o : _root_.Orientation R E ι) :
    (positivePointedCone o : ConvexCone R E).Salient := by
  intro x hx hne hneg
  rw [PointedCone.mem_toConvexCone, mem_positivePointedCone_iff] at hx hneg
  rcases hx with rfl | ⟨β, hβx, hβo⟩
  · exact hne rfl
  rcases hneg with hneg0 | ⟨β', hβ'x, hβ'o⟩
  · exact hne (neg_eq_zero.mp hneg0)
  have hc : 0 < β.det β' := (β.orientation_eq_iff_det_pos β').mp (hβo.trans hβ'o.symm)
  have hrel : β.det β' • x = (-1 : R) • x := by
    rw [← hβx, ← basis_apply_unique_eq_det_smul β β', hβ'x, hβx, neg_one_smul]
  have hdet : β.det β' = -1 := smul_left_injective R hne hrel
  rw [hdet] at hc
  exact absurd hc (not_lt.mpr (le_of_lt neg_one_lt_zero))

/-- Negating an orientation reflects its positive pointed cone through the origin. -/
@[simp]
theorem positivePointedCone_neg (o : _root_.Orientation R E ι) :
    positivePointedCone (-o) = -positivePointedCone o := by
  ext v
  simp only [Submodule.mem_neg, mem_positivePointedCone_iff, neg_eq_zero]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨β, rfl, hβ⟩
    refine ⟨β.unitsSMul (Function.update 1 default (-1)), ?_, ?_⟩
    · simp [Module.Basis.unitsSMul_apply]
    · rw [β.orientation_neg_single, hβ, Module.Ray.neg_neg]
  · rintro ⟨β, hv, hβ⟩
    refine ⟨β.unitsSMul (Function.update 1 default (-1)), ?_, ?_⟩
    · simp [Module.Basis.unitsSMul_apply, hv]
    · rw [β.orientation_neg_single, hβ]

/-- Given a singleton `ι`-basis `β` of `E` with orientation `o`, the positive pointed cone
`positivePointedCone o` is the pointed cone hull generated by `β default`. -/
theorem positivePointedCone_eq_hull_of_orientation_eq {o : _root_.Orientation R E ι}
    (β : Module.Basis ι R E) (hβ : β.orientation = o) :
    positivePointedCone o = PointedCone.hull R {β default} := by
  ext v
  rw [PointedCone.mem_hull_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · rcases mem_positivePointedCone_iff.mp hv with rfl | ⟨β', rfl, hβ'⟩
    · exact ⟨0, le_rfl, zero_smul R (β default)⟩
    · have hc : 0 < β.det β' := (β.orientation_eq_iff_det_pos β').mp (hβ.trans hβ'.symm)
      exact ⟨β.det β', hc.le, (basis_apply_unique_eq_det_smul β β').symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact (positivePointedCone o).smul_mem hr
      (mem_positivePointedCone_iff.mpr (Or.inr ⟨β, rfl, hβ⟩))

private lemma exists_basis_orientation_eq (b : Module.Basis ι R E)
    (o : _root_.Orientation R E ι) :
    ∃ β : Module.Basis ι R E, β.orientation = o :=
  ⟨b.adjustToOrientation o, b.orientation_adjustToOrientation o⟩

/-- On a vector space admitting a singleton `ι`-basis `b`, every vector belongs either to
`positivePointedCone o` or to `-positivePointedCone o`. -/
theorem mem_positivePointedCone_or_neg (b : Module.Basis ι R E) (o : _root_.Orientation R E ι)
    (v : E) :
    v ∈ positivePointedCone o ∨ -v ∈ positivePointedCone o := by
  obtain ⟨β, hβ⟩ := exists_basis_orientation_eq b o
  rw [positivePointedCone_eq_hull_of_orientation_eq β hβ]
  have hv : (β.repr v default) • β default = v := by
    simpa using β.sum_repr v
  rcases le_total 0 (β.repr v default) with hr | hr
  · exact Or.inl (PointedCone.mem_hull_singleton.mpr ⟨β.repr v default, hr, hv⟩)
  · refine Or.inr (PointedCone.mem_hull_singleton.mpr ⟨-β.repr v default, neg_nonneg.mpr hr, ?_⟩)
    rw [neg_smul, hv]

/-- On a vector space admitting a singleton `ι`-basis `b`, the union of `positivePointedCone o`
and `-positivePointedCone o` covers the entire space `E`. -/
theorem positivePointedCone_union_neg (b : Module.Basis ι R E) (o : _root_.Orientation R E ι) :
    (positivePointedCone o : Set E) ∪ ((-positivePointedCone o : PointedCone R E) : Set E) =
      Set.univ := by
  ext v
  simp only [Set.mem_union, SetLike.mem_coe, Submodule.mem_neg, Set.mem_univ, iff_true]
  exact mem_positivePointedCone_or_neg b o v

/-- Pushing forward `positivePointedCone o` along a linear equivalence `f : E ≃ₗ[R] E` gives the
positive pointed cone of the pushed-forward orientation `Orientation.map ι f o`. -/
@[simp]
theorem map_positivePointedCone (o : _root_.Orientation R E ι) (f : E ≃ₗ[R] E) :
    (positivePointedCone o).map f.toLinearMap =
      positivePointedCone (_root_.Orientation.map ι f o) := by
  ext w
  simp only [PointedCone.mem_map, _root_.LinearEquiv.coe_coe, mem_positivePointedCone_iff]
  constructor
  · rintro ⟨v, rfl | ⟨β, rfl, hβ⟩, rfl⟩
    · exact Or.inl (map_zero f)
    · exact Or.inr ⟨β.map f, by simp, by rw [β.orientation_map, hβ]⟩
  · rintro (rfl | ⟨γ, rfl, hγ⟩)
    · exact ⟨0, Or.inl rfl, map_zero f⟩
    · refine ⟨(γ.map f.symm) default, Or.inr ⟨γ.map f.symm, rfl, ?_⟩, by simp⟩
      rw [γ.orientation_map, hγ, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]

private lemma positivePointedCone_inj (b : Module.Basis ι R E)
    {o₁ o₂ : _root_.Orientation R E ι} :
    positivePointedCone o₁ = positivePointedCone o₂ ↔ o₁ = o₂ := by
  refine ⟨fun hcone ↦ ?_, fun ho ↦ congrArg positivePointedCone ho⟩
  have hdisj (o : _root_.Orientation R E ι) :
      positivePointedCone o ≠ -positivePointedCone o := by
    obtain ⟨β, hβ⟩ := exists_basis_orientation_eq b o
    intro heq
    have hmem : β default ∈ positivePointedCone o :=
      mem_positivePointedCone_iff.mpr (Or.inr ⟨β, rfl, hβ⟩)
    have hneg : -β default ∈ positivePointedCone o := by
      have h1 : β default ∈ -positivePointedCone o := heq ▸ hmem
      simpa [Submodule.mem_neg] using h1
    exact salient_positivePointedCone o (β default) hmem (β.ne_zero default) hneg
  rcases b.orientation_eq_or_eq_neg o₁ with ho₁ | ho₁ <;>
    rcases b.orientation_eq_or_eq_neg o₂ with ho₂ | ho₂
  · exact ho₁.trans ho₂.symm
  · exfalso
    apply hdisj b.orientation
    nth_rw 1 [← ho₁]
    rw [hcone, ho₂, positivePointedCone_neg]
  · exfalso
    apply hdisj b.orientation
    nth_rw 1 [← ho₂]
    rw [← hcone, ho₁, positivePointedCone_neg]
  · exact ho₁.trans ho₂.symm

/-- On a vector space admitting a singleton `ι`-basis `b`, a linear automorphism `f : E ≃ₗ[R] E`
maps `positivePointedCone o` onto itself if and only if `f` fixes `o`. -/
theorem map_positivePointedCone_eq_self_iff (b : Module.Basis ι R E)
    (o : _root_.Orientation R E ι) (f : E ≃ₗ[R] E) :
    (positivePointedCone o).map f.toLinearMap = positivePointedCone o ↔
      _root_.Orientation.map ι f o = o := by
  rw [map_positivePointedCone, positivePointedCone_inj b]

/-- On a vector space admitting a singleton `ι`-basis `b`, a linear automorphism `f : E ≃ₗ[R] E`
maps `positivePointedCone o` onto `-positivePointedCone o` if and only if `f` sends `o` to `-o`. -/
theorem map_positivePointedCone_eq_neg_iff (b : Module.Basis ι R E)
    (o : _root_.Orientation R E ι) (f : E ≃ₗ[R] E) :
    (positivePointedCone o).map f.toLinearMap = -positivePointedCone o ↔
      _root_.Orientation.map ι f o = -o := by
  rw [← positivePointedCone_neg, map_positivePointedCone, positivePointedCone_inj b]

end OrientedLine

end PaperLib.Orientation
