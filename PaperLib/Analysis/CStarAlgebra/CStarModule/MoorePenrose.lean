/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import PaperLib.RingTheory.CoreInverse.StarPenrose

import PaperLib.Analysis.CStarAlgebra.CStarModule.StandardModule
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Orthogonal Complements, Closed-Range Moore–Penrose Inverses, and EP Operators

This module develops orthogonal complements, Lance's closed-range Moore–Penrose theorem, the
Douglas–Zhang range-inclusion criterion, double-commuting reverse-order laws, and EP operators with
their Cauchy duals in `CStarModule.AdjointableEnd A E` over a (possibly nonunital) complex
`C*`-algebra `A`. All results are proved sorry-free under standard Lean axioms.

## Main definitions

* `PaperLib.CStarModule.orthogonalComplement`: the $A$-orthogonal complement of a subset of a
  Hilbert $C^*$-module, bundled as a `ℂ`-submodule.
* `PaperLib.CStarModule.AdjointableEnd.IsClosedRange`: predicate asserting that an adjointable
  endomorphism has norm-closed range.
* `PaperLib.CStarModule.AdjointableEnd.moorePenrose`: the Moore–Penrose inverse `T†` in
  `AdjointableEnd A E`.
* `PaperLib.CStarModule.AdjointableEnd.IsEP` and
  `PaperLib.CStarModule.AdjointableEnd.cauchyDual`: EP operators (`IsClosedRange T` and
  `Set.range ⇑T = Set.range ⇑(star T)`) and the Cauchy dual `T• = (T†)*`.

## Main results

* `PaperLib.CStarModule.isClosed_orthogonalComplement`,
  `PaperLib.CStarModule.orthogonalComplement_range_eq_ker_star`,
  `PaperLib.CStarModule.range_star_subset_orthogonalComplement_ker`,
  `PaperLib.CStarModule.orthogonalComplement_ker_eq_range_of_isStarProjection`: norm-closedness
  and kernel–range orthogonality for $A$-orthogonal complements.
* `PaperLib.CStarModule.AdjointableEnd.isClosedRange_iff_isMoorePenroseInvertible`: Lance's
  closed-range Moore–Penrose theorem (`IsClosed (Set.range T)` iff `T` is Moore–Penrose
  invertible on a complete Hilbert $C^*$-module), proved via the Banach open mapping theorem,
  Cauchy–Schwarz, a continuous-functional-calculus spectral gap, and
  `cfc (fun t ↦ if t = 0 then 0 else t⁻¹)`.
* `PaperLib.CStarModule.AdjointableEnd.range_mul_moorePenrose`,
  `PaperLib.CStarModule.AdjointableEnd.range_moorePenrose_eq_range_star`,
  `PaperLib.CStarModule.AdjointableEnd.range_moorePenrose_eq_orthogonalComplement_ker`,
  `PaperLib.CStarModule.AdjointableEnd.ker_moorePenrose_eq_ker_star`,
  `PaperLib.CStarModule.AdjointableEnd.ker_moorePenrose_eq_orthogonalComplement_range`,
  `PaperLib.CStarModule.AdjointableEnd.isClosedRange_star`,
  `PaperLib.CStarModule.AdjointableEnd.moorePenrose_star`,
  `PaperLib.CStarModule.AdjointableEnd.isClosedRange_moorePenrose`,
  `PaperLib.CStarModule.AdjointableEnd.moorePenrose_moorePenrose`,
  `PaperLib.CStarModule.AdjointableEnd.moorePenrose_eq_of_isIdempotentElem`,
  `PaperLib.CStarModule.AdjointableEnd.moorePenrose_of_isStarProjection`,
  `PaperLib.CStarModule.AdjointableEnd.moorePenrose_conj_unitary`: closed-range Moore–Penrose
  calculus, including the idempotent and projection Moore–Penrose formulas and unitary
  equivariance.
* `PaperLib.CStarModule.AdjointableEnd.range_subset_iff_exists_inner_le`: the Douglas–Zhang range
  inclusion theorem for closed-range adjointable endomorphisms.
* `PaperLib.CStarModule.AdjointableEnd.IsClosedRange.commute_moorePenrose`,
  `PaperLib.CStarModule.AdjointableEnd.isClosedRange_mul_of_commute_star`,
  `PaperLib.CStarModule.AdjointableEnd.moorePenrose_mul_of_commute_star`: double-commuting
  preservation of closed range and the reverse-order Moore–Penrose law.
* `PaperLib.CStarModule.AdjointableEnd.isEP_of_isStarNormal`,
  `PaperLib.CStarModule.AdjointableEnd.IsEP.mul_moorePenrose_eq`,
  `PaperLib.CStarModule.AdjointableEnd.IsEP.commute_moorePenrose`,
  `PaperLib.CStarModule.AdjointableEnd.IsEP.commute_moorePenrose_of_commute`,
  `PaperLib.CStarModule.AdjointableEnd.IsEP.cauchyDual`,
  `PaperLib.CStarModule.AdjointableEnd.IsClosedRange.range_cauchyDual`,
  `PaperLib.CStarModule.AdjointableEnd.IsClosedRange.isClosedRange_cauchyDual`,
  `PaperLib.CStarModule.AdjointableEnd.IsClosedRange.cauchyDual_conj_unitary`,
  `PaperLib.CStarModule.AdjointableEnd.IsEP.commute_cauchyDual_of_commute_star`: EP operators,
  Cauchy duals, and commutativity with `star T` implying Cauchy-dual commutativity and an
  inner-product domination inequality on `Set.range T`.
* `PaperLib.CStarModule.AdjointableEnd.exists_nontrivial_isEP_cauchyDual_eq_self`,
  `PaperLib.CStarModule.AdjointableEnd.exists_isClosedRange_commute_not_commute_moorePenrose`:
  nontrivial EP witness on `ℓ²(ℕ, ℂ)` and nilpotent non-double-commuting sharpness witness on
  `ℓ²(Fin 2, ℂ)`.

## References

* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511526206.
* Q. Xu and L. Sheng, *Positive semi-definite matrices of adjointable operators on Hilbert
  C*-modules*, Linear Algebra Appl. 428 (2008), 992–1000, doi:10.1016/j.laa.2007.08.035.
* R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. 17 (1966), 413–415, doi:10.1090/S0002-9939-1966-0203464-1.
* L. Zhang (2007), Douglas-type range inclusion for adjointable operators on Hilbert C*-modules.
* S. L. Campbell and C. D. Meyer, *EP operators and generalized inverses*, Canad. Math. Bull. 18
  (1975), 327–333.
* K. Sharifi (2014), EP operators on Hilbert C*-modules; M. Mohammadzadeh Karizaki and
  D. S. Djordjević (2016), commutativity of EP operators on Hilbert C*-modules.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology

namespace PaperLib.CStarModule

open _root_.CStarModule

/-! ### 1. Orthogonal Complements in Hilbert `C*`-Modules -/

section OrthogonalComplementCore

variable (A : Type*) {E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- The $A$-orthogonal complement $S^\perp = \{x \in E : \forall y \in S,\, \langle y, x \rangle_A =
0\}$ of a subset $S \subseteq E$ in a Hilbert $C^*$-module `E`, bundled as a `ℂ`-submodule. -/
@[expose]
def orthogonalComplement (S : Set E) : Submodule ℂ E where
  carrier := {x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0}
  zero_mem' _ _ := inner_zero_right
  add_mem' hx₁ hx₂ y hy := by
    rw [_root_.CStarModule.inner_add_right, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' c x hx y hy := by rw [inner_smul_right_complex, hx y hy, smul_zero]

lemma orthogonalComplement_def (S : Set E) :
    (orthogonalComplement A S : Set E) = {x : E | ∀ y ∈ S, ⟪y, x⟫_A = 0} := rfl

@[grind =]
lemma mem_orthogonalComplement_iff {S : Set E} {x : E} :
    x ∈ orthogonalComplement A S ↔ ∀ y ∈ S, ⟪y, x⟫_A = 0 := Iff.rfl

variable {A}

/-- The $A$-orthogonal complement is closed under the left $A$-module scalar action. -/
theorem op_smul_mem_orthogonalComplement {S : Set E} {x : E} (a : A)
    (hx : x ∈ orthogonalComplement A S) : a • x ∈ orthogonalComplement A S := by
  intro y hy
  rw [inner_op_smul_right, hx y hy, mul_zero]

/-- Any element lying in both `S` and `orthogonalComplement A S` is zero. -/
theorem eq_zero_of_mem_inter_orthogonalComplement {S : Set E} {x : E}
    (hx : x ∈ S ∩ orthogonalComplement A S) : x = 0 :=
  inner_self.mp (hx.2 x hx.1)

end OrthogonalComplementCore

section OrthogonalComplementTopology

variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The $A$-orthogonal complement of any subset $S \subseteq E$ is norm-closed in `E`. -/
theorem isClosed_orthogonalComplement (S : Set E) :
    IsClosed (orthogonalComplement A S : Set E) := by
  have hset : (orthogonalComplement A S : Set E) =
      ⋂ y ∈ S, (fun x : E ↦ ⟪y, x⟫_A) ⁻¹' {0} := by
    ext x
    simp [mem_orthogonalComplement_iff]
  rw [hset]
  refine isClosed_biInter fun y _ ↦ isClosed_singleton.preimage ?_
  exact continuous_inner.comp (continuous_const.prodMk continuous_id)

end OrthogonalComplementTopology

section OrthogonalComplementOperators

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The orthogonal complement of the range of an adjointable endomorphism `T` equals the kernel of
`star T`. -/
theorem orthogonalComplement_range_eq_ker_star (T : AdjointableEnd A E) :
    orthogonalComplement A (Set.range ⇑T) =
      LinearMap.ker (star T).toContinuousLinearMap.toLinearMap := by
  ext x
  rw [mem_orthogonalComplement_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    AdjointableMap.toContinuousLinearMap_apply]
  refine ⟨fun h ↦ eq_zero_of_forall_inner_left A fun y ↦ ?_, ?_⟩
  · rw [AdjointableMap.star_apply, ← T.inner_map_left]
    exact h (T y) ⟨y, rfl⟩
  · rintro hx _ ⟨y, rfl⟩
    rw [T.inner_map_left, ← AdjointableMap.star_apply, hx, _root_.CStarModule.inner_zero_right]

/-- The range of `star T` is contained in the orthogonal complement of `ker T`. -/
theorem range_star_subset_orthogonalComplement_ker (T : AdjointableEnd A E) :
    Set.range ⇑(star T) ⊆
      (orthogonalComplement A
        (LinearMap.ker T.toContinuousLinearMap.toLinearMap : Set E) : Set E) := by
  rintro _ ⟨x, rfl⟩ y hy
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    AdjointableMap.toContinuousLinearMap_apply] at hy
  rw [AdjointableMap.star_apply, ← T.inner_map_left, hy, _root_.CStarModule.inner_zero_left]

/-- For a star projection `P` (`P * P = P` and `star P = P`), the orthogonal complement of `ker P`
equals `range P`. -/
theorem orthogonalComplement_ker_eq_range_of_isStarProjection {P : AdjointableEnd A E}
    (hP : IsStarProjection P) :
    orthogonalComplement A (LinearMap.ker P.toContinuousLinearMap.toLinearMap) =
      LinearMap.range P.toContinuousLinearMap.toLinearMap := by
  ext x
  rw [mem_orthogonalComplement_iff, LinearMap.mem_range]
  refine ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩
  · have hker : x - P x ∈ LinearMap.ker P.toContinuousLinearMap.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        AdjointableMap.toContinuousLinearMap_apply, map_sub, ← AdjointableMap.mul_apply,
        hP.isIdempotentElem.eq, sub_self]
    have h1 : ⟪x - P x, x⟫_A = 0 := hx (x - P x) hker
    have h2 : ⟪x - P x, P x⟫_A = 0 := by
      rw [P.inner_map_right, ← AdjointableMap.star_apply, hP.isSelfAdjoint.star_eq]
      have hPsub : P (x - P x) = 0 := by
        simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          AdjointableMap.toContinuousLinearMap_apply] using hker
      rw [hPsub, _root_.CStarModule.inner_zero_left]
    have hdiff : ⟪x - P x, x - P x⟫_A = 0 := by
      rw [_root_.CStarModule.inner_sub_right, h1, h2, sub_self]
    exact (sub_eq_zero.mp (inner_self.mp hdiff)).symm
  · rintro ⟨z, rfl⟩ y hy
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      AdjointableMap.toContinuousLinearMap_apply] at hy
    rw [ContinuousLinearMap.coe_coe, AdjointableMap.toContinuousLinearMap_apply,
      P.inner_map_right, ← AdjointableMap.star_apply, hP.isSelfAdjoint.star_eq, hy,
      _root_.CStarModule.inner_zero_left]

end OrthogonalComplementOperators

/-! ### 2. Closed Range and Lance's Moore–Penrose Theorem -/

namespace AdjointableEnd

section MoorePenroseDefs

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- An adjointable endomorphism `T` has closed range if `Set.range ⇑T` is closed in `E`. -/
@[expose]
def IsClosedRange (T : AdjointableEnd A E) : Prop :=
  IsClosed (Set.range ⇑T)

lemma isClosedRange_def (T : AdjointableEnd A E) :
    IsClosedRange T = IsClosed (Set.range ⇑T) := rfl

@[simp, grind =]
lemma isClosedRange_iff {T : AdjointableEnd A E} :
    IsClosedRange T ↔ IsClosed (Set.range ⇑T) := Iff.rfl

/-- The Moore–Penrose inverse `T†` of `T : AdjointableEnd A E` (returning `0` when `T` is not
Moore–Penrose invertible). -/
@[expose]
noncomputable def moorePenrose (T : AdjointableEnd A E) : AdjointableEnd A E :=
  StarRing.moorePenroseInverse T

lemma moorePenrose_def (T : AdjointableEnd A E) :
    moorePenrose T = StarRing.moorePenroseInverse T := rfl

/-- Uniqueness of the Moore–Penrose inverse in `AdjointableEnd A E`. -/
theorem eq_moorePenrose_of_isMoorePenroseInverse {T S : AdjointableEnd A E}
    (h : StarRing.IsMoorePenroseInverse T S) : S = moorePenrose T := by
  rw [moorePenrose_def]
  exact h.eq_moorePenroseInverse

private lemma isMoorePenroseInverse_star_iff {T S : AdjointableEnd A E} :
    StarRing.IsMoorePenroseInverse (star T) (star S) ↔ StarRing.IsMoorePenroseInverse T S := by
  simp only [StarRing.isMoorePenroseInverse_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [star_mul, star_star, mul_assoc] using congrArg star h1
    · simpa only [star_mul, star_star, mul_assoc] using congrArg star h2
    · simpa only [star_mul, star_star] using congrArg star h4
    · simpa only [star_mul, star_star] using congrArg star h3
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [star_mul, mul_assoc] using congrArg star h1
    · simpa only [star_mul, mul_assoc] using congrArg star h2
    · rw [← star_mul S T, star_star, h4]
    · rw [← star_mul T S, star_star, h3]

/-- Involution commutes with the Moore–Penrose inverse: `(T*)† = (T†)*`. -/
theorem moorePenrose_star (T : AdjointableEnd A E) :
    moorePenrose (star T) = star (moorePenrose T) := by
  by_cases hT : StarRing.IsMoorePenroseInvertible T
  · have hmp : StarRing.IsMoorePenroseInverse (star T) (star (moorePenrose T)) :=
      isMoorePenroseInverse_star_iff.mpr hT.isMoorePenroseInverse_moorePenroseInverse
    exact (eq_moorePenrose_of_isMoorePenroseInverse hmp).symm
  · have hTs : ¬ StarRing.IsMoorePenroseInvertible (star T) := by
      rintro ⟨S, hS⟩
      apply hT
      refine ⟨star S, isMoorePenroseInverse_star_iff.mp ?_⟩
      simpa only [star_star] using hS
    rw [moorePenrose_def, moorePenrose_def,
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hTs,
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hT, star_zero]

private lemma isMoorePenroseInverse_conj_unitary_iff {T S U : AdjointableEnd A E}
    (hU₂ : star U * U = 1) :
    StarRing.IsMoorePenroseInverse (U * T * star U) (U * S * star U) ↔
      StarRing.IsMoorePenroseInverse T S := by
  let f : AdjointableEnd A E → AdjointableEnd A E := fun X ↦ U * X * star U
  have hf_inj : Function.Injective f := by
    intro X Y hXY
    dsimp only [f] at hXY
    calc X = (star U * U) * X * (star U * U) := by rw [hU₂, one_mul, mul_one]
      _ = star U * (U * X * star U) * U := by simp only [mul_assoc]
      _ = star U * (U * Y * star U) * U := by rw [hXY]
      _ = (star U * U) * Y * (star U * U) := by simp only [mul_assoc]
      _ = Y := by rw [hU₂, one_mul, mul_one]
  have hTS : f T * f S = f (T * S) := by
    calc (U * T * star U) * (U * S * star U)
        = U * T * (star U * U) * S * star U := by simp only [mul_assoc]
      _ = U * (T * S) * star U := by rw [hU₂]; simp only [mul_one, mul_assoc]
  have hST : f S * f T = f (S * T) := by
    calc (U * S * star U) * (U * T * star U)
        = U * S * (star U * U) * T * star U := by simp only [mul_assoc]
      _ = U * (S * T) * star U := by rw [hU₂]; simp only [mul_one, mul_assoc]
  have hTST : f T * f S * f T = f (T * S * T) := by
    rw [hTS]
    calc U * (T * S) * star U * (U * T * star U)
        = U * (T * S) * (star U * U) * T * star U := by simp only [mul_assoc]
      _ = U * (T * S * T) * star U := by rw [hU₂]; simp only [mul_one, mul_assoc]
  have hSTS : f S * f T * f S = f (S * T * S) := by
    rw [hST]
    calc U * (S * T) * star U * (U * S * star U)
        = U * (S * T) * (star U * U) * S * star U := by simp only [mul_assoc]
      _ = U * (S * T * S) * star U := by rw [hU₂]; simp only [mul_one, mul_assoc]
  have hstar_f : ∀ X : AdjointableEnd A E, star (f X) = f (star X) := fun X ↦ by
    simp only [f, star_mul, star_star, mul_assoc]
  change StarRing.IsMoorePenroseInverse (f T) (f S) ↔ StarRing.IsMoorePenroseInverse T S
  rw [StarRing.isMoorePenroseInverse_iff, StarRing.isMoorePenroseInverse_iff,
    hTST, hSTS, hTS, hST, hstar_f (T * S), hstar_f (S * T)]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨hf_inj a, hf_inj b, hf_inj c, hf_inj d⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨congrArg f a, congrArg f b, congrArg f c, congrArg f d⟩⟩

/-- Unitary equivariance of the Moore–Penrose inverse: `(U T U*)† = U T† U*` for any unitary
`U : AdjointableEnd A E`. -/
theorem moorePenrose_conj_unitary (T : AdjointableEnd A E) {U : AdjointableEnd A E}
    (hU : U * star U = 1 ∧ star U * U = 1) :
    moorePenrose (U * T * star U) = U * moorePenrose T * star U := by
  by_cases hT : StarRing.IsMoorePenroseInvertible T
  · have hmp : StarRing.IsMoorePenroseInverse (U * T * star U) (U * moorePenrose T * star U) :=
      (isMoorePenroseInverse_conj_unitary_iff hU.2).mpr
        hT.isMoorePenroseInverse_moorePenroseInverse
    exact (eq_moorePenrose_of_isMoorePenroseInverse hmp).symm
  · have hTU : ¬ StarRing.IsMoorePenroseInvertible (U * T * star U) := by
      rintro ⟨S, hS⟩
      apply hT
      refine ⟨star U * S * U, ?_⟩
      have hconj := (isMoorePenroseInverse_conj_unitary_iff
        (T := U * T * star U) (S := S) (U := star U)
        (by simpa only [star_star] using hU.1)).mpr hS
      have hT_eq : star U * (U * T * star U) * star (star U) = T := by
        calc star U * (U * T * star U) * star (star U)
            = (star U * U) * T * (star U * U) := by rw [star_star]; simp only [mul_assoc]
          _ = T := by rw [hU.2, one_mul, mul_one]
      rwa [hT_eq, star_star] at hconj
    rw [moorePenrose_def, moorePenrose_def,
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hTU,
      StarRing.moorePenroseInverse_eq_zero_of_not_isMoorePenroseInvertible hT,
      mul_zero, zero_mul]

private lemma isClosedRange_of_isMoorePenroseInvertible {T : AdjointableEnd A E}
    (hMP : StarRing.IsMoorePenroseInvertible T) : IsClosedRange T := by
  obtain ⟨S, hS⟩ := hMP
  rw [StarRing.isMoorePenroseInverse_iff] at hS
  rw [isClosedRange_iff]
  have hset : Set.range ⇑T = {y : E | (T * S) y = y} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨S y, hy⟩⟩
    rintro ⟨x, rfl⟩
    change (T * S * T) x = T x
    rw [hS.1]
  rw [hset]
  exact isClosed_eq (T * S).toContinuousLinearMap.continuous continuous_id

end MoorePenroseDefs

section LanceMoorePenrose

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

private lemma exists_norm_le_mul_norm_star_mul_self {T : AdjointableEnd A E}
    (hT : IsClosedRange T) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : E, ‖T z‖ ≤ C * ‖(star T * T) z‖ := by
  let R : Submodule ℂ E := LinearMap.range T.toContinuousLinearMap.toLinearMap
  have hR_closed : IsClosed (R : Set E) := by
    have hR_eq : (R : Set E) = Set.range ⇑T := by
      ext y
      simp [R, LinearMap.mem_range]
    exact hR_eq ▸ isClosedRange_iff.mp hT
  have instCompleteR : CompleteSpace R := hR_closed.completeSpace_coe
  let T₀ : E →L[ℂ] R := T.toContinuousLinearMap.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hsurj : Function.Surjective T₀ := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨C, hC_pos, hC⟩ := T₀.exists_preimage_norm_le hsurj
  refine ⟨C, hC_pos, fun z ↦ ?_⟩
  obtain ⟨x, hx_eq, hx_norm⟩ := hC ⟨T z, ⟨z, rfl⟩⟩
  have hxTz : T x = T z := congrArg Subtype.val hx_eq
  have hx_le : ‖x‖ ≤ C * ‖T z‖ := by simpa using hx_norm
  by_cases hTz : T z = 0
  · rw [hTz, norm_zero]
    positivity
  · have hTz_pos : 0 < ‖T z‖ := norm_pos_iff.mpr hTz
    have hsq : ‖T z‖ ^ 2 ≤ (C * ‖T z‖) * ‖(star T * T) z‖ := by
      calc ‖T z‖ ^ 2 = ‖⟪T z, T z⟫_A‖ := _root_.CStarModule.norm_sq_eq A
        _ = ‖⟪T x, T z⟫_A‖ := by rw [hxTz]
        _ = ‖⟪x, (star T * T) z⟫_A‖ := by
            rw [T.inner_map_left, ← AdjointableMap.star_apply, ← AdjointableMap.mul_apply]
        _ ≤ ‖x‖ * ‖(star T * T) z‖ := _root_.CStarModule.norm_inner_le E
        _ ≤ (C * ‖T z‖) * ‖(star T * T) z‖ := by gcongr
    nlinarith

private lemma exists_spectral_gap_star_mul_self {T : AdjointableEnd A E}
    (hT : IsClosedRange T) :
    ∃ δ : ℝ, 0 < δ ∧ spectrum ℝ (star T * T) ⊆ {0} ∪ Set.Ici δ := by
  by_cases hT0 : T = 0
  · refine ⟨1, one_pos, fun x hx ↦ Or.inl ?_⟩
    by_contra hx0
    subst hT0
    rw [mul_zero, spectrum.mem_iff, sub_zero] at hx
    exact hx ((Ne.isUnit hx0).map (algebraMap ℝ (AdjointableEnd A E)))
  · obtain ⟨C, hC_pos, hC⟩ := exists_norm_le_mul_norm_star_mul_self hT
    let instOrder : PartialOrder (AdjointableEnd A E) :=
      CStarAlgebra.spectralOrder (AdjointableEnd A E)
    have instStarOrder : StarOrderedRing (AdjointableEnd A E) :=
      CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
    set a : AdjointableEnd A E := star T * T
    have ha_sa : IsSelfAdjoint a := IsSelfAdjoint.star_mul_self T
    have ha_nonneg : 0 ≤ a := star_mul_self_nonneg T
    refine ⟨2 / (9 * C ^ 2), by positivity, fun lam hlam ↦ ?_⟩
    by_cases hlam0 : lam = 0
    · exact Or.inl hlam0
    · right
      have hlam_pos : 0 < lam :=
        lt_of_le_of_ne (spectrum_nonneg_of_nonneg ha_nonneg hlam) (Ne.symm hlam0)
      let f : ℝ → ℝ := fun t ↦ max 0 (1 - |t - lam| / (lam / 2))
      have hf_cont : Continuous f := by fun_prop
      let B : AdjointableEnd A E := cfc f a
      have hB_sa : IsSelfAdjoint B := IsSelfAdjoint.cfc
      have hB_norm : 1 ≤ ‖B‖ := by
        have hflam : f lam = 1 := by simp [f]
        simpa [hflam] using norm_apply_le_norm_cfc f a hlam hf_cont.continuousOn ha_sa
      have hB_ne : B ≠ 0 := fun hB0 ↦ by
        rw [hB0, norm_zero] at hB_norm
        linarith
      obtain ⟨z, hz⟩ : ∃ z : E, B z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hB_ne (AdjointableMap.ext hall)
      have hBz_pos : 0 < ‖B z‖ := norm_pos_iff.mpr hz
      let g : ℝ → ℝ := fun t ↦ min t (3 * lam / 2)
      have hg_cont : Continuous g := by fun_prop
      have htgf : ∀ t : ℝ, t * f t = g t * f t := fun t ↦ by
        by_cases ht : t ≤ 3 * lam / 2
        · simp [g, min_eq_left ht]
        · have habs : lam / 2 < |t - lam| := by
            rw [abs_of_pos (by linarith)]
            linarith
          have hdiv : 1 < |t - lam| / (lam / 2) :=
            (one_lt_div (half_pos hlam_pos)).mpr habs
          have hf0 : f t = 0 := max_eq_left (by linarith)
          simp [hf0]
      have haB_eq : a * B = cfc g a * B := by
        calc a * B = cfc id a * cfc f a := by rw [cfc_id ℝ a ha_sa]
          _ = cfc (fun t ↦ t * f t) a :=
              (cfc_mul id f a continuousOn_id hf_cont.continuousOn).symm
          _ = cfc (fun t ↦ g t * f t) a := cfc_congr fun t _ ↦ htgf t
          _ = cfc g a * cfc f a := cfc_mul g f a hg_cont.continuousOn hf_cont.continuousOn
      have hga_norm : ‖cfc g a‖ ≤ 3 * lam / 2 := by
        refine norm_cfc_le (by positivity) fun t ht ↦ ?_
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nonneg ht
        have hgt0 : 0 ≤ g t := le_min ht0 (by linarith)
        have hgt_le : g t ≤ 3 * lam / 2 := min_le_right _ _
        rw [Real.norm_eq_abs, abs_of_nonneg hgt0]
        exact hgt_le
      have haBz_le : ‖a (B z)‖ ≤ (3 * lam / 2) * ‖B z‖ := by
        calc ‖a (B z)‖ = ‖(a * B) z‖ := rfl
          _ = ‖(cfc g a) (B z)‖ := by rw [haB_eq]; rfl
          _ ≤ ‖cfc g a‖ * ‖B z‖ := (cfc g a).le_opNorm (B z)
          _ ≤ (3 * lam / 2) * ‖B z‖ := by gcongr
      have hTBz_ub : ‖T (B z)‖ ≤ C * (3 * lam / 2) * ‖B z‖ := by
        calc ‖T (B z)‖ ≤ C * ‖a (B z)‖ := hC (B z)
          _ ≤ C * ((3 * lam / 2) * ‖B z‖) := by gcongr
          _ = C * (3 * lam / 2) * ‖B z‖ := by ring
      let D : AdjointableEnd A E := B * a * B - (lam / 2) • (B * B)
      have hD_eq : D = cfc (fun t ↦ f t ^ 2 * (t - lam / 2)) a := by
        have hsmul : (lam / 2) • (B * B) = cfc (fun t ↦ (lam / 2) * (f t * f t)) a := by
          rw [cfc_const_mul (lam / 2) (fun t ↦ f t * f t) a
            (hf_cont.mul hf_cont).continuousOn,
            cfc_mul f f a hf_cont.continuousOn hf_cont.continuousOn]
        have hBa : B * a = cfc (fun t ↦ f t * t) a := by
          calc B * a = cfc f a * cfc id a := by rw [cfc_id ℝ a ha_sa]
            _ = cfc (fun t ↦ f t * t) a :=
                (cfc_mul f id a hf_cont.continuousOn continuousOn_id).symm
        have hBaB : B * a * B = cfc (fun t ↦ f t * t * f t) a := by
          rw [hBa, ← cfc_mul (fun t ↦ f t * t) f a (hf_cont.mul continuous_id).continuousOn
            hf_cont.continuousOn]
        have hsub : D = cfc (fun t ↦ f t * t * f t - (lam / 2) * (f t * f t)) a := by
          dsimp [D]
          rw [hBaB, hsmul, ← cfc_sub (fun t ↦ f t * t * f t)
            (fun t ↦ (lam / 2) * (f t * f t)) a
            ((hf_cont.mul continuous_id).mul hf_cont).continuousOn
            (continuous_const.mul (hf_cont.mul hf_cont)).continuousOn]
        rw [hsub]
        refine cfc_congr fun t _ ↦ ?_
        ring
      have hD_nonneg : 0 ≤ D := by
        rw [hD_eq]
        refine cfc_nonneg fun t _ ↦ ?_
        by_cases ht : t ≤ lam / 2
        · have habs : lam / 2 ≤ |t - lam| := by
            rw [abs_of_neg (by linarith)]
            linarith
          have hdiv : 1 ≤ |t - lam| / (lam / 2) := (one_le_div (half_pos hlam_pos)).mpr habs
          have hf0 : f t = 0 := max_eq_left (by linarith)
          simp [hf0]
        · exact mul_nonneg (sq_nonneg _) (by linarith [lt_of_not_ge ht])
      let S : AdjointableEnd A E := CFC.sqrt D
      have hS_sq : star S * S = D := by
        rw [(CFC.sqrt_nonneg D).star_eq, CFC.sqrt_mul_sqrt_self D hD_nonneg]
      have hDz_nonneg : 0 ≤ ⟪z, D z⟫_A := by
        have hDz_eq : ⟪z, D z⟫_A = ⟪S z, S z⟫_A := by
          rw [← hS_sq, AdjointableMap.mul_apply, AdjointableMap.star_apply, ← S.inner_map_left]
        exact hDz_eq ▸ inner_self_nonneg
      have hlower_inner : (lam / 2) • ⟪B z, B z⟫_A ≤ ⟪T (B z), T (B z)⟫_A := by
        have hdiff_inner : ⟪T (B z), T (B z)⟫_A - (lam / 2) • ⟪B z, B z⟫_A = ⟪z, D z⟫_A := by
          have hBBz : ⟪z, (B * a * B) z⟫_A = ⟪T (B z), T (B z)⟫_A := by
            calc ⟪z, (B * a * B) z⟫_A
                = ⟪z, B (a (B z))⟫_A := rfl
              _ = ⟪(star B) z, a (B z)⟫_A := by
                  rw [B.inner_map_right, ← AdjointableMap.star_apply]
              _ = ⟪B z, (star T * T) (B z)⟫_A := by rw [hB_sa.star_eq]
              _ = ⟪T (B z), T (B z)⟫_A := by
                  rw [AdjointableMap.mul_apply, AdjointableMap.star_apply, ← T.inner_map_left]
          have hsmul_inner : ⟪z, ((lam / 2) • (B * B)) z⟫_A = (lam / 2) • ⟪B z, B z⟫_A := by
            have hsmul_ap : ((lam / 2) • (B * B)) z = (lam / 2) • ((B * B) z) := by
              rw [← Complex.coe_smul, AdjointableMap.smul_apply', Complex.coe_smul]
            rw [hsmul_ap, inner_smul_right_real, AdjointableMap.mul_apply, B.inner_map_right,
              ← AdjointableMap.star_apply, hB_sa.star_eq]
          have hD_ap : D z = (B * a * B) z - ((lam / 2) • (B * B)) z :=
            AdjointableMap.sub_apply' (B * a * B) ((lam / 2) • (B * B)) z
          rw [hD_ap, _root_.CStarModule.inner_sub_right, hBBz, hsmul_inner]
        exact sub_nonneg.mp (hdiff_inner.symm ▸ hDz_nonneg)
      have hTBz_lb : (lam / 2) * ‖B z‖ ^ 2 ≤ ‖T (B z)‖ ^ 2 := by
        calc (lam / 2) * ‖B z‖ ^ 2
            = (lam / 2) * ‖⟪B z, B z⟫_A‖ := by rw [_root_.CStarModule.norm_sq_eq A]
          _ = ‖(lam / 2) • ⟪B z, B z⟫_A‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ ‖⟪T (B z), T (B z)⟫_A‖ :=
              CStarAlgebra.norm_le_norm_of_le_of_nonneg hlower_inner
                (smul_nonneg (by positivity) inner_self_nonneg)
          _ = ‖T (B z)‖ ^ 2 := (_root_.CStarModule.norm_sq_eq A).symm
      have hsq_ineq : (lam / 2) * ‖B z‖ ^ 2 ≤ (C * (3 * lam / 2) * ‖B z‖) ^ 2 :=
        hTBz_lb.trans (pow_le_pow_left₀ (norm_nonneg _) hTBz_ub 2)
      have hBz_sq_pos : 0 < ‖B z‖ ^ 2 := pow_pos hBz_pos 2
      have h_coeff : lam / 2 ≤ C ^ 2 * (9 / 4) * lam ^ 2 := by
        have h1 : (lam / 2) * ‖B z‖ ^ 2 ≤ (C ^ 2 * (9 / 4) * lam ^ 2) * ‖B z‖ ^ 2 := by
          have heq : (C * (3 * lam / 2) * ‖B z‖) ^ 2 = (C ^ 2 * (9 / 4) * lam ^ 2) * ‖B z‖ ^ 2 :=
            by ring
          exact heq ▸ hsq_ineq
        exact (mul_le_mul_iff_left₀ hBz_sq_pos).mp h1
      have h_div : 1 / 2 ≤ C ^ 2 * (9 / 4) * lam := by
        have h1 : (1 / 2) * lam ≤ (C ^ 2 * (9 / 4) * lam) * lam := by linarith
        exact (mul_le_mul_iff_left₀ hlam_pos).mp h1
      rw [Set.mem_Ici, div_le_iff₀ (by positivity)]
      nlinarith

private noncomputable def invZero (t : ℝ) : ℝ :=
  if t = 0 then 0 else t⁻¹

private noncomputable def chiNonzero (t : ℝ) : ℝ :=
  if t = 0 then 0 else 1

private lemma continuousOn_invZero_of_spectral_gap {s : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : s ⊆ {0} ∪ Set.Ici δ) : ContinuousOn invZero s := by
  intro x hx
  rcases hs hx with (rfl | hxδ)
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rcases hs hy with (rfl | hyδ)
    · simpa [invZero] using hε
    · exfalso
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ.le.trans hyδ)] at hdist
      linarith [hyδ.out]
  · have hx0 : x ≠ 0 := ne_of_gt (hδ.trans_le hxδ)
    have hcont : ContinuousAt (fun t : ℝ ↦ t⁻¹) x := continuousAt_inv₀ hx0
    refine ContinuousAt.continuousWithinAt ?_
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hx0] with y hy
    simp [invZero, hy]

private lemma continuousOn_chiNonzero_of_spectral_gap {s : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hs : s ⊆ {0} ∪ Set.Ici δ) : ContinuousOn chiNonzero s := by
  have heq : s.EqOn chiNonzero (fun t ↦ t * invZero t) := fun t _ ↦ by
    by_cases ht : t = 0 <;> simp [invZero, chiNonzero, ht]
  exact (continuousOn_id.mul (continuousOn_invZero_of_spectral_gap hδ hs)).congr heq

private lemma moorePenrose_eq_cfc_of_isClosedRange {T : AdjointableEnd A E}
    (hT : IsClosedRange T) :
    StarRing.IsMoorePenroseInverse T (cfc invZero (star T * T) * star T) ∧
      moorePenrose T = cfc invZero (star T * T) * star T := by
  obtain ⟨δ, hδ, hgap⟩ := exists_spectral_gap_star_mul_self hT
  set a : AdjointableEnd A E := star T * T
  have ha_sa : IsSelfAdjoint a := IsSelfAdjoint.star_mul_self T
  have hinv_cont : ContinuousOn invZero (spectrum ℝ a) :=
    continuousOn_invZero_of_spectral_gap hδ hgap
  have hchi_cont : ContinuousOn chiNonzero (spectrum ℝ a) :=
    continuousOn_chiNonzero_of_spectral_gap hδ hgap
  set b : AdjointableEnd A E := cfc invZero a
  set p : AdjointableEnd A E := cfc chiNonzero a
  have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.cfc
  have hp_sa : IsSelfAdjoint p := IsSelfAdjoint.cfc
  have hba : b * a = p := by
    rw [← cfc_id ℝ a ha_sa, ← cfc_mul invZero id a hinv_cont continuousOn_id]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t = 0 <;> simp [invZero, chiNonzero, ht]
  have hpb : p * b = b := by
    rw [← cfc_mul chiNonzero invZero a hchi_cont hinv_cont]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t = 0 <;> simp [invZero, chiNonzero, ht]
  have hpa : p * a = a := by
    rw [← cfc_id ℝ a ha_sa, ← cfc_mul chiNonzero id a hchi_cont continuousOn_id]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : t = 0 <;> simp [chiNonzero, ht]
  have hT_sub_p : T * (1 - p) = 0 := by
    rw [← star_mul_self_eq_zero]
    calc star (T * (1 - p)) * (T * (1 - p))
        = (1 - star p) * (star T * T) * (1 - p) := by
          simp only [star_mul, star_sub, star_one, mul_assoc]
      _ = (1 - p) * a * (1 - p) := by rw [hp_sa.star_eq]
      _ = (a - p * a) * (1 - p) := by rw [sub_mul, one_mul]
      _ = 0 := by rw [hpa, sub_self, zero_mul]
  have hTp : T * p = T := by
    calc T * p = T - T * (1 - p) := by rw [mul_sub, mul_one, sub_sub_cancel]
      _ = T := by rw [hT_sub_p, sub_zero]
  have hmp : StarRing.IsMoorePenroseInverse T (b * star T) := by
    rw [StarRing.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc T * (b * star T) * T = T * (b * a) := by simp only [mul_assoc, a]
        _ = T * p := by rw [hba]
        _ = T := hTp
    · calc (b * star T) * T * (b * star T) = (b * a) * (b * star T) := by simp only [mul_assoc, a]
        _ = (p * b) * star T := by rw [hba, mul_assoc]
        _ = b * star T := by rw [hpb]
    · simp only [star_mul, star_star, hb_sa.star_eq, mul_assoc]
    · have hbst : (b * star T) * T = p := by rw [mul_assoc, hba]
      rw [hbst, hp_sa.star_eq]
  exact ⟨hmp, (eq_moorePenrose_of_isMoorePenroseInverse hmp).symm⟩

/-- **Lance's closed-range Moore–Penrose theorem**: on a complete Hilbert $C^*$-module `E`, an
adjointable endomorphism `T : AdjointableEnd A E` has closed range if and only if it is
Moore–Penrose invertible in `AdjointableEnd A E`. -/
theorem isClosedRange_iff_isMoorePenroseInvertible {T : AdjointableEnd A E} :
    IsClosedRange T ↔ StarRing.IsMoorePenroseInvertible T :=
  ⟨fun hT ↦ ⟨_, (moorePenrose_eq_cfc_of_isClosedRange hT).1⟩,
    isClosedRange_of_isMoorePenroseInvertible⟩

/-- A closed-range adjointable endomorphism `T` admits `moorePenrose T` as its Moore–Penrose
inverse. -/
theorem IsClosedRange.isMoorePenroseInverse {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    StarRing.IsMoorePenroseInverse T (moorePenrose T) :=
  (isClosedRange_iff_isMoorePenroseInvertible.mp hT).isMoorePenroseInverse_moorePenroseInverse

/-- Closed-range evaluation: if `T` has closed range and `y ∈ Set.range T`, then
`T (moorePenrose T y) = y`. -/
theorem apply_moorePenrose_of_mem_range {T : AdjointableEnd A E} (hT : IsClosedRange T)
    {y : E} (hy : y ∈ Set.range ⇑T) : T (moorePenrose T y) = y := by
  obtain ⟨x, rfl⟩ := hy
  have hmp := (StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse).1
  change (T * moorePenrose T * T) x = T x
  rw [hmp]

/-- For a closed-range operator `T`, `T * moorePenrose T` has the same range as `T`. -/
theorem range_mul_moorePenrose {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    Set.range ⇑(T * moorePenrose T) = Set.range ⇑T := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, apply_moorePenrose_of_mem_range hT hy⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨moorePenrose T x, rfl⟩

private lemma isStarProjection_mul_moorePenrose {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    IsStarProjection (T * moorePenrose T) :=
  hT.isMoorePenroseInverse.isOneThreeInverse.isStarProjection_mul

private lemma isStarProjection_moorePenrose_mul {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    IsStarProjection (moorePenrose T * T) :=
  hT.isMoorePenroseInverse.isOneFourInverse.isStarProjection_mul

/-- For a closed-range operator `T`, `Set.range ⇑(moorePenrose T) = Set.range ⇑(star T)`. -/
theorem range_moorePenrose_eq_range_star {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    Set.range ⇑(moorePenrose T) = Set.range ⇑(star T) := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    have hS : moorePenrose T = star T * (star (moorePenrose T) * moorePenrose T) := by
      calc moorePenrose T = (moorePenrose T * T) * moorePenrose T := hmp.2.1.symm
        _ = star (moorePenrose T * T) * moorePenrose T := by rw [hmp.2.2.2]
        _ = star T * (star (moorePenrose T) * moorePenrose T) := by
            rw [star_mul, mul_assoc]
    exact ⟨(star (moorePenrose T) * moorePenrose T) x, by rw [← AdjointableMap.mul_apply, ← hS]⟩
  · rintro ⟨x, rfl⟩
    have hsT : star T = moorePenrose T * (T * star T) := by
      calc star T = star (T * (moorePenrose T * T)) := by
            rw [← mul_assoc, hmp.1]
        _ = star (moorePenrose T * T) * star T := star_mul _ _
        _ = (moorePenrose T * T) * star T := by rw [hmp.2.2.2]
        _ = moorePenrose T * (T * star T) := mul_assoc _ _ _
    exact ⟨(T * star T) x, by rw [← AdjointableMap.mul_apply, ← hsT]⟩

/-- For a closed-range operator `T`, `LinearMap.range (moorePenrose T)` equals the orthogonal
complement of `LinearMap.ker T`. -/
theorem range_moorePenrose_eq_orthogonalComplement_ker {T : AdjointableEnd A E}
    (hT : IsClosedRange T) :
    LinearMap.range (moorePenrose T).toContinuousLinearMap.toLinearMap =
      orthogonalComplement A (LinearMap.ker T.toContinuousLinearMap.toLinearMap) := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  let P : AdjointableEnd A E := moorePenrose T * T
  have hP : IsStarProjection P := isStarProjection_moorePenrose_mul hT
  have hker : LinearMap.ker P.toContinuousLinearMap.toLinearMap =
      LinearMap.ker T.toContinuousLinearMap.toLinearMap := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      AdjointableMap.toContinuousLinearMap_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · calc T x = (T * P) x := by change T x = (T * (moorePenrose T * T)) x; rw [← mul_assoc, hmp.1]
        _ = T (P x) := rfl
        _ = 0 := by rw [hx, map_zero]
    · change moorePenrose T (T x) = 0
      rw [hx, map_zero]
  have hrange : LinearMap.range P.toContinuousLinearMap.toLinearMap =
      LinearMap.range (moorePenrose T).toContinuousLinearMap.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      AdjointableMap.toContinuousLinearMap_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨T x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨moorePenrose T x, by
        change (moorePenrose T * T * moorePenrose T) x = moorePenrose T x
        rw [hmp.2.1]⟩
  rw [← hrange, ← hker, orthogonalComplement_ker_eq_range_of_isStarProjection hP]

/-- For a closed-range operator `T`, `LinearMap.ker (moorePenrose T) = LinearMap.ker (star T)`. -/
theorem ker_moorePenrose_eq_ker_star {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    LinearMap.ker (moorePenrose T).toContinuousLinearMap.toLinearMap =
      LinearMap.ker (star T).toContinuousLinearMap.toLinearMap := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    AdjointableMap.toContinuousLinearMap_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsT : star T = (star T * T) * moorePenrose T := by
      calc star T = star ((T * moorePenrose T) * T) := by rw [hmp.1]
        _ = star T * star (T * moorePenrose T) := star_mul _ _
        _ = (star T * T) * moorePenrose T := by rw [hmp.2.2.1, mul_assoc]
    rw [hsT, AdjointableMap.mul_apply, hx, map_zero]
  · have hS : moorePenrose T = (moorePenrose T * star (moorePenrose T)) * star T := by
      calc moorePenrose T = moorePenrose T * (T * moorePenrose T) := by
            rw [← mul_assoc, hmp.2.1]
        _ = moorePenrose T * star (T * moorePenrose T) := by rw [hmp.2.2.1]
        _ = (moorePenrose T * star (moorePenrose T)) * star T := by rw [star_mul, mul_assoc]
    rw [hS, AdjointableMap.mul_apply, hx, map_zero]

/-- For a closed-range operator `T`, `LinearMap.ker (moorePenrose T)` equals the orthogonal
complement of `Set.range ⇑T`. -/
theorem ker_moorePenrose_eq_orthogonalComplement_range {T : AdjointableEnd A E}
    (hT : IsClosedRange T) :
    LinearMap.ker (moorePenrose T).toContinuousLinearMap.toLinearMap =
      orthogonalComplement A (Set.range ⇑T) :=
  (ker_moorePenrose_eq_ker_star hT).trans (orthogonalComplement_range_eq_ker_star T).symm

/-- Closed range is preserved under adjoints: `IsClosedRange T → IsClosedRange (star T)`. -/
theorem isClosedRange_star {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    IsClosedRange (star T) :=
  isClosedRange_iff_isMoorePenroseInvertible.mpr
    ⟨star (moorePenrose T), isMoorePenroseInverse_star_iff.mpr hT.isMoorePenroseInverse⟩

/-- Closed range is preserved by the Moore–Penrose inverse. -/
theorem isClosedRange_moorePenrose {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    IsClosedRange (moorePenrose T) := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  exact isClosedRange_iff_isMoorePenroseInvertible.mpr
    ⟨T, StarRing.isMoorePenroseInverse_iff.mpr ⟨hmp.2.1, hmp.1, hmp.2.2.2, hmp.2.2.1⟩⟩

/-- Involutivity of the Moore–Penrose inverse for closed-range operators: `(T†)† = T`. -/
theorem moorePenrose_moorePenrose {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    moorePenrose (moorePenrose T) = T := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  have hrev : StarRing.IsMoorePenroseInverse (moorePenrose T) T :=
    StarRing.isMoorePenroseInverse_iff.mpr ⟨hmp.2.1, hmp.1, hmp.2.2.2, hmp.2.2.1⟩
  exact (eq_moorePenrose_of_isMoorePenroseInverse hrev).symm

/-- Explicit Moore–Penrose inverse formula for an idempotent adjointable endomorphism `T * T = T`:
`moorePenrose T = star T * Ring.inverse (1 + star (T - star T) * (T - star T))`. -/
theorem moorePenrose_eq_of_isIdempotentElem {T : AdjointableEnd A E} (hT : IsIdempotentElem T) :
    moorePenrose T = star T * Ring.inverse (1 + star (T - star T) * (T - star T)) := by
  let instOrder : PartialOrder (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have instStarOrder : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  let H : AdjointableEnd A E := 1 + star (T - star T) * (T - star T)
  have hH_ge : 1 ≤ H := le_add_of_nonneg_right (star_mul_self_nonneg (T - star T))
  have hH_unit : IsUnit H := CStarAlgebra.isUnit_of_le 1 hH_ge (isStrictlyPositive_one)
  have hH_sa : IsSelfAdjoint H := by
    simp only [H, IsSelfAdjoint, star_add, star_one, star_mul, star_star]
  have hT_idem : T * T = T := hT.eq
  have hsT_idem : star T * star T = star T := by
    rw [← star_mul, hT_idem]
  have hH_expand : H = 1 - T - star T + T * star T + star T * T := by
    dsimp [H]
    simp only [star_sub, star_star, mul_sub, sub_mul, hT_idem, hsT_idem]
    abel
  have hHT : H * T = T * star T * T := by
    rw [hH_expand]
    simp only [add_mul, sub_mul, one_mul, mul_assoc, hT_idem]
    abel
  have hTH : T * H = T * star T * T := by
    rw [hH_expand]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hT_idem]
    simp only [mul_assoc]
    abel
  have hcomm_TH : Commute T H := hTH.trans hHT.symm
  have hsTH : star T * H = star T * T * star T := by
    have h := congrArg star hHT
    simpa only [star_mul, star_star, hH_sa.star_eq, mul_assoc] using h
  have hcomm_sTH : Commute (star T) H := by
    rw [commute_iff_eq]
    have h := congrArg star hcomm_TH.eq
    simpa only [star_mul, hH_sa.star_eq] using h.symm
  let u := hH_unit.unit
  have hu_val : (u : AdjointableEnd A E) = H := rfl
  have hinv_eq : Ring.inverse H = (↑u⁻¹ : AdjointableEnd A E) := Ring.inverse_of_isUnit hH_unit
  have hcomm_Tuinv : Commute T (↑u⁻¹ : AdjointableEnd A E) :=
    (hcomm_TH.units_inv_right : Commute T (↑u⁻¹ : AdjointableEnd A E))
  have hcomm_sTuinv : Commute (star T) (↑u⁻¹ : AdjointableEnd A E) :=
    (hcomm_sTH.units_inv_right : Commute (star T) (↑u⁻¹ : AdjointableEnd A E))
  have huinv_sa : IsSelfAdjoint (↑u⁻¹ : AdjointableEnd A E) := by
    rw [IsSelfAdjoint]
    calc star (↑u⁻¹ : AdjointableEnd A E)
        = star (↑u⁻¹ : AdjointableEnd A E) * (H * ↑u⁻¹) := by
          rw [← hu_val, u.mul_inv, mul_one]
      _ = (star (↑u⁻¹ : AdjointableEnd A E) * star H) * ↑u⁻¹ := by
          rw [hH_sa.star_eq, mul_assoc]
      _ = star (H * ↑u⁻¹) * ↑u⁻¹ := by rw [star_mul]
      _ = ↑u⁻¹ := by rw [← hu_val, u.mul_inv, star_one, one_mul]
  have hmp : StarRing.IsMoorePenroseInverse T (star T * (↑u⁻¹ : AdjointableEnd A E)) := by
    rw [StarRing.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc T * (star T * ↑u⁻¹) * T
          = T * star T * (↑u⁻¹ * T) := by simp only [mul_assoc]
        _ = T * star T * (T * ↑u⁻¹) := by rw [hcomm_Tuinv.eq]
        _ = (T * H) * ↑u⁻¹ := by rw [hTH]; simp only [mul_assoc]
        _ = T := by rw [mul_assoc, ← hu_val, u.mul_inv, mul_one]
    · calc (star T * ↑u⁻¹) * T * (star T * ↑u⁻¹)
          = star T * (↑u⁻¹ * T) * (star T * ↑u⁻¹) := by simp only [mul_assoc]
        _ = star T * (T * ↑u⁻¹) * (star T * ↑u⁻¹) := by rw [hcomm_Tuinv.eq]
        _ = star T * T * (↑u⁻¹ * star T) * ↑u⁻¹ := by simp only [mul_assoc]
        _ = star T * T * (star T * ↑u⁻¹) * ↑u⁻¹ := by rw [hcomm_sTuinv.eq]
        _ = (star T * H) * ↑u⁻¹ * ↑u⁻¹ := by rw [hsTH]; simp only [mul_assoc]
        _ = star T * ↑u⁻¹ := by rw [mul_assoc (star T) H ↑u⁻¹, ← hu_val, u.mul_inv, mul_one]
    · calc star (T * (star T * (↑u⁻¹ : AdjointableEnd A E)))
          = (↑u⁻¹ * T) * star T := by
            simp only [star_mul, star_star, huinv_sa.star_eq, mul_assoc]
        _ = (T * ↑u⁻¹) * star T := by rw [hcomm_Tuinv.eq]
        _ = T * (↑u⁻¹ * star T) := mul_assoc _ _ _
        _ = T * (star T * ↑u⁻¹) := by rw [hcomm_sTuinv.eq]
    · calc star ((star T * (↑u⁻¹ : AdjointableEnd A E)) * T)
          = star T * (↑u⁻¹ * T) := by
            simp only [star_mul, star_star, huinv_sa.star_eq, mul_assoc]
        _ = (star T * ↑u⁻¹) * T := (mul_assoc _ _ _).symm
  rw [hinv_eq]
  exact (eq_moorePenrose_of_isMoorePenroseInverse hmp).symm

/-- For a star projection `P`, `moorePenrose P = P`. -/
theorem moorePenrose_of_isStarProjection {P : AdjointableEnd A E} (hP : IsStarProjection P) :
    moorePenrose P = P := by
  rw [moorePenrose_eq_of_isIdempotentElem hP.isIdempotentElem, hP.isSelfAdjoint.star_eq,
    sub_self, mul_zero, add_zero, Ring.inverse_one, mul_one]

/-! ### 3. Douglas–Zhang Range Inclusion -/

/-- **Douglas–Zhang range inclusion theorem**: for a closed-range adjointable endomorphism `G` on a
complete Hilbert $C^*$-module `E`, `Set.range ⇑T ⊆ Set.range ⇑G` if and only if there exists
`α > 0` such that `α • ⟪star T x, star T x⟫_A ≤ ⟪star G x, star G x⟫_A` for all `x : E`. -/
theorem range_subset_iff_exists_inner_le {T G : AdjointableEnd A E} (hG : IsClosedRange G) :
    Set.range ⇑T ⊆ Set.range ⇑G ↔
      ∃ α : ℝ, 0 < α ∧ ∀ x : E, α • ⟪star T x, star T x⟫_A ≤ ⟪star G x, star G x⟫_A := by
  constructor
  · intro hsub
    let D : AdjointableEnd A E := moorePenrose G * T
    have hGD : G * D = T := by
      ext x
      exact apply_moorePenrose_of_mem_range hG (hsub ⟨x, rfl⟩)
    let M : ℝ := max (‖D‖ ^ 2) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun x ↦ ?_⟩
    have hsT : star T = star D * star G := by rw [← hGD, star_mul]
    have h1 : ⟪star T x, star T x⟫_A ≤ ‖star D‖ ^ 2 • ⟪star G x, star G x⟫_A := by
      rw [hsT, AdjointableMap.mul_apply]
      exact (star D).inner_map_self_le (star G x)
    have h2 : ‖star D‖ ^ 2 • ⟪star G x, star G x⟫_A ≤ M • ⟪star G x, star G x⟫_A := by
      rw [norm_star]
      have hsub_nn : 0 ≤ (M - ‖D‖ ^ 2) • ⟪star G x, star G x⟫_A :=
        smul_nonneg (sub_nonneg.mpr (le_max_left _ _)) inner_self_nonneg
      rw [sub_smul] at hsub_nn
      exact sub_nonneg.mp hsub_nn
    have h3 : M⁻¹ • ⟪star T x, star T x⟫_A ≤ M⁻¹ • (M • ⟪star G x, star G x⟫_A) :=
      smul_le_smul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hM_pos.le)
    simpa only [← mul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul] using h3
  · rintro ⟨α, hα, hle⟩
    let Q : AdjointableEnd A E := G * moorePenrose G
    have hQ : IsStarProjection Q := isStarProjection_mul_moorePenrose hG
    have hQG : Q * G = G := (StarRing.isMoorePenroseInverse_iff.mp hG.isMoorePenroseInverse).1
    have hsG_comp : star G * (1 - Q) = 0 := by
      have h0 : (1 - Q) * G = 0 := by rw [sub_mul, one_mul, hQG, sub_self]
      have hst := congrArg star h0
      simpa only [star_mul, star_sub, star_one, hQ.isSelfAdjoint.star_eq, star_zero] using hst
    have hsT_comp : star T * (1 - Q) = 0 := by
      ext y
      have hy0 : ⟪star G ((1 - Q) y), star G ((1 - Q) y)⟫_A = 0 := by
        rw [← AdjointableMap.mul_apply, hsG_comp, AdjointableMap.zero_apply,
          _root_.CStarModule.inner_zero_left]
      have hle_y := hle ((1 - Q) y)
      rw [hy0] at hle_y
      have hα_nn : 0 ≤ α • ⟪star T ((1 - Q) y), star T ((1 - Q) y)⟫_A :=
        smul_nonneg hα.le inner_self_nonneg
      have hzero : α • ⟪star T ((1 - Q) y), star T ((1 - Q) y)⟫_A = 0 := le_antisymm hle_y hα_nn
      have hinner0 : ⟪star T ((1 - Q) y), star T ((1 - Q) y)⟫_A = 0 := by
        calc ⟪star T ((1 - Q) y), star T ((1 - Q) y)⟫_A
            = α⁻¹ • (α • ⟪star T ((1 - Q) y), star T ((1 - Q) y)⟫_A) := by
              rw [← mul_smul, inv_mul_cancel₀ hα.ne', one_smul]
          _ = 0 := by rw [hzero, smul_zero]
      exact inner_self.mp hinner0
    have hQT : Q * T = T := by
      have h0 : (1 - Q) * T = 0 := by
        simpa only [star_mul, star_sub, star_one, hQ.isSelfAdjoint.star_eq, star_star, star_zero]
          using congrArg star hsT_comp
      rw [sub_mul, one_mul, sub_eq_zero] at h0
      exact h0.symm
    rintro _ ⟨x, rfl⟩
    exact ⟨moorePenrose G (T x), by change (Q * T) x = T x; rw [hQT]⟩

/-! ### 4. Double-Commuting Moore–Penrose and Closed-Range Preservation -/

/-- If `T` has closed range and `G` double-commutes with `T` (`Commute G T` and
`Commute G (star T)`), then `G` commutes with `moorePenrose T`. -/
theorem IsClosedRange.commute_moorePenrose {T G : AdjointableEnd A E} (hT : IsClosedRange T)
    (hGT : Commute G T) (hGsT : Commute G (star T)) : Commute G (moorePenrose T) := by
  rw [(moorePenrose_eq_cfc_of_isClosedRange hT).2]
  have hcomm_a : Commute (star T * T) G := (hGsT.mul_right hGT).symm
  have hcomm_cfc : Commute G (cfc invZero (star T * T)) :=
    (hcomm_a.cfc_real invZero).symm
  exact hcomm_cfc.mul_right hGsT

private lemma isMoorePenroseInverse_mul_of_commute_star {T G : AdjointableEnd A E}
    (hT : IsClosedRange T) (hG : IsClosedRange G) (hGT : Commute G T)
    (hGsT : Commute G (star T)) :
    StarRing.IsMoorePenroseInverse (T * G) (moorePenrose G * moorePenrose T) := by
  have hTG : Commute T G := hGT.symm
  have hTsG : Commute T (star G) := by
    rw [commute_iff_eq]
    have h := congrArg star hGsT.eq
    simpa only [star_mul, star_star] using h
  have hGTd : Commute G (moorePenrose T) := hT.commute_moorePenrose hGT hGsT
  have hTGd : Commute T (moorePenrose G) := hG.commute_moorePenrose hTG hTsG
  have hsTGd : Commute (star T) (moorePenrose G) := by
    have hsTsG : Commute (star T) (star G) := by
      rw [commute_iff_eq]
      have h := congrArg star hTG.eq
      simpa only [star_mul] using h.symm
    exact hG.commute_moorePenrose hGsT.symm hsTsG
  have hGdTd : Commute (moorePenrose G) (moorePenrose T) :=
    hT.commute_moorePenrose hTGd.symm hsTGd.symm
  have hT_mp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  have hG_mp := StarRing.isMoorePenroseInverse_iff.mp hG.isMoorePenroseInverse
  have hcomm_TTd_GGd : Commute (T * moorePenrose T) (G * moorePenrose G) :=
    (hTG.mul_right hTGd).mul_left (hGTd.symm.mul_right hGdTd.symm)
  have hcomm_GdG_TdT : Commute (moorePenrose G * G) (moorePenrose T * T) :=
    (hGdTd.mul_right hTGd.symm).mul_left (hGTd.mul_right hGT)
  have hprod1 : (T * G) * (moorePenrose G * moorePenrose T) =
      (T * moorePenrose T) * (G * moorePenrose G) := by
    calc (T * G) * (moorePenrose G * moorePenrose T)
        = T * ((G * moorePenrose G) * moorePenrose T) := by simp only [mul_assoc]
      _ = T * (moorePenrose T * (G * moorePenrose G)) := by
          rw [(hGTd.mul_left hGdTd).eq]
      _ = (T * moorePenrose T) * (G * moorePenrose G) := by simp only [mul_assoc]
  have hprod2 : (moorePenrose G * moorePenrose T) * (T * G) =
      (moorePenrose G * G) * (moorePenrose T * T) := by
    calc (moorePenrose G * moorePenrose T) * (T * G)
        = moorePenrose G * ((moorePenrose T * T) * G) := by simp only [mul_assoc]
      _ = moorePenrose G * (G * (moorePenrose T * T)) := by
          rw [(hGTd.symm.mul_left hGT.symm).eq]
      _ = (moorePenrose G * G) * (moorePenrose T * T) := by simp only [mul_assoc]
  rw [StarRing.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hprod1]
    calc (T * moorePenrose T) * (G * moorePenrose G) * (T * G)
        = (T * moorePenrose T) * (((G * moorePenrose G) * T) * G) := by simp only [mul_assoc]
      _ = (T * moorePenrose T) * ((T * (G * moorePenrose G)) * G) := by
          rw [(hTG.mul_right hTGd).symm.eq]
      _ = ((T * moorePenrose T) * T) * ((G * moorePenrose G) * G) := by simp only [mul_assoc]
      _ = T * G := by rw [hT_mp.1, hG_mp.1]
  · rw [hprod2]
    calc (moorePenrose G * G) * (moorePenrose T * T) * (moorePenrose G * moorePenrose T)
        = (moorePenrose G * G) * (((moorePenrose T * T) * moorePenrose G) * moorePenrose T) := by
          simp only [mul_assoc]
      _ = (moorePenrose G * G) * ((moorePenrose G * (moorePenrose T * T)) * moorePenrose T) := by
          rw [(hGdTd.mul_right hTGd.symm).symm.eq]
      _ = ((moorePenrose G * G) * moorePenrose G) * ((moorePenrose T * T) * moorePenrose T) := by
          simp only [mul_assoc]
      _ = moorePenrose G * moorePenrose T := by rw [hG_mp.2.1, hT_mp.2.1]
  · rw [hprod1, star_mul, hT_mp.2.2.1, hG_mp.2.2.1, hcomm_TTd_GGd.eq]
  · rw [hprod2, star_mul, hT_mp.2.2.2, hG_mp.2.2.2, hcomm_GdG_TdT.eq]

/-- Closed range is preserved under multiplication for double-commuting closed-range operators. -/
theorem isClosedRange_mul_of_commute_star {T G : AdjointableEnd A E}
    (hT : IsClosedRange T) (hG : IsClosedRange G) (hGT : Commute G T)
    (hGsT : Commute G (star T)) : IsClosedRange (T * G) :=
  isClosedRange_iff_isMoorePenroseInvertible.mpr
    ⟨moorePenrose G * moorePenrose T, isMoorePenroseInverse_mul_of_commute_star hT hG hGT hGsT⟩

/-- Reverse-order law for double-commuting closed-range operators: `(T * G)† = G† * T†`. -/
theorem moorePenrose_mul_of_commute_star {T G : AdjointableEnd A E}
    (hT : IsClosedRange T) (hG : IsClosedRange G) (hGT : Commute G T)
    (hGsT : Commute G (star T)) : moorePenrose (T * G) = moorePenrose G * moorePenrose T :=
  (eq_moorePenrose_of_isMoorePenroseInverse
    (isMoorePenroseInverse_mul_of_commute_star hT hG hGT hGsT)).symm

end LanceMoorePenrose

/-! ### 5. EP Operators and the Cauchy Dual -/

section EPDefs

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- An adjointable endomorphism `T` is *EP* if it has closed range and `Set.range ⇑T =
Set.range ⇑(star T)`. -/
@[expose]
def IsEP (T : AdjointableEnd A E) : Prop :=
  IsClosedRange T ∧ Set.range ⇑T = Set.range ⇑(star T)

lemma isEP_def (T : AdjointableEnd A E) :
    IsEP T = (IsClosedRange T ∧ Set.range ⇑T = Set.range ⇑(star T)) := rfl

@[grind =]
lemma isEP_iff {T : AdjointableEnd A E} :
    IsEP T ↔ IsClosedRange T ∧ Set.range ⇑T = Set.range ⇑(star T) := Iff.rfl

lemma IsEP.isClosedRange {T : AdjointableEnd A E} (hT : IsEP T) : IsClosedRange T := hT.1

lemma IsEP.range_eq_range_star {T : AdjointableEnd A E} (hT : IsEP T) :
    Set.range ⇑T = Set.range ⇑(star T) := hT.2

/-- The *Cauchy dual* `T• = (T†)*` of an adjointable endomorphism `T`. -/
@[expose]
noncomputable def cauchyDual (T : AdjointableEnd A E) : AdjointableEnd A E :=
  star (moorePenrose T)

lemma cauchyDual_def (T : AdjointableEnd A E) : cauchyDual T = star (moorePenrose T) := rfl

private lemma eq_of_isStarProjection_of_range_eq {P Q : AdjointableEnd A E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrng : Set.range ⇑P = Set.range ⇑Q) :
    P = Q := by
  have hPQ : P * Q = Q := by
    ext x
    have hQx : Q x ∈ Set.range ⇑P := hrng ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hQx
    change P (Q x) = Q x
    rw [← hy, ← AdjointableMap.mul_apply, hP.isIdempotentElem.eq]
  have hQP : Q * P = P := by
    ext x
    have hPx : P x ∈ Set.range ⇑Q := hrng.symm ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hPx
    change Q (P x) = P x
    rw [← hy, ← AdjointableMap.mul_apply, hQ.isIdempotentElem.eq]
  have hPQ' : P * Q = P := by
    have hst := congrArg star hQP
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using hst
  exact hPQ'.symm.trans hPQ

end EPDefs

section EPTheorems

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Every closed-range normal adjointable endomorphism (`IsStarNormal T`) is EP. -/
theorem isEP_of_isStarNormal {T : AdjointableEnd A E} (hT : IsClosedRange T)
    (hN : IsStarNormal T) : IsEP T := by
  refine ⟨hT, ?_⟩
  have hinner : ∀ x : E, ⟪T x, T x⟫_A = ⟪star T x, star T x⟫_A := fun x ↦ by
    calc ⟪T x, T x⟫_A = ⟪x, (star T * T) x⟫_A := by
          rw [T.inner_map_left, ← AdjointableMap.star_apply]; rfl
      _ = ⟪x, (T * star T) x⟫_A := by rw [hN.star_comm_self.eq]
      _ = ⟪star T x, star T x⟫_A := by
          rw [AdjointableMap.mul_apply, T.inner_map_right, ← AdjointableMap.star_apply]
  have h1 : Set.range ⇑T ⊆ Set.range ⇑(star T) :=
    (range_subset_iff_exists_inner_le (isClosedRange_star hT)).mpr
      ⟨1, one_pos, fun x ↦ by rw [one_smul, star_star, hinner x]⟩
  have h2 : Set.range ⇑(star T) ⊆ Set.range ⇑T :=
    (range_subset_iff_exists_inner_le hT).mpr
      ⟨1, one_pos, fun x ↦ by rw [one_smul, star_star, hinner x]⟩
  exact Set.Subset.antisymm h1 h2

/-- If `T` is EP, then `T * moorePenrose T = moorePenrose T * T`. -/
theorem IsEP.mul_moorePenrose_eq {T : AdjointableEnd A E} (hT : IsEP T) :
    T * moorePenrose T = moorePenrose T * T := by
  have hP : IsStarProjection (T * moorePenrose T) :=
    isStarProjection_mul_moorePenrose hT.isClosedRange
  have hQ : IsStarProjection (moorePenrose T * T) :=
    isStarProjection_moorePenrose_mul hT.isClosedRange
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isClosedRange.isMoorePenroseInverse
  have hrangeQ : Set.range ⇑(moorePenrose T * T) = Set.range ⇑(moorePenrose T) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨T x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨moorePenrose T x, by
        change (moorePenrose T * T * moorePenrose T) x = moorePenrose T x
        rw [hmp.2.1]⟩
  have hrng : Set.range ⇑(T * moorePenrose T) = Set.range ⇑(moorePenrose T * T) := by
    rw [range_mul_moorePenrose hT.isClosedRange, hrangeQ,
      range_moorePenrose_eq_range_star hT.isClosedRange, hT.range_eq_range_star]
  exact eq_of_isStarProjection_of_range_eq hP hQ hrng

/-- Every EP operator commutes with its Moore–Penrose inverse. -/
theorem IsEP.commute_moorePenrose {T : AdjointableEnd A E} (hT : IsEP T) :
    Commute T (moorePenrose T) := hT.mul_moorePenrose_eq

/-- If `T` is EP and `G` commutes with `T`, then `G` commutes with `moorePenrose T`. -/
theorem IsEP.commute_moorePenrose_of_commute {T G : AdjointableEnd A E} (hT : IsEP T)
    (hGT : Commute G T) : Commute G (moorePenrose T) := by
  let P : AdjointableEnd A E := T * moorePenrose T
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isClosedRange.isMoorePenroseInverse
  have hP_eq : P = moorePenrose T * T := hT.mul_moorePenrose_eq
  have hTP : T * P = T := by
    calc T * P = T * (moorePenrose T * T) := by rw [hP_eq]
      _ = T := by rw [← mul_assoc, hmp.1]
  have hPTd : P * moorePenrose T = moorePenrose T := by
    calc P * moorePenrose T = (moorePenrose T * T) * moorePenrose T := by rw [hP_eq]
      _ = moorePenrose T := hmp.2.1
  have hPG_eq : P * G * (1 - P) = 0 := by
    ext x
    have hT_sub : T ((1 - P) x) = 0 := by
      change (T * (1 - P)) x = 0
      rw [mul_sub, mul_one, hTP, sub_self, AdjointableMap.zero_apply]
    have hTG_sub : T (G ((1 - P) x)) = 0 := by
      rw [← AdjointableMap.mul_apply, ← hGT.eq, AdjointableMap.mul_apply, hT_sub, map_zero]
    calc (P * G * (1 - P)) x = P (G ((1 - P) x)) := rfl
      _ = (moorePenrose T * T) (G ((1 - P) x)) := by rw [hP_eq]
      _ = moorePenrose T (T (G ((1 - P) x))) := rfl
      _ = 0 := by rw [hTG_sub, map_zero]
  have hPG_left : P * G = P * G * P := by
    rw [mul_sub, mul_one, sub_eq_zero] at hPG_eq
    exact hPG_eq
  have hPG_right : G * P = P * G * P := by
    ext x
    have hGPx : G (P x) ∈ Set.range ⇑P := by
      have hPx : P x ∈ Set.range ⇑T := range_mul_moorePenrose hT.isClosedRange ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hPx
      have hy' : G (P x) ∈ Set.range ⇑T := by
        refine ⟨G y, ?_⟩
        rw [← hy, ← AdjointableMap.mul_apply, ← hGT.eq, AdjointableMap.mul_apply]
      rwa [range_mul_moorePenrose hT.isClosedRange]
    obtain ⟨z, hz⟩ := hGPx
    change (G * P) x = (P * G * P) x
    calc (G * P) x = P z := hz.symm
      _ = (P * P) z := by
          rw [(isStarProjection_mul_moorePenrose hT.isClosedRange).isIdempotentElem.eq]
      _ = P (P z) := rfl
      _ = P (G (P x)) := by rw [hz]
      _ = (P * G * P) x := rfl
  have hPG : P * G = G * P := hPG_left.trans hPG_right.symm
  have hT_comm : T * (G * moorePenrose T) = T * (moorePenrose T * G) := by
    calc T * (G * moorePenrose T) = (T * G) * moorePenrose T := (mul_assoc _ _ _).symm
      _ = (G * T) * moorePenrose T := by rw [← hGT.eq]
      _ = G * P := mul_assoc _ _ _
      _ = P * G := hPG.symm
      _ = T * (moorePenrose T * G) := mul_assoc _ _ _
  have hP_comm := congrArg (moorePenrose T * ·) hT_comm
  calc G * moorePenrose T = G * (P * moorePenrose T) := by rw [hPTd]
    _ = (G * P) * moorePenrose T := (mul_assoc _ _ _).symm
    _ = (P * G) * moorePenrose T := by rw [hPG]
    _ = P * (G * moorePenrose T) := mul_assoc _ _ _
    _ = (moorePenrose T * T) * (G * moorePenrose T) := by rw [hP_eq]
    _ = moorePenrose T * (T * (G * moorePenrose T)) := mul_assoc _ _ _
    _ = moorePenrose T * (T * (moorePenrose T * G)) := hP_comm
    _ = (moorePenrose T * T) * (moorePenrose T * G) := (mul_assoc _ _ _).symm
    _ = P * (moorePenrose T * G) := by rw [← hP_eq]
    _ = (P * moorePenrose T) * G := (mul_assoc _ _ _).symm
    _ = moorePenrose T * G := by rw [hPTd]

/-- The Cauchy dual of a closed-range operator has the same range: `Set.range ⇑(cauchyDual T) =
Set.range ⇑T`. -/
theorem IsClosedRange.range_cauchyDual {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    Set.range ⇑(cauchyDual T) = Set.range ⇑T := by
  rw [cauchyDual_def, ← moorePenrose_star T,
    range_moorePenrose_eq_range_star (isClosedRange_star hT), star_star]

/-- The Cauchy dual of a closed-range operator has closed range. -/
theorem IsClosedRange.isClosedRange_cauchyDual {T : AdjointableEnd A E} (hT : IsClosedRange T) :
    IsClosedRange (cauchyDual T) :=
  isClosedRange_star (isClosedRange_moorePenrose hT)

/-- Unitary equivariance of the Cauchy dual: `cauchyDual (U * T * star U) =
U * cauchyDual T * star U` for any closed-range `T` and unitary `U`. -/
theorem IsClosedRange.cauchyDual_conj_unitary {T : AdjointableEnd A E} (hT : IsClosedRange T)
    {U : AdjointableEnd A E} (hU : U * star U = 1 ∧ star U * U = 1) :
    cauchyDual (U * T * star U) = U * cauchyDual T * star U := by
  have hmp : StarRing.IsMoorePenroseInverse (U * T * star U) (U * moorePenrose T * star U) :=
    (isMoorePenroseInverse_conj_unitary_iff hU.2).mpr hT.isMoorePenroseInverse
  rw [cauchyDual_def, ← eq_moorePenrose_of_isMoorePenroseInverse hmp, star_mul, star_mul,
    star_star, cauchyDual_def, mul_assoc]

/-- If `T` is EP and `star T * K = K * star T`, then `cauchyDual T` commutes with `K` and
`⟪star K x, star K x⟫_A ≤ ‖T‖ ^ 2 • ⟪star (cauchyDual T * K) x, star (cauchyDual T * K) x⟫_A`
for every `x ∈ Set.range ⇑T`. -/
theorem IsEP.commute_cauchyDual_of_commute_star {T K : AdjointableEnd A E} (hT : IsEP T)
    (hK : star T * K = K * star T) :
    Commute (cauchyDual T) K ∧
      ∀ x ∈ Set.range ⇑T,
        ⟪star K x, star K x⟫_A ≤
          ‖T‖ ^ 2 • ⟪star (cauchyDual T * K) x, star (cauchyDual T * K) x⟫_A := by
  have hTs_EP : IsEP (star T) :=
    ⟨isClosedRange_star hT.isClosedRange, by rw [star_star, hT.range_eq_range_star]⟩
  have hcomm : Commute (cauchyDual T) K := by
    rw [cauchyDual_def, ← moorePenrose_star T]
    exact (hTs_EP.commute_moorePenrose_of_commute hK.symm).symm
  refine ⟨hcomm, fun x hx ↦ ?_⟩
  have hKsT : star K * T = T * star K := by
    have h := congrArg star hK
    simpa only [star_mul, star_star] using h
  have hT_eq : T (star (cauchyDual T * K) x) = star K x := by
    rw [cauchyDual_def, star_mul, star_star]
    calc T ((star K * moorePenrose T) x)
        = (T * star K) (moorePenrose T x) := rfl
      _ = (star K * T) (moorePenrose T x) := by rw [hKsT]
      _ = star K (T (moorePenrose T x)) := rfl
      _ = star K x := by rw [apply_moorePenrose_of_mem_range hT.isClosedRange hx]
  simpa only [hT_eq] using T.inner_map_self_le (star (cauchyDual T * K) x)

/-- The Cauchy dual of an EP operator is EP. -/
theorem IsEP.cauchyDual {T : AdjointableEnd A E} (hT : IsEP T) :
    IsEP (AdjointableEnd.cauchyDual T) := by
  refine ⟨hT.isClosedRange.isClosedRange_cauchyDual, ?_⟩
  rw [hT.isClosedRange.range_cauchyDual, cauchyDual_def, star_star,
    range_moorePenrose_eq_range_star hT.isClosedRange, hT.range_eq_range_star]

/-! ### 6. Base-Case EP and Non-Double-Commuting Sharpness Witnesses -/

section ComplexWitnesses

private local instance instPartialOrderComplex : PartialOrder ℂ := Complex.partialOrder

private local instance instStarOrderedRingComplex : StarOrderedRing ℂ := RCLike.toStarOrderedRing

private noncomputable local instance instNormedAddCommGroupComplex {J : Type} :
    NormedAddCommGroup (StandardModule ℂ J) := StandardModule.instNormedAddCommGroup

private noncomputable local instance instNormedSpaceComplex {J : Type} :
    NormedSpace ℂ (StandardModule ℂ J) := StandardModule.instNormedSpaceComplex

private noncomputable local instance instCStarModuleComplex {J : Type} :
    CStarModule ℂ (StandardModule ℂ J) := StandardModule.instCStarModule

private local instance instCompleteSpaceComplex {J : Type} :
    CompleteSpace (StandardModule ℂ J) := StandardModule.instCompleteSpace

private noncomputable local instance instZeroEndComplex {J : Type} :
    Zero (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instZero

private noncomputable local instance instOneEndComplex {J : Type} :
    One (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instOne

private noncomputable local instance instMulEndComplex {J : Type} :
    Mul (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instMul

private noncomputable local instance instRingEndComplex {J : Type} :
    Ring (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instRing

private noncomputable local instance instStarEndComplex {J : Type} :
    Star (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instStar

private noncomputable local instance instStarRingEndComplex {J : Type} :
    StarRing (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instStarRing

private noncomputable local instance instCStarRingEndComplex {J : Type} :
    CStarRing (AdjointableEnd ℂ (StandardModule ℂ J)) := AdjointableMap.instCStarRing

private lemma isEP_singleMap_comp_coordMap_zero :
    let P₀ : AdjointableEnd ℂ (StandardModule ℂ ℕ) :=
      (StandardModule.singleMap ℂ ℕ 0).comp (StandardModule.coordMap ℂ ℕ 0)
    P₀ ≠ 0 ∧ P₀ ≠ 1 ∧ IsStarProjection P₀ ∧ IsEP P₀ ∧ cauchyDual P₀ = P₀ := by
  let P₀ : AdjointableEnd ℂ (StandardModule ℂ ℕ) :=
    (StandardModule.singleMap ℂ ℕ 0).comp (StandardModule.coordMap ℂ ℕ 0)
  have hP₀_idem : IsIdempotentElem P₀ := by
    rw [IsIdempotentElem]
    ext a n
    cases n with
    | zero =>
      change P₀ (P₀ a) 0 = P₀ a 0
      simp [P₀]
    | succ k =>
      change P₀ (P₀ a) (k + 1) = P₀ a (k + 1)
      dsimp [P₀]
      simp [StandardModule.singleMap_apply_of_ne _ (Nat.succ_ne_zero k)]
  have hP₀_sa : IsSelfAdjoint P₀ := by
    rw [IsSelfAdjoint, AdjointableMap.star_def]
    dsimp [P₀]
    rw [AdjointableMap.symm_comp, StandardModule.symm_coordMap_eq_singleMap,
      StandardModule.symm_singleMap_eq_coordMap]
  have hP₀_proj : IsStarProjection P₀ := ⟨hP₀_idem, hP₀_sa⟩
  have hP₀_mp_inv : StarRing.IsMoorePenroseInverse P₀ P₀ := by
    rw [StarRing.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP₀_idem.eq, hP₀_idem.eq]
    · rw [hP₀_idem.eq, hP₀_idem.eq]
    · rw [hP₀_idem.eq, hP₀_sa.star_eq]
    · rw [hP₀_idem.eq, hP₀_sa.star_eq]
  have hP₀_closed : IsClosedRange P₀ :=
    isClosedRange_iff_isMoorePenroseInvertible.mpr ⟨P₀, hP₀_mp_inv⟩
  have hP₀_ep : IsEP P₀ := ⟨hP₀_closed, by rw [hP₀_sa.star_eq]⟩
  have hP₀_mp : moorePenrose P₀ = P₀ := (eq_moorePenrose_of_isMoorePenroseInverse hP₀_mp_inv).symm
  have hP₀_cd : cauchyDual P₀ = P₀ := by rw [cauchyDual_def, hP₀_mp, hP₀_sa.star_eq]
  have hP₀_ne0 : P₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun S : AdjointableEnd ℂ (StandardModule ℂ ℕ) ↦
      S (StandardModule.singleMap ℂ ℕ 0 1) 0) h0
    simp [P₀] at hval
  have hP₀_ne1 : P₀ ≠ 1 := by
    intro h1
    have hval := congrArg (fun S : AdjointableEnd ℂ (StandardModule ℂ ℕ) ↦
      S (StandardModule.singleMap ℂ ℕ 1 1) 1) h1
    dsimp [P₀] at hval
    simp [StandardModule.singleMap_apply_of_ne _ one_ne_zero] at hval
  exact ⟨hP₀_ne0, hP₀_ne1, hP₀_proj, hP₀_ep, hP₀_cd⟩

private lemma commute_not_commute_moorePenrose_nilpotent_fin2 :
    let T : AdjointableEnd ℂ (StandardModule ℂ (Fin 2)) :=
      (StandardModule.singleMap ℂ (Fin 2) 0).comp (StandardModule.coordMap ℂ (Fin 2) 1)
    T ≠ 0 ∧ T * T = 0 ∧ IsClosedRange T ∧ Commute T T ∧ ¬ Commute T (moorePenrose T) := by
  let T : AdjointableEnd ℂ (StandardModule ℂ (Fin 2)) :=
    (StandardModule.singleMap ℂ (Fin 2) 0).comp (StandardModule.coordMap ℂ (Fin 2) 1)
  have hT_ne0 : T ≠ 0 := by
    intro h0
    have hval := congrArg (fun S : AdjointableEnd ℂ (StandardModule ℂ (Fin 2)) ↦
      S (StandardModule.singleMap ℂ (Fin 2) 1 1) 0) h0
    simp [T] at hval
  have hT_sq : T * T = 0 := by
    ext a i
    change T (T a) i = 0
    dsimp [T]
    rw [StandardModule.coordMap_apply, StandardModule.coordMap_apply,
      StandardModule.singleMap_apply_of_ne _ one_ne_zero, map_zero,
      StandardModule.zero_apply]
  have hsT_eq : star T =
      (StandardModule.singleMap ℂ (Fin 2) 1).comp (StandardModule.coordMap ℂ (Fin 2) 0) := by
    rw [AdjointableMap.star_def]
    dsimp [T]
    rw [AdjointableMap.symm_comp, StandardModule.symm_coordMap_eq_singleMap,
      StandardModule.symm_singleMap_eq_coordMap]
  have hsT_apply : ∀ a : StandardModule ℂ (Fin 2),
      star T a = StandardModule.singleMap ℂ (Fin 2) 1 (a 0) := fun a ↦ by
    rw [hsT_eq, AdjointableMap.comp_apply, StandardModule.coordMap_apply]
  have hT_mp_inv : StarRing.IsMoorePenroseInverse T (star T) := by
    rw [StarRing.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, IsSelfAdjoint.mul_star_self T, IsSelfAdjoint.star_mul_self T⟩
    · ext a i
      change T (star T (T a)) i = T a i
      rw [hsT_apply]
      dsimp [T]
      simp only [StandardModule.coordMap_apply, StandardModule.singleMap_apply_self]
    · ext a i
      change star T (T (star T a)) i = star T a i
      rw [hsT_apply, hsT_apply]
      dsimp [T]
      simp only [StandardModule.coordMap_apply, StandardModule.singleMap_apply_self]
  have hT_closed : IsClosedRange T :=
    isClosedRange_iff_isMoorePenroseInvertible.mpr ⟨star T, hT_mp_inv⟩
  have hT_mp : moorePenrose T = star T := (eq_moorePenrose_of_isMoorePenroseInverse hT_mp_inv).symm
  have hT_not_comm : ¬ Commute T (moorePenrose T) := by
    rw [hT_mp]
    intro hcomm
    have hval : (T * star T) (StandardModule.singleMap ℂ (Fin 2) 0 1) 0 =
        (star T * T) (StandardModule.singleMap ℂ (Fin 2) 0 1) 0 :=
      congrArg (fun S : AdjointableEnd ℂ (StandardModule ℂ (Fin 2)) ↦
        S (StandardModule.singleMap ℂ (Fin 2) 0 1) 0) hcomm.eq
    have hlhs : (T * star T) (StandardModule.singleMap ℂ (Fin 2) 0 1) 0 = 1 := by
      rw [AdjointableMap.mul_apply, hsT_apply]
      dsimp [T]
      simp
    have hrhs : (star T * T) (StandardModule.singleMap ℂ (Fin 2) 0 1) 0 = 0 := by
      rw [AdjointableMap.mul_apply, hsT_apply]
      dsimp [T]
      simp [StandardModule.singleMap_apply_of_ne _ one_ne_zero]
    rw [hlhs, hrhs] at hval
    exact one_ne_zero hval
  exact ⟨hT_ne0, hT_sq, hT_closed, Commute.refl T, hT_not_comm⟩

/-- Nontrivial base-case EP witness (realized on `StandardModule ℂ ℕ` by the rank-one projection
`singleMap ℂ ℕ 0 ∘ coordMap ℂ ℕ 0`): there exists a complete complex Hilbert module `E` and a
nontrivial orthogonal projection `P₀ : AdjointableEnd ℂ E` (`P₀ ≠ 0`, `P₀ ≠ 1`) that is EP with
`cauchyDual P₀ = P₀`. -/
theorem exists_nontrivial_isEP_cauchyDual_eq_self :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : SMul ℂ E)
      (_ : CStarModule ℂ E) (_ : CompleteSpace E) (P₀ : AdjointableEnd ℂ E),
      P₀ ≠ 0 ∧ P₀ ≠ 1 ∧ IsStarProjection P₀ ∧ IsEP P₀ ∧ cauchyDual P₀ = P₀ :=
  ⟨StandardModule ℂ ℕ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (StandardModule.singleMap ℂ ℕ 0).comp (StandardModule.coordMap ℂ ℕ 0),
    isEP_singleMap_comp_coordMap_zero⟩

/-- Sharpness witness for double commutativity (realized on `StandardModule ℂ (Fin 2)` by the
nilpotent operator `singleMap ℂ (Fin 2) 0 ∘ coordMap ℂ (Fin 2) 1`): there exists a complete complex
Hilbert module `E` and a nonzero nilpotent closed-range operator `T : AdjointableEnd ℂ E`
(`T * T = 0`) satisfying `Commute T T` yet `¬ Commute T (moorePenrose T)`, showing that
`Commute G (star T)` cannot be dropped from `IsClosedRange.commute_moorePenrose`. -/
theorem exists_isClosedRange_commute_not_commute_moorePenrose :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : SMul ℂ E)
      (_ : CStarModule ℂ E) (_ : CompleteSpace E) (T : AdjointableEnd ℂ E),
      T ≠ 0 ∧ T * T = 0 ∧ IsClosedRange T ∧ Commute T T ∧ ¬ Commute T (moorePenrose T) :=
  ⟨StandardModule ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    (StandardModule.singleMap ℂ (Fin 2) 0).comp (StandardModule.coordMap ℂ (Fin 2) 1),
    commute_not_commute_moorePenrose_nilpotent_fin2⟩

end ComplexWitnesses

end EPTheorems

end AdjointableEnd

end PaperLib.CStarModule

end
