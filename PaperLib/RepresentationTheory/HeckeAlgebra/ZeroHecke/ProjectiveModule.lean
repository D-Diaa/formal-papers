module

public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.NortonBasis
public import PaperLib.RepresentationTheory.HeckeAlgebra.ZeroHecke.SimpleModule
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.RingTheory.Idempotents.Simple.Basic

/-!
# Projective Indecomposable Modules, Local Corners, and Simple Heads of 0-Hecke Algebras

For a finite Coxeter system `cs : CoxeterSystem M W` (`[Finite W]`) and commutative ring `R`, this
module evaluates subset characters on Norton basis elements and idempotents, builds
`PaperLib.ZeroHeckeAlgebra.nortonToSubsetModule`,
`PaperLib.ZeroHeckeAlgebra.endNortonIdealAlgEquivCornerOp`, and
`PaperLib.ZeroHeckeAlgebra.nortonIdealHomEquiv`, and proves over any field `K` that each corner
`(isIdempotentElem_nortonIdempotent cs K I).Corner` and endomorphism algebra
`Module.End (PaperLib.ZeroHeckeAlgebra M K) (PaperLib.ZeroHeckeAlgebra.nortonIdeal cs K I)` is a
finite-dimensional local `K`-algebra with residue field `K`. Consequently each
`PaperLib.ZeroHeckeAlgebra.nortonIdeal cs K I` (`P_I(K)`) is projective indecomposable with unique
maximal submodule `Module.jacobson = Ring.jacobson • ⊤` and simple head
`PaperLib.ZeroHeckeAlgebra.SubsetModule M K I` (`C_I(K)`), classifying all finitely generated
projective indecomposable left `PaperLib.ZeroHeckeAlgebra M K`-modules (matching `Composition n` in
type `A`), together with the `2`-dimensional square-zero Jacobson radical of
`PaperLib.ZeroHeckeAlgebra (CoxeterMatrix.A 2) K`.

## Main definitions

* `PaperLib.ZeroHeckeAlgebra.nortonToSubsetModule`,
  `PaperLib.ZeroHeckeAlgebra.endNortonIdealAlgEquivCornerOp`,
  `PaperLib.ZeroHeckeAlgebra.nortonIdealHomEquiv`,
  `PaperLib.ZeroHeckeAlgebra.cornerQuotientJacobsonAlgEquiv`,
  `PaperLib.ZeroHeckeAlgebra.nortonHeadLinearEquiv`,
  `PaperLib.ZeroHeckeAlgebra.permThreeJacobsonBasis`:
  head projections, corner-ring and Peirce evaluation isomorphisms, corner residue field, simple
  head equivalence, and explicit basis of the radical in type `A₂`.

## Main results

* `PaperLib.ZeroHeckeAlgebra.subsetChar_nortonElem`,
  `PaperLib.ZeroHeckeAlgebra.nortonElem_mem_commutatorIdeal_of_ne_descentMin`,
  `PaperLib.ZeroHeckeAlgebra.subsetChar_nortonIdempotent_self`,
  `PaperLib.ZeroHeckeAlgebra.jointCharEval_nortonIdempotent`,
  `PaperLib.ZeroHeckeAlgebra.mul_nortonElem_descentMax`,
  `PaperLib.ZeroHeckeAlgebra.nortonToSubsetModule_surjective`,
  `PaperLib.ZeroHeckeAlgebra.ker_nortonToSubsetModule`:
  character evaluations on Norton elements and idempotents, extremal annihilation, and head kernel.
* `PaperLib.ZeroHeckeAlgebra.instIsLocalRingCornerNortonIdempotent`,
  `PaperLib.ZeroHeckeAlgebra.instIsLocalRingEndNortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.isPrimitiveIdempotent_nortonIdempotent`,
  `PaperLib.ZeroHeckeAlgebra.isIndecomposableModule_nortonIdeal`:
  locality of corners and endomorphism algebras, primitivity of Norton idempotents, and
  indecomposability of Norton ideals.
* `PaperLib.ZeroHeckeAlgebra.finrank_hom_nortonIdeal_subsetModule_self`,
  `PaperLib.ZeroHeckeAlgebra.finrank_hom_nortonIdeal_subsetModule_of_ne`,
  `PaperLib.ZeroHeckeAlgebra.jacobson_nortonIdeal_eq_jacobson_smul_top`,
  `PaperLib.ZeroHeckeAlgebra.isCoatom_iff_eq_jacobson_nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.isProjectiveCover_nortonToSubsetModule`:
  Cartan–Hom duality, radical structure, and projective covers.
* `PaperLib.ZeroHeckeAlgebra.nonempty_nortonIdeal_linearEquiv_iff`,
  `PaperLib.ZeroHeckeAlgebra.existsUnique_nortonIdeal_linearEquiv`,
  `PaperLib.ZeroHeckeAlgebra.existsUnique_composition_subsetModule_linearEquiv`,
  `PaperLib.ZeroHeckeAlgebra.existsUnique_composition_nortonIdeal_linearEquiv`,
  `PaperLib.ZeroHeckeAlgebra.sum_finrank_hom_nortonIdeal`,
  `PaperLib.ZeroHeckeAlgebra.permThree_finrank_jacobson`,
  `PaperLib.ZeroHeckeAlgebra.permThree_jacobson_eq_span`,
  `PaperLib.ZeroHeckeAlgebra.permThree_jacobson_sq_eq_bot`:
  classification of projective indecomposable modules, type-`A` composition indexing, dimension
  sum, and square-zero radical on `Equiv.Perm (Fin 3)`.

## References

* P. N. Norton, *0-Hecke algebras*, J. Austral. Math. Soc. Ser. A **27** (1979), 337–357,
  doi:10.1017/s1446788700012453.
* R. W. Carter, *Representation theory of the 0-Hecke algebra*, J. Algebra **104** (1986),
  89–103, doi:10.1016/0021-8693(86)90238-3.
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511623608.
* D. Krob and J.-Y. Thibon, *Noncommutative symmetric functions IV: quantum linear groups and Hecke
  algebras at q = 0*, J. Algebraic Combin. **6** (1997), 339–376, doi:10.1023/a:1008673127310.
* M. Fayers, *0-Hecke algebras of finite Coxeter groups*, J. Pure Appl. Algebra **199** (2005),
  27–41, doi:10.1016/j.jpaa.2004.12.001.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  **231**, Springer, 2005, doi:10.1007/3-540-27596-7.
* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  Oxford University Press, 2000, doi:10.1093/oso/9780198502500.001.0001.

## Tags

zero-Hecke algebra, projective indecomposable module, projective cover, local corner, Jacobson
radical
-/

public section

namespace PaperLib

open scoped Pointwise DirectSum
open _root_.CoxeterSystem MulOpposite

namespace ZeroHeckeAlgebra

section NortonCharacters
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]
private lemma eq_descentMin_of_mem_rightDescentClass_of_support_subset {I : Set B} {w : W}
    (hw : w ∈ CoxeterSystem.rightDescentClass cs I) (hsupp : cs.support w ⊆ I) :
    w = CoxeterSystem.descentMin cs I := by
  have hmem : w ∈ cs.parabolic I := cs.mem_parabolic_iff_support_subset.mpr hsupp
  have hlen :=
    cs.leftWeakLE_iff.mp ((CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE cs).mp hw).1
  have hbruhat : cs.BruhatLE w (CoxeterSystem.descentMin cs I) :=
    CoxeterSystem.descentMin_def cs I ▸
      CoxeterSystem.bruhatLE_parabolicLongestElement_of_mem cs hmem
  by_contra hne; have := hbruhat.length_lt_of_ne hne; omega

section RingChars
variable {R : Type*} [CommRing R]
/-- For `w ∈ cs.rightDescentClass I` and `I ≠ J`, `subsetChar M R J (nortonElem cs w) = 0`. -/
theorem subsetChar_nortonElem_eq_zero_of_mem_of_ne {I J : Set B} {w : W}
    (hw : w ∈ CoxeterSystem.rightDescentClass cs I) (hIJ : I ≠ J) :
    subsetChar M R J (nortonElem cs w) = 0 := by
  rw [nortonElem_def, (CoxeterSystem.mem_rightDescentClass cs).mp hw, map_mul]
  by_cases hJI : J ⊆ I
  · have hInotJ : ¬ I ⊆ J := fun h ↦ hIJ (Set.Subset.antisymm h hJI)
    have hnotw : ¬ cs.support w ⊆ J := fun hwJ ↦ hInotJ <|
      ((CoxeterSystem.mem_rightDescentClass cs).mp hw ▸
        CoxeterSystem.rightDescentSet_subset_support cs w).trans hwJ
    rw [subsetChar_piW_of_not_support_subset cs hnotw, zero_mul]
  · have hnd : ¬ Disjoint (cs.support (CoxeterSystem.parabolicLongestElement cs Iᶜ)) J := by
      rw [CoxeterSystem.support_parabolicLongestElement, Set.disjoint_compl_left_iff_subset]
      exact hJI
    rw [subsetChar_hatPiW_of_not_disjoint cs hnd, mul_zero]

/-- On `w ∈ cs.rightDescentClass I`, `subsetChar M R I (nortonElem cs w)` equals `1` at
`w = cs.descentMin I` and `0` otherwise. -/
theorem subsetChar_nortonElem_of_mem_rightDescentClass {I : Set B} {w : W}
    (hw : w ∈ CoxeterSystem.rightDescentClass cs I)
    [Decidable (w = CoxeterSystem.descentMin cs I)] :
    subsetChar M R I (nortonElem cs w) = if w = CoxeterSystem.descentMin cs I then 1 else 0 := by
  rw [nortonElem_def, (CoxeterSystem.mem_rightDescentClass cs).mp hw, map_mul,
    subsetChar_hatPiW_of_disjoint cs
      (by rw [CoxeterSystem.support_parabolicLongestElement]; exact disjoint_compl_left),
    mul_one]
  split_ifs with hw_eq
  · subst hw_eq; rw [CoxeterSystem.descentMin_def,
      subsetChar_piW_of_support_subset cs (CoxeterSystem.support_parabolicLongestElement cs I).le]
  · exact subsetChar_piW_of_not_support_subset cs fun hsupp ↦
      hw_eq (eq_descentMin_of_mem_rightDescentClass_of_support_subset cs hw hsupp)

/-- Character evaluation on arbitrary Norton elements: `subsetChar M R J (nortonElem cs w)` equals
`1` when `w = cs.descentMin J` and `0` otherwise. -/
theorem subsetChar_nortonElem (J : Set B) (w : W) [Decidable (w = CoxeterSystem.descentMin cs J)] :
    subsetChar M R J (nortonElem cs w) = if w = CoxeterSystem.descentMin cs J then 1 else 0 := by
  rcases eq_or_ne (CoxeterSystem.rightDescentSet cs w) J with hwJ | hwJ
  · exact subsetChar_nortonElem_of_mem_rightDescentClass cs
      ((CoxeterSystem.mem_rightDescentClass cs).mpr hwJ)
  · have hne : w ≠ CoxeterSystem.descentMin cs J :=
      fun h ↦ hwJ (h ▸ CoxeterSystem.rightDescentSet_descentMin cs J)
    rw [subsetChar_nortonElem_eq_zero_of_mem_of_ne cs
      ((CoxeterSystem.mem_rightDescentClass cs).mpr rfl) hwJ]
    simp [hne]

/-- Every `w ≠ cs.descentMin (cs.rightDescentSet w)` has `nortonElem cs w ∈ commutatorIdeal M R`. -/
theorem nortonElem_mem_commutatorIdeal_of_ne_descentMin {w : W}
    (hw : w ≠ CoxeterSystem.descentMin cs (CoxeterSystem.rightDescentSet cs w)) :
    nortonElem (R := R) cs w ∈ commutatorIdeal M R := by
  classical
  rw [mem_commutatorIdeal_iff_forall_subsetChar_eq_zero]; intro J; rw [subsetChar_nortonElem]
  split_ifs with heq
  · exact absurd (heq.trans (congrArg (CoxeterSystem.descentMin cs)
      (heq ▸ (CoxeterSystem.rightDescentSet_descentMin cs J).symm))) hw
  · rfl

/-- For `I ≠ J`, `subsetChar M R J` vanishes identically on `nortonIdeal cs R I`. -/
theorem subsetChar_eq_zero_of_mem_nortonIdeal_of_ne {I J : Set B} {x : ZeroHeckeAlgebra M R}
    (hx : x ∈ nortonIdeal cs R I) (hIJ : I ≠ J) : subsetChar M R J x = 0 := by
  rw [nortonIdeal_def, Ideal.mem_span_singleton'] at hx; obtain ⟨a, rfl⟩ := hx
  rw [map_mul, subsetChar_nortonElem_eq_zero_of_mem_of_ne cs
    (CoxeterSystem.descentMin_mem_rightDescentClass cs I) hIJ, mul_zero]

/-- Evaluating `subsetChar M R I` on `nortonElem cs (cs.descentMin I)` yields `1`. -/
@[simp, grind =] theorem subsetChar_nortonElem_descentMin_self (I : Set B) :
    subsetChar M R I (nortonElem cs (CoxeterSystem.descentMin cs I)) = 1 := by
  classical rw [subsetChar_nortonElem]; simp

/-- For `I ≠ J`, `subsetChar M R J (nortonElem cs (cs.descentMin I)) = 0`. -/
theorem subsetChar_nortonElem_descentMin_of_ne {I J : Set B} (hIJ : I ≠ J) :
    subsetChar M R J (nortonElem cs (CoxeterSystem.descentMin cs I)) = 0 :=
  subsetChar_eq_zero_of_mem_nortonIdeal_of_ne cs (nortonElem_descentMin_mem_nortonIdeal cs I) hIJ

/-- Kronecker-delta formula `χ_J(η_{α_I}) = δ_{I, J}` for extremal Norton elements. -/
theorem subsetChar_nortonElem_descentMin (I J : Set B) [Decidable (I = J)] :
    subsetChar M R J (nortonElem cs (CoxeterSystem.descentMin cs I)) =
      if I = J then 1 else 0 := by
  split_ifs with hIJ
  · subst hIJ; exact subsetChar_nortonElem_descentMin_self cs I
  · exact subsetChar_nortonElem_descentMin_of_ne cs hIJ

/-- For `I ≠ J`, `subsetChar M R J (nortonIdempotent cs R I) = 0`. -/
theorem subsetChar_nortonIdempotent_of_ne {I J : Set B} (hIJ : I ≠ J) :
    subsetChar M R J (nortonIdempotent cs R I) = 0 :=
  subsetChar_eq_zero_of_mem_nortonIdeal_of_ne cs (nortonIdempotent_mem_nortonIdeal cs R I) hIJ

/-- Evaluating `subsetChar M R I` on `nortonIdempotent cs R I` yields `1`. -/
@[simp, grind =] theorem subsetChar_nortonIdempotent_self (I : Set B) :
    subsetChar M R I (nortonIdempotent cs R I) = 1 := by
  classical
  have : Finite B := CoxeterSystem.finite_index cs
  let _ := Fintype.ofFinite (Set B)
  have h1 := congrArg (subsetChar M R I) (sum_nortonIdempotent_univ cs R)
  rw [map_one, map_sum, Finset.sum_eq_single I] at h1
  · exact h1
  · intro J _ hJI; exact subsetChar_nortonIdempotent_of_ne cs hJI
  · intro h; exact absurd (Finset.mem_univ I) h

/-- Kronecker-delta formula `χ_J(e_I) = δ_{I, J}` for Norton idempotents. -/
theorem subsetChar_nortonIdempotent (I J : Set B) [Decidable (I = J)] :
    subsetChar M R J (nortonIdempotent cs R I) = if I = J then 1 else 0 := by
  split_ifs with hIJ
  · subst hIJ; exact subsetChar_nortonIdempotent_self cs I
  · exact subsetChar_nortonIdempotent_of_ne cs hIJ

/-- Joint character evaluation sends `nortonIdempotent cs R I` to `{I}.indicator 1 : Set B → R`. -/
theorem jointCharEval_nortonIdempotent (I : Set B) :
    jointCharEval M R (nortonIdempotent cs R I) = ({I} : Set (Set B)).indicator 1 := by
  classical ext J; rw [jointCharEval_apply, subsetChar_nortonIdempotent, Set.indicator_apply]
  rcases eq_or_ne J I with rfl | hJI; · simp
  simp [hJI, hJI.symm]

/-- `quotientCommutatorIdealAlgEquiv` sends `mk (nortonIdempotent cs R I)` to `{I}.indicator 1`. -/
theorem quotientCommutatorIdealAlgEquiv_mk_nortonIdempotent [Finite B] (I : Set B) :
    quotientCommutatorIdealAlgEquiv M R
      (Ideal.Quotient.mk (commutatorIdeal M R) (nortonIdempotent cs R I)) =
        ({I} : Set (Set B)).indicator 1 := by
  rw [quotientCommutatorIdealAlgEquiv_mk, jointCharEval_nortonIdempotent]

/-- Left multiplication on `nortonElem cs (cs.descentMax I)` acts by `subsetChar` of `Des_L`. -/
theorem mul_nortonElem_descentMax (I : Set B) (a : ZeroHeckeAlgebra M R) :
    a * nortonElem cs (CoxeterSystem.descentMax cs I) =
      subsetChar M R (CoxeterSystem.leftDescentSet cs (CoxeterSystem.descentMax cs I)) a •
        nortonElem cs (CoxeterSystem.descentMax cs I) := by
  have hpi (i : B) : pi M (R := R) i * nortonElem cs (CoxeterSystem.descentMax cs I) =
      subsetChar M R (CoxeterSystem.leftDescentSet cs (CoxeterSystem.descentMax cs I)) (pi M i) •
        nortonElem cs (CoxeterSystem.descentMax cs I) := by
    by_cases hi : cs.IsLeftDescent (CoxeterSystem.descentMax cs I) i
    · rw [pi_mul_nortonElem_of_isLeftDescent cs hi,
        subsetChar_pi_of_mem ((CoxeterSystem.mem_leftDescentSet cs).mpr hi), one_smul]
    · have hne : CoxeterSystem.rightDescentSet cs (cs.simple i * CoxeterSystem.descentMax cs I) ≠
          CoxeterSystem.rightDescentSet cs (CoxeterSystem.descentMax cs I) := by
        rw [CoxeterSystem.rightDescentSet_descentMax]; intro hmem
        have hlen1 := cs.leftWeakLE_iff.mp
          ((CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE cs).mp
            ((CoxeterSystem.mem_rightDescentClass cs).mpr hmem)).2
        have hlen2 := cs.not_isLeftDescent_iff.mp hi; omega
      rw [pi_mul_nortonElem_of_not_isLeftDescent_of_ne cs hi hne,
        subsetChar_pi_of_notMem (mt (CoxeterSystem.mem_leftDescentSet cs).mp hi), zero_smul]
  have ha : a ∈ Algebra.adjoin R (Set.range (pi M (R := R))) := by rw [adjoin_range_pi]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hpi i
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def]
  | add _ _ _ _ hx hy => rw [add_mul, map_add, add_smul, hx, hy]
  | mul _ _ _ _ hx hy => rw [mul_assoc, hy, mul_smul_comm, hx, map_mul, mul_smul, smul_comm]

/-- Elements of `commutatorIdeal M R` annihilate `nortonElem cs (cs.descentMax I)` on the left. -/
theorem mul_nortonElem_descentMax_eq_zero_of_mem_commutatorIdeal {a : ZeroHeckeAlgebra M R}
    (ha : a ∈ commutatorIdeal M R) (I : Set B) :
    a * nortonElem cs (CoxeterSystem.descentMax cs I) = 0 := by
  rw [mul_nortonElem_descentMax, mem_commutatorIdeal_iff_forall_subsetChar_eq_zero.mp ha _,
    zero_smul]
end RingChars

section EvaluationAndHom
variable (R : Type*) [CommRing R]
/-- Canonical `ZeroHeckeAlgebra M R`-linear evaluation `P_I(R) →ₗ C_I(R)`. -/
noncomputable def nortonToSubsetModule (I : Set B) :
    nortonIdeal cs R I →ₗ[ZeroHeckeAlgebra M R] SubsetModule M R I :=
  ⟨⟨fun x ↦ SubsetModule.ofScalar (subsetChar M R I x.1),
    fun x y ↦ SubsetModule.ext (map_add (subsetChar M R I) x.1 y.1)⟩,
   fun a x ↦ SubsetModule.ext (map_mul (subsetChar M R I) a x.1)⟩

/-- Unfolding formula for `nortonToSubsetModule cs R I` on `x : nortonIdeal cs R I`. -/
theorem nortonToSubsetModule_def (I : Set B) (x : nortonIdeal cs R I) :
    nortonToSubsetModule cs R I x = SubsetModule.ofScalar (subsetChar M R I x.1) := (rfl)

/-- The underlying scalar of `nortonToSubsetModule cs R I x` is `subsetChar M R I x.1`. -/
@[simp, grind =] theorem nortonToSubsetModule_toScalar (I : Set B) (x : nortonIdeal cs R I) :
    (nortonToSubsetModule cs R I x).toScalar = subsetChar M R I x.1 := (rfl)

/-- `nortonToSubsetModule cs R I` sends `nortonIdempotent cs R I` to `SubsetModule.ofScalar 1`. -/
@[simp, grind =] theorem nortonToSubsetModule_nortonIdempotent (I : Set B) :
    nortonToSubsetModule cs R I ⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩ =
      SubsetModule.ofScalar 1 := SubsetModule.ext (subsetChar_nortonIdempotent_self cs I)

/-- `nortonToSubsetModule cs R I` sends `nortonElem cs (cs.descentMin I)` to
`SubsetModule.ofScalar 1`. -/
@[simp, grind =] theorem nortonToSubsetModule_descentMin (I : Set B) :
    nortonToSubsetModule cs R I
      ⟨nortonElem cs (CoxeterSystem.descentMin cs I), nortonElem_descentMin_mem_nortonIdeal cs I⟩ =
        SubsetModule.ofScalar 1 := SubsetModule.ext (subsetChar_nortonElem_descentMin_self cs I)

/-- `nortonToSubsetModule cs R I` is surjective over every commutative ring `R`. -/
theorem nortonToSubsetModule_surjective (I : Set B) :
    Function.Surjective (nortonToSubsetModule cs R I) := fun y ↦
  ⟨y.toScalar • ⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩,
    SubsetModule.ext <| by
      change subsetChar M R I (y.toScalar • nortonIdempotent cs R I) = y.toScalar
      rw [map_smul, subsetChar_nortonIdempotent_self cs I, smul_eq_mul, mul_one]⟩

/-- `x ∈ ker (nortonToSubsetModule cs R I)` iff `x.1 ∈ commutatorIdeal M R`. -/
theorem mem_ker_nortonToSubsetModule_iff {I : Set B} {x : nortonIdeal cs R I} :
    x ∈ LinearMap.ker (nortonToSubsetModule cs R I) ↔ x.1 ∈ commutatorIdeal M R := by
  rw [LinearMap.mem_ker, SubsetModule.ext_iff, nortonToSubsetModule_toScalar,
    SubsetModule.zero_toScalar, mem_commutatorIdeal_iff_forall_subsetChar_eq_zero]
  exact ⟨fun hI J ↦ (eq_or_ne I J).elim (fun h ↦ h ▸ hI)
    (subsetChar_eq_zero_of_mem_nortonIdeal_of_ne cs x.2), fun h ↦ h I⟩

/-- The kernel of `nortonToSubsetModule cs R I` equals `commutatorIdeal M R • ⊤`. -/
theorem ker_nortonToSubsetModule (I : Set B) : LinearMap.ker (nortonToSubsetModule cs R I) =
      commutatorIdeal M R • (⊤ : Submodule (ZeroHeckeAlgebra M R) (nortonIdeal cs R I)) :=
  le_antisymm (fun x hx ↦
    (Subtype.ext (mul_nortonIdempotent_self_of_mem cs x.2) :
      (x : ZeroHeckeAlgebra M R) •
        (⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩ : nortonIdeal cs R I) =
        x) ▸ Submodule.smul_mem_smul ((mem_ker_nortonToSubsetModule_iff cs R).mp hx) trivial)
    (Submodule.smul_le.mpr fun _ ha y _ ↦
      (mem_ker_nortonToSubsetModule_iff cs R).mpr ((commutatorIdeal M R).mul_mem_right y.1 ha))

/-- Canonical `R`-algebra isomorphism identifying the endomorphism algebra
`Module.End (ZeroHeckeAlgebra M R) (nortonIdeal cs R I)` with the opposite corner algebra
`((isIdempotentElem_nortonIdempotent cs R I).Corner)ᵐᵒᵖ` via evaluation at `e_I`. -/
noncomputable def endNortonIdealAlgEquivCornerOp (I : Set B) :
    Module.End (ZeroHeckeAlgebra M R) (nortonIdeal cs R I) ≃ₐ[R]
      ((isIdempotentElem_nortonIdempotent cs R I).Corner)ᵐᵒᵖ :=
  let e := LinearEquiv.ofEq _ _ (span_singleton_nortonIdempotent cs R I)
  let re : Module.End (ZeroHeckeAlgebra M R) (nortonIdeal cs R I) ≃+*
      ((isIdempotentElem_nortonIdempotent cs R I).Corner)ᵐᵒᵖ :=
    (e.symm.conjRingEquiv.trans (RingEquiv.opOp _)).trans
      (isIdempotentElem_nortonIdempotent cs R I).endSpanSingletonRingEquiv.op
  AlgEquiv.ofRingEquiv (f := re) fun r ↦ unop_injective <| Subtype.ext <| by
    simp [re, e]

/-- The underlying element of `unop (endNortonIdealAlgEquivCornerOp cs R I φ)` is `φ` evaluated
at `nortonIdempotent cs R I`. -/
@[simp, grind =] theorem val_unop_endNortonIdealAlgEquivCornerOp_apply (I : Set B)
    (φ : Module.End (ZeroHeckeAlgebra M R) (nortonIdeal cs R I)) :
    (unop (endNortonIdealAlgEquivCornerOp cs R I φ)).1 =
      (φ ⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩ :
        ZeroHeckeAlgebra M R) := by
  have hgen : LinearEquiv.ofEq _ _ (span_singleton_nortonIdempotent cs R I)
      (TauCeti.spanSingletonGenerator (nortonIdempotent cs R I)) =
      ⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩ :=
    Subtype.ext (TauCeti.coe_spanSingletonGenerator _)
  simp [endNortonIdealAlgEquivCornerOp, hgen]

/-- The inverse of `endNortonIdealAlgEquivCornerOp cs R I` acts on `x : nortonIdeal cs R I` by
right multiplication by `(unop c).1`. -/
@[simp, grind =] theorem coe_endNortonIdealAlgEquivCornerOp_symm_apply (I : Set B)
    (c : ((isIdempotentElem_nortonIdempotent cs R I).Corner)ᵐᵒᵖ) (x : nortonIdeal cs R I) :
    ((endNortonIdealAlgEquivCornerOp cs R I).symm c x : ZeroHeckeAlgebra M R) =
      (x : ZeroHeckeAlgebra M R) * (unop c).1 := by
  simp [endNortonIdealAlgEquivCornerOp]

/-- Evaluation at `nortonIdempotent cs R I` identifies `Hom_{ℋ₀(M, R)}(P_I(R), V)` `R`-linearly
with the Peirce submodule `nortonIdempotent cs R I • (⊤ : Submodule R V)`. -/
noncomputable def nortonIdealHomEquiv (I : Set B) (V : Type*) [AddCommMonoid V] [Module R V]
    [Module (ZeroHeckeAlgebra M R) V] [IsScalarTower R (ZeroHeckeAlgebra M R) V] :
    (nortonIdeal cs R I →ₗ[ZeroHeckeAlgebra M R] V) ≃ₗ[R]
      ↥(nortonIdempotent cs R I • (⊤ : Submodule R V)) :=
  ((LinearEquiv.ofEq _ _ (span_singleton_nortonIdempotent cs R I)).symm.congrLeft V R).trans
    ((isIdempotentElem_nortonIdempotent cs R I).spanSingletonHomEquivSMulTop (k := R))

/-- `nortonIdealHomEquiv cs R I V` evaluates a linear map `f` at `nortonIdempotent cs R I`. -/
@[simp, grind =] theorem coe_nortonIdealHomEquiv_apply (I : Set B) {V : Type*} [AddCommMonoid V]
    [Module R V] [Module (ZeroHeckeAlgebra M R) V] [IsScalarTower R (ZeroHeckeAlgebra M R) V]
    (f : nortonIdeal cs R I →ₗ[ZeroHeckeAlgebra M R] V) :
    (nortonIdealHomEquiv cs R I V f : V) =
      f ⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩ := by
  have hgen : LinearEquiv.ofEq _ _ (span_singleton_nortonIdempotent cs R I)
      (TauCeti.spanSingletonGenerator (nortonIdempotent cs R I)) =
      ⟨nortonIdempotent cs R I, nortonIdempotent_mem_nortonIdeal cs R I⟩ :=
    Subtype.ext (TauCeti.coe_spanSingletonGenerator _)
  simp [nortonIdealHomEquiv, hgen]

/-- The inverse of `nortonIdealHomEquiv cs R I V` sends `v` to the linear map `x ↦ x • v`. -/
@[simp, grind =] theorem nortonIdealHomEquiv_symm_apply (I : Set B) {V : Type*} [AddCommMonoid V]
    [Module R V] [Module (ZeroHeckeAlgebra M R) V] [IsScalarTower R (ZeroHeckeAlgebra M R) V]
    (v : ↥(nortonIdempotent cs R I • (⊤ : Submodule R V))) (x : nortonIdeal cs R I) :
    (nortonIdealHomEquiv cs R I V).symm v x = (x : ZeroHeckeAlgebra M R) • (v : V) := by
  simp [nortonIdealHomEquiv]
end EvaluationAndHom
end NortonCharacters

section ProjectiveOverField
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Finite W]
variable (K : Type*) [Field K]
include cs in
/-- Over a field `K`, `ZeroHeckeAlgebra M K` of a finite Coxeter system is left Artinian. -/
theorem isArtinianRing_of_finite : IsArtinianRing (ZeroHeckeAlgebra M K) :=
  let _ : Module.Finite K (ZeroHeckeAlgebra M K) := moduleFinite_of_finite cs
  IsArtinianRing.of_finite K (ZeroHeckeAlgebra M K)

include cs in
/-- Over a field `K`, `ZeroHeckeAlgebra M K` of a finite Coxeter system is left Noetherian. -/
theorem isNoetherianRing_of_finite : IsNoetherianRing (ZeroHeckeAlgebra M K) :=
  let _ : Module.Finite K (ZeroHeckeAlgebra M K) := moduleFinite_of_finite cs
  isNoetherian_of_tower K (isNoetherian_iff.mpr inferInstance)

/-- Each corner `(isIdempotentElem_nortonIdempotent cs K I).Corner` is `K`-finite. -/
instance instModuleFiniteCornerNortonIdempotent (I : Set B) :
    Module.Finite K (isIdempotentElem_nortonIdempotent cs K I).Corner := by
  let _ : Module.Finite K (ZeroHeckeAlgebra M K) := moduleFinite_of_finite cs
  have : Module.Finite K
      (TauCeti.cornerSubmodule K (nortonIdempotent cs K I) (nortonIdempotent cs K I)) :=
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  exact Module.Finite.equiv
    ((isIdempotentElem_nortonIdempotent cs K I).cornerLinearEquivCornerSubmodule (R := K)).symm

/-- Each `Module.End (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)` is `K`-finite. -/
instance instModuleFiniteEndNortonIdeal (I : Set B) :
    Module.Finite K (Module.End (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)) :=
  Module.Finite.equiv ((endNortonIdealAlgEquivCornerOp cs K I).toLinearEquiv.trans
    (opLinearEquiv K).symm).symm

private noncomputable def cornerToFieldAlgHom (I : Set B) :
    (isIdempotentElem_nortonIdempotent cs K I).Corner →ₐ[K] K :=
  { toFun := fun x ↦ subsetChar M K I x.1
    map_one' := subsetChar_nortonIdempotent_self cs I
    map_mul' := fun x y ↦ map_mul (subsetChar M K I) x.1 y.1
    map_zero' := map_zero (subsetChar M K I)
    map_add' := fun x y ↦ map_add (subsetChar M K I) x.1 y.1
    commutes' := fun c ↦ by
      change subsetChar M K I (c • nortonIdempotent cs K I) = algebraMap K K c
      rw [map_smul, subsetChar_nortonIdempotent_self cs I, smul_eq_mul, mul_one,
        Algebra.algebraMap_self, RingHom.id_apply] }

private lemma ker_cornerToFieldAlgHom (I : Set B) :
    RingHom.ker (cornerToFieldAlgHom cs K I).toRingHom =
      Ring.jacobson (isIdempotentElem_nortonIdempotent cs K I).Corner := by
  ext x
  rw [RingHom.mem_ker, (isIdempotentElem_nortonIdempotent cs K I).mem_jacobson_corner_iff,
    jacobson_eq_commutatorIdeal cs K, mem_commutatorIdeal_iff_forall_subsetChar_eq_zero]
  change subsetChar M K I x.1 = 0 ↔ _; refine ⟨fun hI J ↦ ?_, fun h ↦ h I⟩
  rcases eq_or_ne I J with rfl | hIJ
  · exact hI
  · have hx_mem : x.1 ∈ nortonIdeal cs K I :=
      (isIdempotentElem_nortonIdempotent cs K I).corner_val_mul x ▸
        Ideal.mul_mem_left _ _ (nortonIdempotent_mem_nortonIdeal cs K I)
    exact subsetChar_eq_zero_of_mem_nortonIdeal_of_ne cs hx_mem hIJ

/-- Canonical `K`-algebra isomorphism identifying the residue ring of the corner algebra
`e_I ℋ₀(M, K) e_I` modulo its Jacobson radical with `K` via `subsetChar M K I`. -/
noncomputable def cornerQuotientJacobsonAlgEquiv (I : Set B) :
    ((isIdempotentElem_nortonIdempotent cs K I).Corner ⧸
      Ring.jacobson (isIdempotentElem_nortonIdempotent cs K I).Corner) ≃ₐ[K] K :=
  (Ideal.quotientEquivAlgOfEq K (ker_cornerToFieldAlgHom cs K I).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := cornerToFieldAlgHom cs K I)
      (g := Algebra.ofId K _) (fun c ↦ by simp))

/-- On a quotient class `mk x`, `cornerQuotientJacobsonAlgEquiv cs K I` evaluates
`subsetChar M K I x.1`. -/
@[simp, grind =] theorem cornerQuotientJacobsonAlgEquiv_mk (I : Set B)
    (x : (isIdempotentElem_nortonIdempotent cs K I).Corner) :
    cornerQuotientJacobsonAlgEquiv cs K I
      (Ideal.Quotient.mk (Ring.jacobson (isIdempotentElem_nortonIdempotent cs K I).Corner) x) =
        subsetChar M K I x.1 := (rfl)

/-- The inverse of `cornerQuotientJacobsonAlgEquiv cs K I` is `algebraMap K _`. -/
@[simp, grind =] theorem cornerQuotientJacobsonAlgEquiv_symm_apply (I : Set B) (c : K) :
    (cornerQuotientJacobsonAlgEquiv cs K I).symm c = algebraMap K _ c := (rfl)

/-- Over a field `K`, `(isIdempotentElem_nortonIdempotent cs K I).Corner` is a local ring. -/
instance instIsLocalRingCornerNortonIdempotent (I : Set B) :
    IsLocalRing (isIdempotentElem_nortonIdempotent cs K I).Corner :=
  have : IsLocalRing ((isIdempotentElem_nortonIdempotent cs K I).Corner ⧸
      Ring.jacobson (isIdempotentElem_nortonIdempotent cs K I).Corner) :=
    (cornerQuotientJacobsonAlgEquiv cs K I).symm.toRingEquiv.isLocalRing
  (Ideal.Quotient.mk (Ring.jacobson _)).domain_isLocalRing

/-- Over a field `K`, `Module.End (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)` is local. -/
instance instIsLocalRingEndNortonIdeal (I : Set B) :
    IsLocalRing (Module.End (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)) :=
  (endNortonIdealAlgEquivCornerOp cs K I).symm.toRingEquiv.isLocalRing

/-- Over a field `K`, `nortonIdeal cs K I` (`P_I(K)`) is an indecomposable module. -/
theorem isIndecomposableModule_nortonIdeal (I : Set B) :
    TauCeti.IsIndecomposableModule (ZeroHeckeAlgebra M K) (nortonIdeal cs K I) :=
  TauCeti.isIndecomposableModule_of_isLocalRing_end

/-- Over any field `K`, each Norton idempotent `nortonIdempotent cs K I` is primitive. -/
theorem isPrimitiveIdempotent_nortonIdempotent (I : Set B) :
    TauCeti.IsPrimitiveIdempotent (nortonIdempotent cs K I) := by
  rw [TauCeti.isPrimitiveIdempotent_iff_isIndecomposableModule
    (isIdempotentElem_nortonIdempotent cs K I), span_singleton_nortonIdempotent cs K I]
  exact isIndecomposableModule_nortonIdeal cs K I

/-- For every `I : Set B`, `dim_K Hom_{ℋ₀(M, K)}(P_I(K), C_I(K)) = 1`. -/
@[simp] theorem finrank_hom_nortonIdeal_subsetModule_self (I : Set B) :
    Module.finrank K (nortonIdeal cs K I →ₗ[ZeroHeckeAlgebra M K] SubsetModule M K I) = 1 := by
  have htop : nortonIdempotent cs K I • (⊤ : Submodule K (SubsetModule M K I)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [(isIdempotentElem_nortonIdempotent cs K I).mem_smul_top_iff_smul_eq_self]
    exact SubsetModule.ext <| by simp [subsetChar_nortonIdempotent_self cs I]
  rw [(nortonIdealHomEquiv cs K I (SubsetModule M K I)).finrank_eq, htop, finrank_top,
    finrank_subsetModule]

/-- For `I ≠ J`, `Hom_{ℋ₀(M, K)}(P_I(K), C_J(K))` is a subsingleton (`0`). -/
theorem subsingleton_hom_nortonIdeal_subsetModule_of_ne {I J : Set B} (hIJ : I ≠ J) :
    Subsingleton (nortonIdeal cs K I →ₗ[ZeroHeckeAlgebra M K] SubsetModule M K J) := by
  have hbot : nortonIdempotent cs K I • (⊤ : Submodule K (SubsetModule M K J)) = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have hv' := (isIdempotentElem_nortonIdempotent cs K I).smul_eq_self_of_mem_smul_top hv
    rw [Submodule.mem_bot, ← hv']
    exact SubsetModule.ext <| by simp [subsetChar_nortonIdempotent_of_ne cs hIJ]
  refine (nortonIdealHomEquiv cs K I (SubsetModule M K J)).toEquiv.subsingleton_congr.mpr ?_
  rw [hbot]; infer_instance

/-- For `I ≠ J`, `dim_K Hom_{ℋ₀(M, K)}(P_I(K), C_J(K)) = 0`. -/
theorem finrank_hom_nortonIdeal_subsetModule_of_ne {I J : Set B} (hIJ : I ≠ J) :
    Module.finrank K (nortonIdeal cs K I →ₗ[ZeroHeckeAlgebra M K] SubsetModule M K J) = 0 := by
  have := subsingleton_hom_nortonIdeal_subsetModule_of_ne cs K hIJ
  exact Module.finrank_zero_of_subsingleton

/-- Cartan--Hom Kronecker-delta formula `dim_K Hom_{ℋ₀(M, K)}(P_I(K), C_J(K)) = δ_{I, J}`. -/
theorem finrank_hom_nortonIdeal_subsetModule (I J : Set B) [Decidable (I = J)] :
    Module.finrank K (nortonIdeal cs K I →ₗ[ZeroHeckeAlgebra M K] SubsetModule M K J) =
      if I = J then 1 else 0 := by
  split_ifs with hIJ
  · subst hIJ; exact finrank_hom_nortonIdeal_subsetModule_self cs K I
  · exact finrank_hom_nortonIdeal_subsetModule_of_ne cs K hIJ

/-- Every proper submodule of `nortonIdeal cs K I` lies in its Jacobson radical. -/
theorem le_jacobson_nortonIdeal_of_ne_top {I : Set B}
    {N : Submodule (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)} (hN : N ≠ ⊤) :
    N ≤ Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I) :=
  TauCeti.le_jacobson_of_ne_top_of_isLocalRing_end hN

private lemma ker_nortonToSubsetModule_eq_jacobson_smul_top (I : Set B) :
    LinearMap.ker (nortonToSubsetModule cs K I) = Ring.jacobson (ZeroHeckeAlgebra M K) •
      (⊤ : Submodule (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)) := by
  rw [ker_nortonToSubsetModule cs K I, jacobson_eq_commutatorIdeal cs K]

/-- `Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)` equals `Ring.jacobson • ⊤`. -/
theorem jacobson_nortonIdeal_eq_jacobson_smul_top (I : Set B) :
    Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I) =
      Ring.jacobson (ZeroHeckeAlgebra M K) •
        (⊤ : Submodule (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)) :=
  le_antisymm (ker_nortonToSubsetModule_eq_jacobson_smul_top cs K I ▸
    IsSemisimpleModule.jacobson_le_ker _ _ _ _ (nortonToSubsetModule cs K I))
    (Ring.jacobson_smul_top_le _ _)

/-- `Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)` is maximal in `P_I(K)`. -/
theorem isCoatom_jacobson_nortonIdeal (I : Set B) :
    IsCoatom (Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)) := by
  have := isArtinianRing_of_finite cs K
  rw [jacobson_nortonIdeal_eq_jacobson_smul_top cs K I]
  exact (isIndecomposableModule_nortonIdeal cs K I).isCoatom_jacobson_smul_top

/-- `Module.jacobson` is the unique maximal proper submodule of `nortonIdeal cs K I`. -/
theorem isCoatom_iff_eq_jacobson_nortonIdeal {I : Set B}
    {N : Submodule (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)} :
    IsCoatom N ↔ N = Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I) :=
  ⟨fun h ↦ ((h.le_iff_eq (isCoatom_jacobson_nortonIdeal cs K I).1).mp
    (le_jacobson_nortonIdeal_of_ne_top cs K h.1)).symm,
   fun h ↦ h ▸ isCoatom_jacobson_nortonIdeal cs K I⟩

/-- Canonical linear isomorphism `(P_I(K) ⧸ rad(P_I(K))) ≃ₗ SubsetModule M K I`. -/
noncomputable def nortonHeadLinearEquiv (I : Set B) :
    (nortonIdeal cs K I ⧸
      Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I)) ≃ₗ[ZeroHeckeAlgebra M K]
        SubsetModule M K I :=
  (Submodule.quotEquivOfEq _ _ ((jacobson_nortonIdeal_eq_jacobson_smul_top cs K I).trans
    (ker_nortonToSubsetModule_eq_jacobson_smul_top cs K I).symm)).trans
    ((nortonToSubsetModule cs K I).quotKerEquivOfSurjective
      (nortonToSubsetModule_surjective cs K I))

/-- On a quotient class `mk x`, `nortonHeadLinearEquiv cs K I` agrees with
`nortonToSubsetModule cs K I x`. -/
@[simp, grind =] theorem nortonHeadLinearEquiv_mk (I : Set B) (x : nortonIdeal cs K I) :
    nortonHeadLinearEquiv cs K I (Submodule.Quotient.mk x) = nortonToSubsetModule cs K I x := (rfl)

/-- `nortonToSubsetModule cs K I : P_I(K) →ₗ C_I(K)` is a projective cover of `C_I(K)`. -/
theorem isProjectiveCover_nortonToSubsetModule (I : Set B) :
    TauCeti.IsProjectiveCover (nortonToSubsetModule cs K I) := by
  have := isArtinianRing_of_finite cs K
  exact (isIndecomposableModule_nortonIdeal cs K I).isProjectiveCover_of_surjective
    (SubsetModule M K I) (nortonToSubsetModule cs K I) (nortonToSubsetModule_surjective cs K I)

/-- `nortonIdeal cs K I ≃ₗ nortonIdeal cs K J` as left modules if and only if `I = J`. -/
theorem nonempty_nortonIdeal_linearEquiv_iff {I J : Set B} :
    Nonempty (nortonIdeal cs K I ≃ₗ[ZeroHeckeAlgebra M K] nortonIdeal cs K J) ↔ I = J := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl _ _⟩⟩
  let eqHead := Submodule.Quotient.equiv
    (Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K I))
    (Module.jacobson (ZeroHeckeAlgebra M K) (nortonIdeal cs K J)) e
    (Module.map_jacobson_of_bijective (f := e.toLinearMap) e.bijective)
  exact (nonempty_subsetModule_linearEquiv_iff K).mp
    ⟨((nortonHeadLinearEquiv cs K I).symm.trans eqHead).trans (nortonHeadLinearEquiv cs K J)⟩

/-- **Classification of projective indecomposable modules**: over any field `K`, every finitely
generated projective indecomposable left `ZeroHeckeAlgebra M K`-module is isomorphic to
`nortonIdeal cs K I` (`P_I(K)`) for a unique subset `I : Set B`. -/
theorem existsUnique_nortonIdeal_linearEquiv (P : Type*) [AddCommGroup P]
    [Module (ZeroHeckeAlgebra M K) P] [Module.Finite (ZeroHeckeAlgebra M K) P]
    [Module.Projective (ZeroHeckeAlgebra M K) P]
    (hP : TauCeti.IsIndecomposableModule (ZeroHeckeAlgebra M K) P) :
    ∃! I : Set B, Nonempty (P ≃ₗ[ZeroHeckeAlgebra M K] nortonIdeal cs K I) := by
  classical
  have := isArtinianRing_of_finite cs K
  have : Finite B := CoxeterSystem.finite_index cs
  let _ := Fintype.ofFinite (Set B)
  obtain ⟨I, ⟨e⟩⟩ :=
    (completeOrthogonalIdempotents_nortonIdempotent cs K).exists_nonempty_linearEquiv_span_singleton
      (isPrimitiveIdempotent_nortonIdempotent cs K) P hP
  let eI := e.trans (LinearEquiv.ofEq _ _ (span_singleton_nortonIdempotent cs K I))
  exact ⟨I, ⟨eI⟩, fun J ⟨eJ⟩ ↦ ((nonempty_nortonIdeal_linearEquiv_iff cs K).mp
    ⟨eI.symm.trans eJ⟩).symm⟩

/-- `finrank K (nortonIdeal cs K I →ₗ V)` equals `finrank K ↥(nortonIdempotent cs K I • ⊤)`. -/
theorem finrank_hom_nortonIdeal_eq_finrank_range_smul (I : Set B) (V : Type*) [AddCommMonoid V]
    [Module K V] [Module (ZeroHeckeAlgebra M K) V] [IsScalarTower K (ZeroHeckeAlgebra M K) V] :
    Module.finrank K (nortonIdeal cs K I →ₗ[ZeroHeckeAlgebra M K] V) =
      Module.finrank K ↥(nortonIdempotent cs K I • (⊤ : Submodule K V)) :=
  (nortonIdealHomEquiv cs K I V).finrank_eq

/-- For any finite-dimensional left `ZeroHeckeAlgebra M K`-module `V`, the `K`-dimensions of
`Hom_{ℋ₀(M, K)}(P_I(K), V)` over all subsets `I ⊆ B` sum to `Module.finrank K V`. -/
theorem sum_finrank_hom_nortonIdeal [Fintype (Set B)] (V : Type*) [AddCommGroup V] [Module K V]
    [Module (ZeroHeckeAlgebra M K) V] [IsScalarTower K (ZeroHeckeAlgebra M K) V]
    [Module.Finite K V] :
    ∑ I : Set B, Module.finrank K (nortonIdeal cs K I →ₗ[ZeroHeckeAlgebra M K] V) =
      Module.finrank K V := by
  simp_rw [finrank_hom_nortonIdeal_eq_finrank_range_smul]
  exact (TauCeti.finrank_eq_sum_finrank_smul_top
    (completeOrthogonalIdempotents_nortonIdempotent cs K)).symm
end ProjectiveOverField

section TypeACompositionClassification
variable {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K]
/-- In type `A_{n - 1}` (`1 ≤ n`), compositions of `n` index the simple left modules of
`ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K` up to isomorphism via `compositionSubsetEquiv`. -/
theorem existsUnique_composition_subsetModule_linearEquiv (V : Type*) [AddCommGroup V]
    [Module (ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K) V]
    [IsSimpleModule (ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K) V] :
    ∃! c : Composition n, Nonempty (V ≃ₗ[ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K]
      SubsetModule (CoxeterMatrix.A (n - 1)) K (CoxeterSystem.compositionSubsetEquiv n hn c)) := by
  obtain ⟨I, hI, huniq⟩ := existsUnique_subsetModule_linearEquiv (TauCeti.permCoxeterSystem n) K V
  refine ⟨(CoxeterSystem.compositionSubsetEquiv n hn).symm I, ?_, fun c hc ↦ ?_⟩
  · dsimp only; rwa [Equiv.apply_symm_apply]
  · exact (CoxeterSystem.compositionSubsetEquiv n hn).injective (by simp [huniq _ hc])

/-- In type `A_{n - 1}` (`1 ≤ n`), compositions of `n` index the finitely generated projective
indecomposable left modules of `ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K` up to isomorphism via
`compositionSubsetEquiv`. -/
theorem existsUnique_composition_nortonIdeal_linearEquiv (P : Type*) [AddCommGroup P]
    [Module (ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K) P]
    [Module.Finite (ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K) P]
    [Module.Projective (ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K) P]
    (hP : TauCeti.IsIndecomposableModule (ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K) P) :
    ∃! c : Composition n, Nonempty (P ≃ₗ[ZeroHeckeAlgebra (CoxeterMatrix.A (n - 1)) K]
      nortonIdeal (TauCeti.permCoxeterSystem n) K
        (CoxeterSystem.compositionSubsetEquiv n hn c)) := by
  obtain ⟨I, hI, huniq⟩ := existsUnique_nortonIdeal_linearEquiv (TauCeti.permCoxeterSystem n) K P hP
  refine ⟨(CoxeterSystem.compositionSubsetEquiv n hn).symm I, ?_, fun c hc ↦ ?_⟩
  · dsimp only; rwa [Equiv.apply_symm_apply]
  · exact (CoxeterSystem.compositionSubsetEquiv n hn).injective (by simp [huniq _ hc])
end TypeACompositionClassification

section PermThreeJacobson
variable (K : Type*) [Field K]
/-- Over any field `K`, `finrank K J(ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) = 2`. -/
@[simp, grind =] theorem permThree_finrank_jacobson :
    Module.finrank K (Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)) = 2 := by
  let cs₃ := TauCeti.permCoxeterSystem 3
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  rw [finrank_jacobson cs₃ K, hcard, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

private lemma permThree_s1s0_ne_s0s1 :
    let cs₃ := TauCeti.permCoxeterSystem 3
    cs₃.simple 1 * cs₃.simple 0 ≠ cs₃.simple 0 * cs₃.simple 1 := by
  simp only [TauCeti.permCoxeterSystem_simple,
    TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; decide

private lemma permThree_mem_jacobson {i j : Fin 2}
    (hclass : CoxeterSystem.rightDescentClass (TauCeti.permCoxeterSystem 3) {i} =
      {(TauCeti.permCoxeterSystem 3).simple i,
       (TauCeti.permCoxeterSystem 3).simple j * (TauCeti.permCoxeterSystem 3).simple i}) :
    nortonElem (R := K) (TauCeti.permCoxeterSystem 3)
      ((TauCeti.permCoxeterSystem 3).simple j * (TauCeti.permCoxeterSystem 3).simple i) ∈
      Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) := by
  let cs₃ := TauCeti.permCoxeterSystem 3; rw [jacobson_eq_commutatorIdeal cs₃ K]
  have hdes : CoxeterSystem.rightDescentSet cs₃ (cs₃.simple j * cs₃.simple i) = {i} :=
    (CoxeterSystem.mem_rightDescentClass cs₃).mp (hclass ▸ Or.inr rfl)
  refine nortonElem_mem_commutatorIdeal_of_ne_descentMin cs₃ ?_
  rw [hdes, CoxeterSystem.descentMin_def, CoxeterSystem.parabolicLongestElement_singleton]
  exact fun h ↦ cs₃.simple_ne_one j (mul_right_cancel (h.trans (one_mul _).symm))

private noncomputable def permThreeJacobsonVec :
    Fin 2 → Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) :=
  let cs₃ := TauCeti.permCoxeterSystem 3
  ![⟨nortonElem cs₃ (cs₃.simple 1 * cs₃.simple 0),
      permThree_mem_jacobson K permThree_rightDescentClass_zero⟩,
    ⟨nortonElem cs₃ (cs₃.simple 0 * cs₃.simple 1),
      permThree_mem_jacobson K permThree_rightDescentClass_one⟩]

private lemma linearIndependent_coe_permThreeJacobsonVec : LinearIndependent K
    (fun i : Fin 2 ↦ (permThreeJacobsonVec K i : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)) := by
  let cs₃ := TauCeti.permCoxeterSystem 3
  let w : Fin 2 → Equiv.Perm (Fin 3) := ![cs₃.simple 1 * cs₃.simple 0, cs₃.simple 0 * cs₃.simple 1]
  have hw : Function.Injective w := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd h permThree_s1s0_ne_s0s1 |
        exact absurd h.symm permThree_s1s0_ne_s0s1
  have hfun : (fun i ↦ (permThreeJacobsonVec K i : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)) =
      fun i ↦ nortonElem cs₃ (w i) := by ext i; fin_cases i <;> rfl
  exact hfun ▸ (linearIndependent_nortonElem cs₃).comp w hw

private lemma range_coe_permThreeJacobsonVec :
    let cs₃ := TauCeti.permCoxeterSystem 3
    Set.range (fun i ↦ (permThreeJacobsonVec K i : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)) =
      {nortonElem cs₃ (cs₃.simple 1 * cs₃.simple 0),
       nortonElem cs₃ (cs₃.simple 0 * cs₃.simple 1)} := by
  intro cs₃; ext y; simp only [Set.mem_range, Fin.exists_fin_two, permThreeJacobsonVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

/-- Over any field `K`, `Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)` is the `K`-span of
`η_{s₁ s₀}` and `η_{s₀ s₁}`. -/
theorem permThree_jacobson_eq_span :
    let cs₃ := TauCeti.permCoxeterSystem 3
    (Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)).restrictScalars K =
      Submodule.span K {nortonElem (R := K) cs₃ (cs₃.simple 1 * cs₃.simple 0),
        nortonElem (R := K) cs₃ (cs₃.simple 0 * cs₃.simple 1)} := by
  intro cs₃; set J := (Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)).restrictScalars K
  have hle : Submodule.span K
      (Set.range fun i ↦ (permThreeJacobsonVec K i : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)) ≤
      J := Submodule.span_le.mpr <| by rintro _ ⟨i, rfl⟩; exact (permThreeJacobsonVec K i).2
  let _ : Module.Finite K (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) := moduleFinite_of_finite cs₃
  have : Module.Finite K J := Module.Finite.of_injective J.subtype J.injective_subtype
  have hdim : Module.finrank K (Submodule.span K
      (Set.range fun i ↦ (permThreeJacobsonVec K i : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K))) =
      Module.finrank K J := by
    rw [finrank_span_eq_card (linearIndependent_coe_permThreeJacobsonVec K), Fintype.card_fin]
    exact (permThree_finrank_jacobson K).symm
  rw [← range_coe_permThreeJacobsonVec K]; exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- Explicit `K`-basis `![η_{s₁ s₀}, η_{s₀ s₁}]` of `Ring.jacobson` in type `A₂`. -/
noncomputable def permThreeJacobsonBasis :
    Module.Basis (Fin 2) K (Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)) := by
  set J := (Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)).restrictScalars K
  have hli := LinearIndependent.of_comp J.subtype (linearIndependent_coe_permThreeJacobsonVec K)
  refine Module.Basis.mk hli fun x _ ↦ ?_
  have hx : (x : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) ∈
      (Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K)).restrictScalars K := x.2
  rw [permThree_jacobson_eq_span K, ← range_coe_permThreeJacobsonVec K] at hx
  have himg : J.subtype '' Set.range (permThreeJacobsonVec K) =
      Set.range fun i ↦ (permThreeJacobsonVec K i : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) :=
    Set.ext fun y ↦ ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩,
      by rintro ⟨i, rfl⟩; exact ⟨permThreeJacobsonVec K i, ⟨i, rfl⟩, rfl⟩⟩
  rw [← himg, ← Submodule.map_span] at hx; obtain ⟨z, hz, hzx⟩ := hx; exact Subtype.ext hzx ▸ hz

/-- The `0`-th vector of `permThreeJacobsonBasis K` coerces to `η_{s₁ s₀}`. -/
@[simp, grind =] theorem coe_permThreeJacobsonBasis_zero :
    (permThreeJacobsonBasis K 0 : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) =
      nortonElem (TauCeti.permCoxeterSystem 3)
        ((TauCeti.permCoxeterSystem 3).simple 1 * (TauCeti.permCoxeterSystem 3).simple 0) := by
  simp [permThreeJacobsonBasis, permThreeJacobsonVec]

/-- The `1`-st vector of `permThreeJacobsonBasis K` coerces to `η_{s₀ s₁}`. -/
@[simp, grind =] theorem coe_permThreeJacobsonBasis_one :
    (permThreeJacobsonBasis K 1 : ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) =
      nortonElem (TauCeti.permCoxeterSystem 3)
        ((TauCeti.permCoxeterSystem 3).simple 0 * (TauCeti.permCoxeterSystem 3).simple 1) := by
  simp [permThreeJacobsonBasis, permThreeJacobsonVec]

private lemma permThree_descentMax_singleton {i j : Fin 2}
    (hclass : CoxeterSystem.rightDescentClass (TauCeti.permCoxeterSystem 3) {i} =
      {(TauCeti.permCoxeterSystem 3).simple i,
       (TauCeti.permCoxeterSystem 3).simple j * (TauCeti.permCoxeterSystem 3).simple i}) :
    CoxeterSystem.descentMax (TauCeti.permCoxeterSystem 3) {i} =
      (TauCeti.permCoxeterSystem 3).simple j * (TauCeti.permCoxeterSystem 3).simple i := by
  let cs₃ := TauCeti.permCoxeterSystem 3
  rcases hclass ▸ CoxeterSystem.descentMax_mem_rightDescentClass cs₃ {i} with heq | heq
  · have hle := (CoxeterSystem.mem_rightDescentClass_iff_leftWeakLE cs₃).mp
      (show cs₃.simple j * cs₃.simple i ∈ CoxeterSystem.rightDescentClass cs₃ {i} from
        hclass ▸ Or.inr rfl)
    have h1 := cs₃.leftWeakLE_iff.mp hle.1
    have h2 := cs₃.leftWeakLE_iff.mp (heq ▸ hle.2)
    rw [CoxeterSystem.descentMin_def, CoxeterSystem.parabolicLongestElement_singleton,
      mul_inv_cancel_right, cs₃.length_simple, cs₃.length_simple] at h1
    rw [cs₃.length_simple] at h2; omega
  · exact heq

/-- Over any field `K`, `Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) ^ 2 = ⊥`. -/
theorem permThree_jacobson_sq_eq_bot :
    Ring.jacobson (ZeroHeckeAlgebra (CoxeterMatrix.A 2) K) ^ 2 = ⊥ := by
  let cs₃ := TauCeti.permCoxeterSystem 3
  rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one, eq_bot_iff,
    Ideal.mul_le]
  intro a ha b hb; rw [Submodule.mem_bot]
  have ha_comm : a ∈ commutatorIdeal (CoxeterMatrix.A 2) K :=
    (jacobson_eq_commutatorIdeal cs₃ K) ▸ ha
  have hb_span : b ∈ Submodule.span K {nortonElem (R := K) cs₃ (cs₃.simple 1 * cs₃.simple 0),
      nortonElem (R := K) cs₃ (cs₃.simple 0 * cs₃.simple 1)} := by
    rw [← permThree_jacobson_eq_span K]; exact hb
  clear hb; induction hb_span using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with rfl | rfl
    · rw [← permThree_descentMax_singleton permThree_rightDescentClass_zero]
      exact mul_nortonElem_descentMax_eq_zero_of_mem_commutatorIdeal cs₃ ha_comm {0}
    · rw [← permThree_descentMax_singleton permThree_rightDescentClass_one]
      exact mul_nortonElem_descentMax_eq_zero_of_mem_commutatorIdeal cs₃ ha_comm {1}
  | zero => exact mul_zero a
  | add _ _ _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c _ _ hx => rw [mul_smul_comm, hx, smul_zero]
end PermThreeJacobson
end ZeroHeckeAlgebra

end PaperLib
