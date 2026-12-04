/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.EqLocus
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.GradedCorrespondence.Basic

/-!
# Admissible Truncations, Total Lift Kernels, Joint Injectivity, and Fiber-Product Composition

For a module `U` over a semiring `R` with submodule family `𝒰 : ι → Submodule R U` and admissible
set `I : Set ι`, `PaperLib.DirectSum.admissibleSubmodule 𝒰 I = ⨆ i ∈ I, 𝒰 i` collects sums of
admissible pieces. Under `DirectSum.Decomposition 𝒰`, extending `(𝒰 i).subtype` on `I` and `0`
outside `I` defines the idempotent *admissible truncation projection*
`PaperLib.DirectSum.admissibleProj 𝒰 I : U →ₗ[R] U` whose semiring-level range is
`PaperLib.DirectSum.admissibleSubmodule 𝒰 I` and whose kernel is
`PaperLib.DirectSum.admissibleSubmodule 𝒰 Iᶜ`.

For `C : TauCeti.GradedCorrespondence 𝒰 𝒱 I J`, we establish right total lifts (`liftRightTotal`),
domain restriction (`monoAdmissible`), truncation and kernel/injectivity laws for `liftLeftTotal`
and `totalTransfer`, joint injectivity (`IsJointlyInjective`) with section uniqueness, round-trip
transfers, `totalTransferLinearEquiv`, and `ℤ`-module existence/non-existence witnesses on
`TauCeti.trivialGrading ℤ ℤ`, and fiber-product composition (`pullbackMiddle`, `pullbackComp`)
with Chapman–Kolmogorov expansion.

## Main definitions

* `PaperLib.DirectSum.admissibleSubmodule`, `PaperLib.DirectSum.admissibleProj`: the `I`-admissible
  submodule supremum and idempotent `R`-linear truncation projection on an internally decomposed
  module.
* `PaperLib.GradedCorrespondence.liftRightTotal`, `PaperLib.GradedCorrespondence.monoAdmissible`:
  total right lift extending admissible right sections by zero, and restriction of admissible sets.
* `PaperLib.GradedCorrespondence.IsJointlyInjective`,
  `PaperLib.GradedCorrespondence.totalTransferLinearEquiv`: joint injectivity of the paired span
  map `(C.left, C.right)` and bundled linear isomorphism for full-admissibility correspondences
  with injective legs.
* `PaperLib.GradedCorrespondence.pullbackMiddle`, `PaperLib.GradedCorrespondence.pullbackComp`:
  fiber-product middle submodule and composite correspondence along an internally decomposed
  intermediate module.

## Main results

* `PaperLib.DirectSum.decompose_admissibleProj`, `PaperLib.DirectSum.admissibleProj_idem`,
  `PaperLib.DirectSum.range_admissibleProj`, `PaperLib.DirectSum.ker_admissibleProj`,
  `PaperLib.DirectSum.mem_admissibleSubmodule_iff`, `PaperLib.DirectSum.admissibleProj_eq_self_iff`:
  semiring-level component, idempotence, image, kernel, fixed-point, and support characterizations
  of `admissibleProj`.
* `PaperLib.GradedCorrespondence.left_comp_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.ker_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.injective_liftLeftTotal_iff`,
  `PaperLib.GradedCorrespondence.left_comp_liftLeftTotal_univ`,
  `PaperLib.GradedCorrespondence.right_comp_liftRightTotal_univ`: truncation, kernel, and exact
  injectivity criteria for total lifts.
* `PaperLib.GradedCorrespondence.isJointlyInjective_symm_iff`,
  `PaperLib.GradedCorrespondence.isJointlyInjective_iff_ker_inf_eq_bot`,
  `PaperLib.GradedCorrespondence.eq_liftLeft_of_injective_left`,
  `PaperLib.GradedCorrespondence.symm_totalTransfer_comp_totalTransfer`,
  `PaperLib.GradedCorrespondence.exists_isJointlyInjective_trivialGrading_int`,
  `PaperLib.GradedCorrespondence.exists_not_isJointlyInjective_trivialGrading_int`: symmetry,
  ring-level kernel-intersection criterion, section uniqueness, round-trip transfer identities, and
  nontrivial `ℤ`-module witnesses.
* `PaperLib.GradedCorrespondence.pullbackComp_totalTransfer`,
  `PaperLib.GradedCorrespondence.symm_pullbackComp_totalTransfer`,
  `PaperLib.GradedCorrespondence.pullbackComp_transfer_eq_sum`,
  `PaperLib.GradedCorrespondence.pullbackComp_transfer_apply`: functoriality of total transfers
  and Chapman–Kolmogorov transfer expansion under fiber-product composition.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Springer, 2004,
  `doi:10.1007/b94904`.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag,
  ISBN 3-540-64243-9.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer,
  `doi:10.1007/978-1-4612-0525-8`.
* A. Facchini, *Module Theory: Endomorphism rings and direct sum decompositions in some classes
  of modules*, Birkhäuser, 1998, `doi:10.1007/978-3-0348-0303-8`.

## Tags

graded correspondence, direct sum, truncation projection, joint injectivity, fiber product
-/

public section

namespace PaperLib

namespace DirectSum

open _root_.DirectSum

section AdmissibleSubmodule

variable {R U ι : Type*} [Semiring R] [AddCommMonoid U] [Module R U]

/-- For an indexed family of submodules `𝒰 : ι → Submodule R U` and a set `I : Set ι` of
admissible degrees, the `I`-admissible submodule of `U` is the supremum `⨆ i ∈ I, 𝒰 i`. -/
def admissibleSubmodule (𝒰 : ι → Submodule R U) (I : Set ι) : Submodule R U := ⨆ i ∈ I, 𝒰 i

/-- Definitional unfolding of `PaperLib.DirectSum.admissibleSubmodule`. -/
theorem admissibleSubmodule_def (𝒰 : ι → Submodule R U) (I : Set ι) :
    admissibleSubmodule 𝒰 I = ⨆ i ∈ I, 𝒰 i := by rfl

@[simp]
theorem admissibleSubmodule_empty (𝒰 : ι → Submodule R U) :
    admissibleSubmodule 𝒰 (∅ : Set ι) = ⊥ := by simp [admissibleSubmodule_def]

@[simp]
theorem admissibleSubmodule_singleton (𝒰 : ι → Submodule R U) (i : ι) :
    admissibleSubmodule 𝒰 {i} = 𝒰 i := by simp [admissibleSubmodule_def]

/-- Every admissible piece `𝒰 i` (`i ∈ I`) is contained in
`PaperLib.DirectSum.admissibleSubmodule 𝒰 I`. -/
theorem le_admissibleSubmodule {𝒰 : ι → Submodule R U} {I : Set ι} {i : ι} (hi : i ∈ I) :
    𝒰 i ≤ admissibleSubmodule 𝒰 I := le_iSup₂ (f := fun k (_ : k ∈ I) ↦ 𝒰 k) i hi

/-- Any homogeneous element of degree `i ∈ I` belongs to
`PaperLib.DirectSum.admissibleSubmodule 𝒰 I`. -/
theorem mem_admissibleSubmodule_of_mem {𝒰 : ι → Submodule R U} {I : Set ι} {i : ι} {x : U}
    (hi : i ∈ I) (hx : x ∈ 𝒰 i) : x ∈ admissibleSubmodule 𝒰 I := le_admissibleSubmodule hi hx

/-- `PaperLib.DirectSum.admissibleSubmodule` is monotone in the set of admissible degrees. -/
@[gcongr]
theorem admissibleSubmodule_mono {𝒰 : ι → Submodule R U} {I I' : Set ι} (h : I ⊆ I') :
    admissibleSubmodule 𝒰 I ≤ admissibleSubmodule 𝒰 I' :=
  iSup₂_le fun _ hi ↦ le_admissibleSubmodule (h hi)

/-- Binary unions of admissible degree sets correspond to joins of admissible submodules. -/
theorem admissibleSubmodule_union (𝒰 : ι → Submodule R U) (I I' : Set ι) :
    admissibleSubmodule 𝒰 (I ∪ I') = admissibleSubmodule 𝒰 I ⊔ admissibleSubmodule 𝒰 I' := by
  rw [admissibleSubmodule_def, iSup_union, ← admissibleSubmodule_def, ← admissibleSubmodule_def]

/-- When `𝒰` forms an internal direct-sum decomposition of `U`, the `Set.univ`-admissible
submodule is the whole module `⊤`. -/
@[simp]
theorem admissibleSubmodule_univ_of_decomposition [DecidableEq ι]
    (𝒰 : ι → Submodule R U) [Decomposition 𝒰] : admissibleSubmodule 𝒰 Set.univ = ⊤ := by
  rw [admissibleSubmodule_def, iSup_univ]
  exact (Decomposition.isInternal 𝒰).submodule_iSup_eq_top

end AdmissibleSubmodule

section AdmissibleProj

variable {R U ι : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
  [DecidableEq ι] (𝒰 : ι → Submodule R U) [Decomposition 𝒰]

/-- For an internal direct-sum decomposition `𝒰 : ι → Submodule R U` and a set `I : Set ι` of
admissible degrees, `PaperLib.DirectSum.admissibleProj 𝒰 I : U →ₗ[R] U` is the unique `R`-linear
truncation projection acting as `(𝒰 i).subtype` on `𝒰 i` for `i ∈ I` and `0` on `𝒰 i` for
`i ∉ I`. -/
noncomputable def admissibleProj (I : Set ι) : U →ₗ[R] U := by
  classical
  exact homogeneousExtend 𝒰 (fun i ↦ if i ∈ I then (𝒰 i).subtype else 0)

/-- Characterization of `PaperLib.DirectSum.admissibleProj` as a homogeneous extension with an
explicit decidability instance for `· ∈ I`. -/
theorem admissibleProj_def (I : Set ι) [DecidablePred (· ∈ I)] :
    admissibleProj 𝒰 I = homogeneousExtend 𝒰 (fun i ↦ if i ∈ I then (𝒰 i).subtype else 0) := by
  classical
  rw [admissibleProj]
  congr 1; ext i a; split_ifs <;> rfl

/-- On a homogeneous element `x ∈ 𝒰 i`, `PaperLib.DirectSum.admissibleProj 𝒰 I` acts as the
identity when `i ∈ I` and vanishes when `i ∉ I`. -/
theorem admissibleProj_of_mem (I : Set ι) {i : ι} [Decidable (i ∈ I)] {x : U} (hx : x ∈ 𝒰 i) :
    admissibleProj 𝒰 I x = if i ∈ I then x else 0 := by
  classical
  rw [admissibleProj, homogeneousExtend_of_mem 𝒰 _ hx]
  split_ifs <;> rfl

@[simp, grind =]
theorem admissibleProj_coe_of_mem (I : Set ι) {i : ι} (a : 𝒰 i) (hi : i ∈ I) :
    admissibleProj 𝒰 I a = a := by
  classical
  rw [admissibleProj_of_mem 𝒰 I a.property, ite_eq_left hi]

@[simp, grind =]
theorem admissibleProj_coe_of_notMem (I : Set ι) {i : ι} (a : 𝒰 i) (hi : i ∉ I) :
    admissibleProj 𝒰 I a = 0 := by
  classical
  rw [admissibleProj_of_mem 𝒰 I a.property, ite_eq_right hi]

@[simp]
theorem admissibleProj_comp_subtype_of_mem (I : Set ι) {i : ι} (hi : i ∈ I) :
    (admissibleProj 𝒰 I).comp (𝒰 i).subtype = (𝒰 i).subtype :=
  LinearMap.ext fun a ↦ admissibleProj_coe_of_mem 𝒰 I a hi

@[simp]
theorem admissibleProj_comp_subtype_of_notMem (I : Set ι) {i : ι} (hi : i ∉ I) :
    (admissibleProj 𝒰 I).comp (𝒰 i).subtype = 0 :=
  LinearMap.ext fun a ↦ admissibleProj_coe_of_notMem 𝒰 I a hi

/-- Uniqueness characterization of `PaperLib.DirectSum.admissibleProj`: an `R`-linear endomorphism
of `U` equals `PaperLib.DirectSum.admissibleProj 𝒰 I` when it restricts to `(𝒰 i).subtype` for
`i ∈ I` and to `0` for `i ∉ I`. -/
theorem eq_admissibleProj (I : Set ι) (f : U →ₗ[R] U)
    (hpos : ∀ {i : ι}, i ∈ I → f.comp (𝒰 i).subtype = (𝒰 i).subtype)
    (hneg : ∀ {i : ι}, i ∉ I → f.comp (𝒰 i).subtype = 0) : f = admissibleProj 𝒰 I := by
  classical
  rw [admissibleProj_def]
  refine homogeneousExtend_unique 𝒰 _ f fun i ↦ ?_
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]; exact hpos hi
  · rw [ite_eq_right hi]; exact hneg hi

/-- Finite-support sum expansion of `PaperLib.DirectSum.admissibleProj 𝒰 I x` over homogeneous
components of `x`. -/
theorem admissibleProj_eq_sum (I : Set ι) [DecidablePred (· ∈ I)]
    [∀ i (a : 𝒰 i), Decidable (a ≠ 0)] (x : U) : admissibleProj 𝒰 I x =
      ∑ i ∈ (decompose 𝒰 x).support, if i ∈ I then (decompose 𝒰 x i : U) else 0 := by
  classical
  rw [admissibleProj_def, homogeneousExtend_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

/-- Homogeneous components of `PaperLib.DirectSum.admissibleProj 𝒰 I x` retain components in `I`
and annihilate components outside `I`. -/
theorem decompose_admissibleProj (I : Set ι) (x : U) (i : ι) [Decidable (i ∈ I)] :
    decompose 𝒰 (admissibleProj 𝒰 I x) i = if i ∈ I then decompose 𝒰 x i else 0 := by
  induction x using Decomposition.inductionOn 𝒰 with
  | zero => simp
  | @homogeneous k a =>
    by_cases hk : k ∈ I
    · rw [admissibleProj_coe_of_mem 𝒰 I a hk]
      by_cases hik : i = k
      · subst hik; rw [ite_eq_left hk]
      · have hzero : decompose 𝒰 (a : U) i = 0 :=
          Subtype.ext (decompose_of_mem_ne 𝒰 a.property (Ne.symm hik))
        rw [hzero, ite_self]
    · rw [admissibleProj_coe_of_notMem 𝒰 I a hk, decompose_zero, _root_.DirectSum.zero_apply]
      by_cases hi : i ∈ I
      · have hik : k ≠ i := fun h ↦ hk (h ▸ hi)
        rw [ite_eq_left hi]
        exact (Subtype.ext (decompose_of_mem_ne 𝒰 a.property hik)).symm
      · rw [ite_eq_right hi]
  | add x y hx hy =>
    rw [map_add, decompose_add, _root_.DirectSum.add_apply, hx, hy, decompose_add,
      _root_.DirectSum.add_apply]
    split_ifs <;> simp

@[simp]
theorem decompose_admissibleProj_of_mem (I : Set ι) (x : U) {i : ι} (hi : i ∈ I) :
    decompose 𝒰 (admissibleProj 𝒰 I x) i = decompose 𝒰 x i := by
  classical
  rw [decompose_admissibleProj 𝒰 I x i, ite_eq_left hi]

@[simp]
theorem decompose_admissibleProj_of_notMem (I : Set ι) (x : U) {i : ι} (hi : i ∉ I) :
    decompose 𝒰 (admissibleProj 𝒰 I x) i = 0 := by
  classical
  rw [decompose_admissibleProj 𝒰 I x i, ite_eq_right hi]

/-- Truncating to the empty degree set yields the zero endomorphism. -/
@[simp]
theorem admissibleProj_empty : admissibleProj 𝒰 (∅ : Set ι) = 0 :=
  (eq_admissibleProj 𝒰 ∅ 0 (fun hi ↦ hi.elim) fun _ ↦ LinearMap.zero_comp _).symm

/-- Truncating to all degrees yields the identity endomorphism. -/
@[simp]
theorem admissibleProj_univ : admissibleProj 𝒰 Set.univ = LinearMap.id :=
  (eq_admissibleProj 𝒰 Set.univ LinearMap.id (fun _ ↦ LinearMap.id_comp _)
    fun hi ↦ (hi (Set.mem_univ _)).elim).symm

/-- Composing two admissible truncation projections truncates to the intersection of their
admissible sets. -/
@[simp]
theorem admissibleProj_comp_admissibleProj (I I' : Set ι) :
    (admissibleProj 𝒰 I).comp (admissibleProj 𝒰 I') = admissibleProj 𝒰 (I ∩ I') := by
  apply eq_admissibleProj 𝒰 (I ∩ I')
  · intro i hi
    rw [LinearMap.comp_assoc, admissibleProj_comp_subtype_of_mem 𝒰 I' hi.2,
      admissibleProj_comp_subtype_of_mem 𝒰 I hi.1]
  · intro i hi
    by_cases hi' : i ∈ I'
    · rw [LinearMap.comp_assoc, admissibleProj_comp_subtype_of_mem 𝒰 I' hi',
        admissibleProj_comp_subtype_of_notMem 𝒰 I fun hI ↦ hi ⟨hI, hi'⟩]
    · rw [LinearMap.comp_assoc, admissibleProj_comp_subtype_of_notMem 𝒰 I' hi',
        LinearMap.comp_zero]

@[simp]
theorem admissibleProj_admissibleProj (I I' : Set ι) (x : U) :
    admissibleProj 𝒰 I (admissibleProj 𝒰 I' x) = admissibleProj 𝒰 (I ∩ I') x :=
  DFunLike.congr_fun (admissibleProj_comp_admissibleProj 𝒰 I I') x

/-- Every admissible truncation projection is idempotent. -/
theorem admissibleProj_idem (I : Set ι) :
    (admissibleProj 𝒰 I).comp (admissibleProj 𝒰 I) = admissibleProj 𝒰 I := by
  rw [admissibleProj_comp_admissibleProj, Set.inter_self]

/-- Any two admissible truncation projections commute in `Module.End R U`. -/
theorem commute_admissibleProj (I I' : Set ι) :
    Commute (admissibleProj 𝒰 I) (admissibleProj 𝒰 I') := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    admissibleProj_comp_admissibleProj, admissibleProj_comp_admissibleProj, Set.inter_comm]

/-- Without assuming additive inverses in `R` or `U`, every element of
`PaperLib.DirectSum.admissibleSubmodule 𝒰 I` is fixed by
`PaperLib.DirectSum.admissibleProj 𝒰 I`. -/
theorem admissibleProj_eq_self_of_mem {I : Set ι} {x : U} (hx : x ∈ admissibleSubmodule 𝒰 I) :
    admissibleProj 𝒰 I x = x := by
  have hle : admissibleSubmodule 𝒰 I ≤ LinearMap.eqLocus (admissibleProj 𝒰 I) LinearMap.id :=
    iSup₂_le fun i hi a ha ↦ admissibleProj_coe_of_mem 𝒰 I ⟨a, ha⟩ hi
  exact hle hx

/-- Semiring-level fixed-point characterization: `PaperLib.DirectSum.admissibleProj 𝒰 I x = x` if
and only if `x ∈ PaperLib.DirectSum.admissibleSubmodule 𝒰 I`. -/
theorem admissibleProj_eq_self_iff (I : Set ι) (x : U) :
    admissibleProj 𝒰 I x = x ↔ x ∈ admissibleSubmodule 𝒰 I := by
  refine ⟨fun h ↦ ?_, admissibleProj_eq_self_of_mem 𝒰⟩
  classical
  have hsupp : ∀ i, decompose 𝒰 x i ≠ 0 → i ∈ I := fun i hne ↦ by
    by_contra hi
    exact hne (by rw [← h, decompose_admissibleProj_of_notMem 𝒰 I x hi])
  rw [← sum_support_decompose 𝒰 x]
  exact Submodule.sum_mem _ fun i hi ↦
    mem_admissibleSubmodule_of_mem (hsupp i (DFinsupp.mem_support_iff.mp hi))
      (decompose 𝒰 x i).property

/-- Semiring-level support characterization: `x ∈ PaperLib.DirectSum.admissibleSubmodule 𝒰 I` if
and only if every nonzero homogeneous component of `x` has degree in `I`. -/
theorem mem_admissibleSubmodule_iff (I : Set ι) (x : U) :
    x ∈ admissibleSubmodule 𝒰 I ↔ ∀ i, decompose 𝒰 x i ≠ 0 → i ∈ I := by
  refine ⟨fun hx i hne ↦ ?_, fun hsupp ↦ ?_⟩
  · by_contra hi
    exact hne (by rw [← admissibleProj_eq_self_of_mem 𝒰 hx,
      decompose_admissibleProj_of_notMem 𝒰 I x hi])
  · classical
    rw [← sum_support_decompose 𝒰 x]
    exact Submodule.sum_mem _ fun i hi ↦
      mem_admissibleSubmodule_of_mem (hsupp i (DFinsupp.mem_support_iff.mp hi))
        (decompose 𝒰 x i).property

/-- `PaperLib.DirectSum.admissibleProj 𝒰 I x = x` if and only if every nonzero homogeneous
component of `x` lies in `I`. -/
theorem admissibleProj_eq_self_iff_support (I : Set ι) (x : U) :
    admissibleProj 𝒰 I x = x ↔ ∀ i, decompose 𝒰 x i ≠ 0 → i ∈ I :=
  (admissibleProj_eq_self_iff 𝒰 I x).trans (mem_admissibleSubmodule_iff 𝒰 I x)

/-- Without assuming additive inverses in `R` or `U`, the range of
`PaperLib.DirectSum.admissibleProj 𝒰 I` is `PaperLib.DirectSum.admissibleSubmodule 𝒰 I`. -/
@[simp]
theorem range_admissibleProj (I : Set ι) :
    LinearMap.range (admissibleProj 𝒰 I) = admissibleSubmodule 𝒰 I := by
  refine le_antisymm ?_ fun x hx ↦ ⟨x, admissibleProj_eq_self_of_mem 𝒰 hx⟩
  rintro _ ⟨x, rfl⟩
  refine (admissibleProj_eq_self_iff 𝒰 I _).mp ?_
  rw [admissibleProj_admissibleProj, Set.inter_self]

/-- `PaperLib.DirectSum.admissibleProj 𝒰 I x = 0` if and only if every homogeneous component of
`x` in `I` vanishes. -/
theorem admissibleProj_eq_zero_iff (I : Set ι) (x : U) :
    admissibleProj 𝒰 I x = 0 ↔ ∀ i ∈ I, decompose 𝒰 x i = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · rw [← decompose_admissibleProj_of_mem 𝒰 I x hi, h, decompose_zero, _root_.DirectSum.zero_apply]
  · classical
    rw [admissibleProj_eq_sum 𝒰 I x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, h i hi, ZeroMemClass.coe_zero]
    · rw [ite_eq_right hi]

/-- Without assuming additive inverses in `R` or `U`, the kernel of
`PaperLib.DirectSum.admissibleProj 𝒰 I` is the complementary admissible submodule
`PaperLib.DirectSum.admissibleSubmodule 𝒰 Iᶜ`. -/
@[simp]
theorem ker_admissibleProj (I : Set ι) :
    LinearMap.ker (admissibleProj 𝒰 I) = admissibleSubmodule 𝒰 Iᶜ := by
  ext x
  rw [LinearMap.mem_ker, admissibleProj_eq_zero_iff, mem_admissibleSubmodule_iff]
  exact ⟨fun h i hne hiI ↦ hne (h i hiI), fun h i hiI ↦ Classical.not_not.mp fun hne ↦ h i hne hiI⟩

/-- `PaperLib.DirectSum.admissibleProj 𝒰 I x = 0` if and only if
`x ∈ PaperLib.DirectSum.admissibleSubmodule 𝒰 Iᶜ`. -/
theorem admissibleProj_eq_zero_iff_mem_compl (I : Set ι) (x : U) :
    admissibleProj 𝒰 I x = 0 ↔ x ∈ admissibleSubmodule 𝒰 Iᶜ := by
  rw [← LinearMap.mem_ker, ker_admissibleProj]

end AdmissibleProj

end DirectSum

section GradedCorrespondence

open TauCeti
open TauCeti.GradedCorrespondence

namespace GradedCorrespondence

section Semiring

variable {R B U V ι κ : Type*} [Semiring R]
  [AddCommMonoid B] [Module R B] [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V} {I : Set ι} {J : Set κ}

section LiftRightTotal

variable [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]
  (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)

/-- Extend all chosen admissible right lifts of a graded correspondence `C` to a single `R`-linear
map `V →ₗ[R] B`, vanishing on inadmissible homogeneous pieces. -/
noncomputable def liftRightTotal : V →ₗ[R] B := C.symm.liftLeftTotal

/-- Definitional unfolding of `PaperLib.GradedCorrespondence.liftRightTotal`. -/
theorem liftRightTotal_def : liftRightTotal C = C.symm.liftLeftTotal := by rfl

/-- The left total lift of `C.symm` equals the right total lift of `C`. -/
theorem symm_liftLeftTotal : C.symm.liftLeftTotal = liftRightTotal C := by rfl

/-- On a homogeneous right input `c ∈ 𝒱 j`, `liftRightTotal C` agrees with `C.liftRight` when
`j ∈ J` and vanishes when `j ∉ J`. -/
theorem liftRightTotal_of_mem {j : κ} [Decidable (j ∈ J)] {c : V} (hc : c ∈ 𝒱 j) :
    liftRightTotal C c = if hj : j ∈ J then C.liftRight ⟨j, hj⟩ ⟨c, hc⟩ else 0 := by
  simpa only [symm_liftLeftTotal, symm_liftLeft] using C.symm.liftLeftTotal_of_mem hc

@[simp]
theorem liftRightTotal_coe (j : J) (c : 𝒱 j) : liftRightTotal C c = C.liftRight j c := by
  simpa only [symm_liftLeftTotal, symm_liftLeft] using C.symm.liftLeftTotal_coe j c

/-- An inadmissible homogeneous right input has zero right total lift. -/
theorem liftRightTotal_of_notMem {j : κ} (hj : j ∉ J) {c : V} (hc : c ∈ 𝒱 j) :
    liftRightTotal C c = 0 := by
  simpa only [symm_liftLeftTotal] using C.symm.liftLeftTotal_of_not_mem hj hc

@[simp]
theorem liftRightTotal_coe_of_notMem {j : κ} (c : 𝒱 j) (hj : j ∉ J) :
    liftRightTotal C c = 0 := by
  simpa only [symm_liftLeftTotal] using C.symm.liftLeftTotal_coe_of_not_mem c hj

@[simp]
theorem liftRightTotal_comp_subtype (j : J) :
    (liftRightTotal C).comp (𝒱 j).subtype = C.liftRight j := by
  simpa only [symm_liftLeftTotal, symm_liftLeft] using C.symm.liftLeftTotal_comp_subtype j

/-- Finite-support sum expansion of `liftRightTotal C c` over homogeneous components of `c`. -/
theorem liftRightTotal_eq_sum [DecidablePred (· ∈ J)] [∀ j (c : 𝒱 j), Decidable (c ≠ 0)] (c : V) :
    liftRightTotal C c = ∑ j ∈ (_root_.DirectSum.decompose 𝒱 c).support,
      if hj : j ∈ J then C.liftRight ⟨j, hj⟩ (_root_.DirectSum.decompose 𝒱 c j) else 0 := by
  simpa only [symm_liftLeftTotal, symm_liftLeft] using C.symm.liftLeftTotal_eq_sum c

/-- Projecting `liftRightTotal C c` along `C.right` on `c ∈ 𝒱 j` retains `c` when `j ∈ J` and
yields `0` when `j ∉ J`. -/
theorem right_liftRightTotal_of_mem {j : κ} [Decidable (j ∈ J)] {c : V} (hc : c ∈ 𝒱 j) :
    C.right (liftRightTotal C c) = if j ∈ J then c else 0 := by
  simpa only [symm_left, symm_liftLeftTotal] using C.symm.left_liftLeftTotal_of_mem hc

/-- `liftRightTotal C` is a section of `C.right` on any element supported in `J`. -/
theorem right_liftRightTotal_of_support (c : V)
    (hc : ∀ j, _root_.DirectSum.decompose 𝒱 c j ≠ 0 → j ∈ J) :
    C.right (liftRightTotal C c) = c := by
  simpa only [symm_left, symm_liftLeftTotal] using C.symm.left_liftLeftTotal_of_support c hc

/-- Uniqueness characterization of `liftRightTotal C` via its restrictions to homogeneous pieces
`𝒱 j`. -/
theorem eq_liftRightTotal (g : V →ₗ[R] B)
    (hpos : ∀ j : J, g.comp (𝒱 j).subtype = C.liftRight j)
    (hneg : ∀ j, j ∉ J → g.comp (𝒱 j).subtype = 0) : g = liftRightTotal C := by
  rw [liftRightTotal_def]
  exact C.symm.eq_liftLeftTotal g (fun j ↦ by simpa only [symm_liftLeft] using hpos j) hneg

/-- Following `liftRightTotal C` by `C.left` recovers the opposite total transfer
`C.symm.totalTransfer : V →ₗ[R] U`. -/
theorem left_comp_liftRightTotal : C.left.comp (liftRightTotal C) = C.symm.totalTransfer := by
  ext c
  rw [LinearMap.comp_apply, C.symm.totalTransfer_apply, symm_right, symm_liftLeftTotal]

end LiftRightTotal

@[simp]
theorem symm_liftRightTotal [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) : liftRightTotal C.symm = C.liftLeftTotal := by
  rw [liftRightTotal_def, symm_symm]

section MonoAdmissible

variable {I' : Set ι} {J' : Set κ} (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
  (hI : I' ⊆ I) (hJ : J' ⊆ J)

/-- Restrict the admissible degree sets of a graded correspondence along subset inclusions
`I' ⊆ I` and `J' ⊆ J`, keeping the same middle module and legs while restricting the chosen
homogeneous lifts. -/
def monoAdmissible : GradedCorrespondence (B := B) 𝒰 𝒱 I' J' where
  left := C.left
  right := C.right
  liftLeft i := C.liftLeft ⟨i, hI i.property⟩
  liftRight j := C.liftRight ⟨j, hJ j.property⟩
  left_liftLeft i := C.left_liftLeft ⟨i, hI i.property⟩
  right_liftRight j := C.right_liftRight ⟨j, hJ j.property⟩

@[simp]
theorem monoAdmissible_left : (monoAdmissible C hI hJ).left = C.left := by rfl

@[simp]
theorem monoAdmissible_right : (monoAdmissible C hI hJ).right = C.right := by rfl

@[simp]
theorem monoAdmissible_liftLeft (i : I') :
    (monoAdmissible C hI hJ).liftLeft i = C.liftLeft ⟨i, hI i.property⟩ := by rfl

@[simp]
theorem monoAdmissible_liftRight (j : J') :
    (monoAdmissible C hI hJ).liftRight j = C.liftRight ⟨j, hJ j.property⟩ := by rfl

@[simp]
theorem monoAdmissible_rfl : monoAdmissible C Set.Subset.rfl Set.Subset.rfl = C := by rfl

/-- Restricting admissible sets twice agrees with restricting along the composed inclusions. -/
theorem monoAdmissible_monoAdmissible {I'' : Set ι} {J'' : Set κ}
    (hI' : I'' ⊆ I') (hJ' : J'' ⊆ J') :
    monoAdmissible (monoAdmissible C hI hJ) hI' hJ' =
      monoAdmissible C (hI'.trans hI) (hJ'.trans hJ) := by rfl

/-- Reversing legs commutes with admissibility domain restriction. -/
@[simp]
theorem symm_monoAdmissible :
    (monoAdmissible C hI hJ).symm = monoAdmissible C.symm hJ hI := by ext <;> simp

@[simp]
theorem monoAdmissible_transfer [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]
    (i : I') (j : κ) :
    (monoAdmissible C hI hJ).transfer i j = C.transfer ⟨i, hI i.property⟩ j := by
  ext a; rw [transfer_apply, monoAdmissible_right, monoAdmissible_liftLeft, transfer_apply]

/-- Restricting admissible sets preserves each remaining homogeneous transfer. -/
theorem monoAdmissible_transfer_apply [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]
    (i : I') (j : κ) (a : 𝒰 i) :
    (monoAdmissible C hI hJ).transfer i j a = C.transfer ⟨i, hI i.property⟩ j a := by
  rw [monoAdmissible_transfer]

/-- Restricting the left admissible set to `I' ⊆ I` precomposes `C.liftLeftTotal` with the
truncation projection `PaperLib.DirectSum.admissibleProj 𝒰 I'`. -/
theorem monoAdmissible_liftLeftTotal [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰] :
    (monoAdmissible C hI hJ).liftLeftTotal =
      C.liftLeftTotal.comp (DirectSum.admissibleProj 𝒰 I') := by
  symm
  apply (monoAdmissible C hI hJ).eq_liftLeftTotal
  · intro i; ext a
    simp only [LinearMap.comp_apply, Submodule.subtype_apply,
      DirectSum.admissibleProj_coe_of_mem 𝒰 I' a i.property, monoAdmissible_liftLeft]
    exact C.liftLeftTotal_coe ⟨i, hI i.property⟩ a
  · intro i hi; ext a
    simp [DirectSum.admissibleProj_coe_of_notMem 𝒰 I' a hi]

/-- Restricting the left admissible set to `I' ⊆ I` precomposes `C.totalTransfer` with
`PaperLib.DirectSum.admissibleProj 𝒰 I'`. -/
theorem monoAdmissible_totalTransfer [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰] :
    (monoAdmissible C hI hJ).totalTransfer =
      C.totalTransfer.comp (DirectSum.admissibleProj 𝒰 I') := by
  ext x
  rw [totalTransfer_apply, monoAdmissible_right, monoAdmissible_liftLeftTotal,
    LinearMap.comp_apply, LinearMap.comp_apply, totalTransfer_apply]

end MonoAdmissible

section TruncationAndKer

variable [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]

section ArbitrarySet

variable (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)

/-- Composing the left leg `C.left` with the total left lift `C.liftLeftTotal` yields the
admissible truncation projection `PaperLib.DirectSum.admissibleProj 𝒰 I`. -/
theorem left_comp_liftLeftTotal :
    C.left.comp C.liftLeftTotal = DirectSum.admissibleProj 𝒰 I := by
  apply DirectSum.eq_admissibleProj 𝒰 I
  · intro i hi; ext a
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [C.liftLeftTotal_coe ⟨i, hi⟩ a, C.left_liftLeft_apply]
  · intro i hi; ext a
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
    rw [C.liftLeftTotal_coe_of_not_mem a hi, map_zero]

/-- Pointwise evaluation of `left_comp_liftLeftTotal`: `C.left (C.liftLeftTotal x)` equals the
`I`-admissible truncation `PaperLib.DirectSum.admissibleProj 𝒰 I x`. -/
theorem left_liftLeftTotal_apply (x : U) :
    C.left (C.liftLeftTotal x) = DirectSum.admissibleProj 𝒰 I x :=
  DFunLike.congr_fun (left_comp_liftLeftTotal C) x

/-- Precomposing `C.liftLeftTotal` with `PaperLib.DirectSum.admissibleProj 𝒰 I` leaves
`C.liftLeftTotal` unchanged. -/
@[simp]
theorem liftLeftTotal_comp_admissibleProj :
    C.liftLeftTotal.comp (DirectSum.admissibleProj 𝒰 I) = C.liftLeftTotal := by
  apply C.eq_liftLeftTotal
  · intro i
    rw [LinearMap.comp_assoc, DirectSum.admissibleProj_comp_subtype_of_mem 𝒰 I i.property,
      C.liftLeftTotal_comp_subtype]
  · intro i hi
    rw [LinearMap.comp_assoc, DirectSum.admissibleProj_comp_subtype_of_notMem 𝒰 I hi,
      LinearMap.comp_zero]

@[simp]
theorem liftLeftTotal_admissibleProj_apply (x : U) :
    C.liftLeftTotal (DirectSum.admissibleProj 𝒰 I x) = C.liftLeftTotal x :=
  DFunLike.congr_fun (liftLeftTotal_comp_admissibleProj C) x

/-- Generalized inverse law `C.liftLeftTotal ∘ₗ (C.left ∘ₗ C.liftLeftTotal) = C.liftLeftTotal`
for the left total lift. -/
theorem liftLeftTotal_comp_left_comp_liftLeftTotal :
    C.liftLeftTotal.comp (C.left.comp C.liftLeftTotal) = C.liftLeftTotal := by
  rw [left_comp_liftLeftTotal, liftLeftTotal_comp_admissibleProj]

/-- Precomposing `C.totalTransfer` with `PaperLib.DirectSum.admissibleProj 𝒰 I` leaves
`C.totalTransfer` unchanged. -/
@[simp]
theorem totalTransfer_comp_admissibleProj :
    C.totalTransfer.comp (DirectSum.admissibleProj 𝒰 I) = C.totalTransfer := by
  ext x
  rw [LinearMap.comp_apply, totalTransfer_apply, liftLeftTotal_admissibleProj_apply,
    ← totalTransfer_apply]

@[simp]
theorem totalTransfer_admissibleProj_apply (x : U) :
    C.totalTransfer (DirectSum.admissibleProj 𝒰 I x) = C.totalTransfer x :=
  DFunLike.congr_fun (totalTransfer_comp_admissibleProj C) x

/-- On an admissible homogeneous input `a : 𝒰 i` (`i : I`), `C.totalTransfer a` equals
`C.right (C.liftLeft i a)`. -/
theorem totalTransfer_coe (i : I) (a : 𝒰 i) :
    C.totalTransfer a = C.right (C.liftLeft i a) := by
  rw [totalTransfer_apply, C.liftLeftTotal_coe i a]

/-- On an inadmissible homogeneous input `a : 𝒰 i` (`i ∉ I`), `C.totalTransfer a` vanishes. -/
theorem totalTransfer_coe_of_notMem {i : ι} (a : 𝒰 i) (hi : i ∉ I) :
    C.totalTransfer a = 0 := by
  rw [totalTransfer_apply, C.liftLeftTotal_coe_of_not_mem a hi, map_zero]

/-- Without assuming additive inverses in `R`, `B`, or `U`, the kernel of `C.liftLeftTotal` is
the complementary admissible submodule `PaperLib.DirectSum.admissibleSubmodule 𝒰 Iᶜ`. -/
theorem ker_liftLeftTotal :
    LinearMap.ker C.liftLeftTotal = DirectSum.admissibleSubmodule 𝒰 Iᶜ := by
  refine le_antisymm (fun x hx ↦ ?_)
    (iSup₂_le fun i hi a ha ↦ LinearMap.mem_ker.mpr (C.liftLeftTotal_of_not_mem hi ha))
  rw [← DirectSum.ker_admissibleProj 𝒰 I, LinearMap.mem_ker, ← left_liftLeftTotal_apply C,
    LinearMap.mem_ker.mp hx, map_zero]

/-- Exact semiring-level injectivity criterion: `C.liftLeftTotal : U →ₗ[R] B` is injective if and
only if every inadmissible homogeneous piece `𝒰 i` (`i ∉ I`) is trivial. -/
theorem injective_liftLeftTotal_iff :
    Function.Injective C.liftLeftTotal ↔ ∀ i, i ∉ I → 𝒰 i = ⊥ := by
  constructor
  · intro hinj i hi
    rw [eq_bot_iff]
    intro a ha
    rw [Submodule.mem_bot]
    exact hinj (by rw [C.liftLeftTotal_of_not_mem hi ha, map_zero])
  · intro hbot x y hxy
    have hproj : DirectSum.admissibleProj 𝒰 I x = DirectSum.admissibleProj 𝒰 I y := by
      rw [← left_liftLeftTotal_apply C, ← left_liftLeftTotal_apply C, hxy]
    apply (_root_.DirectSum.decomposeLinearEquiv 𝒰).injective
    ext i
    change ((_root_.DirectSum.decompose 𝒰 x i : 𝒰 i) : U) =
      ((_root_.DirectSum.decompose 𝒰 y i : 𝒰 i) : U)
    by_cases hi : i ∈ I
    · have hdecomp : _root_.DirectSum.decompose 𝒰 (DirectSum.admissibleProj 𝒰 I x) i =
          _root_.DirectSum.decompose 𝒰 (DirectSum.admissibleProj 𝒰 I y) i := by rw [hproj]
      rw [DirectSum.decompose_admissibleProj_of_mem 𝒰 I x hi,
        DirectSum.decompose_admissibleProj_of_mem 𝒰 I y hi] at hdecomp
      exact congrArg Subtype.val hdecomp
    · have hx0 : (_root_.DirectSum.decompose 𝒰 x i : U) = 0 := by
        simpa using (hbot i hi ▸ (_root_.DirectSum.decompose 𝒰 x i).property :
          (_root_.DirectSum.decompose 𝒰 x i : U) ∈ (⊥ : Submodule R U))
      have hy0 : (_root_.DirectSum.decompose 𝒰 y i : U) = 0 := by
        simpa using (hbot i hi ▸ (_root_.DirectSum.decompose 𝒰 y i).property :
          (_root_.DirectSum.decompose 𝒰 y i : U) ∈ (⊥ : Submodule R U))
      exact hx0.trans hy0.symm

end ArbitrarySet

/-- When all left degrees are admissible (`I = Set.univ`), `C.left ∘ₗ C.liftLeftTotal = id`. -/
theorem left_comp_liftLeftTotal_univ (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ J) :
    C.left.comp C.liftLeftTotal = LinearMap.id := by
  rw [left_comp_liftLeftTotal, DirectSum.admissibleProj_univ]

/-- When all left degrees are admissible (`I = Set.univ`), `C.liftLeftTotal` is injective. -/
theorem injective_liftLeftTotal_univ (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ J) :
    Function.Injective C.liftLeftTotal :=
  Function.LeftInverse.injective (DFunLike.congr_fun (left_comp_liftLeftTotal_univ C))

/-- When all left degrees are admissible (`I = Set.univ`), `C.left` is surjective. -/
theorem surjective_left_univ (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ J) :
    Function.Surjective C.left :=
  Function.RightInverse.surjective (DFunLike.congr_fun (left_comp_liftLeftTotal_univ C))

end TruncationAndKer

section TruncationRight

variable [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]

section ArbitrarySetRight

variable (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)

@[simp]
theorem right_comp_liftRightTotal :
    C.right.comp (liftRightTotal C) = DirectSum.admissibleProj 𝒱 J := by
  simpa only [symm_left, symm_liftLeftTotal] using left_comp_liftLeftTotal C.symm

@[simp]
theorem right_liftRightTotal_apply (y : V) :
    C.right (liftRightTotal C y) = DirectSum.admissibleProj 𝒱 J y :=
  DFunLike.congr_fun (right_comp_liftRightTotal C) y

@[simp]
theorem liftRightTotal_comp_admissibleProj :
    (liftRightTotal C).comp (DirectSum.admissibleProj 𝒱 J) = liftRightTotal C := by
  simpa only [symm_liftLeftTotal] using liftLeftTotal_comp_admissibleProj C.symm

@[simp]
theorem ker_liftRightTotal :
    LinearMap.ker (liftRightTotal C) = DirectSum.admissibleSubmodule 𝒱 Jᶜ := by
  simpa only [symm_liftLeftTotal] using ker_liftLeftTotal C.symm

/-- Exact semiring-level injectivity criterion for `liftRightTotal C : V →ₗ[R] B`. -/
theorem injective_liftRightTotal_iff :
    Function.Injective (liftRightTotal C) ↔ ∀ j, j ∉ J → 𝒱 j = ⊥ := by
  simpa only [symm_liftLeftTotal] using injective_liftLeftTotal_iff C.symm

end ArbitrarySetRight

/-- When every target degree is admissible (`J = Set.univ`), `liftRightTotal C` is a global right
inverse to `C.right`. -/
theorem right_comp_liftRightTotal_univ (C : GradedCorrespondence (B := B) 𝒰 𝒱 I Set.univ) :
    C.right.comp (liftRightTotal C) = LinearMap.id := by
  rw [right_comp_liftRightTotal, DirectSum.admissibleProj_univ]

/-- When every target degree is admissible (`J = Set.univ`), `liftRightTotal C` is injective. -/
theorem injective_liftRightTotal_univ (C : GradedCorrespondence (B := B) 𝒰 𝒱 I Set.univ) :
    Function.Injective (liftRightTotal C) :=
  Function.LeftInverse.injective (DFunLike.congr_fun (right_comp_liftRightTotal_univ C))

/-- When every target degree is admissible (`J = Set.univ`), the right leg `C.right` is
surjective. -/
theorem surjective_right_univ (C : GradedCorrespondence (B := B) 𝒰 𝒱 I Set.univ) :
    Function.Surjective C.right :=
  Function.RightInverse.surjective (DFunLike.congr_fun (right_comp_liftRightTotal_univ C))

end TruncationRight

section JointInjectivity

section BasicJointInjectivity

variable (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)

/-- A graded correspondence `C` is *jointly injective* if `C.left.prod C.right` is injective. -/
def IsJointlyInjective : Prop := Function.Injective (C.left.prod C.right)

/-- Definitional unfolding of `PaperLib.GradedCorrespondence.IsJointlyInjective`. -/
theorem isJointlyInjective_def :
    IsJointlyInjective C = Function.Injective (C.left.prod C.right) := by rfl

/-- Elementwise characterization of joint injectivity: two middle elements with the same left and
right images are equal. -/
theorem isJointlyInjective_iff :
    IsJointlyInjective C ↔ ∀ ⦃b₁ b₂ : B⦄, C.left b₁ = C.left b₂ → C.right b₁ = C.right b₂ →
      b₁ = b₂ := by
  rw [isJointlyInjective_def]
  exact ⟨fun h _ _ hL hR ↦ h (Prod.ext hL hR),
    fun h _ _ hLR ↦ h (congrArg Prod.fst hLR) (congrArg Prod.snd hLR)⟩

/-- Joint injectivity is invariant under reversing the two legs of a graded correspondence. -/
@[grind =]
theorem isJointlyInjective_symm_iff :
    IsJointlyInjective C.symm ↔ IsJointlyInjective C := by
  simp only [isJointlyInjective_iff, symm_left, symm_right]
  exact ⟨fun h _ _ hL hR ↦ h hR hL, fun h _ _ hR hL ↦ h hL hR⟩

/-- Joint injectivity is invariant under restricting the admissible degree sets. -/
@[grind =]
theorem isJointlyInjective_monoAdmissible_iff {I' : Set ι} {J' : Set κ}
    (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    IsJointlyInjective (monoAdmissible C hI hJ) ↔ IsJointlyInjective C := by
  simp only [isJointlyInjective_iff, monoAdmissible_left, monoAdmissible_right]

/-- Injectivity of the left leg implies joint injectivity of the correspondence. -/
theorem isJointlyInjective_of_injective_left (hleft : Function.Injective C.left) :
    IsJointlyInjective C := (isJointlyInjective_iff C).mpr fun _ _ hL _ ↦ hleft hL

/-- Injectivity of the right leg implies joint injectivity of the correspondence. -/
theorem isJointlyInjective_of_injective_right (hright : Function.Injective C.right) :
    IsJointlyInjective C := (isJointlyInjective_iff C).mpr fun _ _ _ hR ↦ hright hR

/-- When `C.left` is injective, `C.liftLeft i` is the unique linear section of `C.left` on `𝒰 i`.
-/
theorem eq_liftLeft_of_injective_left (hleft : Function.Injective C.left) (i : I)
    (f : 𝒰 i →ₗ[R] B) (hf : C.left.comp f = (𝒰 i).subtype) : f = C.liftLeft i :=
  LinearMap.ext fun a ↦ hleft <| by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, C.left_liftLeft_apply] using
      DFunLike.congr_fun hf a

/-- When `C.right` is injective, `C.liftRight j` is the unique section of `C.right` on `𝒱 j`. -/
theorem eq_liftRight_of_injective_right (hright : Function.Injective C.right) (j : J)
    (g : 𝒱 j →ₗ[R] B) (hg : C.right.comp g = (𝒱 j).subtype) : g = C.liftRight j :=
  LinearMap.ext fun c ↦ hright <| by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, C.right_liftRight_apply] using
      DFunLike.congr_fun hg c

/-- Under `Function.Injective C.left`, `C.liftLeftTotal` recovers `b` when `C.left b` is
`I`-admissible. -/
theorem liftLeftTotal_left_of_mem_admissibleSubmodule [DecidableEq ι]
    [_root_.DirectSum.Decomposition 𝒰] (hleft : Function.Injective C.left) {b : B}
    (hb : C.left b ∈ DirectSum.admissibleSubmodule 𝒰 I) : C.liftLeftTotal (C.left b) = b :=
  hleft (by rw [left_liftLeftTotal_apply C, DirectSum.admissibleProj_eq_self_of_mem 𝒰 hb])

/-- Under `Function.Injective C.right`, `liftRightTotal C` recovers `b` when `C.right b` is
`J`-admissible. -/
theorem liftRightTotal_right_of_mem_admissibleSubmodule [DecidableEq κ]
    [_root_.DirectSum.Decomposition 𝒱] (hright : Function.Injective C.right) {b : B}
    (hb : C.right b ∈ DirectSum.admissibleSubmodule 𝒱 J) : liftRightTotal C (C.right b) = b :=
  hright (by rw [right_liftRightTotal_apply C, DirectSum.admissibleProj_eq_self_of_mem 𝒱 hb])

end BasicJointInjectivity

/-- Every graph correspondence is jointly injective. -/
theorem graph_isJointlyInjective (e : U ≃ₗ[R] V) : IsJointlyInjective (graph 𝒰 𝒱 e) :=
  graph_injective e

@[simp]
theorem graph_liftRightTotal [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱] (e : U ≃ₗ[R] V) :
    liftRightTotal (graph 𝒰 𝒱 e) = e.symm.toLinearMap :=
  (eq_liftRightTotal (graph 𝒰 𝒱 e) _ (fun j ↦ by rw [graph_liftRight])
    fun j hj ↦ (hj (Set.mem_univ j)).elim).symm

section RoundTrip

variable [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
  [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]

/-- Round-trip transfer identity when `C.right` is injective and admissible left lifts land in
`PaperLib.DirectSum.admissibleSubmodule 𝒱 J`. -/
theorem symm_totalTransfer_comp_totalTransfer (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hright : Function.Injective C.right)
    (hadm : ∀ (i : I) (a : 𝒰 i), C.right (C.liftLeft i a) ∈ DirectSum.admissibleSubmodule 𝒱 J) :
    C.symm.totalTransfer.comp C.totalTransfer = DirectSum.admissibleProj 𝒰 I := by
  apply DirectSum.eq_admissibleProj 𝒰 I
  · intro i hi; ext a
    simp only [LinearMap.comp_apply, Submodule.subtype_apply,
      totalTransfer_coe C ⟨i, hi⟩ a, C.symm.totalTransfer_apply, symm_right, symm_liftLeftTotal]
    rw [liftRightTotal_right_of_mem_admissibleSubmodule C hright (hadm ⟨i, hi⟩ a),
      C.left_liftLeft_apply]
  · intro i hi; ext a
    simp only [LinearMap.comp_apply, Submodule.subtype_apply,
      totalTransfer_coe_of_notMem C a hi, map_zero, LinearMap.zero_apply]

/-- Under the hypotheses of `symm_totalTransfer_comp_totalTransfer`, `C.symm.totalTransfer` is a
left inverse to `C.totalTransfer` on `PaperLib.DirectSum.admissibleSubmodule 𝒰 I`. -/
theorem symm_totalTransfer_totalTransfer_of_mem_admissibleSubmodule
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) (hright : Function.Injective C.right)
    (hadm : ∀ (i : I) (a : 𝒰 i), C.right (C.liftLeft i a) ∈ DirectSum.admissibleSubmodule 𝒱 J)
    {x : U} (hx : x ∈ DirectSum.admissibleSubmodule 𝒰 I) :
    C.symm.totalTransfer (C.totalTransfer x) = x := by
  rw [← LinearMap.comp_apply, symm_totalTransfer_comp_totalTransfer C hright hadm,
    DirectSum.admissibleProj_eq_self_of_mem 𝒰 hx]

/-- Symmetric round-trip transfer identity for `C.totalTransfer ∘ₗ C.symm.totalTransfer`. -/
theorem totalTransfer_comp_symm_totalTransfer (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (hleft : Function.Injective C.left)
    (hadm : ∀ (j : J) (c : 𝒱 j), C.left (C.liftRight j c) ∈ DirectSum.admissibleSubmodule 𝒰 I) :
    C.totalTransfer.comp C.symm.totalTransfer = DirectSum.admissibleProj 𝒱 J := by
  have hleft' : Function.Injective C.symm.right := by simpa only [symm_right] using hleft
  have hadm' : ∀ (j : J) (c : 𝒱 j),
      C.symm.right (C.symm.liftLeft j c) ∈ DirectSum.admissibleSubmodule 𝒰 I := fun j c ↦ by
    simpa only [symm_right, symm_liftLeft] using hadm j c
  simpa only [symm_symm] using symm_totalTransfer_comp_totalTransfer C.symm hleft' hadm'

section TotalTransferLinearEquiv

variable (C : GradedCorrespondence (B := B) 𝒰 𝒱 Set.univ Set.univ)
  (hleft : Function.Injective C.left) (hright : Function.Injective C.right)

/-- When all degrees on both sides are admissible (`I = Set.univ`, `J = Set.univ`) and both span
legs `C.left` and `C.right` are injective, `C.totalTransfer` and `C.symm.totalTransfer` form a
bundled `R`-linear isomorphism `U ≃ₗ[R] V`. -/
noncomputable def totalTransferLinearEquiv : U ≃ₗ[R] V :=
  LinearEquiv.ofLinearMap C.totalTransfer C.symm.totalTransfer
    (by
      rw [totalTransfer_comp_symm_totalTransfer C hleft fun _ _ ↦
        (DirectSum.admissibleSubmodule_univ_of_decomposition 𝒰).symm ▸ Submodule.mem_top,
        DirectSum.admissibleProj_univ])
    (by
      rw [symm_totalTransfer_comp_totalTransfer C hright fun _ _ ↦
        (DirectSum.admissibleSubmodule_univ_of_decomposition 𝒱).symm ▸ Submodule.mem_top,
        DirectSum.admissibleProj_univ])

@[simp]
theorem toLinearMap_totalTransferLinearEquiv :
    (totalTransferLinearEquiv C hleft hright).toLinearMap = C.totalTransfer := by rfl

@[simp, grind =]
theorem totalTransferLinearEquiv_apply (x : U) :
    totalTransferLinearEquiv C hleft hright x = C.totalTransfer x := by rfl

@[simp]
theorem toLinearMap_totalTransferLinearEquiv_symm :
    (totalTransferLinearEquiv C hleft hright).symm.toLinearMap = C.symm.totalTransfer := by rfl

@[simp, grind =]
theorem totalTransferLinearEquiv_symm_apply (y : V) :
    (totalTransferLinearEquiv C hleft hright).symm y = C.symm.totalTransfer y := by rfl

end TotalTransferLinearEquiv

end RoundTrip

end JointInjectivity

end Semiring

section JointInjectivityRing

variable {R B U V ι κ : Type*} [Ring R]
  [AddCommGroup B] [Module R B] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V} {I : Set ι} {J : Set κ}

/-- Over a ring, a graded correspondence is jointly injective if and only if the kernels of its
left and right legs intersect trivially. -/
theorem isJointlyInjective_iff_ker_inf_eq_bot (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    IsJointlyInjective C ↔ LinearMap.ker C.left ⊓ LinearMap.ker C.right = ⊥ := by
  rw [isJointlyInjective_def, ← LinearMap.ker_eq_bot, LinearMap.ker_prod]

end JointInjectivityRing

section JointInjectivityWitnesses

/-- Over `ℤ` with `TauCeti.trivialGrading ℤ ℤ` on `U = V = ℤ` and full admissibility `Set.univ`,
there exists a jointly injective graded correspondence (with middle module `B = ℤ`). -/
theorem exists_isJointlyInjective_trivialGrading_int :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℤ B)
      (C : GradedCorrespondence (B := B) (trivialGrading ℤ ℤ) (trivialGrading ℤ ℤ)
        Set.univ Set.univ), IsJointlyInjective C :=
  ⟨ℤ, inferInstance, inferInstance,
    graph (trivialGrading ℤ ℤ) (trivialGrading ℤ ℤ) (LinearEquiv.refl ℤ ℤ),
    graph_isJointlyInjective (LinearEquiv.refl ℤ ℤ)⟩

/-- Over `ℤ` with `TauCeti.trivialGrading ℤ ℤ` on `U = V = ℤ` and full admissibility `Set.univ`,
there exists a graded correspondence (with middle module `B = ℤ × ℤ`) that is not jointly
injective. -/
theorem exists_not_isJointlyInjective_trivialGrading_int :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℤ B)
      (C : GradedCorrespondence (B := B) (trivialGrading ℤ ℤ) (trivialGrading ℤ ℤ)
        Set.univ Set.univ), ¬ IsJointlyInjective C := by
  refine ⟨ℤ × ℤ, inferInstance, inferInstance,
    { left := LinearMap.fst ℤ ℤ ℤ
      right := LinearMap.fst ℤ ℤ ℤ
      liftLeft := fun i ↦ (LinearMap.inl ℤ ℤ ℤ).comp (trivialGrading ℤ ℤ i).subtype
      liftRight := fun j ↦ (LinearMap.inl ℤ ℤ ℤ).comp (trivialGrading ℤ ℤ j).subtype
      left_liftLeft := fun _ ↦ by ext; rfl
      right_liftRight := fun _ ↦ by ext; rfl }, ?_⟩
  rw [isJointlyInjective_iff]
  exact fun h ↦ one_ne_zero (congrArg Prod.snd (h (b₁ := (0, 1)) (b₂ := (0, 0)) rfl rfl))

end JointInjectivityWitnesses

section PullbackComp

variable {R B₁ B₂ U V W ι κ μ : Type*} [Semiring R]
  [AddCommMonoid B₁] [Module R B₁] [AddCommMonoid B₂] [Module R B₂]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V} {𝒲 : μ → Submodule R W}
  {I : Set ι} {K₁ K₂ : Set κ} {L : Set μ}

/-- The fiber-product middle `R`-submodule `{(b₁, b₂) : B₁ × B₂ | C₁.right b₁ = C₂.left b₂}` of
two graded correspondences `C₁` and `C₂` sharing an intermediate module `V`. -/
def pullbackMiddle (C₁ : GradedCorrespondence (B := B₁) 𝒰 𝒱 I K₁)
    (C₂ : GradedCorrespondence (B := B₂) 𝒱 𝒲 K₂ L) : Submodule R (B₁ × B₂) :=
  LinearMap.eqLocus (C₁.right.comp (LinearMap.fst R B₁ B₂))
    (C₂.left.comp (LinearMap.snd R B₁ B₂))

/-- Definitional unfolding of `PaperLib.GradedCorrespondence.pullbackMiddle` as a linear-map
equalizer locus. -/
theorem pullbackMiddle_def (C₁ : GradedCorrespondence (B := B₁) 𝒰 𝒱 I K₁)
    (C₂ : GradedCorrespondence (B := B₂) 𝒱 𝒲 K₂ L) :
    pullbackMiddle C₁ C₂ = LinearMap.eqLocus (C₁.right.comp (LinearMap.fst R B₁ B₂))
      (C₂.left.comp (LinearMap.snd R B₁ B₂)) := by rfl

@[simp, grind =]
theorem mem_pullbackMiddle_iff {C₁ : GradedCorrespondence (B := B₁) 𝒰 𝒱 I K₁}
    {C₂ : GradedCorrespondence (B := B₂) 𝒱 𝒲 K₂ L} {x : B₁ × B₂} :
    x ∈ pullbackMiddle C₁ C₂ ↔ C₁.right x.1 = C₂.left x.2 := by rfl

/-- Every element `x` of `pullbackMiddle C₁ C₂` satisfies the fiber-product matching relation
`C₁.right x.1.1 = C₂.left x.1.2`. -/
theorem pullbackMiddle_right_eq_left {C₁ : GradedCorrespondence (B := B₁) 𝒰 𝒱 I K₁}
    {C₂ : GradedCorrespondence (B := B₂) 𝒱 𝒲 K₂ L} (x : pullbackMiddle C₁ C₂) :
    C₁.right x.1.1 = C₂.left x.1.2 := mem_pullbackMiddle_iff.mp x.2

section DecompositionV

variable [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]
  (C₁ : GradedCorrespondence (B := B₁) 𝒰 𝒱 I K₁)
  (C₂ : GradedCorrespondence (B := B₂) 𝒱 𝒲 K₂ L)
  (h₁₂ : ∀ (i : I) (a : 𝒰 i), C₁.right (C₁.liftLeft i a) ∈ DirectSum.admissibleSubmodule 𝒱 K₂)
  (h₂₁ : ∀ (l : L) (c : 𝒲 l), C₂.left (C₂.liftRight l c) ∈ DirectSum.admissibleSubmodule 𝒱 K₁)

/-- Fiber-product composition `C₁ ∘_𝒱 C₂` of two graded correspondences sharing an internally
decomposed intermediate module `V`, under the intermediate admissibility hypotheses that every
admissible left lift of `C₁` maps into `PaperLib.DirectSum.admissibleSubmodule 𝒱 K₂` and every
admissible right lift of `C₂` maps into `PaperLib.DirectSum.admissibleSubmodule 𝒱 K₁`. -/
noncomputable def pullbackComp : GradedCorrespondence (B := pullbackMiddle C₁ C₂) 𝒰 𝒲 I L where
  left := C₁.left.comp ((LinearMap.fst R B₁ B₂).comp (pullbackMiddle C₁ C₂).subtype)
  right := C₂.right.comp ((LinearMap.snd R B₁ B₂).comp (pullbackMiddle C₁ C₂).subtype)
  liftLeft i :=
    ((C₁.liftLeft i).prod (C₂.liftLeftTotal.comp (C₁.right.comp (C₁.liftLeft i)))).codRestrict
      (pullbackMiddle C₁ C₂) fun a ↦ by
        rw [mem_pullbackMiddle_iff]
        change C₁.right (C₁.liftLeft i a) = C₂.left (C₂.liftLeftTotal (C₁.right (C₁.liftLeft i a)))
        rw [left_liftLeftTotal_apply C₂, DirectSum.admissibleProj_eq_self_of_mem 𝒱 (h₁₂ i a)]
  liftRight l :=
    (((liftRightTotal C₁).comp (C₂.left.comp (C₂.liftRight l))).prod (C₂.liftRight l)).codRestrict
      (pullbackMiddle C₁ C₂) fun c ↦ by
        rw [mem_pullbackMiddle_iff]
        change C₁.right (liftRightTotal C₁ (C₂.left (C₂.liftRight l c))) =
          C₂.left (C₂.liftRight l c)
        rw [right_liftRightTotal_apply C₁, DirectSum.admissibleProj_eq_self_of_mem 𝒱 (h₂₁ l c)]
  left_liftLeft i := LinearMap.ext fun a ↦ C₁.left_liftLeft_apply i a
  right_liftRight l := LinearMap.ext fun c ↦ C₂.right_liftRight_apply l c

@[simp]
theorem pullbackComp_left_apply (x : pullbackMiddle C₁ C₂) :
    (pullbackComp C₁ C₂ h₁₂ h₂₁).left x = C₁.left x.1.1 := by rfl

@[simp]
theorem pullbackComp_right_apply (x : pullbackMiddle C₁ C₂) :
    (pullbackComp C₁ C₂ h₁₂ h₂₁).right x = C₂.right x.1.2 := by rfl

@[simp]
theorem coe_pullbackComp_liftLeft_apply (i : I) (a : 𝒰 i) :
    (((pullbackComp C₁ C₂ h₁₂ h₂₁).liftLeft i a : pullbackMiddle C₁ C₂) : B₁ × B₂) =
      (C₁.liftLeft i a, C₂.liftLeftTotal (C₁.right (C₁.liftLeft i a))) := by rfl

@[simp]
theorem coe_pullbackComp_liftRight_apply (l : L) (c : 𝒲 l) :
    (((pullbackComp C₁ C₂ h₁₂ h₂₁).liftRight l c : pullbackMiddle C₁ C₂) : B₁ × B₂) =
      (liftRightTotal C₁ (C₂.left (C₂.liftRight l c)), C₂.liftRight l c) := by rfl

/-- Functoriality of total transfers under fiber-product composition: the total transfer of
`pullbackComp C₁ C₂ h₁₂ h₂₁` equals `C₂.totalTransfer ∘ₗ C₁.totalTransfer`. -/
@[simp]
theorem pullbackComp_totalTransfer [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰] :
    (pullbackComp C₁ C₂ h₁₂ h₂₁).totalTransfer = C₂.totalTransfer.comp C₁.totalTransfer := by
  apply _root_.DirectSum.decompose_lhom_ext 𝒰
  intro i; ext a
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  by_cases hi : i ∈ I
  · rw [totalTransfer_coe (pullbackComp C₁ C₂ h₁₂ h₂₁) ⟨i, hi⟩ a, pullbackComp_right_apply,
      coe_pullbackComp_liftLeft_apply, totalTransfer_coe C₁ ⟨i, hi⟩ a, C₂.totalTransfer_apply]
  · rw [totalTransfer_coe_of_notMem (pullbackComp C₁ C₂ h₁₂ h₂₁) a hi,
      totalTransfer_coe_of_notMem C₁ a hi, map_zero]

/-- Opposite total transfer of `pullbackComp C₁ C₂ h₁₂ h₂₁`: reversing the composite
correspondence gives the reversed composite `C₁.symm.totalTransfer ∘ₗ C₂.symm.totalTransfer`. -/
@[simp]
theorem symm_pullbackComp_totalTransfer [DecidableEq μ] [_root_.DirectSum.Decomposition 𝒲] :
    (pullbackComp C₁ C₂ h₁₂ h₂₁).symm.totalTransfer =
      C₁.symm.totalTransfer.comp C₂.symm.totalTransfer := by
  apply _root_.DirectSum.decompose_lhom_ext 𝒲
  intro l; ext c
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  by_cases hl : l ∈ L
  · rw [totalTransfer_coe (pullbackComp C₁ C₂ h₁₂ h₂₁).symm ⟨l, hl⟩ c, symm_right,
      symm_liftLeft, pullbackComp_left_apply, coe_pullbackComp_liftRight_apply,
      totalTransfer_coe C₂.symm ⟨l, hl⟩ c, symm_right, symm_liftLeft,
      C₁.symm.totalTransfer_apply, symm_right, symm_liftLeftTotal]
  · rw [totalTransfer_coe_of_notMem (pullbackComp C₁ C₂ h₁₂ h₂₁).symm c hl,
      totalTransfer_coe_of_notMem C₂.symm c hl, map_zero]

/-- The opposite total transfer of `pullbackComp C₁ C₂ h₁₂ h₂₁` coincides with the total transfer
of the reversed fiber-product composite `pullbackComp C₂.symm C₁.symm`. -/
theorem symm_pullbackComp_totalTransfer_eq_pullbackComp_symm
    [DecidableEq μ] [_root_.DirectSum.Decomposition 𝒲]
    (h₂₁' : ∀ (l : L) (c : 𝒲 l),
      C₂.symm.right (C₂.symm.liftLeft l c) ∈ DirectSum.admissibleSubmodule 𝒱 K₁)
    (h₁₂' : ∀ (i : I) (a : 𝒰 i),
      C₁.symm.left (C₁.symm.liftRight i a) ∈ DirectSum.admissibleSubmodule 𝒱 K₂) :
    (pullbackComp C₁ C₂ h₁₂ h₂₁).symm.totalTransfer =
      (pullbackComp C₂.symm C₁.symm h₂₁' h₁₂').totalTransfer := by
  rw [symm_pullbackComp_totalTransfer, pullbackComp_totalTransfer]

/-- Subtype-valued Chapman–Kolmogorov transfer expansion for `pullbackComp C₁ C₂ h₁₂ h₂₁` in
`𝒲 l`. -/
theorem pullbackComp_transfer_eq_sum [DecidableEq μ] [_root_.DirectSum.Decomposition 𝒲]
    [DecidablePred (· ∈ K₂)] [∀ k (v : 𝒱 k), Decidable (v ≠ 0)]
    (i : I) (l : μ) (a : 𝒰 i) : (pullbackComp C₁ C₂ h₁₂ h₂₁).transfer i l a =
      ∑ k ∈ (_root_.DirectSum.decompose 𝒱 (C₁.right (C₁.liftLeft i a))).support,
        if hk : k ∈ K₂ then C₂.transfer ⟨k, hk⟩ l (C₁.transfer i k a) else 0 := by
  rw [transfer_apply, pullbackComp_right_apply, coe_pullbackComp_liftLeft_apply,
    C₂.liftLeftTotal_eq_sum, map_sum, _root_.DirectSum.decompose_sum, _root_.DirectSum.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ K₂
  · rw [dite_eq_left hk, dite_eq_left hk, ← C₁.transfer_apply i k a,
      ← C₂.transfer_apply ⟨k, hk⟩ l]
  · rw [dite_eq_right hk, dite_eq_right hk, map_zero, _root_.DirectSum.decompose_zero,
      _root_.DirectSum.zero_apply]

/-- Chapman–Kolmogorov transfer expansion for `pullbackComp C₁ C₂ h₁₂ h₂₁`: each composite
piece-to-piece transfer `(pullbackComp C₁ C₂ h₁₂ h₂₁).transfer i l a` expands in `W` as the
finite sum over the `𝒱`-support of `C₁.right (C₁.liftLeft i a)` of the two-step transfers
`C₂.transfer ⟨k, hk⟩ l (C₁.transfer i k a)`. -/
theorem pullbackComp_transfer_apply [DecidableEq μ] [_root_.DirectSum.Decomposition 𝒲]
    [DecidablePred (· ∈ K₂)] [∀ k (v : 𝒱 k), Decidable (v ≠ 0)]
    (i : I) (l : μ) (a : 𝒰 i) : ((pullbackComp C₁ C₂ h₁₂ h₂₁).transfer i l a : W) =
      ∑ k ∈ (_root_.DirectSum.decompose 𝒱 (C₁.right (C₁.liftLeft i a))).support,
        if hk : k ∈ K₂ then (C₂.transfer ⟨k, hk⟩ l (C₁.transfer i k a) : W) else 0 := by
  rw [pullbackComp_transfer_eq_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

end DecompositionV

/-- Under the intermediate admissibility hypothesis `h₁₂`, every homogeneous support degree `k`
of `C₁.right (C₁.liftLeft i a)` in `V` belongs to `K₂`. -/
theorem mem_admissible_of_mem_support_right_liftLeft
    [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱] [∀ k (v : 𝒱 k), Decidable (v ≠ 0)]
    {C₁ : GradedCorrespondence (B := B₁) 𝒰 𝒱 I K₁}
    (h₁₂ : ∀ (i : I) (a : 𝒰 i), C₁.right (C₁.liftLeft i a) ∈ DirectSum.admissibleSubmodule 𝒱 K₂)
    (i : I) (a : 𝒰 i) {k : κ}
    (hk : k ∈ (_root_.DirectSum.decompose 𝒱 (C₁.right (C₁.liftLeft i a))).support) : k ∈ K₂ :=
  (DirectSum.mem_admissibleSubmodule_iff 𝒱 K₂ _).mp (h₁₂ i a) k
    (DFinsupp.mem_support_iff.mp hk)

end PullbackComp

end GradedCorrespondence

end GradedCorrespondence

end PaperLib
