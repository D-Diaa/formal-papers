/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.SimpleRing.LocallyMatrix.InfiniteTensor
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Sparse Set Systems and Bezushchak's Derivation Theorem for Infinite Tensor Products

This module develops sparse set systems on `ℕ`, pointwise-finite adjoint derivation sums on
countable infinite tensor products of algebras, and Bezushchak's (2021) characterization of
derivations of countable infinite tensor products of finite-dimensional matrix algebras over a
field `F`.

## Main definitions

* `PaperLib.Finset.IsSparseSystem`, `PaperLib.Finset.sparseClosure`: sparse set systems on `ℕ`
  and downward sparse closures.
* `PaperLib.Algebra.InfiniteTensorProduct.finsetSubalgebra`: finite-stage subalgebras `A_S`.
* `PaperLib.Algebra.InfiniteTensorProduct.IsSparseAdSum`,
  `PaperLib.Algebra.InfiniteTensorProduct.sparseDerivationSubmodule`: pointwise-finite sparse
  adjoint sums and derivation submodules `D_℘`.
* `PaperLib.Algebra.InfiniteTensorProduct.matrixSubalgebraInnerGen`: explicit matrix-unit inner
  derivation generator on finite-dimensional unital matrix subalgebras.

## Main results

* `PaperLib.Finset.isSparseSystem_empty`, `PaperLib.Finset.IsSparseSystem.union`,
  `PaperLib.Finset.isSparseSystem_sparseClosure`,
  `PaperLib.Finset.isSparseSystem_sparseClosure_Ico`: closure properties of sparse set systems.
* `PaperLib.Algebra.InfiniteTensorProduct.stageAlgHom_injective`,
  `PaperLib.Algebra.InfiniteTensorProduct.commute_stageAlgHom_of_disjoint`,
  `PaperLib.Algebra.InfiniteTensorProduct.commute_of_mem_finsetSubalgebra_of_disjoint`:
  finite-stage injectivity and disjoint-stage commutativity.
* `PaperLib.Algebra.InfiniteTensorProduct.isSparseAdSum_iff_tendsto`,
  `PaperLib.Algebra.InfiniteTensorProduct.exists_derivation_of_sparseAdSum`: discrete-topology
  `Filter.Tendsto` equivalence and unique derivation realization of sparse adjoint sums.
* `PaperLib.Algebra.InfiniteTensorProduct.apply_eq_commutator_matrixSubalgebraInnerGen`,
  `PaperLib.Algebra.InfiniteTensorProduct.exists_isSparseSystem_mem_sparseDerivationSubmodule`,
  `PaperLib.Algebra.InfiniteTensorProduct.derivation_eq_iSup_sparseDerivationSubmodule`,
  `PaperLib.Algebra.InfiniteTensorProduct.derivation_eq_biSup_sparseDerivationSubmodule`:
  matrix-unit inner realization and Bezushchak's sparse derivation decomposition theorem.

## References

* O. Bezushchak, *Derivations and automorphisms of locally matrix algebras*,
  J. Algebra 576 (2021), 1–26, `doi:10.1016/j.jalgebra.2021.02.013`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189,
  Springer, New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### 1. Sparse Set Systems -/

namespace Finset

/-- A family `P : Set (Finset ℕ)` of finite subsets of `ℕ` is a *sparse system* if every member
of `P` is nonempty, `P` is closed under nonempty subsets, and every natural number belongs to
only finitely many members of `P`. -/
@[expose]
def IsSparseSystem (P : Set (Finset ℕ)) : Prop :=
  (∀ S ∈ P, S.Nonempty) ∧
    (∀ S ∈ P, ∀ T : Finset ℕ, T.Nonempty → T ⊆ S → T ∈ P) ∧
    (∀ i : ℕ, {S ∈ P | i ∈ S}.Finite)

/-- Definitional characterization of `PaperLib.Finset.IsSparseSystem`. -/
theorem isSparseSystem_def (P : Set (Finset ℕ)) :
    IsSparseSystem P ↔
      (∀ S ∈ P, S.Nonempty) ∧
        (∀ S ∈ P, ∀ T : Finset ℕ, T.Nonempty → T ⊆ S → T ∈ P) ∧
        (∀ i : ℕ, {S ∈ P | i ∈ S}.Finite) :=
  Iff.rfl

/-- Characterization of `PaperLib.Finset.IsSparseSystem`. -/
@[grind =]
theorem isSparseSystem_iff (P : Set (Finset ℕ)) :
    IsSparseSystem P ↔
      (∀ S ∈ P, S.Nonempty) ∧
        (∀ S ∈ P, ∀ T : Finset ℕ, T.Nonempty → T ⊆ S → T ∈ P) ∧
        (∀ i : ℕ, {S ∈ P | i ∈ S}.Finite) :=
  Iff.rfl

namespace IsSparseSystem

variable {P Q : Set (Finset ℕ)}

/-- Every member of a sparse system is nonempty. -/
theorem nonempty (hP : IsSparseSystem P) {S : Finset ℕ} (hS : S ∈ P) : S.Nonempty :=
  hP.1 S hS

/-- A sparse system is closed under nonempty subsets. -/
theorem subset (hP : IsSparseSystem P) {S T : Finset ℕ} (hS : S ∈ P)
    (hT : T.Nonempty) (hTS : T ⊆ S) : T ∈ P :=
  hP.2.1 S hS T hT hTS

/-- Every natural number belongs to only finitely many sets in a sparse system. -/
theorem finite_mem (hP : IsSparseSystem P) (i : ℕ) : {S ∈ P | i ∈ S}.Finite :=
  hP.2.2 i

/-- Only finitely many sets in a sparse system meet a given finite set `U : Finset ℕ`. -/
theorem finite_not_disjoint (hP : IsSparseSystem P) (U : Finset ℕ) :
    {S ∈ P | ¬ Disjoint S U}.Finite := by
  have hsub : {S ∈ P | ¬ Disjoint S U} ⊆ ⋃ i ∈ U, {S ∈ P | i ∈ S} := by
    intro S hS
    obtain ⟨i, hiS, hiU⟩ := Finset.not_disjoint_iff.mp hS.2
    exact Set.mem_iUnion₂.mpr ⟨i, hiU, hS.1, hiS⟩
  exact (U.finite_toSet.biUnion fun i _ => hP.finite_mem i).subset hsub

/-- The union of two sparse systems is a sparse system. -/
theorem union (hP : IsSparseSystem P) (hQ : IsSparseSystem Q) :
    IsSparseSystem (P ∪ Q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro S (hS | hS)
    · exact hP.nonempty hS
    · exact hQ.nonempty hS
  · rintro S (hS | hS) T hT hTS
    · exact Or.inl (hP.subset hS hT hTS)
    · exact Or.inr (hQ.subset hS hT hTS)
  · intro i
    have heq : {S ∈ P ∪ Q | i ∈ S} = {S ∈ P | i ∈ S} ∪ {S ∈ Q | i ∈ S} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    rw [heq]
    exact (hP.finite_mem i).union (hQ.finite_mem i)

end IsSparseSystem

/-- The empty family of finite sets is a sparse system. -/
theorem isSparseSystem_empty : IsSparseSystem (∅ : Set (Finset ℕ)) :=
  (isSparseSystem_iff (∅ : Set (Finset ℕ))).mpr
    ⟨fun _ h => False.elim h, fun _ h => False.elim h, fun _ => by simp⟩

/-- A finite indexed union of sparse systems is a sparse system. -/
theorem isSparseSystem_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {P : ι → Set (Finset ℕ)} (hP : ∀ i ∈ s, IsSparseSystem (P i)) :
    IsSparseSystem (⋃ i ∈ s, P i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, hi, hSi⟩ := Set.mem_iUnion₂.mp hS
    exact (hP i hi).nonempty hSi
  · intro S hS T hT hTS
    obtain ⟨i, hi, hSi⟩ := Set.mem_iUnion₂.mp hS
    exact Set.mem_iUnion₂.mpr ⟨i, hi, (hP i hi).subset hSi hT hTS⟩
  · intro n
    have heq : {S ∈ ⋃ i ∈ s, P i | n ∈ S} = ⋃ i ∈ s, {S ∈ P i | n ∈ S} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      tauto
    rw [heq]
    exact hs.biUnion fun i hi => (hP i hi).finite_mem n

/-- The nonempty downward closure of a family `F : Set (Finset ℕ)` of finite sets. -/
@[expose]
def sparseClosure (F : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {T : Finset ℕ | T.Nonempty ∧ ∃ S ∈ F, T ⊆ S}

/-- Definitional membership characterization of `Finset.sparseClosure`. -/
theorem mem_sparseClosure_def (F : Set (Finset ℕ)) (T : Finset ℕ) :
    T ∈ sparseClosure F ↔ T.Nonempty ∧ ∃ S ∈ F, T ⊆ S :=
  Iff.rfl

/-- Membership characterization of `Finset.sparseClosure`. -/
@[simp, grind =]
theorem mem_sparseClosure (F : Set (Finset ℕ)) (T : Finset ℕ) :
    T ∈ sparseClosure F ↔ T.Nonempty ∧ ∃ S ∈ F, T ⊆ S :=
  Iff.rfl

/-- If every natural number lies in finitely many members of `F : Set (Finset ℕ)`, then
`Finset.sparseClosure F` is a sparse system. -/
theorem isSparseSystem_sparseClosure {F : Set (Finset ℕ)}
    (hF : ∀ i : ℕ, {S ∈ F | i ∈ S}.Finite) :
    IsSparseSystem (sparseClosure F) := by
  refine ⟨fun _ hT => hT.1, ?_, ?_⟩
  · rintro T ⟨_, S, hSF, hTS⟩ U hU hUT
    exact ⟨hU, S, hSF, hUT.trans hTS⟩
  · intro i
    have hsub : {T ∈ sparseClosure F | i ∈ T} ⊆
        ⋃ S ∈ {S ∈ F | i ∈ S}, (S.powerset : Set (Finset ℕ)) := by
      rintro T ⟨⟨_, S, hSF, hTS⟩, hiT⟩
      exact Set.mem_iUnion₂.mpr ⟨S, ⟨hSF, hTS hiT⟩, Finset.mem_powerset.mpr hTS⟩
    exact ((hF i).biUnion fun S _ => S.powerset.finite_toSet).subset hsub

/-- The nonempty downward closure of any interval family `{Finset.Ico k (r k) | k : ℕ}` is a
sparse system. -/
theorem isSparseSystem_sparseClosure_Ico (r : ℕ → ℕ) :
    IsSparseSystem (sparseClosure {Finset.Ico k (r k) | k : ℕ}) := by
  refine isSparseSystem_sparseClosure fun i => ?_
  have hsub : {S ∈ {Finset.Ico k (r k) | k : ℕ} | i ∈ S} ⊆
      (fun k => Finset.Ico k (r k)) '' (Finset.range (i + 1) : Set ℕ) := by
    rintro S ⟨⟨k, rfl⟩, hi⟩
    have hki : k ≤ i := (Finset.mem_Ico.mp hi).1
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hki)), rfl⟩
  exact ((Finset.range (i + 1)).finite_toSet.image _).subset hsub

/-- When `k < r k`, the interval `Finset.Ico k (r k)` belongs to
`Finset.sparseClosure {Finset.Ico m (r m) | m : ℕ}`. -/
theorem Ico_mem_sparseClosure_Ico {r : ℕ → ℕ} (hr : ∀ k, k < r k) (k : ℕ) :
    Finset.Ico k (r k) ∈ sparseClosure {Finset.Ico m (r m) | m : ℕ} :=
  ⟨Finset.nonempty_Ico.mpr (hr k), Finset.Ico k (r k), ⟨k, rfl⟩, Finset.Subset.refl _⟩

end Finset

/-! ### 2. Stage Subalgebras, Pointwise Adjoint Sums, and Subspaces `D_℘` -/

namespace Algebra.InfiniteTensorProduct

section RingModuleInstances

/-- `R`-module structure on `InfiniteTensorProduct R A` compatible with its `Ring` instance. -/
noncomputable instance instModuleOfRing {R : Type*} {ι : Type*} [CommRing R] [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] :
    @Module R (InfiniteTensorProduct R A) _
      (@NonUnitalNonAssocSemiring.toAddCommMonoid _
        (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring _
          (@NonAssocRing.toNonUnitalNonAssocRing _
            (@Ring.toNonAssocRing _ instRing)))) :=
  { (inferInstance : Algebra R (InfiniteTensorProduct R A)).toModule with }

/-- `SMulCommClass` on `InfiniteTensorProduct R A` compatible with its `Ring` instance. -/
instance instSMulCommClassOfRing {R : Type*} {ι : Type*} [CommRing R] [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] :
    @SMulCommClass R (InfiniteTensorProduct R A) (InfiniteTensorProduct R A)
      instModuleOfRing.toSMul _ :=
  ⟨fun r x y => (mul_smul_comm r x y).symm⟩

/-- `IsScalarTower` on `InfiniteTensorProduct R A` compatible with its `Ring` instance. -/
instance instIsScalarTowerOfRing {R : Type*} {ι : Type*} [CommRing R] [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] :
    @IsScalarTower R (InfiniteTensorProduct R A) (InfiniteTensorProduct R A)
      instModuleOfRing.toSMul _ instModuleOfRing.toSMul :=
  ⟨fun r x y => smul_mul_assoc r x y⟩

end RingModuleInstances

section StageProperties

variable {F : Type*} [Field F] {A : ℕ → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]

private theorem exists_dual_apply_eq_one {V : Type*} [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[F] F, φ v = 1 := by
  let f : F →ₗ[F] V := LinearMap.toSpanSingleton F V v
  have hf : Function.Injective f := fun _ _ hab => smul_left_injective F hv hab
  obtain ⟨φ, hφ⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨φ, by simpa [f] using DFunLike.congr_fun hφ 1⟩

private theorem nontrivial_piTensorProduct [∀ i, Nontrivial (A i)] (U : Finset ℕ) :
    Nontrivial (⨂[F] (k : U), A k) := by
  classical
  have hdual : ∀ k : U, ∃ φ : A k →ₗ[F] F, φ 1 = 1 :=
    fun k => exists_dual_apply_eq_one (F := F) (one_ne_zero : (1 : A k.1) ≠ 0)
  let φ : ∀ k : U, A k →ₗ[F] F := fun k => Classical.choose (hdual k)
  let M : MultilinearMap (RingHom.id F) (fun k : U => A k.1) F :=
    (MultilinearMap.mkPiRing F U (1 : F)).compLinearMap φ
  let ψ : (⨂[F] (k : U), A k) →ₗ[F] F := PiTensorProduct.lift M
  have hψ1 : ψ 1 = 1 := by
    rw [PiTensorProduct.one_def (R := F), PiTensorProduct.lift.tprod]
    simp [M, φ, fun k => Classical.choose_spec (hdual k)]
  refine nontrivial_of_ne (1 : ⨂[F] (k : U), A k) 0 fun h10 => ?_
  have h01 : (1 : F) = 0 := by rw [← hψ1, h10, map_zero]
  exact one_ne_zero h01

/-- For nontrivial `F`-algebras `A i` over a field `F`, every transition homomorphism
`stageTransition hST` is injective. -/
theorem stageTransition_injective [∀ i, Nontrivial (A i)] {S T : Finset ℕ} (hST : S ⊆ T) :
    Function.Injective (stageTransition (R := F) (A := A) hST) := by
  classical
  have hnt : Nontrivial (⨂[F] (k : (T \ S : Finset ℕ)), A k) :=
    nontrivial_piTensorProduct (T \ S)
  obtain ⟨ψ, hψ1⟩ :=
    exists_dual_apply_eq_one (F := F)
      (one_ne_zero : (1 : ⨂[F] (k : (T \ S : Finset ℕ)), A k) ≠ 0)
  let ret : (⨂[F] (j : T), A j) →ₗ[F] (⨂[F] (i : S), A i) :=
    ((TensorProduct.AlgebraTensorModule.rid F F (⨂[F] (i : S), A i)).toLinearMap.comp
      (LinearMap.lTensor (⨂[F] (i : S), A i) ψ)).comp
      (PiTensorProduct.sdiffAlgEquiv F A hST).toLinearMap
  have hret : Function.LeftInverse ret (stageTransition (R := F) (A := A) hST) := by
    intro x
    simp [ret, hψ1]
  exact hret.injective

/-- For nontrivial `F`-algebras `A i` over a field `F`, every stage inclusion
`stageAlgHom S : (⨂[F] i : S, A i) →ₐ[F] InfiniteTensorProduct F A` is injective. -/
theorem stageAlgHom_injective [∀ i, Nontrivial (A i)] (S : Finset ℕ) :
    Function.Injective (stageAlgHom (R := F) (A := A) S) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  have hx0 : stageAlgHom (R := F) (A := A) S x = 0 := hx
  rw [stageAlgHom_def] at hx0
  change (⟦⟨S, x⟩⟧ : InfiniteTensorProduct F A) = 0 at hx0
  obtain ⟨T, hST, hTx⟩ := (DirectLimit.exists_eq_zero
    (G := fun t : Finset ℕ => ⨂[F] (i : t), A i)
    (f := fun _ _ h => (stageTransition (R := F) (A := A) h).toAddMonoidHom) ⟨S, x⟩).mp hx0
  exact stageTransition_injective hST (hTx.trans (map_zero _).symm)

/-- When each `A i` is isomorphic to a positive-size matrix algebra
`Matrix (Fin (d i)) (Fin (d i)) F` (`0 < d i`), every stage inclusion `stageAlgHom S` is
injective. -/
theorem stageAlgHom_injective_of_matrixEquiv {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) (S : Finset ℕ) :
    Function.Injective (stageAlgHom (R := F) (A := A) S) := by
  have hnt : ∀ i, Nontrivial (A i) := fun i => by
    obtain ⟨ei⟩ := hA i
    have hfin : Nonempty (Fin (d i)) := ⟨⟨0, hd i⟩⟩
    exact ei.toEquiv.nontrivial
  exact stageAlgHom_injective S

/-- The finite-stage subalgebra `A_S` of `InfiniteTensorProduct F A` associated to `S : Finset ℕ`,
defined as the range of `InfiniteTensorProduct.stageAlgHom S`. -/
@[expose]
noncomputable def finsetSubalgebra (S : Finset ℕ) : Subalgebra F (InfiniteTensorProduct F A) :=
  (stageAlgHom S).range

/-- Definitional formula for `InfiniteTensorProduct.finsetSubalgebra`. -/
theorem finsetSubalgebra_def (S : Finset ℕ) :
    finsetSubalgebra (F := F) (A := A) S = (stageAlgHom S).range :=
  rfl

/-- Membership characterization for `InfiniteTensorProduct.finsetSubalgebra`. -/
@[simp, grind =]
theorem mem_finsetSubalgebra (S : Finset ℕ) (x : InfiniteTensorProduct F A) :
    x ∈ finsetSubalgebra (F := F) (A := A) S ↔
      x ∈ Set.range (stageAlgHom (R := F) (A := A) S) :=
  Iff.rfl

/-- Monotonicity of `InfiniteTensorProduct.finsetSubalgebra` under `Finset` inclusion. -/
theorem finsetSubalgebra_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    finsetSubalgebra (F := F) (A := A) S ≤ finsetSubalgebra (F := F) (A := A) T := by
  rintro _ ⟨x, rfl⟩
  exact ⟨stageTransition hST x, stageAlgHom_stageTransition hST x⟩

/-- Elements from disjoint finite stages `S` and `T` commute in `InfiniteTensorProduct F A`. -/
theorem commute_stageAlgHom_of_disjoint {S T : Finset ℕ} (hST : Disjoint S T)
    (x : ⨂[F] (i : S), A i) (y : ⨂[F] (j : T), A j) :
    Commute (stageAlgHom (R := F) (A := A) S x) (stageAlgHom (R := F) (A := A) T y) := by
  classical
  let U := S ∪ T
  rw [← stageAlgHom_stageTransition (t := U) Finset.subset_union_left x,
    ← stageAlgHom_stageTransition (t := U) Finset.subset_union_right y]
  refine Commute.map ?_ (stageAlgHom U)
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      rw [map_smul, map_smul, stageTransition_tprod, stageTransition_tprod]
      refine Commute.smul_left (Commute.smul_right ?_ s) r
      simp only [Commute, SemiconjBy, PiTensorProduct.tprod_mul_tprod]
      congr 1
      ext k
      simp only [Pi.mul_apply]
      by_cases hkS : (k : ℕ) ∈ S <;> by_cases hkT : (k : ℕ) ∈ T
      · exact False.elim (Finset.disjoint_left.mp hST hkS hkT)
      · simp [hkS, hkT]
      · simp [hkS, hkT]
      · simp [hkS, hkT]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add]
      exact hy₁.add_right hy₂
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add]
    exact hx₁.add_left hx₂

/-- Every element of `finsetSubalgebra S` commutes with `stageAlgHom T y` whenever
`Disjoint S T`. -/
theorem commute_of_mem_finsetSubalgebra_stageAlgHom {S T : Finset ℕ} (hST : Disjoint S T)
    {a : InfiniteTensorProduct F A} (ha : a ∈ finsetSubalgebra S) (y : ⨂[F] (j : T), A j) :
    Commute a (stageAlgHom (R := F) (A := A) T y) := by
  obtain ⟨x, rfl⟩ := (mem_finsetSubalgebra S a).mp ha
  exact commute_stageAlgHom_of_disjoint hST x y

/-- Elements of `finsetSubalgebra S` and `finsetSubalgebra T` commute whenever `Disjoint S T`. -/
theorem commute_of_mem_finsetSubalgebra_of_disjoint {S T : Finset ℕ} (hST : Disjoint S T)
    {a b : InfiniteTensorProduct F A}
    (ha : a ∈ finsetSubalgebra S) (hb : b ∈ finsetSubalgebra T) :
    Commute a b := by
  obtain ⟨y, rfl⟩ := (mem_finsetSubalgebra T b).mp hb
  exact commute_of_mem_finsetSubalgebra_stageAlgHom hST ha y

end StageProperties

section SparseAdSum

variable {F : Type*} [Field F] {A : ℕ → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]

/-- Predicate asserting that a derivation
`D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)`
is the pointwise-finite adjoint sum `∑_{S ∈ P} ad(a_S)` for `a : ∀ S, finsetSubalgebra S`. -/
@[expose]
def IsSparseAdSum (P : Set (Finset ℕ))
    (a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S)
    (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) : Prop :=
  ∀ x : InfiniteTensorProduct F A,
    ∃ hfin : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite,
      ∑ S ∈ hfin.toFinset, ((a S : InfiniteTensorProduct F A) * x -
        x * (a S : InfiniteTensorProduct F A)) = D.val x

/-- Definitional characterization of `InfiniteTensorProduct.IsSparseAdSum`. -/
theorem isSparseAdSum_def (P : Set (Finset ℕ))
    (a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S)
    (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) :
    IsSparseAdSum P a D ↔
      ∀ x : InfiniteTensorProduct F A,
        ∃ hfin : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
          x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite,
          ∑ S ∈ hfin.toFinset, ((a S : InfiniteTensorProduct F A) * x -
            x * (a S : InfiniteTensorProduct F A)) = D.val x :=
  Iff.rfl

/-- Characterization of `PaperLib.Algebra.InfiniteTensorProduct.IsSparseAdSum`. -/
@[grind =]
theorem isSparseAdSum_iff (P : Set (Finset ℕ))
    (a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S)
    (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) :
    IsSparseAdSum P a D ↔
      ∀ x : InfiniteTensorProduct F A,
        ∃ hfin : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
          x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite,
          ∑ S ∈ hfin.toFinset, ((a S : InfiniteTensorProduct F A) * x -
            x * (a S : InfiniteTensorProduct F A)) = D.val x :=
  Iff.rfl

private theorem sum_toFinset_eq_of_subset {M : Type*} [AddCommMonoid M]
    (P : Set (Finset ℕ)) (f : Finset ℕ → M)
    (hfin : {S ∈ P | f S ≠ 0}.Finite) {U : Finset (Finset ℕ)}
    (hU_sub : hfin.toFinset ⊆ U) (hUP : ∀ S ∈ U, S ∈ P) :
    ∑ S ∈ hfin.toFinset, f S = ∑ S ∈ U, f S := by
  refine Finset.sum_subset hU_sub fun S hSU hSn => ?_
  by_contra hne
  exact hSn (hfin.mem_toFinset.mpr ⟨hUP S hSU, hne⟩)

private theorem finite_support_of_isSparseSystem {P : Set (Finset ℕ)}
    (hP : Finset.IsSparseSystem P)
    (a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S)
    (x : InfiniteTensorProduct F A) :
    {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite := by
  obtain ⟨T, y, rfl⟩ := exists_mem_range_stageAlgHom x
  have hsub : {S ∈ P | (a S : InfiniteTensorProduct F A) * stageAlgHom T y -
      stageAlgHom T y * (a S : InfiniteTensorProduct F A) ≠ 0} ⊆
      {S ∈ P | ¬ Disjoint S T} := by
    intro S hS
    refine ⟨hS.1, fun hdisj => hS.2 ?_⟩
    exact sub_eq_zero.mpr (commute_of_mem_finsetSubalgebra_stageAlgHom hdisj (a S).2 y).eq
  exact (hP.finite_not_disjoint T).subset hsub

/-- For any sparse system `P` and any family `a : ∀ S : Finset ℕ, finsetSubalgebra S`, there
exists a unique derivation `D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)`
satisfying `IsSparseAdSum P a D`. -/
theorem exists_derivation_of_sparseAdSum {P : Set (Finset ℕ)}
    (hP : Finset.IsSparseSystem P)
    (a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S) :
    ∃! D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A),
      IsSparseAdSum P a D := by
  classical
  let term : Finset ℕ → InfiniteTensorProduct F A → InfiniteTensorProduct F A :=
    fun S x => (a S : InfiniteTensorProduct F A) * x - x * (a S : InfiniteTensorProduct F A)
  have hfin : ∀ x : InfiniteTensorProduct F A, {S ∈ P | term S x ≠ 0}.Finite :=
    finite_support_of_isSparseSystem hP a
  let fn : InfiniteTensorProduct F A → InfiniteTensorProduct F A :=
    fun x => ∑ S ∈ (hfin x).toFinset, term S x
  have hfn_eq : ∀ (x : InfiniteTensorProduct F A) (U : Finset (Finset ℕ)),
      (hfin x).toFinset ⊆ U → (∀ S ∈ U, S ∈ P) → fn x = ∑ S ∈ U, term S x :=
    fun x U h1 h2 => sum_toFinset_eq_of_subset P (fun S => term S x) (hfin x) h1 h2
  have hadd : ∀ x y : InfiniteTensorProduct F A, fn (x + y) = fn x + fn y := by
    intro x y
    let U := (hfin (x + y)).toFinset ∪ ((hfin x).toFinset ∪ (hfin y).toFinset)
    have hUP : ∀ S ∈ U, S ∈ P := by
      intro S hS
      simp only [U, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
      rcases hS with hS | hS | hS <;> exact hS.1
    rw [hfn_eq (x + y) U Finset.subset_union_left hUP,
      hfn_eq x U (Finset.subset_union_left.trans Finset.subset_union_right) hUP,
      hfn_eq y U (Finset.subset_union_right.trans Finset.subset_union_right) hUP,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [term, mul_add, add_mul]
    abel
  have hsmul : ∀ (c : F) (x : InfiniteTensorProduct F A), fn (c • x) = c • fn x := by
    intro c x
    let U := (hfin (c • x)).toFinset ∪ (hfin x).toFinset
    have hUP : ∀ S ∈ U, S ∈ P := by
      intro S hS
      simp only [U, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
      rcases hS with hS | hS <;> exact hS.1
    rw [hfn_eq (c • x) U Finset.subset_union_left hUP,
      hfn_eq x U Finset.subset_union_right hUP, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [term, mul_smul_comm, smul_mul_assoc, smul_sub]
  have hleib : ∀ x y : InfiniteTensorProduct F A, fn (x * y) = fn x * y + x * fn y := by
    intro x y
    let U := (hfin (x * y)).toFinset ∪ ((hfin x).toFinset ∪ (hfin y).toFinset)
    have hUP : ∀ S ∈ U, S ∈ P := by
      intro S hS
      simp only [U, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
      rcases hS with hS | hS | hS <;> exact hS.1
    rw [hfn_eq (x * y) U Finset.subset_union_left hUP,
      hfn_eq x U (Finset.subset_union_left.trans Finset.subset_union_right) hUP,
      hfn_eq y U (Finset.subset_union_right.trans Finset.subset_union_right) hUP]
    clear hadd hsmul hfn_eq fn
    induction U using Finset.induction with
    | empty => simp
    | @insert S U hSU ih =>
      rw [Finset.sum_insert hSU, Finset.sum_insert hSU, Finset.sum_insert hSU, ih]
      simp only [term, sub_mul, mul_sub, mul_add, add_mul, mul_assoc]
      abel
  let D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A) :=
    ⟨{ toFun := fn, map_add' := hadd, map_smul' := hsmul },
      (TauCeti.mem_derivationLieAlgebra (R := F) (A := InfiniteTensorProduct F A)).mpr hleib⟩
  refine ⟨D, fun x => ⟨hfin x, rfl⟩, fun E hE => ?_⟩
  apply TauCeti.derivationLieAlgebra.ext
  intro x
  obtain ⟨hfinE, hsumE⟩ := hE x
  have hset : hfinE.toFinset = (hfin x).toFinset := by
    ext S
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, term]
  change E.val x = D.val x
  rw [← hsumE, hset]
  rfl

/-- Equivalence between `InfiniteTensorProduct.IsSparseAdSum` and net convergence along
`Filter.atTop : Filter (Finset (Finset ℕ))` in the discrete topology on
`InfiniteTensorProduct F A`. -/
theorem isSparseAdSum_iff_tendsto
    (P : Set (Finset ℕ))
    (a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S)
    (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A))
    [TopologicalSpace (InfiniteTensorProduct F A)]
    [DiscreteTopology (InfiniteTensorProduct F A)] :
    IsSparseAdSum P a D ↔
      ∀ x : InfiniteTensorProduct F A,
        Filter.Tendsto
          (fun U : Finset (Finset ℕ) =>
            ∑ S ∈ U, Set.indicator P (fun S =>
              (a S : InfiniteTensorProduct F A) * x -
                x * (a S : InfiniteTensorProduct F A)) S)
          Filter.atTop
          (nhds (D.val x)) := by
  classical
  refine forall_congr' fun x => ?_
  let f : Finset ℕ → InfiniteTensorProduct F A :=
    Set.indicator P (fun S =>
      (a S : InfiniteTensorProduct F A) * x - x * (a S : InfiniteTensorProduct F A))
  let L : InfiniteTensorProduct F A := D.val x
  have hsupp : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0} = {S : Finset ℕ | f S ≠ 0} := by
    ext S
    by_cases hS : S ∈ P <;> simp [f, hS]
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
  change (∃ hfin : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite,
      ∑ S ∈ hfin.toFinset, ((a S : InfiniteTensorProduct F A) * x -
        x * (a S : InfiniteTensorProduct F A)) = L) ↔
    ∃ U₀ : Finset (Finset ℕ), ∀ U : Finset (Finset ℕ), U₀ ⊆ U → (∑ S ∈ U, f S) = L
  constructor
  · rintro ⟨hfin, hsum⟩
    refine ⟨hfin.toFinset, fun U hU => ?_⟩
    have hsum' : (∑ S ∈ hfin.toFinset, f S) = L := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun S hS => ?_
      exact Set.indicator_of_mem (hfin.mem_toFinset.mp hS).1 _
    rw [← hsum']
    symm
    refine Finset.sum_subset hU fun S _ hSn => ?_
    by_cases hSP : S ∈ P
    · have h0 : (a S : InfiniteTensorProduct F A) * x -
          x * (a S : InfiniteTensorProduct F A) = 0 := by
        by_contra hne
        exact hSn (hfin.mem_toFinset.mpr ⟨hSP, hne⟩)
      simp [f, hSP, h0]
    · simp [f, hSP]
  · rintro ⟨U₀, hU₀⟩
    have hf0 : ∀ S ∉ U₀, f S = 0 := by
      intro S hSn
      have h1 : (∑ T ∈ insert S U₀, f T) = L := hU₀ (insert S U₀) (Finset.subset_insert S U₀)
      have h2 : (∑ T ∈ U₀, f T) = L := hU₀ U₀ Finset.Subset.rfl
      rw [Finset.sum_insert hSn, h2] at h1
      exact add_eq_right.mp h1
    have hfin : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
        x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite := by
      rw [hsupp]
      refine U₀.finite_toSet.subset fun S hS => ?_
      by_contra hSn
      exact hS (hf0 S hSn)
    refine ⟨hfin, ?_⟩
    have hsub : hfin.toFinset ⊆ U₀ := by
      intro S hS
      rw [hfin.mem_toFinset] at hS
      by_contra hSn
      have hfS : f S = 0 := hf0 S hSn
      simp only [f, Set.indicator_of_mem hS.1] at hfS
      exact hS.2 hfS
    have hsum1 : (∑ S ∈ hfin.toFinset, ((a S : InfiniteTensorProduct F A) * x -
        x * (a S : InfiniteTensorProduct F A))) = ∑ S ∈ hfin.toFinset, f S := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hfin.mem_toFinset] at hS
      simp [f, hS.1]
    have hsum2 : (∑ S ∈ hfin.toFinset, f S) = ∑ S ∈ U₀, f S := by
      refine Finset.sum_subset hsub fun S _ hSn => ?_
      by_contra hne
      by_cases hSP : S ∈ P
      · have had : (a S : InfiniteTensorProduct F A) * x -
            x * (a S : InfiniteTensorProduct F A) ≠ 0 := by
          simpa [f, hSP] using hne
        exact hSn (hfin.mem_toFinset.mpr ⟨hSP, had⟩)
      · exact hne (by simp [f, hSP])
    rw [hsum1, hsum2, hU₀ U₀ Finset.Subset.rfl]

end SparseAdSum

section SparseSubmodule

/-- The `F`-submodule `D_℘` of derivations of `InfiniteTensorProduct F A` represented by
pointwise-finite sparse adjoint sums supported on `P : Set (Finset ℕ)`. -/
@[expose]
def sparseDerivationSubmodule (F : Type*) [Field F] (A : ℕ → Type*)
    [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] (P : Set (Finset ℕ)) :
    Submodule F (TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) where
  carrier := {D | ∃ a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S,
    IsSparseAdSum P a D}
  zero_mem' := by
    refine ⟨fun _ => 0, fun x => ⟨by simp, by simp⟩⟩
  add_mem' := by
    rintro D₁ D₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    refine ⟨fun S => a₁ S + a₂ S, fun x => ?_⟩
    obtain ⟨hfin₁, hsum₁⟩ := h₁ x
    obtain ⟨hfin₂, hsum₂⟩ := h₂ x
    have hsub : {S ∈ P | ((a₁ S + a₂ S : finsetSubalgebra S) : InfiniteTensorProduct F A) * x -
        x * ((a₁ S + a₂ S : finsetSubalgebra S) : InfiniteTensorProduct F A) ≠ 0} ⊆
        {S ∈ P | (a₁ S : InfiniteTensorProduct F A) * x -
          x * (a₁ S : InfiniteTensorProduct F A) ≠ 0} ∪
        {S ∈ P | (a₂ S : InfiniteTensorProduct F A) * x -
          x * (a₂ S : InfiniteTensorProduct F A) ≠ 0} := by
      intro S hS
      by_cases h01 : (a₁ S : InfiniteTensorProduct F A) * x -
          x * (a₁ S : InfiniteTensorProduct F A) = 0
      · right
        refine ⟨hS.1, fun h02 => hS.2 ?_⟩
        simp only [Subalgebra.coe_add, add_mul, mul_add]
        have heq : ((a₁ S : InfiniteTensorProduct F A) * x +
            (a₂ S : InfiniteTensorProduct F A) * x) -
            (x * (a₁ S : InfiniteTensorProduct F A) +
            x * (a₂ S : InfiniteTensorProduct F A)) =
            ((a₁ S : InfiniteTensorProduct F A) * x -
            x * (a₁ S : InfiniteTensorProduct F A)) +
            ((a₂ S : InfiniteTensorProduct F A) * x -
            x * (a₂ S : InfiniteTensorProduct F A)) := by abel
        rw [heq, h01, h02, add_zero]
      · exact Or.inl ⟨hS.1, h01⟩
    have hfin := (hfin₁.union hfin₂).subset hsub
    refine ⟨hfin, ?_⟩
    let U := hfin₁.toFinset ∪ hfin₂.toFinset
    have hUP : ∀ S ∈ U, S ∈ P := by
      intro S hS
      simp only [U, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hS
      rcases hS with hS | hS <;> exact hS.1
    have hU_sub : hfin.toFinset ⊆ U := by
      intro S hS
      rw [hfin.mem_toFinset] at hS
      simpa [U, hfin₁.mem_toFinset, hfin₂.mem_toFinset] using hsub hS
    rw [sum_toFinset_eq_of_subset P _ hfin₁ Finset.subset_union_left hUP] at hsum₁
    rw [sum_toFinset_eq_of_subset P _ hfin₂ Finset.subset_union_right hUP] at hsum₂
    change ∑ S ∈ hfin.toFinset,
      (((a₁ S + a₂ S : finsetSubalgebra S) : InfiniteTensorProduct F A) * x -
        x * ((a₁ S + a₂ S : finsetSubalgebra S) : InfiniteTensorProduct F A)) =
      D₁.val x + D₂.val x
    rw [sum_toFinset_eq_of_subset P _ hfin hU_sub hUP,
      ← hsum₁, ← hsum₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Subalgebra.coe_add, add_mul, mul_add]
    abel
  smul_mem' := by
    rintro c D ⟨a, hD⟩
    refine ⟨fun S => c • a S, fun x => ?_⟩
    obtain ⟨hfin, hsum⟩ := hD x
    have hsub : {S ∈ P | ((c • a S : finsetSubalgebra S) : InfiniteTensorProduct F A) * x -
        x * ((c • a S : finsetSubalgebra S) : InfiniteTensorProduct F A) ≠ 0} ⊆
        {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
          x * (a S : InfiniteTensorProduct F A) ≠ 0} := by
      intro S hS
      refine ⟨hS.1, fun h0 => hS.2 ?_⟩
      simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, h0, smul_zero]
    have hfin' := hfin.subset hsub
    refine ⟨hfin', ?_⟩
    have hsub' : hfin'.toFinset ⊆ hfin.toFinset := by
      intro S hS
      rw [hfin'.mem_toFinset] at hS
      exact hfin.mem_toFinset.mpr (hsub hS)
    rw [sum_toFinset_eq_of_subset P _ hfin' hsub' fun S hS => (hfin.mem_toFinset.mp hS).1]
    change (∑ S ∈ hfin.toFinset, (c • (a S : InfiniteTensorProduct F A) * x -
        x * (c • (a S : InfiniteTensorProduct F A)))) = c • D.val x
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Membership characterization for `InfiniteTensorProduct.sparseDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_sparseDerivationSubmodule
    (F : Type*) [Field F] (A : ℕ → Type*) [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    (P : Set (Finset ℕ)) (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) :
    D ∈ sparseDerivationSubmodule F A P ↔
      ∃ a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S, IsSparseAdSum P a D :=
  Iff.rfl

/-- Monotonicity of `InfiniteTensorProduct.sparseDerivationSubmodule` under set inclusion. -/
theorem sparseDerivationSubmodule_mono
    (F : Type*) [Field F] (A : ℕ → Type*) [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    {P Q : Set (Finset ℕ)} (hPQ : P ⊆ Q) :
    sparseDerivationSubmodule F A P ≤ sparseDerivationSubmodule F A Q := by
  classical
  rintro D ⟨a, ha⟩
  let b : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S :=
    fun S => if hS : S ∈ P then a S else 0
  refine ⟨b, fun x => ?_⟩
  obtain ⟨hfin, hsum⟩ := ha x
  have heq : {S ∈ Q | (b S : InfiniteTensorProduct F A) * x -
      x * (b S : InfiniteTensorProduct F A) ≠ 0} =
      {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0} := by
    ext S
    by_cases hS : S ∈ P
    · simp [b, hS, hPQ hS]
    · simp [b, hS]
  have hfin' : {S ∈ Q | (b S : InfiniteTensorProduct F A) * x -
      x * (b S : InfiniteTensorProduct F A) ≠ 0}.Finite := heq ▸ hfin
  refine ⟨hfin', ?_⟩
  have hto : hfin'.toFinset = hfin.toFinset := by
    ext S
    simp [hfin.mem_toFinset, heq]
  rw [hto, ← hsum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSP : S ∈ P := (hfin.mem_toFinset.mp hS).1
  simp [b, hSP]

end SparseSubmodule

/-! ### 3. Bezushchak's Theorem (`Der(⨂_{i ∈ ℕ} A_i) = ⋃_℘ D_℘`) -/

section MatrixInnerRealization

/-- Canonical element realizing any derivation `D` on a unital matrix subalgebra
`B ≃ₐ[F] Matrix (Fin N) (Fin N) F` (`0 < N`) as the inner commutator `X * b - b * X`. -/
@[expose]
noncomputable def matrixSubalgebraInnerGen {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {B : Subalgebra F R} {N : ℕ} (hN : 0 < N)
    (e : B ≃ₐ[F] Matrix (Fin N) (Fin N) F)
    (D : TauCeti.derivationLieAlgebra F R) : R :=
  let p₀ : Fin N := ⟨0, hN⟩
  ∑ p : Fin N,
    (D : Module.End F R) (e.symm (Matrix.single p p₀ 1) : R) *
      (e.symm (Matrix.single p₀ p 1) : R)

/-- Definitional formula for `InfiniteTensorProduct.matrixSubalgebraInnerGen`. -/
theorem matrixSubalgebraInnerGen_def {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {B : Subalgebra F R} {N : ℕ} (hN : 0 < N)
    (e : B ≃ₐ[F] Matrix (Fin N) (Fin N) F)
    (D : TauCeti.derivationLieAlgebra F R) :
    matrixSubalgebraInnerGen hN e D =
      ∑ p : Fin N,
        (D : Module.End F R) (e.symm (Matrix.single p ⟨0, hN⟩ 1) : R) *
          (e.symm (Matrix.single ⟨0, hN⟩ p 1) : R) :=
  rfl

/-- For `N = 1`, `InfiniteTensorProduct.matrixSubalgebraInnerGen` vanishes identically. -/
theorem matrixSubalgebraInnerGen_eq_zero_of_eq_one
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {B : Subalgebra F R} {N : ℕ} (hN : 0 < N) (hN1 : N = 1)
    (e : B ≃ₐ[F] Matrix (Fin N) (Fin N) F)
    (D : TauCeti.derivationLieAlgebra F R) :
    matrixSubalgebraInnerGen hN e D = 0 := by
  subst hN1
  rw [matrixSubalgebraInnerGen_def]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hp : p = ⟨0, hN⟩ := Subsingleton.elim p ⟨0, hN⟩
  subst hp
  have hmat : Matrix.single (⟨0, hN⟩ : Fin 1) (⟨0, hN⟩ : Fin 1) (1 : F) = 1 := by
    ext a b
    have ha : a = ⟨0, hN⟩ := Subsingleton.elim a ⟨0, hN⟩
    have hb : b = ⟨0, hN⟩ := Subsingleton.elim b ⟨0, hN⟩
    subst ha hb
    simp
  rw [hmat, map_one, OneMemClass.coe_one, TauCeti.derivationLieAlgebra.apply_one_eq_zero,
    zero_mul]

/-- **Matrix-unit inner-derivation realization**: for any unital `F`-subalgebra `B` of `R`
isomorphic to `Matrix (Fin N) (Fin N) F` (`0 < N`), any derivation `D` of `R` agrees on `B` with
the inner derivation `b ↦ X * b - b * X` for `X = matrixSubalgebraInnerGen hN e D`. -/
theorem apply_eq_commutator_matrixSubalgebraInnerGen
    {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {B : Subalgebra F R} {N : ℕ} (hN : 0 < N)
    (e : B ≃ₐ[F] Matrix (Fin N) (Fin N) F)
    (D : TauCeti.derivationLieAlgebra F R) :
    ∀ b ∈ B, (D : Module.End F R) b =
      matrixSubalgebraInnerGen hN e D * b - b * matrixSubalgebraInnerGen hN e D := by
  classical
  let p₀ : Fin N := ⟨0, hN⟩
  let E : Fin N → Fin N → R := fun i j => (e.symm (Matrix.single i j (1 : F)) : R)
  have hsingle_mul : ∀ i j k l : Fin N,
      Matrix.single i j (1 : F) * Matrix.single k l (1 : F) =
        if j = k then Matrix.single i l (1 : F) else 0 := by
    intro i j k l
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hjk : j = k
      · subst hjk
        by_cases hia : i = a <;> by_cases hlb : l = b <;> simp [hia, hlb]
      · simp [hjk]
    · intro x _ hxk
      simp [hxk.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hEmul : ∀ i j k l : Fin N, E i j * E k l = if j = k then E i l else 0 := by
    intro i j k l
    simp only [E, ← Subalgebra.coe_mul, ← map_mul, hsingle_mul]
    by_cases hjk : j = k <;> simp [hjk]
  have hEdiag : (∑ p : Fin N, E p p) = 1 := by
    have h1 : (∑ p : Fin N, Matrix.single p p (1 : F)) = 1 := by
      ext a b
      rw [Matrix.sum_apply, Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab
          simp
        · simp [hab]
      · intro p _ hpa
        simp [hpa]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    have h2 : (∑ p : Fin N, e.symm (Matrix.single p p (1 : F))) = 1 := by
      rw [← map_sum, h1, map_one]
    simpa [E] using congrArg (Subtype.val : B → R) h2
  have hunit : ∀ i j : Fin N, (D : Module.End F R) (E i j) =
      matrixSubalgebraInnerGen hN e D * E i j - E i j * matrixSubalgebraInnerGen hN e D := by
    intro i j
    have hleft : matrixSubalgebraInnerGen hN e D * E i j =
        (D : Module.End F R) (E i p₀) * E p₀ j := by
      rw [matrixSubalgebraInnerGen_def, Finset.sum_mul]
      change (∑ p : Fin N, (D : Module.End F R) (E p p₀) * E p₀ p * E i j) =
        (D : Module.End F R) (E i p₀) * E p₀ j
      rw [Finset.sum_eq_single i]
      · rw [mul_assoc, hEmul]
        simp
      · intro p _ hpi
        rw [mul_assoc, hEmul]
        simp [hpi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hright : E i j * matrixSubalgebraInnerGen hN e D =
        (D : Module.End F R) (E i p₀) * E p₀ j - (D : Module.End F R) (E i j) := by
      rw [matrixSubalgebraInnerGen_def, Finset.mul_sum]
      change (∑ p : Fin N, E i j * ((D : Module.End F R) (E p p₀) * E p₀ p)) =
        (D : Module.End F R) (E i p₀) * E p₀ j - (D : Module.End F R) (E i j)
      have hterm : ∀ p : Fin N, E i j * ((D : Module.End F R) (E p p₀) * E p₀ p) =
          (D : Module.End F R) (E i j * E p p₀) * E p₀ p -
            (D : Module.End F R) (E i j) * (E p p₀ * E p₀ p) := by
        intro p
        rw [TauCeti.derivationLieAlgebra.leibniz D (E i j) (E p p₀)]
        simp only [add_mul, mul_assoc]
        abel
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum1 : (∑ p : Fin N, (D : Module.End F R) (E i j * E p p₀) * E p₀ p) =
          (D : Module.End F R) (E i p₀) * E p₀ j := by
        rw [Finset.sum_eq_single j]
        · rw [hEmul]
          simp
        · intro p _ hpj
          rw [hEmul]
          simp [hpj.symm]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      have hsum2 : (∑ p : Fin N, E p p₀ * E p₀ p) = 1 := by
        have hpp : ∀ p : Fin N, E p p₀ * E p₀ p = E p p := fun p => by
          rw [hEmul]
          simp
        simp_rw [hpp, hEdiag]
      rw [hsum1, hsum2, mul_one]
    rw [hleft, hright]
    abel
  intro b hb
  have hb_decomp : b = ∑ i : Fin N, ∑ j : Fin N, (e ⟨b, hb⟩ i j) • E i j := by
    have hmat : e ⟨b, hb⟩ =
        ∑ i : Fin N, ∑ j : Fin N, (e ⟨b, hb⟩ i j) • Matrix.single i j (1 : F) := by
      ext r c
      rw [Matrix.sum_apply, Finset.sum_eq_single r]
      · rw [Matrix.sum_apply, Finset.sum_eq_single c]
        · simp
        · intro j _ hjc
          simp [hjc]
        · intro hc
          exact False.elim (hc (Finset.mem_univ c))
      · intro i _ hir
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hir]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))
    have hB : (⟨b, hb⟩ : B) =
        ∑ i : Fin N, ∑ j : Fin N, (e ⟨b, hb⟩ i j) • e.symm (Matrix.single i j (1 : F)) := by
      apply e.injective
      simpa only [map_sum, map_smul, AlgEquiv.apply_symm_apply] using hmat
    dsimp only [E]
    simpa only [map_sum, map_smul, Subalgebra.coe_val] using congrArg B.val hB
  rw [hb_decomp]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hunit i j]

end MatrixInnerRealization

section BezushchakTheorem

private theorem finset_prod_pos_nat (s : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) :
    0 < ∏ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hd a) ih

private theorem stage_sdiff_subset_Ico (m r : ℕ) :
    Finset.range r \ Finset.range m ⊆ Finset.Ico m r := by
  intro k hk
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk ⊢
  omega

/-- **Bezushchak's theorem (matrix-order family form)**: for any countable family `A : ℕ → Type*`
of unital `F`-algebras with `A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F` and `0 < d i` for all
`i : ℕ`, every derivation `D` of `InfiniteTensorProduct F A` belongs to
`sparseDerivationSubmodule F A P` for some sparse system `P : Set (Finset ℕ)`. -/
theorem exists_isSparseSystem_mem_sparseDerivationSubmodule_of_matrixEquiv
    {F : Type*} [Field F] {A : ℕ → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F))
    (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) :
    ∃ P : Set (Finset ℕ), Finset.IsSparseSystem P ∧ D ∈ sparseDerivationSubmodule F A P := by
  classical
  let N : ℕ → ℕ := fun m => ∏ i ∈ Finset.range m, d i
  have hN : ∀ m, 0 < N m := fun m => finset_prod_pos_nat (Finset.range m) d hd
  let e : ∀ m : ℕ,
      finsetSubalgebra (F := F) (A := A) (Finset.range m) ≃ₐ[F]
        Matrix (Fin (N m)) (Fin (N m)) F := fun m =>
    (AlgEquiv.ofInjective (stageAlgHom (R := F) (A := A) (Finset.range m))
      (stageAlgHom_injective_of_matrixEquiv hd hA (Finset.range m))).symm.trans
      (finsetTensorProdAlgEquiv hA (Finset.range m))
  let X : ℕ → InfiniteTensorProduct F A := fun m =>
    matrixSubalgebraInnerGen (hN m) (e m) D
  have hX0 : X 0 = 0 :=
    matrixSubalgebraInnerGen_eq_zero_of_eq_one (hN 0) (by simp [N]) (e 0) D
  have hX_spec : ∀ (m : ℕ) (b : InfiniteTensorProduct F A),
      b ∈ finsetSubalgebra (F := F) (A := A) (Finset.range m) →
      D.val b = X m * b - b * X m :=
    fun m => apply_eq_commutator_matrixSubalgebraInnerGen (hN m) (e m) D
  let Y : ℕ → InfiniteTensorProduct F A := fun m => X (m + 1) - X m
  have hk_ex : ∀ m : ℕ, ∃ k : ℕ,
      Y m ∈ Set.range (stageAlgHom (R := F) (A := A) (Finset.range k)) :=
    fun m => exists_mem_range_stageAlgHom_range (Y m)
  let k : ℕ → ℕ := fun m => Classical.choose (hk_ex m)
  let r : ℕ → ℕ := Nat.rec (max 1 (k 0)) fun m rm => max (rm + 1) (k (m + 1))
  have hr_gt : ∀ m, m < r m := by
    intro m
    induction m with
    | zero => exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (k 0))
    | succ m ih =>
      exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (le_max_left (r m + 1) (k (m + 1)))
  have hkr : ∀ m, k m ≤ r m := by
    intro m
    cases m with
    | zero => exact le_max_right 1 (k 0)
    | succ m => exact le_max_right (r m + 1) (k (m + 1))
  have hY_mem : ∀ m : ℕ, Y m ∈ finsetSubalgebra (F := F) (A := A) (Finset.Ico m (r m)) := by
    intro m
    have hym_ex : Y m ∈ Set.range (stageAlgHom (R := F) (A := A) (Finset.range (k m))) :=
      Classical.choose_spec (hk_ex m)
    obtain ⟨ym₀, hym₀⟩ := hym_ex
    have hkr_sub : Finset.range (k m) ⊆ Finset.range (r m) := Finset.range_mono (hkr m)
    let ym : ⨂[F] (j : Finset.range (r m)), A j := stageTransition hkr_sub ym₀
    have hym : stageAlgHom (R := F) (A := A) (Finset.range (r m)) ym = Y m := by
      rw [stageAlgHom_stageTransition, hym₀]
    have hmr : Finset.range m ⊆ Finset.range (r m) :=
      Finset.range_mono (Nat.le_of_lt (hr_gt m))
    have hcomm : ∀ x : ⨂[F] (i : Finset.range m), A i,
        Commute (stageTransition hmr x) ym := by
      intro x
      have hx_inj := stageAlgHom_injective_of_matrixEquiv hd hA (Finset.range (r m))
      apply hx_inj
      rw [map_mul, map_mul, stageAlgHom_stageTransition, hym]
      let b := stageAlgHom (R := F) (A := A) (Finset.range m) x
      have hbm : b ∈ finsetSubalgebra (F := F) (A := A) (Finset.range m) := ⟨x, rfl⟩
      have hbm1 : b ∈ finsetSubalgebra (F := F) (A := A) (Finset.range (m + 1)) :=
        finsetSubalgebra_mono (Finset.range_mono (Nat.le_succ m)) hbm
      have h1 : D.val b = X m * b - b * X m := hX_spec m b hbm
      have h2 : D.val b = X (m + 1) * b - b * X (m + 1) := hX_spec (m + 1) b hbm1
      change b * Y m = Y m * b
      have hsub : (X (m + 1) - X m) * b - b * (X (m + 1) - X m) = 0 := by
        have hid : (X (m + 1) - X m) * b - b * (X (m + 1) - X m) =
            (X (m + 1) * b - b * X (m + 1)) - (X m * b - b * X m) := by
          simp only [sub_mul, mul_sub]
          abel
        rw [hid, ← h2, ← h1, sub_self]
      exact (sub_eq_zero.mp hsub).symm
    obtain ⟨w, hw⟩ := (centralizer_stageTransition_eq hmr (hN m)
      (finsetTensorProdAlgEquiv hA (Finset.range m)) ym).mp hcomm
    let z : ⨂[F] (i : Finset.Ico m (r m)), A i :=
      stageTransition (stage_sdiff_subset_Ico m (r m)) w
    refine ⟨z, ?_⟩
    have hIco_sub : Finset.Ico m (r m) ⊆ Finset.range (r m) :=
      fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    have hcomp : stageTransition hIco_sub z = stageTransition Finset.sdiff_subset w := by
      dsimp only [z]
      rw [← AlgHom.comp_apply, stageTransition_comp]
    change stageAlgHom (R := F) (A := A) (Finset.Ico m (r m)) z = Y m
    rw [← stageAlgHom_stageTransition hIco_sub z, hcomp, hw, hym]
  let P : Set (Finset ℕ) := Finset.sparseClosure {Finset.Ico m (r m) | m : ℕ}
  refine ⟨P, Finset.isSparseSystem_sparseClosure_Ico r, ?_⟩
  have hIco_inj : Function.Injective fun m : ℕ => Finset.Ico m (r m) := by
    intro m₁ m₂ heq
    dsimp only at heq
    have hm1 : m₁ ∈ Finset.Ico m₂ (r m₂) := by
      rw [← heq]
      exact Finset.mem_Ico.mpr ⟨le_rfl, hr_gt m₁⟩
    have hm2 : m₂ ∈ Finset.Ico m₁ (r m₁) := by
      rw [heq]
      exact Finset.mem_Ico.mpr ⟨le_rfl, hr_gt m₂⟩
    exact le_antisymm (Finset.mem_Ico.mp hm2).1 (Finset.mem_Ico.mp hm1).1
  let a : ∀ S : Finset ℕ, finsetSubalgebra (F := F) (A := A) S := fun S =>
    if hS : ∃ m : ℕ, S = Finset.Ico m (r m) then
      ⟨Y (Classical.choose hS),
        Eq.mpr (congrArg (fun T => Y (Classical.choose hS) ∈
          finsetSubalgebra (F := F) (A := A) T) (Classical.choose_spec hS))
          (hY_mem (Classical.choose hS))⟩
    else 0
  have ha_Ico : ∀ m : ℕ, (a (Finset.Ico m (r m)) : InfiniteTensorProduct F A) = Y m := by
    intro m
    have hEx : ∃ k : ℕ, Finset.Ico m (r m) = Finset.Ico k (r k) := ⟨m, rfl⟩
    simp only [a, dite_eq_left hEx]
    exact congrArg Y (hIco_inj (Classical.choose_spec hEx).symm)
  refine ⟨a, fun x => ?_⟩
  obtain ⟨M, yM, hyM⟩ := exists_mem_range_stageAlgHom_range x
  have hxM : x ∈ finsetSubalgebra (F := F) (A := A) (Finset.range M) := ⟨yM, hyM⟩
  let U : Finset (Finset ℕ) := (Finset.range M).image fun m => Finset.Ico m (r m)
  have hsub : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0} ⊆ U := by
    intro S hS
    by_cases hEx : ∃ m : ℕ, S = Finset.Ico m (r m)
    · obtain ⟨m, rfl⟩ := hEx
      change (Finset.Ico m (r m) ∈ P ∧
        (a (Finset.Ico m (r m)) : InfiniteTensorProduct F A) * x -
          x * (a (Finset.Ico m (r m)) : InfiniteTensorProduct F A) ≠ 0) at hS
      rw [ha_Ico m] at hS
      by_cases hmM : m < M
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hmM)
      · have hMm : M ≤ m := Nat.le_of_not_lt hmM
        have hxm : x ∈ finsetSubalgebra (F := F) (A := A) (Finset.range m) :=
          finsetSubalgebra_mono (Finset.range_mono hMm) hxM
        have hxm1 : x ∈ finsetSubalgebra (F := F) (A := A) (Finset.range (m + 1)) :=
          finsetSubalgebra_mono (Finset.range_mono (Nat.le_succ m)) hxm
        have h0 : Y m * x - x * Y m = 0 := by
          have hid : (X (m + 1) - X m) * x - x * (X (m + 1) - X m) =
              (X (m + 1) * x - x * X (m + 1)) - (X m * x - x * X m) := by
            simp only [sub_mul, mul_sub]
            abel
          rw [hid, ← hX_spec (m + 1) x hxm1, ← hX_spec m x hxm, sub_self]
        exact False.elim (hS.2 h0)
    · have ha0 : (a S : InfiniteTensorProduct F A) = 0 := by simp [a, hEx]
      simp [ha0] at hS
  have hfin : {S ∈ P | (a S : InfiniteTensorProduct F A) * x -
      x * (a S : InfiniteTensorProduct F A) ≠ 0}.Finite := U.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hUP : ∀ S ∈ U, S ∈ P := by
    intro S hS
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.Ico_mem_sparseClosure_Ico hr_gt m
  have htoU : hfin.toFinset ⊆ U := fun S hS => hsub (hfin.mem_toFinset.mp hS)
  rw [sum_toFinset_eq_of_subset P _ hfin htoU hUP]
  rw [Finset.sum_image (fun m₁ _ m₂ _ h => hIco_inj h)]
  simp_rw [ha_Ico]
  have htel : ∀ M : ℕ, (∑ m ∈ Finset.range M, (Y m * x - x * Y m)) = X M * x - x * X M := by
    intro M
    induction M with
    | zero => simp [hX0]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Y, sub_mul, mul_sub]
      abel
  rw [htel M, ← hX_spec M x hxM]

/-- **Bezushchak's theorem**: for any countable family `A : ℕ → Type*` of unital `F`-algebras
each isomorphic to a positive-size matrix algebra over `F`, every derivation `D` of
`InfiniteTensorProduct F A` belongs to `sparseDerivationSubmodule F A P` for some sparse system
`P : Set (Finset ℕ)`. -/
theorem exists_isSparseSystem_mem_sparseDerivationSubmodule
    {F : Type*} [Field F] {A : ℕ → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    (hA : ∀ i : ℕ, ∃ d : ℕ, 0 < d ∧ Nonempty (A i ≃ₐ[F] Matrix (Fin d) (Fin d) F))
    (D : TauCeti.derivationLieAlgebra F (InfiniteTensorProduct F A)) :
    ∃ P : Set (Finset ℕ), Finset.IsSparseSystem P ∧ D ∈ sparseDerivationSubmodule F A P := by
  classical
  exact exists_isSparseSystem_mem_sparseDerivationSubmodule_of_matrixEquiv
    (fun i => (Classical.choose_spec (hA i)).1)
    (fun i => (Classical.choose_spec (hA i)).2) D

/-- **Bezushchak's theorem (`Der(⨂_{i ∈ ℕ} A_i) = ⋃_℘ D_℘`)**: the derivation Lie algebra of a
countable infinite tensor product of positive-size matrix algebras over `F` is the supremum of the
sparse derivation submodules `sparseDerivationSubmodule F A P` over all sparse systems `P`. -/
theorem derivation_eq_iSup_sparseDerivationSubmodule
    {F : Type*} [Field F] {A : ℕ → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    (hA : ∀ i : ℕ, ∃ d : ℕ, 0 < d ∧ Nonempty (A i ≃ₐ[F] Matrix (Fin d) (Fin d) F)) :
    (⨆ P : {P : Set (Finset ℕ) // Finset.IsSparseSystem P},
      sparseDerivationSubmodule F A P.1) = ⊤ := by
  rw [← top_le_iff]
  intro D _
  obtain ⟨P, hP, hD⟩ := exists_isSparseSystem_mem_sparseDerivationSubmodule hA D
  exact Submodule.mem_iSup_of_mem ⟨P, hP⟩ hD

/-- Bounded-supremum form of
`Algebra.InfiniteTensorProduct.derivation_eq_iSup_sparseDerivationSubmodule`. -/
theorem derivation_eq_biSup_sparseDerivationSubmodule
    {F : Type*} [Field F] {A : ℕ → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    (hA : ∀ i : ℕ, ∃ d : ℕ, 0 < d ∧ Nonempty (A i ≃ₐ[F] Matrix (Fin d) (Fin d) F)) :
    (⨆ P ∈ {P : Set (Finset ℕ) | Finset.IsSparseSystem P},
      sparseDerivationSubmodule F A P) = ⊤ := by
  rw [← top_le_iff]
  intro D _
  obtain ⟨P, hP, hD⟩ := exists_isSparseSystem_mem_sparseDerivationSubmodule hA D
  exact Submodule.mem_iSup_of_mem P (Submodule.mem_iSup_of_mem hP hD)

/-- Concrete non-vacuity witness on the rational UHF $2^\infty$ algebra
$\bigotimes_{n \in \mathbb{N}} M_2(\mathbb{Q})$: the formal adjoint series
$\sum_{k \in \mathbb{N}} \mathrm{ad}(e_{01}^{(k)})$ defines a genuine derivation in
`sparseDerivationSubmodule ℚ (fun _ => Matrix (Fin 2) (Fin 2) ℚ) P` for a sparse system `P`,
converges pointwise in the discrete topology as
`∑' k, (singleAlgHom k (Matrix.single 0 1 1) * x - x * singleAlgHom k (Matrix.single 0 1 1))`,
and is **not** an inner derivation of
`InfiniteTensorProduct ℚ (fun _ => Matrix (Fin 2) (Fin 2) ℚ)`. -/
private theorem uhfTwoRat_nonInner_sparseDerivation_witness :
    ∃ (P : Set (Finset ℕ))
      (D : TauCeti.derivationLieAlgebra ℚ
        (InfiniteTensorProduct ℚ (fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ))),
      Finset.IsSparseSystem P ∧
        D ∈ sparseDerivationSubmodule ℚ (fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ) P ∧
        D ∉ Set.range (TauCeti.innerDerivation
          (A := InfiniteTensorProduct ℚ (fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ)) ℚ) ∧
        (∀ [TopologicalSpace
              (InfiniteTensorProduct ℚ (fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ))]
            [DiscreteTopology
              (InfiniteTensorProduct ℚ (fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ))]
            (x : InfiniteTensorProduct ℚ (fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ)),
          (∑' k : ℕ,
            (singleAlgHom (R := ℚ) (A := fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ)
                k (Matrix.single 0 1 1) * x -
              x * singleAlgHom (R := ℚ) (A := fun _ : ℕ => Matrix (Fin 2) (Fin 2) ℚ)
                k (Matrix.single 0 1 1))) =
            D.val x) := by
  classical
  let A : ℕ → Type := fun _ => Matrix (Fin 2) (Fin 2) ℚ
  let r : ℕ → ℕ := fun k => k + 1
  have hr : ∀ k : ℕ, k < r k := fun k => Nat.lt_succ_self k
  let P : Set (Finset ℕ) := Finset.sparseClosure {Finset.Ico k (r k) | k : ℕ}
  have hP : Finset.IsSparseSystem P := Finset.isSparseSystem_sparseClosure_Ico r
  let e01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  have he01_mem : ∀ k : ℕ, singleAlgHom (R := ℚ) (A := A) k e01 ∈
      finsetSubalgebra (F := ℚ) (A := A) {k} := by
    intro k
    rw [singleAlgHom_def]
    exact ⟨_, rfl⟩
  let a : ∀ S : Finset ℕ, finsetSubalgebra (F := ℚ) (A := A) S := fun S =>
    if hS : ∃ k : ℕ, S = {k} then
      ⟨singleAlgHom (R := ℚ) (A := A) (Classical.choose hS) e01,
        Eq.mpr (congrArg (fun T =>
          singleAlgHom (R := ℚ) (A := A) (Classical.choose hS) e01 ∈
            finsetSubalgebra (F := ℚ) (A := A) T) (Classical.choose_spec hS))
          (he01_mem (Classical.choose hS))⟩
    else 0
  have ha_singleton : ∀ k : ℕ, (a {k} : InfiniteTensorProduct ℚ A) =
      singleAlgHom (R := ℚ) (A := A) k e01 := by
    intro k
    have hEx : ∃ m : ℕ, ({k} : Finset ℕ) = {m} := ⟨k, rfl⟩
    simp only [a, dite_eq_left hEx]
    exact congrArg (fun idx => singleAlgHom (R := ℚ) (A := A) idx e01)
      (Finset.singleton_injective (Classical.choose_spec hEx).symm)
  obtain ⟨D, hD, _⟩ := exists_derivation_of_sparseAdSum hP a
  have hP_singleton : ∀ S ∈ P, ∃ k : ℕ, S = {k} := by
    rintro S ⟨hSne, T, ⟨k, rfl⟩, hST⟩
    have hT : Finset.Ico k (k + 1) = {k} := Nat.Ico_succ_singleton k
    rw [hT] at hST
    rcases Finset.subset_singleton_iff.mp hST with rfl | rfl
    · obtain ⟨s0, hs0⟩ := hSne
      exact False.elim (Finset.notMem_empty s0 hs0)
    · exact ⟨k, rfl⟩
  have hD_eval_single : ∀ (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℚ),
      D.val (singleAlgHom (R := ℚ) (A := A) n M) =
        singleAlgHom (R := ℚ) (A := A) n (e01 * M - M * e01) := by
    intro n M
    let x := singleAlgHom (R := ℚ) (A := A) n M
    obtain ⟨hfin, hsum⟩ := hD x
    have hx_mem : x ∈ finsetSubalgebra (F := ℚ) (A := A) {n} := by
      dsimp only [x]
      rw [singleAlgHom_def]
      exact ⟨_, rfl⟩
    have hsub : {S ∈ P | (a S : InfiniteTensorProduct ℚ A) * x -
        x * (a S : InfiniteTensorProduct ℚ A) ≠ 0} ⊆ ({ {n} } : Finset (Finset ℕ)) := by
      intro S hS
      obtain ⟨k, rfl⟩ := hP_singleton S hS.1
      change (({k} : Finset ℕ) ∈ P ∧
        (a {k} : InfiniteTensorProduct ℚ A) * x -
          x * (a {k} : InfiniteTensorProduct ℚ A) ≠ 0) at hS
      rw [ha_singleton k] at hS
      by_cases hkn : k = n
      · subst hkn
        exact Finset.mem_singleton_self ({k} : Finset ℕ)
      · have hdisj : Disjoint ({k} : Finset ℕ) ({n} : Finset ℕ) :=
          Finset.disjoint_singleton.mpr hkn
        have hk_mem : singleAlgHom (R := ℚ) (A := A) k e01 ∈
            finsetSubalgebra (F := ℚ) (A := A) {k} := he01_mem k
        have hcomm := commute_of_mem_finsetSubalgebra_of_disjoint hdisj hk_mem hx_mem
        exact False.elim (hS.2 (sub_eq_zero.mpr hcomm.eq))
    have hnP : ({n} : Finset ℕ) ∈ P := by
      have hIco : ({n} : Finset ℕ) = Finset.Ico n (r n) := (Nat.Ico_succ_singleton n).symm
      rw [hIco]
      exact Finset.Ico_mem_sparseClosure_Ico hr n
    have hto : hfin.toFinset ⊆ ({ {n} } : Finset (Finset ℕ)) :=
      fun S hS => hsub (hfin.mem_toFinset.mp hS)
    rw [← hsum, sum_toFinset_eq_of_subset P _ hfin hto (fun S hS => by
      rw [Finset.mem_singleton.mp hS]; exact hnP)]
    rw [Finset.sum_singleton, ha_singleton n]
    simp only [x, ← map_mul, ← map_sub]
  refine ⟨P, D, hP, ⟨a, hD⟩, ?_, ?_⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨n, y, hy⟩ := exists_mem_range_stageAlgHom_range (R := ℚ) (A := A) z
    have hzn : z ∈ finsetSubalgebra (F := ℚ) (A := A) (Finset.range n) := ⟨y, hy⟩
    let e10 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
    let x := singleAlgHom (R := ℚ) (A := A) n e10
    have hxn : x ∈ finsetSubalgebra (F := ℚ) (A := A) {n} := by
      dsimp only [x]
      rw [singleAlgHom_def]
      exact ⟨_, rfl⟩
    have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hcomm := commute_of_mem_finsetSubalgebra_of_disjoint hdisj hzn hxn
    have hzero : (TauCeti.innerDerivation (A := InfiniteTensorProduct ℚ A) ℚ z).val x = 0 := by
      have hcoe :
          (TauCeti.innerDerivation (A := InfiniteTensorProduct ℚ A) ℚ z).val x = z * x - x * z :=
        LinearMap.congr_fun (TauCeti.coe_innerDerivation ℚ z) x
      rw [hcoe]
      exact sub_eq_zero.mpr hcomm.eq
    have hnonzero :
        (TauCeti.innerDerivation (A := InfiniteTensorProduct ℚ A) ℚ z).val x =
          singleAlgHom (R := ℚ) (A := A) n (e01 * e10 - e10 * e01) :=
      hD_eval_single n e10
    have hinj : Function.Injective (singleAlgHom (R := ℚ) (A := A) n) :=
      @RingHom.injective _ _ _ _ _
        (nontrivial_of_matrixEquiv (F := ℚ) (A := A) (fun _ => Nat.zero_lt_two)
          (fun _ => ⟨AlgEquiv.refl⟩))
        (singleAlgHom (R := ℚ) (A := A) n).toRingHom
    have hmat0 : e01 * e10 - e10 * e01 = 0 :=
      hinj (by rw [← hnonzero, hzero, map_zero])
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hmat0
    simp [e01, e10] at h00
  · intro _ _ x
    obtain ⟨M, yM, hyM⟩ := exists_mem_range_stageAlgHom_range (R := ℚ) (A := A) x
    have hxM : x ∈ finsetSubalgebra (F := ℚ) (A := A) (Finset.range M) := ⟨yM, hyM⟩
    let f : ℕ → InfiniteTensorProduct ℚ A := fun k =>
      singleAlgHom (R := ℚ) (A := A) k e01 * x - x * singleAlgHom (R := ℚ) (A := A) k e01
    have hf_zero : ∀ k ∉ Finset.range M, f k = 0 := by
      intro k hk
      have hdisj : Disjoint ({k} : Finset ℕ) (Finset.range M) :=
        Finset.disjoint_singleton_left.mpr hk
      have hcomm := commute_of_mem_finsetSubalgebra_of_disjoint hdisj (he01_mem k) hxM
      exact sub_eq_zero.mpr hcomm.eq
    have hhas : HasSum f (∑ k ∈ Finset.range M, f k) :=
      hasSum_sum_of_ne_finset_zero hf_zero
    rw [hhas.tsum_eq]
    obtain ⟨hfin, hsum⟩ := hD x
    let U : Finset (Finset ℕ) := (Finset.range M).image (fun k : ℕ => ({k} : Finset ℕ))
    have hsub : {S ∈ P | (a S : InfiniteTensorProduct ℚ A) * x -
        x * (a S : InfiniteTensorProduct ℚ A) ≠ 0} ⊆ U := by
      intro S hS
      obtain ⟨k, rfl⟩ := hP_singleton S hS.1
      change (({k} : Finset ℕ) ∈ P ∧
        (a {k} : InfiniteTensorProduct ℚ A) * x -
          x * (a {k} : InfiniteTensorProduct ℚ A) ≠ 0) at hS
      rw [ha_singleton k] at hS
      by_cases hk : k ∈ Finset.range M
      · exact Finset.mem_image_of_mem _ hk
      · exact False.elim (hS.2 (hf_zero k hk))
    have hUP : ∀ S ∈ U, S ∈ P := by
      intro S hS
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hS
      have hIco : ({k} : Finset ℕ) = Finset.Ico k (r k) := (Nat.Ico_succ_singleton k).symm
      rw [hIco]
      exact Finset.Ico_mem_sparseClosure_Ico hr k
    have hto : hfin.toFinset ⊆ U := fun S hS => hsub (hfin.mem_toFinset.mp hS)
    rw [← hsum, sum_toFinset_eq_of_subset P _ hfin hto hUP]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha_singleton k]

end BezushchakTheorem

end Algebra.InfiniteTensorProduct

end PaperLib
