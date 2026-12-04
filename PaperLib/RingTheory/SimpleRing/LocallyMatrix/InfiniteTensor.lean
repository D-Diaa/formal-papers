/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.RingTheory.SimpleRing.Defs
public import PaperLib.RingTheory.SimpleRing.LocallyMatrix.Basic
public import PaperLib.RingTheory.TensorProduct.PiTensorProduct
public import TauCeti.LinearAlgebra.Matrix.TensorProduct

import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Colimit.DirectLimit

/-!
# Directed Infinite Tensor Products of Algebras and Locally Matrix Stage Structure

This module constructs directed infinite tensor products of unital associative algebras over a
commutative semiring, proves their universal property and isomorphism criterion for commuting
families of algebra homomorphisms, and establishes matrix tensor flattening, stage centralizer
identifications, and local matrix structure over fields.

## Main definitions

* `PaperLib.Algebra.InfiniteTensorProduct.stageTransition`,
  `PaperLib.Algebra.InfiniteTensorProduct.instDirectedSystem`: directed system of finite-subset
  tensor products of `R`-algebras along unit insertions.
* `PaperLib.Algebra.InfiniteTensorProduct`,
  `PaperLib.Algebra.InfiniteTensorProduct.instSemiring`,
  `PaperLib.Algebra.InfiniteTensorProduct.instRing`,
  `PaperLib.Algebra.InfiniteTensorProduct.instAlgebra`: directed colimit infinite tensor product
  and its ring and `R`-algebra instances.
* `PaperLib.Algebra.InfiniteTensorProduct.stageAlgHom`,
  `PaperLib.Algebra.InfiniteTensorProduct.singleAlgHom`: stage and single-factor embeddings.
* `PaperLib.Algebra.InfiniteTensorProduct.stageLift`,
  `PaperLib.Algebra.InfiniteTensorProduct.liftOfCommuting`,
  `PaperLib.Algebra.InfiniteTensorProduct.algEquivOfCommuting`,
  `PaperLib.Algebra.InfiniteTensorProduct.algEquivOfCommutingNat`,
  `PaperLib.Algebra.InfiniteTensorProduct.mapAlgHom`,
  `PaperLib.Algebra.InfiniteTensorProduct.congrAlgEquiv`: universal property lifts,
  isomorphisms from commuting families, and functoriality.
* `PaperLib.Matrix.tensorLeftAlgEquiv`, `PaperLib.Matrix.tensorProdAlgEquiv`,
  `PaperLib.PiTensorProduct.tmulAlgEquivDep`, `PaperLib.PiTensorProduct.sdiffAlgEquiv`,
  `PaperLib.PiTensorProduct.matrixFinsetAlgEquiv`,
  `PaperLib.Algebra.InfiniteTensorProduct.finsetTensorProdAlgEquiv`,
  `PaperLib.Algebra.InfiniteTensorProduct.finsetTensorProdAlgEquivGen`: matrix tensor
  flattening and finite-stage complement splittings.

## Main results

* `PaperLib.Algebra.InfiniteTensorProduct.stageAlgHom_comp_stageTransition`,
  `PaperLib.Algebra.InfiniteTensorProduct.commute_singleAlgHom`,
  `PaperLib.Algebra.InfiniteTensorProduct.exists_mem_range_stageAlgHom`,
  `PaperLib.Algebra.InfiniteTensorProduct.exists_finset_subset_range_stageAlgHom`,
  `PaperLib.Algebra.InfiniteTensorProduct.exists_mem_range_stageAlgHom_range`: stage
  compatibility, factor commutativity, and finite-stage exhaustion.
* `PaperLib.Algebra.InfiniteTensorProduct.algHom_ext`,
  `PaperLib.Matrix.centralizer_tensorLeft_eq`,
  `PaperLib.Algebra.InfiniteTensorProduct.centralizer_stageTransition_eq`: uniqueness of
  colimit homomorphisms and complementary-stage centralizer identifications.
* `PaperLib.Algebra.isUnitalLocallyMatrix_iff_exists_algHom`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.isSimpleRing`,
  `PaperLib.Algebra.IsUnitalLocallyMatrix.isCentral`,
  `PaperLib.Algebra.InfiniteTensorProduct.nontrivial_of_matrixEquiv`,
  `PaperLib.Algebra.InfiniteTensorProduct.isUnitalLocallyMatrix`,
  `PaperLib.Algebra.InfiniteTensorProduct.isSimpleRing_of_matrixEquiv`,
  `PaperLib.Algebra.InfiniteTensorProduct.isCentral_of_matrixEquiv`,
  `PaperLib.Algebra.InfiniteTensorProduct.existsUnique_normalizedTrace_of_charZero`: central
  simplicity of unital locally matrix algebras, locally matrix structure on infinite tensor
  products of matrix algebras, and unique normalized trace in characteristic zero.

## References

* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, `isbn:3-540-64243-9`.
* O. Bezushchak and B. Oliynyk, *Unital locally matrix algebras and Steinitz numbers*,
  J. Algebra Appl. 19 (2020), 2050180, `doi:10.1142/s0219498820501807`.
* J. G. Glimm, *On a certain class of operator algebras*,
  Trans. Amer. Math. Soc. 95 (1960), 318–340, `doi:10.1090/s0002-9947-1960-0112057-5`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189,
  Springer, New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
-/

public section

open scoped Kronecker Matrix TensorProduct

namespace PaperLib

namespace Algebra

namespace InfiniteTensorProduct

/-! ### 1. Finite-Subset Directed System and Infinite Tensor Product -/

section DirectedSystem

variable {R : Type*} {ι : Type*} [CommSemiring R] [LinearOrder ι]
  {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]

private def extendByOne {s t : Finset ι} (x : Π i : s, A i) (j : t) : A j :=
  if hj : (j : ι) ∈ s then x ⟨j, hj⟩ else 1

private theorem extendByOne_update {s t : Finset ι} [DecidableEq s] [DecidableEq t]
    (hst : s ⊆ t) (m : Π i : s, A i) (i₀ : s) (a : A i₀) :
    extendByOne (Function.update m i₀ a) =
      Function.update (extendByOne m) ⟨i₀.1, hst i₀.2⟩ a := by
  ext j
  obtain rfl | hji := eq_or_ne j ⟨i₀.1, hst i₀.2⟩
  · simp [extendByOne, i₀.2]
  · rw [Function.update_of_ne hji]
    by_cases hj : (j : ι) ∈ s
    · have hne : (⟨j.1, hj⟩ : s) ≠ i₀ :=
        fun h => hji (Subtype.ext (congrArg (Subtype.val : s → ι) h))
      simp [extendByOne, hj, Function.update_of_ne hne]
    · simp [extendByOne, hj]

/-- Canonical `R`-algebra transition homomorphism `(⨂[R] i : s, A i) →ₐ[R] (⨂[R] j : t, A j)`
for finite subsets `s ⊆ t`, inserting `1` in factors `j ∈ t \ s`. -/
noncomputable def stageTransition {s t : Finset ι} (hst : s ⊆ t) :
    (⨂[R] i : s, A i) →ₐ[R] (⨂[R] j : t, A j) :=
  PiTensorProduct.liftAlgHom
    { toFun := fun x => PiTensorProduct.tprod R (extendByOne x)
      map_update_add' := fun m i₀ a b => by
        rw [extendByOne_update hst, extendByOne_update hst, extendByOne_update hst,
          MultilinearMap.map_update_add]
      map_update_smul' := fun m i₀ c a => by
        rw [extendByOne_update hst, extendByOne_update hst, MultilinearMap.map_update_smul] }
    (by
      have h1 : (extendByOne (1 : Π i : s, A i) : Π j : t, A j) = 1 := by
        ext j; simp [extendByOne]
      dsimp
      rw [h1]
      exact (PiTensorProduct.one_def (R := R) (A := fun j : t => A j)).symm)
    (fun x y => by
      have hmul : (extendByOne (x * y) : Π j : t, A j) = extendByOne x * extendByOne y := by
        ext j; by_cases hj : (j : ι) ∈ s <;> simp [extendByOne, hj]
      dsimp
      rw [hmul, PiTensorProduct.tprod_mul_tprod])

/-- Evaluating `InfiniteTensorProduct.stageTransition` on a pure tensor inserts `1` in factors
outside `s`. -/
@[simp, grind =]
theorem stageTransition_tprod {s t : Finset ι} (hst : s ⊆ t) (x : Π i : s, A i) :
    stageTransition hst (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun j : t => if hj : (j : ι) ∈ s then x ⟨j, hj⟩ else 1 := by
  rw [stageTransition, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
  rfl

/-- Pre-simp compatibility of `InfiniteTensorProduct.stageTransition` with
`PiTensorProduct.singleAlgHom`. -/
@[simp↓, grind =]
theorem stageTransition_singleAlgHom {s t : Finset ι} (hst : s ⊆ t) (i : s) (a : A i) :
    stageTransition hst (PiTensorProduct.singleAlgHom (R := R) i a) =
      PiTensorProduct.singleAlgHom (R := R) ⟨i.1, hst i.2⟩ a := by
  rw [PiTensorProduct.singleAlgHom_apply (R := R), PiTensorProduct.singleAlgHom_apply (R := R),
    stageTransition_tprod]
  congr 1
  ext j
  simp only [MonoidHom.mulSingle_apply]
  split_ifs with hj
  · by_cases hji : (⟨j.1, hj⟩ : s) = i
    · subst hji
      exact (Pi.mulSingle_eq_same _ _).trans
        (Pi.mulSingle_eq_same (M := fun k : t => A k.1) j a).symm
    · have hne : j ≠ ⟨i.1, hst i.2⟩ :=
        fun h => hji (Subtype.ext (congrArg (Subtype.val : t → ι) h))
      rw [Pi.mulSingle_eq_of_ne hji, Pi.mulSingle_eq_of_ne hne]
  · have hne : j ≠ ⟨i.1, hst i.2⟩ := fun h => hj (h ▸ i.2)
    rw [Pi.mulSingle_eq_of_ne hne]

/-- Self-transition `s ⊆ s` is the identity `R`-algebra homomorphism. -/
@[simp]
theorem stageTransition_self (s : Finset ι) :
    stageTransition (le_refl s) = AlgHom.id R (⨂[R] i : s, A i) := by
  ext i a
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_comp]
  rw [stageTransition_singleAlgHom]

/-- Composition of transition homomorphisms along `s ⊆ t ⊆ u` equals the transition along
`s ⊆ u`. -/
@[simp]
theorem stageTransition_comp {s t u : Finset ι} (hst : s ⊆ t) (htu : t ⊆ u) :
    (stageTransition htu).comp (stageTransition hst) =
      stageTransition (R := R) (A := A) (hst.trans htu) := by
  ext i a
  simp only [AlgHom.coe_comp, Function.comp_apply]
  rw [stageTransition_singleAlgHom, stageTransition_singleAlgHom, stageTransition_singleAlgHom]

/-- Directed system instance for the finite-subset tensor products `(⨂[R] i : s, A i)` along
`InfiniteTensorProduct.stageTransition`. -/
instance instDirectedSystem :
    DirectedSystem (fun s : Finset ι => ⨂[R] i : s, A i)
      (fun _ _ h => stageTransition h) where
  map_self s x := DFunLike.congr_fun (stageTransition_self s) x
  map_map _ _ _ hst htu x := DFunLike.congr_fun (stageTransition_comp hst htu) x

end DirectedSystem

end InfiniteTensorProduct

/-- The infinite tensor product $\bigotimes_{i \in \iota} A_i$ of a family of unital associative
`R`-algebras indexed by a linearly ordered type `ι`, defined as the directed colimit of the
finite-subset tensor products $\bigotimes_{i \in s} A_i$ along unit-inserting transitions. -/
@[expose]
def InfiniteTensorProduct (R : Type*) {ι : Type*} [CommSemiring R] [LinearOrder ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] : Type _ :=
  DirectLimit (fun s : Finset ι => ⨂[R] i : s, A i)
    (fun _ _ h => InfiniteTensorProduct.stageTransition h)

namespace InfiniteTensorProduct

/-- Unital associative semiring structure on `InfiniteTensorProduct R A`. -/
noncomputable instance instSemiring {R : Type*} {ι : Type*} [CommSemiring R] [LinearOrder ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    Semiring (InfiniteTensorProduct R A) :=
  (inferInstance : Semiring (DirectLimit (fun s : Finset ι => ⨂[R] i : s, A i)
    (fun _ _ h => stageTransition h)))

/-- Unital associative ring structure on `InfiniteTensorProduct R A` when `R` is a commutative
ring and each factor `A i` is a ring. -/
noncomputable instance instRing {R : Type*} {ι : Type*} [CommRing R] [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)] :
    Ring (InfiniteTensorProduct R A) :=
  let r : Ring (DirectLimit (fun s : Finset ι => ⨂[R] i : s, A i)
      (fun _ _ h => stageTransition h)) := inferInstance
  { (inferInstance : Semiring (InfiniteTensorProduct R A)) with
    neg := r.neg
    sub := r.sub
    zsmul := r.zsmul
    zsmul_zero' := r.zsmul_zero'
    zsmul_succ' := r.zsmul_succ'
    zsmul_neg' := r.zsmul_neg'
    neg_add_cancel := r.neg_add_cancel
    sub_eq_add_neg := r.sub_eq_add_neg
    intCast := r.intCast
    intCast_ofNat := r.intCast_ofNat
    intCast_negSucc := r.intCast_negSucc }

/-- Associative unital `R`-algebra structure on `InfiniteTensorProduct R A`. -/
noncomputable instance instAlgebra {R : Type*} {ι : Type*} [CommSemiring R] [LinearOrder ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    Algebra R (InfiniteTensorProduct R A) :=
  (inferInstance : Algebra R (DirectLimit (fun s : Finset ι => ⨂[R] i : s, A i)
    (fun _ _ h => stageTransition h)))

section StageMaps

variable {R : Type*} {ι : Type*} [CommSemiring R] [LinearOrder ι]
  {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]

/-- Canonical `R`-algebra homomorphism from the finite-subset stage `⨂[R] i : s, A i` into
`InfiniteTensorProduct R A`. -/
noncomputable def stageAlgHom (s : Finset ι) :
    (⨂[R] i : s, A i) →ₐ[R] InfiniteTensorProduct R A :=
  DirectLimit.Algebra.of (fun t : Finset ι => ⨂[R] i : t, A i)
    (fun _ _ h => stageTransition h) s

/-- Definitional formula for `InfiniteTensorProduct.stageAlgHom`. -/
theorem stageAlgHom_def (s : Finset ι) :
    stageAlgHom (R := R) (A := A) s =
      DirectLimit.Algebra.of (fun t : Finset ι => ⨂[R] i : t, A i)
        (fun _ _ h => stageTransition h) s := by
  rfl

/-- Canonical `R`-algebra homomorphism embedding `A i` into `InfiniteTensorProduct R A`
via `{i}`. -/
noncomputable def singleAlgHom (i : ι) : A i →ₐ[R] InfiniteTensorProduct R A :=
  (stageAlgHom {i}).comp
    (PiTensorProduct.singleAlgHom (R := R) (A := fun j : ({i} : Finset ι) => A j)
      ⟨i, Finset.mem_singleton_self i⟩)

/-- Definitional formula for `InfiniteTensorProduct.singleAlgHom`. -/
theorem singleAlgHom_def (i : ι) :
    singleAlgHom (R := R) (A := A) i =
      (stageAlgHom {i}).comp
        (PiTensorProduct.singleAlgHom (R := R) (A := fun j : ({i} : Finset ι) => A j)
          ⟨i, Finset.mem_singleton_self i⟩) := by
  rfl

/-- Stage inclusions commute with the directed-system transition homomorphisms. -/
@[simp, grind =]
theorem stageAlgHom_comp_stageTransition {s t : Finset ι} (hst : s ⊆ t) :
    (stageAlgHom (R := R) (A := A) t).comp (stageTransition hst) = stageAlgHom s :=
  TauCeti.DirectLimit.Algebra.of_comp_f hst

/-- Pointwise compatibility of `InfiniteTensorProduct.stageAlgHom` with
`InfiniteTensorProduct.stageTransition`. -/
@[simp, grind =]
theorem stageAlgHom_stageTransition {s t : Finset ι} (hst : s ⊆ t) (x : ⨂[R] i : s, A i) :
    stageAlgHom t (stageTransition hst x) = stageAlgHom s x :=
  DFunLike.congr_fun (stageAlgHom_comp_stageTransition hst) x

/-- Pre-simp evaluation of `InfiniteTensorProduct.stageAlgHom` on a stage factor inclusion. -/
@[simp↓, grind =]
theorem stageAlgHom_singleAlgHom (s : Finset ι) (i : s) (a : A i) :
    stageAlgHom s (PiTensorProduct.singleAlgHom (R := R) i a) = singleAlgHom i.1 a := by
  rw [singleAlgHom_def, AlgHom.comp_apply,
    ← stageTransition_singleAlgHom (R := R) (Finset.singleton_subset_iff.mpr i.2)
      ⟨i.1, Finset.mem_singleton_self i.1⟩ a,
    stageAlgHom_stageTransition]

/-- Images of distinct factors `i ≠ j` in `InfiniteTensorProduct R A` commute elementwise. -/
theorem commute_singleAlgHom {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    Commute (singleAlgHom (R := R) (A := A) i a) (singleAlgHom j b) := by
  let s : Finset ι := {i, j}
  have hi : i ∈ s := Finset.mem_insert_self i {j}
  have hj : j ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (Subtype.ext_iff.mp h)
  rw [← stageAlgHom_singleAlgHom s ⟨i, hi⟩ a, ← stageAlgHom_singleAlgHom s ⟨j, hj⟩ b]
  refine Commute.map ?_ (stageAlgHom s)
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  refine Commute.tprod (funext fun k => ?_)
  simp only [Pi.mul_apply]
  by_cases hki : k = ⟨i, hi⟩
  · subst hki
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne]
    exact Commute.one_right _
  · rw [Pi.mulSingle_eq_of_ne hki]
    exact Commute.one_left _

/-- Every element of `InfiniteTensorProduct R A` lies in the image of `stageAlgHom s` for some
finite subset `s : Finset ι`. -/
theorem exists_mem_range_stageAlgHom (x : InfiniteTensorProduct R A) :
    ∃ s : Finset ι, x ∈ Set.range (stageAlgHom (R := R) (A := A) s) := by
  obtain ⟨s, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact ⟨s, y, rfl⟩

/-- Every finite subset of `InfiniteTensorProduct R A` is contained in the image of `stageAlgHom s`
for a single finite subset `s : Finset ι`. -/
theorem exists_finset_subset_range_stageAlgHom (S : Finset (InfiniteTensorProduct R A)) :
    ∃ s : Finset ι, (S : Set (InfiniteTensorProduct R A)) ⊆
      Set.range (stageAlgHom (R := R) (A := A) s) := by
  obtain ⟨s, hs⟩ := TauCeti.DirectLimit.Monoid.exists_subset_range_of S
  refine ⟨s, fun z hz => ?_⟩
  obtain ⟨x, rfl⟩ := hs hz
  refine ⟨x, ?_⟩
  rw [TauCeti.DirectLimit.Monoid.of_apply]
  rfl

/-- For `ι = ℕ`, every element of `InfiniteTensorProduct R A` lies in the image of
`stageAlgHom (Finset.range n)` for some `n : ℕ`. -/
theorem exists_mem_range_stageAlgHom_range {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (x : InfiniteTensorProduct R A) :
    ∃ n : ℕ, x ∈ Set.range (stageAlgHom (R := R) (A := A) (Finset.range n)) := by
  obtain ⟨s, y, rfl⟩ := exists_mem_range_stageAlgHom x
  obtain ⟨n, hsn⟩ := Finset.exists_nat_subset_range s
  exact ⟨n, stageTransition hsn y, stageAlgHom_stageTransition hsn y⟩

end StageMaps

/-! ### 2. Universal Property and Isomorphism Criterion for Commuting Families -/

section ListProdHelpers

private theorem list_prod_map_mul {B : Type*} [Semiring B]
    {α : Type*} {C : α → Type*} [∀ i, MulOneClass (C i)]
    (g : ∀ i, C i →* B) (hg : ∀ i j, i ≠ j → ∀ a b, Commute (g i a) (g j b))
    (l : List α) (hnd : l.Nodup) (x y : ∀ i, C i) :
    (l.map fun i => g i (x i * y i)).prod =
      (l.map fun i => g i (x i)).prod * (l.map fun i => g i (y i)).prod := by
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨hit, ht⟩ := List.nodup_cons.mp hnd
    have hcomm : Commute (g i (y i)) (t.map fun j => g j (x j)).prod := by
      refine Commute.list_prod_right (t.map fun j => g j (x j)) (g i (y i)) fun b hb => ?_
      obtain ⟨j, hjt, rfl⟩ := List.mem_map.mp hb
      exact hg i j (fun h => hit (h ▸ hjt)) (y i) (x j)
    calc
      ((i :: t).map fun j => g j (x j * y j)).prod
          = g i (x i) * g i (y i) * (t.map fun j => g j (x j * y j)).prod := by
            simp only [List.map_cons, List.prod_cons, map_mul]
      _ = g i (x i) * g i (y i) *
            ((t.map fun j => g j (x j)).prod * (t.map fun j => g j (y j)).prod) :=
          congrArg _ (ih ht)
      _ = ((i :: t).map fun j => g j (x j)).prod * ((i :: t).map fun j => g j (y j)).prod := by
          simp only [List.map_cons, List.prod_cons]
          rw [mul_assoc, ← mul_assoc (g i (y i)), hcomm.eq, mul_assoc, ← mul_assoc]

private theorem list_prod_map_eq_single {B : Type*} [Semiring B] {α : Type*} (g : α → B) :
    ∀ (l : List α), l.Nodup → ∀ i ∈ l, (∀ j ∈ l, j ≠ i → g j = 1) →
      (l.map g).prod = g i
  | [], _, _, hi, _ => by cases hi
  | k :: t, hnd, i, hi, h1 => by
    classical
    obtain ⟨hkt, ht⟩ := List.nodup_cons.mp hnd
    by_cases hki : k = i
    · subst hki
      have ht1 : (t.map g).prod = 1 :=
        List.prod_eq_one fun b hb => by
          obtain ⟨j, hjt, rfl⟩ := List.mem_map.mp hb
          exact h1 j (List.mem_cons_of_mem k hjt) (fun h => hkt (h ▸ hjt))
      simp [ht1]
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hki)
      have hk1 : g k = 1 := h1 k List.mem_cons_self hki
      rw [List.map_cons, List.prod_cons, hk1, one_mul]
      exact list_prod_map_eq_single g t ht i hit fun j hj => h1 j (List.mem_cons_of_mem k hj)

end ListProdHelpers

section UniversalProperty

variable {R : Type*} {ι : Type*} [CommSemiring R] [LinearOrder ι]
  {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  {B : Type*} [Semiring B] [Algebra R B]

private theorem list_prod_map_update_add {α : Type*} [DecidableEq α] {C : α → Type*}
    [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)] (g : ∀ i, C i →ₐ[R] B) :
    ∀ (l : List α), l.Nodup → ∀ (m : ∀ i, C i) (i₀ : α), i₀ ∈ l → ∀ (a b : C i₀),
      (l.map fun i => g i (Function.update m i₀ (a + b) i)).prod =
        (l.map fun i => g i (Function.update m i₀ a i)).prod +
          (l.map fun i => g i (Function.update m i₀ b i)).prod
  | [], _, _, _, hi₀, _, _ => by cases hi₀
  | j :: t, hnd, m, i₀, hi₀, a, b => by
    obtain ⟨hjt, ht⟩ := List.nodup_cons.mp hnd
    by_cases hji : j = i₀
    · subst hji
      have hmap : ∀ c : C j,
          t.map (fun i => g i (Function.update m j c i)) = t.map (fun i => g i (m i)) :=
        fun c => List.map_congr_left fun i hi => by
          rw [Function.update_of_ne (fun (h : i = j) => hjt (h ▸ hi))]
      simp only [List.map_cons, List.prod_cons, Function.update_self, map_add, hmap, add_mul]
    · have hi₀t : i₀ ∈ t := (List.mem_cons.mp hi₀).resolve_left (Ne.symm hji)
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hji,
        list_prod_map_update_add g t ht m i₀ hi₀t a b, mul_add]

private theorem list_prod_map_update_smul {α : Type*} [DecidableEq α] {C : α → Type*}
    [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)] (g : ∀ i, C i →ₐ[R] B) :
    ∀ (l : List α), l.Nodup → ∀ (m : ∀ i, C i) (i₀ : α), i₀ ∈ l → ∀ (c : R) (a : C i₀),
      (l.map fun i => g i (Function.update m i₀ (c • a) i)).prod =
        c • (l.map fun i => g i (Function.update m i₀ a i)).prod
  | [], _, _, _, hi₀, _, _ => by cases hi₀
  | j :: t, hnd, m, i₀, hi₀, c, a => by
    obtain ⟨hjt, ht⟩ := List.nodup_cons.mp hnd
    by_cases hji : j = i₀
    · subst hji
      have hmap : ∀ d : C j,
          t.map (fun i => g i (Function.update m j d i)) = t.map (fun i => g i (m i)) :=
        fun d => List.map_congr_left fun i hi => by
          rw [Function.update_of_ne (fun (h : i = j) => hjt (h ▸ hi))]
      simp only [List.map_cons, List.prod_cons, Function.update_self, map_smul, hmap,
        smul_mul_assoc]
    · have hi₀t : i₀ ∈ t := (List.mem_cons.mp hi₀).resolve_left (Ne.symm hji)
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hji,
        list_prod_map_update_smul g t ht m i₀ hi₀t c a, mul_smul_comm]

/-- Stagewise `R`-algebra lift `(⨂[R] i : s, A i) →ₐ[R] B` of a family `f : ∀ i, A i →ₐ[R] B`
with pairwise commuting ranges, sending `tprod R x` to the ordered product over `s`. -/
noncomputable def stageLift (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (s : Finset ι) :
    (⨂[R] i : s, A i) →ₐ[R] B :=
  PiTensorProduct.liftAlgHom
    { toFun := fun x => ((s.attach.sort (· ≤ ·)).map fun i => f i.1 (x i)).prod
      map_update_add' := fun m i₀ a b =>
        list_prod_map_update_add (fun i : s => f i.1)
          (s.attach.sort (· ≤ ·)) (Finset.sort_nodup _ _) m i₀
          ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_attach s i₀)) a b
      map_update_smul' := fun m i₀ c a =>
        list_prod_map_update_smul (fun i : s => f i.1)
          (s.attach.sort (· ≤ ·)) (Finset.sort_nodup _ _) m i₀
          ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_attach s i₀)) c a }
    (by
      have hmap : ((s.attach.sort (· ≤ ·)).map fun i : s => f i.1 1) =
          List.replicate (s.attach.sort (· ≤ ·)).length (1 : B) := by
        rw [List.map_eq_replicate_iff]
        intro i _
        exact map_one (f i.1)
      dsimp
      rw [hmap, List.prod_replicate, one_pow])
    (fun x y => by
      dsimp
      exact list_prod_map_mul (fun i : s => (f i.1).toMonoidHom)
        (fun i j hij a b => hf i.1 j.1 (fun h => hij (Subtype.ext h)) a b)
        (s.attach.sort (· ≤ ·)) (Finset.sort_nodup _ _) x y)

/-- Evaluating `InfiniteTensorProduct.stageLift` on a pure tensor yields the ordered product. -/
@[simp, grind =]
theorem stageLift_tprod (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (s : Finset ι) (x : Π i : s, A i) :
    stageLift f hf s (PiTensorProduct.tprod R x) =
      ((s.attach.sort (· ≤ ·)).map fun i => f i.1 (x i)).prod := by
  rw [stageLift, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
  rfl

/-- Pre-simp evaluation of `InfiniteTensorProduct.stageLift` on a stage factor inclusion. -/
@[simp↓, grind =]
theorem stageLift_singleAlgHom (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (s : Finset ι) (i : s) (a : A i) :
    stageLift f hf s (PiTensorProduct.singleAlgHom (R := R) i a) = f i.1 a := by
  rw [PiTensorProduct.singleAlgHom_apply (R := R), stageLift_tprod]
  have h := list_prod_map_eq_single
    (fun j : s => f j.1 (MonoidHom.mulSingle (fun j : s => A j.1) i a j))
    (s.attach.sort (· ≤ ·)) (Finset.sort_nodup _ _) i
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_attach s i)) fun j _ hj => by
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  simpa using h

/-- Compatibility of `InfiniteTensorProduct.stageLift` with
`InfiniteTensorProduct.stageTransition`. -/
@[simp, grind =]
theorem stageLift_comp_stageTransition (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) {s t : Finset ι} (hst : s ⊆ t) :
    (stageLift f hf t).comp (stageTransition hst) = stageLift f hf s := by
  ext i a
  simp only [AlgHom.coe_comp, Function.comp_apply]
  rw [stageTransition_singleAlgHom, stageLift_singleAlgHom, stageLift_singleAlgHom]

/-- Pointwise compatibility of `InfiniteTensorProduct.stageLift` with
`InfiniteTensorProduct.stageTransition`. -/
theorem stageLift_stageTransition (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    {s t : Finset ι} (hst : s ⊆ t) (x : ⨂[R] i : s, A i) :
    stageLift f hf t (stageTransition hst x) = stageLift f hf s x :=
  DFunLike.congr_fun (stageLift_comp_stageTransition f hf hst) x

/-- Universal `R`-algebra homomorphism `InfiniteTensorProduct R A →ₐ[R] B` induced by a family of
algebra homomorphisms `f : ∀ i, A i →ₐ[R] B` with pairwise commuting ranges. -/
noncomputable def liftOfCommuting (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    InfiniteTensorProduct R A →ₐ[R] B :=
  DirectLimit.Algebra.lift (fun s : Finset ι => ⨂[R] i : s, A i)
    (fun _ _ h => stageTransition h) B (stageLift f hf)
    (fun _ _ hst x => stageLift_stageTransition f hf hst x)

/-- Definitional formula for `InfiniteTensorProduct.liftOfCommuting`. -/
theorem liftOfCommuting_def (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    liftOfCommuting (R := R) (A := A) f hf =
      DirectLimit.Algebra.lift (fun s : Finset ι => ⨂[R] i : s, A i)
        (fun _ _ h => stageTransition h) B (stageLift f hf)
        (fun _ _ hst x => stageLift_stageTransition f hf hst x) := by
  rfl

/-- Evaluating `InfiniteTensorProduct.liftOfCommuting` on a finite-stage element recovers
`stageLift`. -/
@[simp, grind =]
theorem liftOfCommuting_stageAlgHom (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (s : Finset ι) (x : ⨂[R] i : s, A i) :
    liftOfCommuting f hf (stageAlgHom s x) = stageLift f hf s x := by
  rfl

/-- Composing `InfiniteTensorProduct.liftOfCommuting` with `stageAlgHom s` yields `stageLift`. -/
theorem liftOfCommuting_comp_stageAlgHom (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (s : Finset ι) :
    (liftOfCommuting f hf).comp (stageAlgHom s) = stageLift f hf s := by
  rfl

/-- Evaluating `InfiniteTensorProduct.liftOfCommuting` on `singleAlgHom i a` yields `f i a`. -/
@[simp, grind =]
theorem liftOfCommuting_singleAlgHom (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (i : ι) (a : A i) :
    liftOfCommuting f hf (singleAlgHom i a) = f i a := by
  rw [singleAlgHom_def, AlgHom.comp_apply, liftOfCommuting_stageAlgHom, stageLift_singleAlgHom]

/-- Composing `InfiniteTensorProduct.liftOfCommuting` with `singleAlgHom i` recovers `f i`. -/
theorem liftOfCommuting_comp_singleAlgHom (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (i : ι) :
    (liftOfCommuting f hf).comp (singleAlgHom i) = f i :=
  AlgHom.ext (liftOfCommuting_singleAlgHom f hf i)

/-- Extensionality for `R`-algebra homomorphisms out of `InfiniteTensorProduct R A`: two algebra
homomorphisms agree if they agree on `singleAlgHom i` for every `i : ι`. -/
@[ext high]
theorem algHom_ext ⦃g₁ g₂ : InfiniteTensorProduct R A →ₐ[R] B⦄
    (h : ∀ i, g₁.comp (singleAlgHom i) = g₂.comp (singleAlgHom i)) : g₁ = g₂ := by
  refine DirectLimit.Algebra.hom_ext _ fun s => ?_
  ext i a
  simp only [AlgHom.comp_apply]
  change g₁ (stageAlgHom s (PiTensorProduct.singleAlgHom i a)) =
    g₂ (stageAlgHom s (PiTensorProduct.singleAlgHom i a))
  rw [stageAlgHom_singleAlgHom]
  exact DFunLike.congr_fun (h i.1) a

/-- `InfiniteTensorProduct.liftOfCommuting f hf` is injective whenever every finite stage lift
`stageLift f hf s` is injective. -/
theorem liftOfCommuting_injective (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hinj : ∀ s : Finset ι, Function.Injective (stageLift f hf s)) :
    Function.Injective (liftOfCommuting (R := R) (A := A) f hf) := by
  intro x y hxy
  obtain ⟨s₁, x₁, rfl⟩ := exists_mem_range_stageAlgHom x
  obtain ⟨s₂, y₂, rfl⟩ := exists_mem_range_stageAlgHom y
  let s := s₁ ∪ s₂
  rw [← stageAlgHom_stageTransition (t := s) Finset.subset_union_left x₁,
    ← stageAlgHom_stageTransition (t := s) Finset.subset_union_right y₂] at hxy ⊢
  simp only [liftOfCommuting_stageAlgHom] at hxy
  rw [hinj s hxy]

/-- For `ι = ℕ`, `InfiniteTensorProduct.liftOfCommuting f hf` is injective whenever every initial
segment lift `stageLift f hf (Finset.range n)` is injective. -/
theorem liftOfCommuting_injective_of_range {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hinj : ∀ n : ℕ, Function.Injective (stageLift f hf (Finset.range n))) :
    Function.Injective (liftOfCommuting (R := R) (A := A) f hf) := by
  intro x y hxy
  obtain ⟨m, xm, rfl⟩ := exists_mem_range_stageAlgHom_range x
  obtain ⟨k, yk, rfl⟩ := exists_mem_range_stageAlgHom_range y
  let n := max m k
  have hm : Finset.range m ⊆ Finset.range n := Finset.range_mono (le_max_left m k)
  have hk : Finset.range k ⊆ Finset.range n := Finset.range_mono (le_max_right m k)
  rw [← stageAlgHom_stageTransition (t := Finset.range n) hm xm,
    ← stageAlgHom_stageTransition (t := Finset.range n) hk yk] at hxy ⊢
  simp only [liftOfCommuting_stageAlgHom] at hxy
  rw [hinj n hxy]

/-- `InfiniteTensorProduct.liftOfCommuting f hf` is surjective whenever `⋃ i, Set.range (f i)`
generates `B` as an `R`-algebra. -/
theorem liftOfCommuting_surjective (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤) :
    Function.Surjective (liftOfCommuting (R := R) (A := A) f hf) := by
  rw [← AlgHom.range_eq_top, ← top_le_iff, ← hadj, Algebra.adjoin_le_iff]
  rintro b hb
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hb
  exact ⟨singleAlgHom i a, liftOfCommuting_singleAlgHom f hf i a⟩

/-- `InfiniteTensorProduct.liftOfCommuting f hf` is bijective when the ranges of `f i` generate `B`
and every finite stage lift is injective. -/
theorem bijective_liftOfCommuting (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ s : Finset ι, Function.Injective (stageLift f hf s)) :
    Function.Bijective (liftOfCommuting (R := R) (A := A) f hf) :=
  ⟨liftOfCommuting_injective f hf hinj, liftOfCommuting_surjective f hf hadj⟩

/-- For `ι = ℕ`, `InfiniteTensorProduct.liftOfCommuting f hf` is bijective when the ranges of `f i`
generate `B` and every initial segment lift `stageLift f hf (Finset.range n)` is injective. -/
theorem bijective_liftOfCommuting_of_range {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ n : ℕ, Function.Injective (stageLift f hf (Finset.range n))) :
    Function.Bijective (liftOfCommuting (R := R) (A := A) f hf) :=
  ⟨liftOfCommuting_injective_of_range f hf hinj, liftOfCommuting_surjective f hf hadj⟩

/-- Canonical `R`-algebra isomorphism `InfiniteTensorProduct R A ≃ₐ[R] B` induced by a commuting
family `f : ∀ i, A i →ₐ[R] B` whose ranges generate `B` and whose finite stage lifts are
injective. -/
noncomputable def algEquivOfCommuting (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ s : Finset ι, Function.Injective (stageLift f hf s)) :
    InfiniteTensorProduct R A ≃ₐ[R] B :=
  AlgEquiv.ofBijective (liftOfCommuting f hf) (bijective_liftOfCommuting f hf hadj hinj)

/-- Evaluation of `InfiniteTensorProduct.algEquivOfCommuting` agrees with `liftOfCommuting`. -/
@[simp, grind =]
theorem algEquivOfCommuting_apply (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ s : Finset ι, Function.Injective (stageLift f hf s))
    (x : InfiniteTensorProduct R A) :
    algEquivOfCommuting f hf hadj hinj x = liftOfCommuting f hf x := by
  rfl

/-- Inverse of `InfiniteTensorProduct.algEquivOfCommuting` on `f i a` recovers
`singleAlgHom i a`. -/
@[simp, grind =]
theorem algEquivOfCommuting_symm_apply (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ s : Finset ι, Function.Injective (stageLift f hf s)) (i : ι) (a : A i) :
    (algEquivOfCommuting f hf hadj hinj).symm (f i a) = singleAlgHom i a := by
  rw [AlgEquiv.symm_apply_eq, algEquivOfCommuting_apply, liftOfCommuting_singleAlgHom]

/-- For `ι = ℕ`, canonical `R`-algebra isomorphism `InfiniteTensorProduct R A ≃ₐ[R] B` induced by a
commuting family `f : ∀ i, A i →ₐ[R] B` whose ranges generate `B` and whose initial segment
stage lifts `stageLift f hf (Finset.range n)` are injective. -/
noncomputable def algEquivOfCommutingNat {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ n : ℕ, Function.Injective (stageLift f hf (Finset.range n))) :
    InfiniteTensorProduct R A ≃ₐ[R] B :=
  AlgEquiv.ofBijective (liftOfCommuting f hf)
    (bijective_liftOfCommuting_of_range f hf hadj hinj)

/-- Evaluation of `InfiniteTensorProduct.algEquivOfCommutingNat` agrees with `liftOfCommuting`. -/
@[simp, grind =]
theorem algEquivOfCommutingNat_apply {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ n : ℕ, Function.Injective (stageLift f hf (Finset.range n)))
    (x : InfiniteTensorProduct R A) :
    algEquivOfCommutingNat f hf hadj hinj x = liftOfCommuting f hf x := by
  rfl

/-- Inverse of `InfiniteTensorProduct.algEquivOfCommutingNat` on `f i a` recovers
`singleAlgHom i a`. -/
@[simp, grind =]
theorem algEquivOfCommutingNat_symm_apply {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : ∀ i, A i →ₐ[R] B)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (hadj : Algebra.adjoin R (⋃ i, Set.range (f i)) = ⊤)
    (hinj : ∀ n : ℕ, Function.Injective (stageLift f hf (Finset.range n))) (i : ℕ) (a : A i) :
    (algEquivOfCommutingNat f hf hadj hinj).symm (f i a) = singleAlgHom i a := by
  rw [AlgEquiv.symm_apply_eq, algEquivOfCommutingNat_apply, liftOfCommuting_singleAlgHom]

end UniversalProperty

section Functoriality

variable {R : Type*} {ι : Type*} [CommSemiring R] [LinearOrder ι]
  {A B C : ι → Type*}
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)]

/-- Factorwise `R`-algebra homomorphism `InfiniteTensorProduct R A →ₐ[R] InfiniteTensorProduct R B`
induced by a family `f : ∀ i, A i →ₐ[R] B i`. -/
noncomputable def mapAlgHom (f : ∀ i, A i →ₐ[R] B i) :
    InfiniteTensorProduct R A →ₐ[R] InfiniteTensorProduct R B :=
  liftOfCommuting (fun i => (singleAlgHom i).comp (f i))
    (fun _ _ hij a b => commute_singleAlgHom hij (f _ a) (f _ b))

/-- Definitional formula for `InfiniteTensorProduct.mapAlgHom`. -/
theorem mapAlgHom_def (f : ∀ i, A i →ₐ[R] B i) :
    mapAlgHom (R := R) f =
      liftOfCommuting (fun i => (singleAlgHom i).comp (f i))
        (fun _ _ hij a b => commute_singleAlgHom hij (f _ a) (f _ b)) := by
  rfl

/-- Evaluating `InfiniteTensorProduct.mapAlgHom` on `singleAlgHom i a` applies `f i`. -/
@[simp, grind =]
theorem mapAlgHom_singleAlgHom (f : ∀ i, A i →ₐ[R] B i) (i : ι) (a : A i) :
    mapAlgHom f (singleAlgHom i a) = singleAlgHom i (f i a) :=
  liftOfCommuting_singleAlgHom _ _ i a

/-- Composing `InfiniteTensorProduct.mapAlgHom` with `stageAlgHom s` intertwines
`PiTensorProduct.mapAlgHom`. -/
theorem mapAlgHom_comp_stageAlgHom (f : ∀ i, A i →ₐ[R] B i) (s : Finset ι) :
    (mapAlgHom f).comp (stageAlgHom s) =
      (stageAlgHom s).comp (PaperLib.PiTensorProduct.mapAlgHom fun i => f i.1) := by
  ext i a
  simp only [AlgHom.comp_apply, stageAlgHom_singleAlgHom, mapAlgHom_singleAlgHom,
    PaperLib.PiTensorProduct.mapAlgHom_singleAlgHom]

/-- Compatibility of `InfiniteTensorProduct.mapAlgHom` with `stageAlgHom` and
`PiTensorProduct.mapAlgHom`. -/
@[simp, grind =]
theorem mapAlgHom_stageAlgHom (f : ∀ i, A i →ₐ[R] B i) (s : Finset ι) (x : ⨂[R] i : s, A i) :
    mapAlgHom f (stageAlgHom s x) =
      stageAlgHom s (PaperLib.PiTensorProduct.mapAlgHom (fun i => f i.1) x) :=
  DFunLike.congr_fun (mapAlgHom_comp_stageAlgHom f s) x

/-- Factorwise identity homomorphisms induce the identity on `InfiniteTensorProduct R A`. -/
@[simp]
theorem mapAlgHom_id :
    mapAlgHom (fun i => AlgHom.id R (A i)) = AlgHom.id R (InfiniteTensorProduct R A) := by
  ext i a
  simp

/-- Composition of `InfiniteTensorProduct.mapAlgHom` morphisms is the map of the factorwise
composites. -/
@[simp]
theorem mapAlgHom_comp (g : ∀ i, B i →ₐ[R] C i) (f : ∀ i, A i →ₐ[R] B i) :
    (mapAlgHom g).comp (mapAlgHom f) = mapAlgHom fun i => (g i).comp (f i) := by
  ext i a
  simp

/-- Factorwise `R`-algebra isomorphism `InfiniteTensorProduct R A ≃ₐ[R] InfiniteTensorProduct R B`
induced by `e : ∀ i, A i ≃ₐ[R] B i`. -/
noncomputable def congrAlgEquiv (e : ∀ i, A i ≃ₐ[R] B i) :
    InfiniteTensorProduct R A ≃ₐ[R] InfiniteTensorProduct R B :=
  AlgEquiv.ofAlgHom
    (mapAlgHom fun i => (e i).toAlgHom)
    (mapAlgHom fun i => (e i).symm.toAlgHom)
    (by ext i b; simp)
    (by ext i a; simp)

/-- Definitional formula for `InfiniteTensorProduct.congrAlgEquiv`. -/
theorem congrAlgEquiv_def (e : ∀ i, A i ≃ₐ[R] B i) :
    congrAlgEquiv (R := R) e =
      AlgEquiv.ofAlgHom
        (mapAlgHom fun i => (e i).toAlgHom)
        (mapAlgHom fun i => (e i).symm.toAlgHom)
        (by ext i b; simp)
        (by ext i a; simp) := by
  rfl

/-- Evaluating `InfiniteTensorProduct.congrAlgEquiv` on `singleAlgHom i a` applies `e i`. -/
@[simp, grind =]
theorem congrAlgEquiv_singleAlgHom (e : ∀ i, A i ≃ₐ[R] B i) (i : ι) (a : A i) :
    congrAlgEquiv e (singleAlgHom i a) = singleAlgHom i (e i a) :=
  mapAlgHom_singleAlgHom (fun i => (e i).toAlgHom) i a

/-- Evaluating `(InfiniteTensorProduct.congrAlgEquiv e).symm` on `singleAlgHom i b` applies
`(e i).symm`. -/
@[grind =]
theorem congrAlgEquiv_symm_singleAlgHom (e : ∀ i, A i ≃ₐ[R] B i) (i : ι) (b : B i) :
    (congrAlgEquiv e).symm (singleAlgHom i b) = singleAlgHom i ((e i).symm b) :=
  mapAlgHom_singleAlgHom (fun i => (e i).symm.toAlgHom) i b

/-- Congruence on factorwise identity equivalences is the identity equivalence. -/
@[simp]
theorem congrAlgEquiv_refl :
    congrAlgEquiv (fun i => AlgEquiv.refl (R := R) (A₁ := A i)) = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext i a
  simp

/-- Congruence respects factorwise composition of equivalences. -/
@[simp]
theorem congrAlgEquiv_trans (e₁ : ∀ i, A i ≃ₐ[R] B i) (e₂ : ∀ i, B i ≃ₐ[R] C i) :
    (congrAlgEquiv e₁).trans (congrAlgEquiv e₂) = congrAlgEquiv fun i => (e₁ i).trans (e₂ i) := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext i a
  simp

/-- Congruence commutes with inversion. -/
@[simp]
theorem congrAlgEquiv_symm (e : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv e).symm = congrAlgEquiv fun i => (e i).symm := by
  apply AlgEquiv.coe_toAlgHom_injective
  ext i b
  simp [congrAlgEquiv_symm_singleAlgHom]

end Functoriality

end InfiniteTensorProduct

end Algebra

/-! ### 3. Matrix Tensor Flattening, Stage Centralizers, and Locally Matrix Structure -/

namespace Matrix

open _root_.Matrix

/-- Canonical `F`-algebra isomorphism
`Matrix (Fin m) (Fin m) F ⊗[F] B ≃ₐ[F] Matrix (Fin m) (Fin m) B`
for any unital associative `F`-algebra `B`. -/
def tensorLeftAlgEquiv (F : Type*) [Field F] (m : ℕ) (B : Type*) [Semiring B] [Algebra F B] :
    Matrix (Fin m) (Fin m) F ⊗[F] B ≃ₐ[F] Matrix (Fin m) (Fin m) B :=
  (Algebra.TensorProduct.comm F (Matrix (Fin m) (Fin m) F) B).trans
    (matrixEquivTensor (Fin m) F B).symm

/-- Definitional formula for `PaperLib.Matrix.tensorLeftAlgEquiv`. -/
theorem tensorLeftAlgEquiv_def (F : Type*) [Field F] (m : ℕ) (B : Type*)
    [Semiring B] [Algebra F B] :
    tensorLeftAlgEquiv F m B =
      (Algebra.TensorProduct.comm F (Matrix (Fin m) (Fin m) F) B).trans
        (matrixEquivTensor (Fin m) F B).symm := by
  rfl

/-- Evaluating `PaperLib.Matrix.tensorLeftAlgEquiv` on a pure tensor `X ⊗ₜ[F] b`. -/
@[simp, grind =]
theorem tensorLeftAlgEquiv_tmul (F : Type*) [Field F] (m : ℕ) (B : Type*)
    [Semiring B] [Algebra F B] (X : Matrix (Fin m) (Fin m) F) (b : B) :
    tensorLeftAlgEquiv F m B (X ⊗ₜ[F] b) = b • X.map (algebraMap F B) := by
  rfl

/-- Canonical `F`-algebra isomorphism flattening
`Matrix (Fin m) (Fin m) F ⊗[F] Matrix (Fin n) (Fin n) F`
onto `Matrix (Fin (m * n)) (Fin (m * n)) F`. -/
def tensorProdAlgEquiv (F : Type*) [Field F] (m n : ℕ) :
    Matrix (Fin m) (Fin m) F ⊗[F] Matrix (Fin n) (Fin n) F ≃ₐ[F]
      Matrix (Fin (m * n)) (Fin (m * n)) F :=
  (kroneckerTMulFinAlgEquiv m n F F F).trans (Algebra.TensorProduct.lid F F).mapMatrix

/-- Definitional formula for `PaperLib.Matrix.tensorProdAlgEquiv`. -/
theorem tensorProdAlgEquiv_def (F : Type*) [Field F] (m n : ℕ) :
    tensorProdAlgEquiv F m n =
      (kroneckerTMulFinAlgEquiv m n F F F).trans (Algebra.TensorProduct.lid F F).mapMatrix := by
  rfl

/-- Evaluating `PaperLib.Matrix.tensorProdAlgEquiv` on a pure tensor `A ⊗ₜ[F] B` yields the
reindexed Kronecker product. -/
@[simp, grind =]
theorem tensorProdAlgEquiv_tmul (F : Type*) [Field F] (m n : ℕ)
    (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin n) (Fin n) F) :
    tensorProdAlgEquiv F m n (A ⊗ₜ[F] B) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := by
  ext i j
  simp [tensorProdAlgEquiv]

/-- Factorization of `PaperLib.Matrix.tensorProdAlgEquiv` through
`PaperLib.Matrix.tensorLeftAlgEquiv` and `Matrix.compAlgEquiv`. -/
theorem tensorProdAlgEquiv_eq_compAlgEquiv (F : Type*) [Field F] (m n : ℕ) :
    tensorProdAlgEquiv F m n =
      (tensorLeftAlgEquiv F m (Matrix (Fin n) (Fin n) F)).trans
        ((compAlgEquiv (Fin m) (Fin n) F F).trans (reindexAlgEquiv F F finProdFinEquiv)) := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine Algebra.TensorProduct.ext (AlgHom.ext fun A => ?_) (AlgHom.ext fun B => ?_)
  · ext i j
    by_cases h : i.divNat = j.divNat <;> simp [h, Algebra.algebraMap_eq_smul_one]
  · ext i j
    by_cases h : i.divNat = j.divNat <;> simp [h]

/-- For `0 < m` and any unital associative `F`-algebra `B`, an element
`z : Matrix (Fin m) (Fin m) F ⊗[F] B` satisfies `∀ X, Commute (X ⊗ₜ[F] (1 : B)) z` if and only
if `z` lies in the range of `Algebra.TensorProduct.includeRight`. -/
theorem centralizer_tensorLeft_eq {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {B : Type*} [Semiring B] [Algebra F B] (z : Matrix (Fin m) (Fin m) F ⊗[F] B) :
    (∀ X : Matrix (Fin m) (Fin m) F, Commute (X ⊗ₜ[F] (1 : B)) z) ↔
      z ∈ Set.range (Algebra.TensorProduct.includeRight :
        B →ₐ[F] Matrix (Fin m) (Fin m) F ⊗[F] B) := by
  refine ⟨fun hz => ?_, ?_⟩
  · let e := tensorLeftAlgEquiv F m B
    have hcomm : ∀ i j : Fin m, Commute (Matrix.single i j (1 : B)) (e z) := fun i j => by
      have h1 : e ((Matrix.single i j (1 : F)) ⊗ₜ[F] (1 : B)) = Matrix.single i j (1 : B) := by
        ext a b
        simp [e, Matrix.single_apply]
      simpa only [← h1, ← map_mul] using (hz (Matrix.single i j 1)).map e
    let i₀ : Fin m := ⟨0, hm⟩
    refine ⟨e z i₀ i₀, e.injective ?_⟩
    ext j k
    change (e ((1 : Matrix (Fin m) (Fin m) F) ⊗ₜ[F] e z i₀ i₀)) j k = e z j k
    rw [tensorLeftAlgEquiv_tmul]
    obtain rfl | hjk := eq_or_ne j k
    · simp [Matrix.diag_eq_of_commute_single (hcomm i₀ j)]
    · simp [hjk, Matrix.col_eq_zero_of_commute_single (hcomm k j) hjk]
  · rintro ⟨b, rfl⟩ X
    simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

end Matrix

namespace PiTensorProduct

open _root_.PiTensorProduct _root_.Algebra PaperLib.Algebra

/-- Dependent binary sum splitting of an indexed tensor product of algebras as an `R`-algebra
equivalence `(⨂[R] i₁, A (.inl i₁)) ⊗[R] (⨂[R] i₂, A (.inr i₂)) ≃ₐ[R] ⨂[R] i, A i`. -/
noncomputable def tmulAlgEquivDep (R : Type*) {ι₁ ι₂ : Type*} [CommSemiring R]
    (A : ι₁ ⊕ ι₂ → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (⨂[R] i₁, A (.inl i₁)) ⊗[R] (⨂[R] i₂, A (.inr i₂)) ≃ₐ[R] ⨂[R] i, A i :=
  AlgEquiv.ofLinearEquiv (tmulEquivDep R A)
    (by
      change tmulEquivDep R A (1 ⊗ₜ[R] 1) = 1
      rw [PiTensorProduct.one_def, PiTensorProduct.one_def, tmulEquivDep_apply,
        PiTensorProduct.one_def]
      congr 1
      ext (_ | _) <;> rfl)
    ((LinearMap.map_mul_iff (tmulEquivDep R A).toLinearMap).mpr <| by
      ext a b
      simp only [LinearMap.compMultilinearMap_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        LinearMap.restrictScalars_self, TensorProduct.curry_apply, LinearMap.compr₂_apply,
        LinearMap.mul_apply_apply, Algebra.TensorProduct.tmul_mul_tmul, tprod_mul_tprod,
        LinearEquiv.coe_coe, tmulEquivDep_apply, LinearMap.compl₂_apply, LinearMap.coe_comp,
        Function.comp_apply]
      congr 1
      ext (_ | _) <;> rfl)

/-- Evaluating `PiTensorProduct.tmulAlgEquivDep` on pure tensors. -/
@[simp, grind =]
theorem tmulAlgEquivDep_tmul {R ι₁ ι₂ : Type*} [CommSemiring R] (A : ι₁ ⊕ ι₂ → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (a : Π i₁, A (.inl i₁)) (b : Π i₂, A (.inr i₂)) :
    tmulAlgEquivDep R A (tprod R a ⊗ₜ[R] tprod R b) = tprod R (Sum.rec a b) :=
  tmulEquivDep_apply R A a b

/-- Evaluating `(PiTensorProduct.tmulAlgEquivDep R A).symm` on a pure tensor. -/
@[simp, grind =]
theorem tmulAlgEquivDep_symm_tprod {R ι₁ ι₂ : Type*} [CommSemiring R] (A : ι₁ ⊕ ι₂ → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (f : Π i, A i) :
    (tmulAlgEquivDep R A).symm (tprod R f) =
      tprod R (fun i₁ => f (.inl i₁)) ⊗ₜ[R] tprod R (fun i₂ => f (.inr i₂)) :=
  tmulEquivDep_symm_apply R A f

@[reducible]
private def sdiffSumEquiv {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t) :
    s ⊕ (t \ s : Finset ι) ≃ t where
  toFun
    | .inl i => ⟨i.1, hst i.2⟩
    | .inr k => ⟨k.1, Finset.sdiff_subset k.2⟩
  invFun j :=
    if hj : (j : ι) ∈ s then .inl ⟨j.1, hj⟩
    else .inr ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
  left_inv
    | .inl i => by simp [i.2]
    | .inr k => by
      have hk : (k : ι) ∉ s := (Finset.mem_sdiff.mp k.2).2
      simp [hk]
  right_inv j := by
    by_cases hj : (j : ι) ∈ s <;> simp [hj]

/-- Decomposition of a finite-subset tensor product `⨂[R] j : t, A j` for `s ⊆ t` as
`(⨂[R] i : s, A i) ⊗[R] (⨂[R] k : (t \ s : Finset ι), A k)`. -/
noncomputable def sdiffAlgEquiv (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    {s t : Finset ι} (hst : s ⊆ t) :
    (⨂[R] j : t, A j) ≃ₐ[R]
      (⨂[R] i : s, A i) ⊗[R] (⨂[R] k : (t \ s : Finset ι), A k) :=
  (reindexAlgEquiv (R := R) (fun j : t => A j) (sdiffSumEquiv hst).symm).trans
    (tmulAlgEquivDep R fun z => A ((sdiffSumEquiv hst) z)).symm

/-- Under `PiTensorProduct.sdiffAlgEquiv`, `stageTransition hst x` maps to `x ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem sdiffAlgEquiv_stageTransition (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    {s t : Finset ι} (hst : s ⊆ t) (x : ⨂[R] i : s, A i) :
    sdiffAlgEquiv R A hst (InfiniteTensorProduct.stageTransition hst x) = x ⊗ₜ[R] 1 := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, map_smul, ← TensorProduct.smul_tmul']
    congr 1
    rw [InfiniteTensorProduct.stageTransition_tprod]
    dsimp [sdiffAlgEquiv]
    rw [reindexAlgEquiv_tprod, tmulAlgEquivDep_symm_tprod]
    congr 1
    · congr 1
      ext i
      simp [i.2]
    · rw [PiTensorProduct.one_def (R := R)]
      congr 1
      ext k
      have hk : (k : ι) ∉ s := (Finset.mem_sdiff.mp k.2).2
      simp [hk]
  | add x y hx hy => simp [map_add, TensorProduct.add_tmul, hx, hy]

/-- Under `(PiTensorProduct.sdiffAlgEquiv R A hst).symm`, `1 ⊗ₜ[R] w` maps to
`InfiniteTensorProduct.stageTransition Finset.sdiff_subset w`. -/
@[simp, grind =]
theorem sdiffAlgEquiv_symm_one_tmul (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    {s t : Finset ι} (hst : s ⊆ t) (w : ⨂[R] k : (t \ s : Finset ι), A k) :
    (sdiffAlgEquiv R A hst).symm (1 ⊗ₜ[R] w) =
      InfiniteTensorProduct.stageTransition Finset.sdiff_subset w := by
  rw [AlgEquiv.symm_apply_eq]
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r b =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    rw [InfiniteTensorProduct.stageTransition_tprod]
    dsimp [sdiffAlgEquiv]
    rw [reindexAlgEquiv_tprod, tmulAlgEquivDep_symm_tprod]
    congr 1
    · rw [PiTensorProduct.one_def (R := R)]
      congr 1
      ext i
      have hi : (i : ι) ∉ t \ s := fun h => (Finset.mem_sdiff.mp h).2 i.2
      simp [hi]
    · congr 1
      ext k
      simp [k.2]
  | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, map_add, hw₁, hw₂]

private def finSuccOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.cases none some
  invFun := Option.elim' 0 Fin.succ
  left_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv o := by cases o <;> rfl

private noncomputable def finMatrixTensorProdAlgEquiv (F : Type*) [Field F] :
    ∀ (n : ℕ) (d : Fin n → ℕ),
      (⨂[F] i : Fin n, Matrix (Fin (d i)) (Fin (d i)) F) ≃ₐ[F]
        Matrix (Fin (∏ i : Fin n, d i)) (Fin (∏ i : Fin n, d i)) F
  | 0, d =>
    (isEmptyAlgEquiv (Fin 0) _).trans
      ((Matrix.finOneAlgEquiv F F).trans
        (Matrix.reindexAlgEquiv F F (finCongr (Fin.prod_univ_zero d).symm)))
  | n + 1, d =>
    (reindexAlgEquiv (R := F)
      (fun i : Fin (n + 1) => Matrix (Fin (d i)) (Fin (d i)) F) (finSuccOptionEquiv n)).trans
      ((optionAlgEquiv (R := F)
        (fun o : Option (Fin n) =>
          Matrix (Fin (d ((finSuccOptionEquiv n).symm o)))
            (Fin (d ((finSuccOptionEquiv n).symm o))) F)).trans
        ((Algebra.TensorProduct.congr
          (finMatrixTensorProdAlgEquiv F n (fun i => d i.succ)) AlgEquiv.refl).trans
          ((Matrix.tensorProdAlgEquiv F (∏ i : Fin n, d i.succ) (d 0)).trans
            (Matrix.reindexAlgEquiv F F
              (finCongr ((mul_comm _ _).trans (Fin.prod_univ_succ d).symm))))))

/-- Canonical `F`-algebra isomorphism flattening `⨂[F] i : s, Matrix (Fin (d i.1)) (Fin (d i.1)) F`
onto `Matrix (Fin (∏ i ∈ s, d i)) (Fin (∏ i ∈ s, d i)) F` for any finite subset `s` of a linearly
ordered type `ι`. -/
noncomputable def matrixFinsetAlgEquiv (F : Type*) [Field F] {ι : Type*} [LinearOrder ι]
    (d : ι → ℕ) (s : Finset ι) :
    (⨂[F] i : s, Matrix (Fin (d i.1)) (Fin (d i.1)) F) ≃ₐ[F]
      Matrix (Fin (∏ i ∈ s, d i)) (Fin (∏ i ∈ s, d i)) F :=
  let e : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
  have hprod : (∏ k : Fin s.card, d (e k).1) = ∏ i ∈ s, d i :=
    (Fintype.prod_equiv e (fun k => d (e k).1) (fun i => d i.1) (fun _ => rfl)).trans
      (Finset.prod_coe_sort s d)
  (reindexAlgEquiv (R := F) (fun i : s => Matrix (Fin (d i.1)) (Fin (d i.1)) F) e.symm).trans
    ((finMatrixTensorProdAlgEquiv F s.card (fun k => d (e k).1)).trans
      (Matrix.reindexAlgEquiv F F (finCongr hprod)))

end PiTensorProduct

namespace Algebra

namespace InfiniteTensorProduct

private theorem finset_prod_pos {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ i, 0 < d i) : 0 < ∏ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hd a) ih

/-- Every finite stage `⨂[F] i : s, A i` of an infinite tensor product of matrix-isomorphic
`F`-algebras `A : ℕ → Type*` is `F`-algebra isomorphic to `Matrix (Fin (∏ i ∈ s, d i)) ... F`. -/
noncomputable def finsetTensorProdAlgEquiv {F : Type*} [Field F] {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)] {d : ℕ → ℕ}
    (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) (s : Finset ℕ) :
    (⨂[F] i : s, A i) ≃ₐ[F] Matrix (Fin (∏ i ∈ s, d i)) (Fin (∏ i ∈ s, d i)) F :=
  (PiTensorProduct.congrAlgEquiv fun i : s => Classical.choice (hA i.1)).trans
    (PiTensorProduct.matrixFinsetAlgEquiv F d s)

/-- General-index version of `InfiniteTensorProduct.finsetTensorProdAlgEquiv` for any linearly
ordered index type `ι`. -/
noncomputable def finsetTensorProdAlgEquivGen {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)] {d : ι → ℕ}
    (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) (s : Finset ι) :
    (⨂[F] i : s, A i) ≃ₐ[F] Matrix (Fin (∏ i ∈ s, d i)) (Fin (∏ i ∈ s, d i)) F :=
  (PiTensorProduct.congrAlgEquiv fun i : s => Classical.choice (hA i.1)).trans
    (PiTensorProduct.matrixFinsetAlgEquiv F d s)

/-- When `∀ i, 0 < d i`, every finite stage `⨂[F] i : s, A i` is isomorphic to a positive-size
full matrix algebra `Matrix (Fin N) (Fin N) F` (`0 < N`). -/
theorem exists_finsetTensorProdAlgEquiv {F : Type*} [Field F] {A : ℕ → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)] {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) (s : Finset ℕ) :
    ∃ N : ℕ, 0 < N ∧
      Nonempty ((⨂[F] i : s, A i) ≃ₐ[F] Matrix (Fin N) (Fin N) F) :=
  ⟨∏ i ∈ s, d i, finset_prod_pos s d hd, ⟨finsetTensorProdAlgEquiv hA s⟩⟩

/-- **Stage Centralizer Theorem**: for `s ⊆ t` in `Finset ι`, if `⨂[F] i : s, A i` is isomorphic
to `Matrix (Fin N) (Fin N) F` with `0 < N`, then the centralizer of the image of
`stageTransition hst` inside `⨂[F] j : t, A j` is the image of
`stageTransition Finset.sdiff_subset`. -/
theorem centralizer_stageTransition_eq {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)]
    {s t : Finset ι} (hst : s ⊆ t) {N : ℕ} (hN : 0 < N)
    (es : (⨂[F] i : s, A i) ≃ₐ[F] Matrix (Fin N) (Fin N) F) (y : ⨂[F] j : t, A j) :
    (∀ x : ⨂[F] i : s, A i, Commute (stageTransition hst x) y) ↔
      y ∈ Set.range (stageTransition Finset.sdiff_subset :
        (⨂[F] k : (t \ s : Finset ι), A k) →ₐ[F] (⨂[F] j : t, A j)) := by
  let Φ : (⨂[F] j : t, A j) ≃ₐ[F]
      Matrix (Fin N) (Fin N) F ⊗[F] (⨂[F] k : (t \ s : Finset ι), A k) :=
    (PiTensorProduct.sdiffAlgEquiv F A hst).trans (Algebra.TensorProduct.congr es AlgEquiv.refl)
  have hcomm : (∀ x : ⨂[F] i : s, A i, Commute (stageTransition hst x) y) ↔
      ∀ X : Matrix (Fin N) (Fin N) F, Commute (X ⊗ₜ[F] (1 : ⨂[F] k : (t \ s : Finset ι), A k))
        (Φ y) := by
    refine ⟨fun h X => ?_, fun h x => ?_⟩
    · have h1 : Φ (stageTransition hst (es.symm X)) = X ⊗ₜ[F] 1 := by
        simp [Φ]
      simpa only [← h1, ← map_mul] using (h (es.symm X)).map Φ
    · have h1 : Φ (stageTransition hst x) = es x ⊗ₜ[F] 1 := by
        simp [Φ]
      have h2 := (h (es x)).map Φ.symm
      simpa only [map_mul, ← h1, AlgEquiv.symm_apply_apply] using h2
  rw [hcomm, Matrix.centralizer_tensorLeft_eq hN (Φ y)]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, Φ.injective ?_⟩
    rw [← hw, Algebra.TensorProduct.includeRight_apply]
    have h1 : (Φ.symm (1 ⊗ₜ[F] w)) = stageTransition Finset.sdiff_subset w := by
      simp [Φ]
    rw [← h1, AlgEquiv.apply_symm_apply]
  · rintro ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    rw [Algebra.TensorProduct.includeRight_apply]
    have h1 : (Φ.symm (1 ⊗ₜ[F] w)) = stageTransition Finset.sdiff_subset w := by
      simp [Φ]
    rw [← h1, AlgEquiv.apply_symm_apply]

end InfiniteTensorProduct

/-- Characterization of `Algebra.IsUnitalLocallyMatrix` via injective `F`-algebra homomorphisms
from positive-size matrix algebras. -/
theorem isUnitalLocallyMatrix_iff_exists_algHom (F R : Type*) [Field F] [Ring R] [Algebra F R] :
    IsUnitalLocallyMatrix F R ↔
      ∀ S : Finset R, ∃ (N : ℕ) (_ : 0 < N) (φ : Matrix (Fin N) (Fin N) F →ₐ[F] R),
        Function.Injective φ ∧ (S : Set R) ⊆ φ.range := by
  refine ⟨fun h S => ?_, fun h S => ?_⟩
  · obtain ⟨N, hN, sub, ⟨e⟩, hS⟩ := h S
    refine ⟨N, hN, sub.val.comp e.symm.toAlgHom, Subtype.val_injective.comp e.symm.injective, ?_⟩
    intro x hx
    exact ⟨e ⟨x, hS hx⟩, by simp⟩
  · obtain ⟨N, hN, φ, hφ, hS⟩ := h S
    exact ⟨N, hN, φ.range, ⟨(AlgEquiv.ofInjective φ hφ).symm⟩, hS⟩

/-- Every unital locally matrix algebra over a field `F` is a simple ring. -/
theorem IsUnitalLocallyMatrix.isSimpleRing {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (h : IsUnitalLocallyMatrix F R) : IsSimpleRing R := by
  have hnt : Nontrivial R := h.nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
    obtain ⟨N, hN, sub, ⟨e⟩, hxsub⟩ := h {x}
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hsimpSub : IsSimpleRing sub := IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
    have hxsub' : x ∈ sub := hxsub (Finset.mem_singleton_self x)
    have hcomap : I.comap sub.val ≠ ⊥ := by
      intro hbot
      have hmem : (⟨x, hxsub'⟩ : sub) ∈ I.comap sub.val := hxI
      rw [hbot] at hmem
      exact hx0 (congrArg Subtype.val hmem)
    have h1 : (1 : sub) ∈ I.comap sub.val :=
      IsSimpleRing.one_mem_of_ne_bot (I.comap sub.val) hcomap
    exact (TwoSidedIdeal.one_mem_iff I).mp h1

/-- Every unital locally matrix algebra over a field `F` is central over `F`. -/
theorem IsUnitalLocallyMatrix.isCentral {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (h : IsUnitalLocallyMatrix F R) : Algebra.IsCentral F R where
  out z hz := by
    obtain ⟨N, _, sub, ⟨e⟩, hzsub⟩ := h {z}
    have hzsub' : z ∈ sub := hzsub (Finset.mem_singleton_self z)
    have hzcent : (⟨z, hzsub'⟩ : sub) ∈ Subalgebra.center F sub :=
      Subalgebra.mem_center_iff.mpr fun y => Subtype.ext (Subalgebra.mem_center_iff.mp hz y.1)
    have hcentSub : Algebra.IsCentral F sub :=
      { out := fun w hw => by
          have hew : e w ∈ Subalgebra.center F (Matrix (Fin N) (Fin N) F) :=
            Subalgebra.mem_center_iff.mpr fun m => by
              simpa using congrArg e (Subalgebra.mem_center_iff.mp hw (e.symm m))
          have hewBot : e w ∈ (⊥ : Subalgebra F (Matrix (Fin N) (Fin N) F)) :=
            Algebra.IsCentral.out hew
          obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hewBot
          exact Algebra.mem_bot.mpr ⟨c, e.injective (by simpa using hc)⟩ }
    have hzBot : (⟨z, hzsub'⟩ : sub) ∈ (⊥ : Subalgebra F sub) := Algebra.IsCentral.out hzcent
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hzBot
    exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

namespace InfiniteTensorProduct

/-- An infinite tensor product of positive-size matrix algebras over a field `F` is nontrivial. -/
theorem nontrivial_of_matrixEquiv {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra F (A i)] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) :
    Nontrivial (InfiniteTensorProduct F A) := by
  have hntStage : ∀ t : Finset ι, Nontrivial (⨂[F] j : t, A j) := fun t => by
    have : Nonempty (Fin (∏ j ∈ t, d j)) := ⟨⟨0, finset_prod_pos t d hd⟩⟩
    let et := finsetTensorProdAlgEquivGen hA t
    obtain ⟨x, y, hxy⟩ :=
      (inferInstance : Nontrivial (Matrix (Fin (∏ j ∈ t, d j)) (Fin (∏ j ∈ t, d j)) F))
    exact ⟨⟨et.symm x, et.symm y, fun h => hxy (et.symm.injective h)⟩⟩
  refine nontrivial_iff.mpr ⟨0, 1, fun h01 => ?_⟩
  have h0 : (0 : InfiniteTensorProduct F A) =
      DirectLimit.Algebra.of (fun s : Finset ι => ⨂[F] i : s, A i)
        (fun _ _ h => stageTransition h) ∅ 0 :=
    (map_zero (DirectLimit.Algebra.of (fun s : Finset ι => ⨂[F] i : s, A i)
      (fun _ _ h => stageTransition h) ∅)).symm
  rw [h0] at h01
  obtain ⟨t, _, heq⟩ := (DirectLimit.exists_eq_one
    (G := fun s : Finset ι => ⨂[F] j : s, A j) ⟨∅, 0⟩).mp h01
  rw [map_zero] at heq
  have := hntStage t
  exact zero_ne_one heq

/-- An infinite tensor product of positive-size matrix rings over a field `F` is a unital
locally matrix `F`-algebra. -/
theorem isUnitalLocallyMatrix {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) :
    Algebra.IsUnitalLocallyMatrix F (InfiniteTensorProduct F A) := by
  have : Nontrivial (InfiniteTensorProduct F A) := nontrivial_of_matrixEquiv hd hA
  rw [Algebra.isUnitalLocallyMatrix_iff_exists_algHom]
  intro S
  obtain ⟨s, hS⟩ := exists_finset_subset_range_stageAlgHom S
  let N := ∏ i ∈ s, d i
  have hN : 0 < N := finset_prod_pos s d hd
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let e := finsetTensorProdAlgEquivGen hA s
  let φ : Matrix (Fin N) (Fin N) F →ₐ[F] InfiniteTensorProduct F A :=
    (stageAlgHom s).comp e.symm.toAlgHom
  refine ⟨N, hN, φ, RingHom.injective φ.toRingHom, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hS hx
  exact ⟨e y, by simp [φ]⟩

/-- An infinite tensor product of positive-size matrix rings over a field `F` is a simple ring. -/
theorem isSimpleRing_of_matrixEquiv {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) :
    IsSimpleRing (InfiniteTensorProduct F A) :=
  (isUnitalLocallyMatrix hd hA).isSimpleRing

/-- An infinite tensor product of positive-size matrix rings over a field `F` is central
over `F`. -/
theorem isCentral_of_matrixEquiv {F : Type*} [Field F] {ι : Type*} [LinearOrder ι]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) :
    Algebra.IsCentral F (InfiniteTensorProduct F A) :=
  (isUnitalLocallyMatrix hd hA).isCentral

/-- Over any field `F` of characteristic zero (`[CharZero F]`), an infinite tensor product of
positive-size matrix rings admits a unique cyclic unital `F`-linear functional
(`tr (a * b) = tr (b * a)` and `tr 1 = 1`). -/
theorem existsUnique_normalizedTrace_of_charZero {F : Type*} [Field F] [CharZero F]
    {ι : Type*} [LinearOrder ι] {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra F (A i)]
    {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (hA : ∀ i, Nonempty (A i ≃ₐ[F] Matrix (Fin (d i)) (Fin (d i)) F)) :
    ∃! tr : InfiniteTensorProduct F A →ₗ[F] F,
      (∀ a b, tr (a * b) = tr (b * a)) ∧ tr 1 = 1 :=
  (isUnitalLocallyMatrix hd hA).existsUnique_normalizedTrace fun _ hn =>
    Nat.cast_ne_zero.mpr (Algebra.pos_of_mem_matrixOrderSet hn).ne'

/-- Non-vacuity benchmark witness: the countable tensor product
$\bigotimes_{n \in \mathbb{N}} M_2(\mathbb{Q})$ is nontrivial, unital locally matrix, simple,
central, and equipped with a unique cyclic unital `ℚ`-linear trace. -/
private theorem uhfTwoRat_witness :
    let A : ℕ → Type := fun _ => Matrix (Fin 2) (Fin 2) ℚ
    Nontrivial (InfiniteTensorProduct ℚ A) ∧
      Algebra.IsUnitalLocallyMatrix ℚ (InfiniteTensorProduct ℚ A) ∧
      IsSimpleRing (InfiniteTensorProduct ℚ A) ∧
      Algebra.IsCentral ℚ (InfiniteTensorProduct ℚ A) ∧
      (∃! tr : InfiniteTensorProduct ℚ A →ₗ[ℚ] ℚ,
        (∀ a b, tr (a * b) = tr (b * a)) ∧ tr 1 = 1) := by
  intro A
  have hd : ∀ _ : ℕ, 0 < (2 : ℕ) := fun _ => Nat.zero_lt_two
  have hA : ∀ i : ℕ, Nonempty (A i ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := fun _ => ⟨AlgEquiv.refl⟩
  have hloc : Algebra.IsUnitalLocallyMatrix ℚ (InfiniteTensorProduct ℚ A) :=
    isUnitalLocallyMatrix hd hA
  exact ⟨hloc.nontrivial, hloc, hloc.isSimpleRing, hloc.isCentral,
    existsUnique_normalizedTrace_of_charZero hd hA⟩

end InfiniteTensorProduct

end Algebra

end PaperLib
