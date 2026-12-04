/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.ZMod

/-!
# Coproduct Topology on Direct Sums of Topological Abelian Groups

For an indexed family $(A_i)_{i \in \iota}$ of topological abelian groups, the algebraic direct sum
$\bigoplus_{i \in \iota} A_i$ carries a canonical **coproduct group topology** (the Higgins–Nickolas
asterisque / coproduct topology in the category $\mathbf{TA}$ of topological abelian groups),
defined as the finest additive group topology on $\bigoplus_{i \in \iota} A_i$ making every
canonical inclusion $A_i \hookrightarrow \bigoplus_{i \in \iota} A_i$ continuous.

This module introduces the wrapper `TopologicalDirectSum ι A` over `DirectSum ι A` so that the
coproduct group topology never conflicts with product-subspace or Bohr topologies on
`DirectSum ι A`.

## Main definitions

* `TopologicalDirectSum`: thin structure wrapping `DirectSum ι A` with `AddCommGroup`, `DFunLike`,
  `toDirectSum`, `ofDirectSum`, `single`, and `induction_on`.
* `TopologicalDirectSum.instTopologicalSpace`, `TopologicalDirectSum.instIsTopologicalAddGroup`,
  `TopologicalDirectSum.of`: the coproduct group topology and canonical continuous inclusions.
* `TopologicalDirectSum.lift`, `TopologicalDirectSum.liftEquiv`: universal lifting of families of
  continuous additive homomorphisms in $\mathbf{TA}$.
* `TopologicalDirectSum.map`, `TopologicalDirectSum.mapEquiv`, `TopologicalDirectSum.congrLeft`:
  functorial action and index reindexing on `TopologicalDirectSum`.
* `TopologicalDirectSum.proj`, `TopologicalDirectSum.toPi`,
  `TopologicalDirectSum.continuousAddEquivPi`, `TopologicalDirectSum.finiteContinuousAddEquivPi`,
  `TopologicalDirectSum.uniqueContinuousAddEquiv`: coordinate projections, comparison map into the
  Tychonoff product, and finite/singleton coproduct isomorphisms.

## Main results

* `TopologicalDirectSum.hom_ext`, `TopologicalDirectSum.continuous_iff_continuous_comp_of`,
  `TopologicalDirectSum.continuous_toAddMonoid`, `TopologicalDirectSum.lift_unique`: universal
  property and continuity criterion for morphisms out of `TopologicalDirectSum ι A`.
* `TopologicalDirectSum.map_injective_iff`, `TopologicalDirectSum.map_surjective_iff`,
  `TopologicalDirectSum.map_exact_iff`, `TopologicalDirectSum.isQuotientMap_map`,
  `TopologicalDirectSum.isOpenMap_map`: preservation of injectivity, surjectivity, exactness,
  quotient maps, and open maps.
* `TopologicalDirectSum.isEmbedding_of`, `TopologicalDirectSum.isClosedEmbedding_of`,
  `TopologicalDirectSum.toPi_injective`, `TopologicalDirectSum.toPi_surjective_iff`,
  `TopologicalDirectSum.instT2Space`, `TopologicalDirectSum.t2Space_iff`,
  `TopologicalDirectSum.discreteTopology_iff`: summand embeddings, product comparison,
  Hausdorffness, and discreteness characterizations.
* Concrete examples and counterexamples on `ℕ`, `ZMod 2`, and `ℝ`:
  `TopologicalDirectSum.discreteTopology_nat_zmod_two`,
  `TopologicalDirectSum.nontrivial_nat_zmod_two`, `TopologicalDirectSum.t2Space_nat_real`,
  `TopologicalDirectSum.not_discreteTopology_nat_real`,
  `TopologicalDirectSum.not_surjective_toPi_nat_zmod_two`,
  `TopologicalDirectSum.not_isInducing_toPi_nat_zmod_two`.

## References

* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, doi:10.2991/978-94-91216-35-0.
* N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann / Addison-Wesley,
  1966, MR0205210, Zbl 0301.54001.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis, Vol. I*, Grundlehren der
  mathematischen Wissenschaften 115, Springer, 1963, doi:10.1007/978-3-662-40409-6,
  ISBN 978-3-662-39358-1.
-/

public section

universe u v w z

open Set Topology
open scoped DirectSum

/-- Thin structure wrapping the algebraic direct sum `⨁ i, A i` so that it can carry the canonical
coproduct group topology without clashing with product-subspace or Bohr topologies on
`DirectSum ι A`. -/
structure TopologicalDirectSum (ι : Type u) (A : ι → Type v) [∀ i, AddCommGroup (A i)] where
  /-- The underlying element of the algebraic direct sum `⨁ i, A i`. -/
  val : ⨁ i, A i

namespace TopologicalDirectSum

/-! ### Algebraic Interface and Coordinate Evaluation -/

section Algebraic

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)]

/-- Coordinatewise additive commutative group structure on `TopologicalDirectSum ι A`, inherited
from `DirectSum ι A`. -/
instance instAddCommGroup : AddCommGroup (TopologicalDirectSum ι A) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg mk (zero_add x.val)
  add_zero x := congrArg mk (add_zero x.val)
  add_comm x y := congrArg mk (add_comm x.val y.val)
  nsmul_zero x := congrArg mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg mk (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg mk (by rw [Int.negSucc_eq, neg_zsmul]; rfl)
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.val)

/-- Default inhabited instance on `TopologicalDirectSum ι A`. -/
instance instInhabited : Inhabited (TopologicalDirectSum ι A) := ⟨0⟩

/-- Coordinate evaluation on `TopologicalDirectSum ι A`, inherited from `DirectSum ι A`. -/
instance instDFunLike : DFunLike (TopologicalDirectSum ι A) ι A where
  coe x := ⇑x.val
  coe_injective x y h := by cases x; cases y; exact congrArg mk (DFunLike.coe_injective h)

/-- Extensionality for elements of `TopologicalDirectSum ι A`: two elements with identical
coordinates are equal. -/
@[ext]
theorem ext {x y : TopologicalDirectSum ι A} (h : ∀ i, x i = y i) : x = y := DFunLike.ext x y h

@[simp, grind =] theorem zero_apply (i : ι) : (0 : TopologicalDirectSum ι A) i = 0 := rfl

@[simp, grind =] theorem add_apply (x y : TopologicalDirectSum ι A) (i : ι) :
    (x + y) i = x i + y i := rfl

@[simp, grind =] theorem neg_apply (x : TopologicalDirectSum ι A) (i : ι) : (-x) i = -x i :=
  DFinsupp.neg_apply x.val i

@[simp, grind =] theorem sub_apply (x y : TopologicalDirectSum ι A) (i : ι) :
    (x - y) i = x i - y i := rfl

@[simp, grind =] theorem nsmul_apply (n : ℕ) (x : TopologicalDirectSum ι A) (i : ι) :
    (n • x) i = n • x i := DFinsupp.smul_apply n x.val i

@[simp, grind =] theorem zsmul_apply (n : ℤ) (x : TopologicalDirectSum ι A) (i : ι) :
    (n • x) i = n • x i := DFinsupp.smul_apply n x.val i

@[simp]
theorem sum_apply {α : Type*} (s : Finset α) (g : α → TopologicalDirectSum ι A) (i : ι) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Canonical algebraic isomorphism `TopologicalDirectSum ι A ≃+ ⨁ i, A i`. -/
@[expose]
def toDirectSum : TopologicalDirectSum ι A ≃+ (⨁ i, A i) where
  toFun := TopologicalDirectSum.val
  invFun := TopologicalDirectSum.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Canonical algebraic isomorphism `(⨁ i, A i) ≃+ TopologicalDirectSum ι A`. -/
@[expose]
def ofDirectSum : (⨁ i, A i) ≃+ TopologicalDirectSum ι A where
  toFun := TopologicalDirectSum.mk
  invFun := TopologicalDirectSum.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem toDirectSum_def (x : TopologicalDirectSum ι A) : toDirectSum x = x.val := rfl

theorem ofDirectSum_def (x : ⨁ i, A i) : ofDirectSum x = ⟨x⟩ := rfl

@[simp, grind =] theorem toDirectSum_apply (x : TopologicalDirectSum ι A) (i : ι) :
    toDirectSum x i = x i := rfl

@[simp, grind =] theorem ofDirectSum_apply (x : ⨁ i, A i) (i : ι) : ofDirectSum x i = x i := rfl

@[simp, grind =] theorem toDirectSum_ofDirectSum (x : ⨁ i, A i) :
    toDirectSum (ofDirectSum x) = x := rfl

@[simp, grind =] theorem ofDirectSum_toDirectSum (x : TopologicalDirectSum ι A) :
    ofDirectSum (toDirectSum x) = x := rfl

@[simp] theorem toDirectSum_symm : (toDirectSum (ι := ι) (A := A)).symm = ofDirectSum := rfl

theorem ofDirectSum_symm : (ofDirectSum (ι := ι) (A := A)).symm = toDirectSum := rfl

/-- Algebraic inclusion `A i →+ TopologicalDirectSum ι A` of the `i`-th summand, defined without
requiring `[DecidableEq ι]` in the signature. -/
@[expose]
noncomputable def single (i : ι) : A i →+ TopologicalDirectSum ι A :=
  let _ := Classical.decEq ι
  ofDirectSum.toAddMonoidHom.comp (DirectSum.of A i)

theorem single_def [DecidableEq ι] (i : ι) (a : A i) :
    single i a = ofDirectSum (DirectSum.of A i a) := by
  ext j
  change (@DirectSum.of ι A _ (Classical.decEq ι) i a) j = (DirectSum.of A i a) j
  by_cases h : j = i
  · subst h; rw [@DirectSum.of_eq_same ι A _ (Classical.decEq ι), DirectSum.of_eq_same]
  · rw [@DirectSum.of_eq_of_ne ι A _ (Classical.decEq ι) i j a h, DirectSum.of_eq_of_ne _ _ _ h]

@[simp, grind =]
theorem single_apply_same (i : ι) (a : A i) : single i a i = a := by
  classical
  rw [single_def, ofDirectSum_apply, DirectSum.of_eq_same]

theorem single_apply_ne {i j : ι} (h : j ≠ i) (a : A i) : single i a j = 0 := by
  classical
  rw [single_def, ofDirectSum_apply, DirectSum.of_eq_of_ne _ _ _ h]

/-- Each algebraic summand inclusion `single i` is injective. -/
theorem single_injective (i : ι) : Function.Injective (single (ι := ι) (A := A) i) := fun _ _ hab ↦
  by simpa only [single_apply_same] using congrArg (fun x : TopologicalDirectSum ι A ↦ x i) hab

@[simp]
theorem toDirectSum_single [DecidableEq ι] (i : ι) (a : A i) :
    toDirectSum (single i a) = DirectSum.of A i a := by rw [single_def, toDirectSum_ofDirectSum]

/-- Induction principle on `TopologicalDirectSum ι A` generated by `0`, summand inclusions
`single i a`, and binary addition. -/
@[elab_as_elim]
protected theorem induction_on {motive : TopologicalDirectSum ι A → Prop}
    (x : TopologicalDirectSum ι A) (zero : motive 0)
    (single : ∀ (i : ι) (a : A i), motive (single i a))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  classical
  have h : motive (ofDirectSum (toDirectSum x)) := by
    induction toDirectSum x using DirectSum.induction_on with
    | zero => exact zero
    | of i a => rw [← single_def]; exact single i a
    | add u v ihu ihv => rw [map_add]; exact add _ _ ihu ihv
  simpa only [ofDirectSum_toDirectSum] using h

/-- Two additive homomorphisms out of `TopologicalDirectSum ι A` agree if they agree on every
summand inclusion `single i`. -/
theorem addHom_ext {M : Type w} [AddZeroClass M] {φ ψ : TopologicalDirectSum ι A →+ M}
    (h : ∀ (i : ι) (a : A i), φ (single i a) = ψ (single i a)) : φ = ψ := by
  ext x
  induction x using TopologicalDirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | single i a => exact h i a
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- `TopologicalDirectSum ι A` is trivial when the index type `ι` is empty. -/
instance instUniqueOfIsEmpty [IsEmpty ι] : Unique (TopologicalDirectSum ι A) where
  uniq _ := ext fun i ↦ isEmptyElim i

/-- `TopologicalDirectSum ι A` is trivial when every summand `A i` is a subsingleton. -/
instance instUniqueOfSubsingleton [∀ i, Subsingleton (A i)] :
    Unique (TopologicalDirectSum ι A) where
  uniq x := ext fun i ↦ Subsingleton.elim (x i) 0

/-- `TopologicalDirectSum ι A` is nontrivial whenever at least one summand `A i` is nontrivial. -/
theorem nontrivial_of_nontrivial (i : ι) [Nontrivial (A i)] :
    Nontrivial (TopologicalDirectSum ι A) :=
  let ⟨a, b, hab⟩ := exists_pair_ne (A i)
  ⟨⟨single i a, single i b, fun h ↦ hab (single_injective i h)⟩⟩

/-- `TopologicalDirectSum ι A` is nontrivial when `ι` is nonempty and every summand is
nontrivial. -/
instance instNontrivial [Nonempty ι] [∀ i, Nontrivial (A i)] :
    Nontrivial (TopologicalDirectSum ι A) :=
  let ⟨i⟩ := ‹Nonempty ι›; nontrivial_of_nontrivial i

end Algebraic

/-! ### Coproduct Group Topology and Canonical Inclusions -/

section Topology

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]

/-- The **coproduct group topology** on `TopologicalDirectSum ι A`: the finest additive group
topology making every canonical summand inclusion `single i : A i → TopologicalDirectSum ι A`
continuous. -/
instance instTopologicalSpace : TopologicalSpace (TopologicalDirectSum ι A) :=
  sInf { t : TopologicalSpace (TopologicalDirectSum ι A) |
    @IsTopologicalAddGroup (TopologicalDirectSum ι A) t _ ∧
    ∀ i, @Continuous (A i) (TopologicalDirectSum ι A) _ t (single i) }

theorem topologicalSpace_def :
    (instTopologicalSpace (ι := ι) (A := A)) =
      sInf { t : TopologicalSpace (TopologicalDirectSum ι A) |
        @IsTopologicalAddGroup (TopologicalDirectSum ι A) t _ ∧
        ∀ i, @Continuous (A i) (TopologicalDirectSum ι A) _ t (single i) } := rfl

/-- The coproduct group topology is finer than (`≤`) any additive group topology on
`TopologicalDirectSum ι A` making every summand inclusion continuous. -/
theorem topologicalSpace_le (t : TopologicalSpace (TopologicalDirectSum ι A))
    (ht : @IsTopologicalAddGroup (TopologicalDirectSum ι A) t _)
    (hcont : ∀ i, @Continuous (A i) (TopologicalDirectSum ι A) _ t (single i)) :
    instTopologicalSpace ≤ t := sInf_le ⟨ht, hcont⟩

/-- `TopologicalDirectSum ι A` equipped with the coproduct group topology is a topological
additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (TopologicalDirectSum ι A) :=
  isTopologicalAddGroup_sInf fun _ ht ↦ ht.1

/-- Each algebraic inclusion `single i : A i → TopologicalDirectSum ι A` is continuous for the
coproduct group topology. -/
@[continuity, fun_prop]
theorem continuous_single (i : ι) : Continuous (single (ι := ι) (A := A) i) :=
  continuous_sInf_rng.mpr fun _ ht ↦ ht.2 i

/-- The canonical continuous inclusion `of i : A i →ₜ+ TopologicalDirectSum ι A` of the `i`-th
summand into the coproduct. -/
@[expose]
noncomputable def of (i : ι) : A i →ₜ+ TopologicalDirectSum ι A where
  toAddMonoidHom := single i
  continuous_toFun := continuous_single i

theorem of_def (i : ι) : (of (ι := ι) (A := A) i).toAddMonoidHom = single i := rfl

@[simp, grind =] theorem of_apply_same (i : ι) (a : A i) : of i a i = a := single_apply_same i a

theorem of_apply_ne {i j : ι} (h : j ≠ i) (a : A i) : of i a j = 0 := single_apply_ne h a

private lemma sum_of_apply_mem {s : Finset ι} {g : ∀ i, A i} {j : ι} (hj : j ∈ s) :
    (∑ i ∈ s, of i (g i)) j = g j := by
  rw [sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ of_apply_ne hij.symm _)
    (fun hn ↦ (hn hj).elim), of_apply_same]

private lemma sum_of_apply_notMem {s : Finset ι} {g : ∀ i, A i} {j : ι} (hj : j ∉ s) :
    (∑ i ∈ s, of i (g i)) j = 0 := by
  rw [sum_apply,
    Finset.sum_eq_zero fun i hi ↦ of_apply_ne (fun hji : j = i ↦ hj (hji.symm ▸ hi)) _]

/-- Each canonical continuous inclusion `of i : A i →ₜ+ TopologicalDirectSum ι A` is injective. -/
theorem of_injective (i : ι) : Function.Injective (of (ι := ι) (A := A) i) := single_injective i

@[simp] theorem toDirectSum_of [DecidableEq ι] (i : ι) (a : A i) :
    toDirectSum (of i a) = DirectSum.of A i a := toDirectSum_single i a

theorem of_eq_ofDirectSum [DecidableEq ι] (i : ι) (a : A i) :
    of i a = ofDirectSum (DirectSum.of A i a) := single_def i a

/-- When `[DecidableEq ι]` is available, the coproduct group topology is explicitly the infimum of
all group topologies making `a ↦ ofDirectSum (DirectSum.of A i a)` continuous for every `i`. -/
theorem topologicalSpace_eq_sInf_of [DecidableEq ι] :
    (instTopologicalSpace (ι := ι) (A := A)) =
      sInf { t : TopologicalSpace (TopologicalDirectSum ι A) |
        @IsTopologicalAddGroup (TopologicalDirectSum ι A) t _ ∧
        ∀ i, @Continuous (A i) (TopologicalDirectSum ι A) _ t
          (fun a ↦ ofDirectSum (DirectSum.of A i a)) } := by
  have hfun : ∀ i : ι, (single (ι := ι) (A := A) i : A i → TopologicalDirectSum ι A) =
      fun a ↦ ofDirectSum (DirectSum.of A i a) := fun i ↦ funext (single_def i)
  simp only [topologicalSpace_def, hfun]

end Topology

/-! ### Universal Property (Coproduct in $\mathbf{TA}$) -/

section HomExt

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]
variable {B : Type w} [AddCommGroup B] [TopologicalSpace B]

/-- Extensionality for continuous additive homomorphisms out of `TopologicalDirectSum ι A`:
two homomorphisms agreeing on `of i a` for all `i` and `a` are equal. -/
@[ext]
theorem hom_ext {φ ψ : TopologicalDirectSum ι A →ₜ+ B}
    (h : ∀ (i : ι) (a : A i), φ (of i a) = ψ (of i a)) : φ = ψ :=
  ContinuousAddMonoidHom.toAddMonoidHom_injective <| addHom_ext h

/-- Point-free extensionality for continuous additive homomorphisms out of
`TopologicalDirectSum ι A`. -/
theorem hom_ext' {φ ψ : TopologicalDirectSum ι A →ₜ+ B}
    (h : ∀ i : ι, φ.comp (of i) = ψ.comp (of i)) : φ = ψ :=
  hom_ext fun i a ↦ DFunLike.congr_fun (h i) a

end HomExt

section UniversalProperty

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]
variable {B : Type w} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]

/-- **Continuity criterion**: an additive homomorphism `φ : TopologicalDirectSum ι A →+ B` into a
topological additive group `B` is continuous if and only if each restriction `φ ∘ of i` is
continuous. -/
theorem continuous_iff_continuous_comp_of (φ : TopologicalDirectSum ι A →+ B) :
    Continuous φ ↔ ∀ i : ι, Continuous (φ ∘ of i) := by
  refine ⟨fun hφ i ↦ hφ.comp (of i).continuous, fun hcomp ↦ ?_⟩
  rw [continuous_iff_le_induced]
  exact topologicalSpace_le (TopologicalSpace.induced φ ‹_›)
    (isTopologicalAddGroup_induced φ) fun i ↦ continuous_induced_rng.mpr
      (show Continuous (φ ∘ single i) from hcomp i)

/-- The algebraic coproduct map `DirectSum.toAddMonoid (fun i ↦ (f i).toAddMonoidHom)` is continuous
on `TopologicalDirectSum ι A` for every family of continuous additive homomorphisms
`f : ∀ i, A i →ₜ+ B` into a topological additive group `B`. -/
theorem continuous_toAddMonoid [DecidableEq ι] (f : ∀ i : ι, A i →ₜ+ B) :
    Continuous (fun x : TopologicalDirectSum ι A ↦
      DirectSum.toAddMonoid (fun i ↦ (f i).toAddMonoidHom) (toDirectSum x)) := by
  let φ : TopologicalDirectSum ι A →+ B :=
    (DirectSum.toAddMonoid fun i ↦ (f i).toAddMonoidHom).comp toDirectSum.toAddMonoidHom
  refine (continuous_iff_continuous_comp_of φ).mpr fun i ↦ ?_
  have hcomp : (⇑φ ∘ ⇑(of i)) = ⇑(f i) := funext fun a ↦ by
    change DirectSum.toAddMonoid (fun j ↦ (f j).toAddMonoidHom) (toDirectSum (of i a)) = f i a
    rw [toDirectSum_of, DirectSum.toAddMonoid_of]; rfl
  exact hcomp ▸ (f i).continuous

/-- The unique continuous additive homomorphism `TopologicalDirectSum ι A →ₜ+ B` extending a family
`f : ∀ i, A i →ₜ+ B` into a topological additive group `B`. -/
@[expose]
noncomputable def lift (f : ∀ i : ι, A i →ₜ+ B) : TopologicalDirectSum ι A →ₜ+ B :=
  let _ := Classical.decEq ι
  { toAddMonoidHom :=
      (DirectSum.toAddMonoid fun i ↦ (f i).toAddMonoidHom).comp toDirectSum.toAddMonoidHom
    continuous_toFun := continuous_toAddMonoid f }

theorem lift_eq_toAddMonoid [DecidableEq ι] (f : ∀ i : ι, A i →ₜ+ B)
    (x : TopologicalDirectSum ι A) :
    lift f x = DirectSum.toAddMonoid (fun i ↦ (f i).toAddMonoidHom) (toDirectSum x) := by
  induction x using TopologicalDirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | single i a =>
    calc lift f (single i a)
      _ = @DirectSum.toAddMonoid ι A _ (Classical.decEq ι) B _ (fun j ↦ (f j).toAddMonoidHom)
            (@DirectSum.of ι A _ (Classical.decEq ι) i a) :=
          congrArg
            (@DirectSum.toAddMonoid ι A _ (Classical.decEq ι) B _ (fun j ↦ (f j).toAddMonoidHom))
            (@toDirectSum_single ι A _ (Classical.decEq ι) i a)
      _ = f i a := @DirectSum.toAddMonoid_of ι A _ (Classical.decEq ι) B _ _ i a
      _ = DirectSum.toAddMonoid (fun j ↦ (f j).toAddMonoidHom) (DirectSum.of A i a) :=
          (DirectSum.toAddMonoid_of (fun j ↦ (f j).toAddMonoidHom) i a).symm
      _ = DirectSum.toAddMonoid (fun j ↦ (f j).toAddMonoidHom) (toDirectSum (single i a)) :=
          congrArg (DirectSum.toAddMonoid fun j ↦ (f j).toAddMonoidHom)
            (toDirectSum_single i a).symm
  | add x y ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]

@[simp, grind =]
theorem lift_of (f : ∀ i : ι, A i →ₜ+ B) (i : ι) (a : A i) : lift f (of i a) = f i a := by
  classical
  rw [lift_eq_toAddMonoid, toDirectSum_of, DirectSum.toAddMonoid_of]; rfl

@[simp]
theorem lift_comp_of (f : ∀ i : ι, A i →ₜ+ B) (i : ι) : (lift f).comp (of i) = f i :=
  ContinuousAddMonoidHom.ext (lift_of f i)

/-- Uniqueness in the universal property of `TopologicalDirectSum ι A`. -/
theorem lift_unique (f : ∀ i : ι, A i →ₜ+ B) (φ : TopologicalDirectSum ι A →ₜ+ B)
    (hφ : ∀ (i : ι) (a : A i), φ (of i a) = f i a) : φ = lift f :=
  hom_ext fun i a ↦ (hφ i a).trans (lift_of f i a).symm

/-- Naturality of `lift` under postcomposition with a continuous additive homomorphism. -/
theorem comp_lift {C : Type*} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
    (ψ : B →ₜ+ C) (f : ∀ i : ι, A i →ₜ+ B) :
    ψ.comp (lift f) = lift (fun i ↦ ψ.comp (f i)) := hom_ext fun _ _ ↦ by simp

/-- Lifting the family of canonical inclusions `of` recovers the identity homomorphism. -/
@[simp]
theorem lift_of_eq_id :
    lift (of (ι := ι) (A := A)) = ContinuousAddMonoidHom.id (TopologicalDirectSum ι A) :=
  (lift_unique _ _ fun _ _ ↦ rfl).symm

/-- The canonical additive group isomorphism `(∀ i, A i →ₜ+ B) ≃+ (TopologicalDirectSum ι A →ₜ+ B)`
expressing the coproduct universal property in $\mathbf{TA}$. -/
@[expose]
noncomputable def liftEquiv : (∀ i : ι, A i →ₜ+ B) ≃+ (TopologicalDirectSum ι A →ₜ+ B) where
  toFun := lift
  invFun φ i := φ.comp (of i)
  left_inv f := funext fun i ↦ lift_comp_of f i
  right_inv φ := (lift_unique _ φ fun _ _ ↦ rfl).symm
  map_add' _ _ := hom_ext fun _ _ ↦ by
    simp only [Pi.add_apply, lift_of, ContinuousAddMonoidHom.add_apply]

@[simp, grind =] theorem liftEquiv_apply (f : ∀ i : ι, A i →ₜ+ B) : liftEquiv f = lift f := rfl

@[simp, grind =] theorem liftEquiv_symm_apply (φ : TopologicalDirectSum ι A →ₜ+ B) (i : ι) :
    liftEquiv.symm φ i = φ.comp (of i) := rfl

end UniversalProperty

/-! ### Functoriality, Index Reindexing, and Quotient Maps -/

section Functoriality

variable {ι : Type u} {A : ι → Type v} {B : ι → Type w} {C : ι → Type z}
variable [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]
variable [∀ i, AddCommGroup (B i)] [∀ i, TopologicalSpace (B i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, TopologicalSpace (C i)]

/-- Functorial action of a family `f : ∀ i, A i →ₜ+ B i` of continuous additive homomorphisms on
`TopologicalDirectSum`. -/
@[expose]
def map (f : ∀ i : ι, A i →ₜ+ B i) :
    TopologicalDirectSum ι A →ₜ+ TopologicalDirectSum ι B where
  toAddMonoidHom :=
    ofDirectSum.toAddMonoidHom.comp
      ((DirectSum.map fun i ↦ (f i).toAddMonoidHom).comp toDirectSum.toAddMonoidHom)
  continuous_toFun := by
    let φ : TopologicalDirectSum ι A →+ TopologicalDirectSum ι B :=
      ofDirectSum.toAddMonoidHom.comp
        ((DirectSum.map fun i ↦ (f i).toAddMonoidHom).comp toDirectSum.toAddMonoidHom)
    refine (continuous_iff_continuous_comp_of φ).mpr fun i ↦ ?_
    have hcomp : (⇑φ ∘ ⇑(of i)) = fun a ↦ of i (f i a) := funext fun a ↦ by
      ext j
      change f j (of i a j) = of i (f i a) j
      by_cases hj : j = i
      · subst hj; simp only [of_apply_same]
      · simp only [of_apply_ne hj, map_zero]
    exact hcomp ▸ (of i).continuous.comp (f i).continuous

theorem map_def (f : ∀ i : ι, A i →ₜ+ B i) :
    (map f).toAddMonoidHom =
      ofDirectSum.toAddMonoidHom.comp
        ((DirectSum.map fun i ↦ (f i).toAddMonoidHom).comp toDirectSum.toAddMonoidHom) := rfl

@[simp, grind =] theorem map_apply (f : ∀ i : ι, A i →ₜ+ B i) (x : TopologicalDirectSum ι A)
    (i : ι) : map f x i = f i (x i) := rfl

@[simp, grind =]
theorem map_of (f : ∀ i : ι, A i →ₜ+ B i) (i : ι) (a : A i) :
    map f (of i a) = of i (f i a) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp only [map_apply, of_apply_same]
  · simp only [map_apply, of_apply_ne hj, map_zero]

/-- `map f` coincides with `lift (fun i ↦ (of i).comp (f i))`. -/
theorem map_eq_lift (f : ∀ i : ι, A i →ₜ+ B i) :
    map f = lift (fun i ↦ (of i).comp (f i)) := hom_ext fun _ _ ↦ by simp

@[simp]
theorem map_id :
    map (fun i : ι ↦ ContinuousAddMonoidHom.id (A i)) =
      ContinuousAddMonoidHom.id (TopologicalDirectSum ι A) := hom_ext fun _ _ ↦ by simp

@[simp]
theorem map_comp (g : ∀ i : ι, B i →ₜ+ C i) (f : ∀ i : ι, A i →ₜ+ B i) :
    map (fun i ↦ (g i).comp (f i)) = (map g).comp (map f) := hom_ext fun _ _ ↦ by simp

/-- Composition of `lift` with `map`. -/
theorem lift_comp_map {D : Type*} [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D]
    (g : ∀ i : ι, B i →ₜ+ D) (f : ∀ i : ι, A i →ₜ+ B i) :
    (lift g).comp (map f) = lift (fun i ↦ (g i).comp (f i)) := hom_ext fun _ _ ↦ by simp

/-- `map f` is injective if and only if each component `f i` is injective. -/
theorem map_injective_iff (f : ∀ i : ι, A i →ₜ+ B i) :
    Function.Injective (map f) ↔ ∀ i : ι, Function.Injective (f i) := by
  refine ⟨fun hinj i a b hab ↦ of_injective i (hinj ?_), fun h x y hxy ↦ ext fun i ↦ h i ?_⟩
  · rw [map_of, map_of, hab]
  · exact congrArg (fun z : TopologicalDirectSum ι B ↦ z i) hxy

/-- `map f` is surjective if and only if each component `f i` is surjective. -/
theorem map_surjective_iff (f : ∀ i : ι, A i →ₜ+ B i) :
    Function.Surjective (map f) ↔ ∀ i : ι, Function.Surjective (f i) := by
  refine ⟨fun hsurj i b ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (of i b)
    have hxi : f i (x i) = b := by
      simpa only [map_apply, of_apply_same] using
        congrArg (fun z : TopologicalDirectSum ι B ↦ z i) hx
    exact ⟨x i, hxi⟩
  · obtain ⟨u, hu⟩ :=
      (DirectSum.map_surjective (fun i ↦ (f i).toAddMonoidHom)).mpr h (toDirectSum y)
    exact ⟨ofDirectSum u, ext fun i ↦ congrArg (fun z : ⨁ j, B j ↦ z i) hu⟩

/-- The induced sequence `map f`, `map g` on `TopologicalDirectSum` is exact if and only if
`(f i, g i)` is exact at every index `i`. -/
theorem map_exact_iff (f : ∀ i : ι, A i →ₜ+ B i) (g : ∀ i : ι, B i →ₜ+ C i) :
    Function.Exact (map f) (map g) ↔ ∀ i : ι, Function.Exact (f i) (g i) := by
  classical
  refine ⟨fun hex i b ↦ ?_, fun h y ↦ ?_⟩
  · refine ⟨fun hgb ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := (hex (of i b)).mp (by rw [map_of, hgb, map_zero])
      have hxi : f i (x i) = b := by
        simpa only [map_apply, of_apply_same] using
          congrArg (fun z : TopologicalDirectSum ι B ↦ z i) hx
      exact ⟨x i, hxi⟩
    · have h0 := (hex (of i b)).mpr ⟨of i a, by rw [map_of, ha]⟩
      simpa only [map_of, of_apply_same, zero_apply] using
        congrArg (fun z : TopologicalDirectSum ι C ↦ z i) h0
  · refine ⟨fun hgy ↦ ?_, fun ⟨x, hx⟩ ↦ ext fun i ↦ ?_⟩
    · choose a ha using fun i : ι ↦
        (h i (y i)).mp (congrArg (fun z : TopologicalDirectSum ι C ↦ z i) hgy)
      let S := (toDirectSum y).support
      refine ⟨∑ i ∈ S, of i (a i), ext fun j ↦ ?_⟩
      rw [map_apply]
      by_cases hj : j ∈ S
      · rw [sum_of_apply_mem hj, ha j]
      · rw [sum_of_apply_notMem hj, map_zero]
        exact (DFinsupp.notMem_support_iff.mp hj).symm
    · rw [← hx, map_apply, map_apply, zero_apply]
      exact (h i (f i (x i))).mpr ⟨x i, rfl⟩

/-- Functorial topological additive group isomorphism on `TopologicalDirectSum` induced by a family
`e : ∀ i, A i ≃ₜ+ B i` of topological additive group isomorphisms. -/
@[expose]
def mapEquiv (e : ∀ i : ι, A i ≃ₜ+ B i) :
    TopologicalDirectSum ι A ≃ₜ+ TopologicalDirectSum ι B where
  toFun := map fun i ↦ (e i : A i →ₜ+ B i)
  invFun := map fun i ↦ ((e i).symm : B i →ₜ+ A i)
  left_inv x := ext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv y := ext fun i ↦ (e i).apply_symm_apply (y i)
  map_add' _ _ := map_add _ _ _
  continuous_toFun := (map fun i ↦ (e i : A i →ₜ+ B i)).continuous
  continuous_invFun := (map fun i ↦ ((e i).symm : B i →ₜ+ A i)).continuous

@[simp, grind =] theorem mapEquiv_apply (e : ∀ i : ι, A i ≃ₜ+ B i) (x : TopologicalDirectSum ι A)
    (i : ι) : mapEquiv e x i = e i (x i) := rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : ∀ i : ι, A i ≃ₜ+ B i)
    (y : TopologicalDirectSum ι B) (i : ι) : (mapEquiv e).symm y i = (e i).symm (y i) := rfl

@[simp] theorem mapEquiv_of (e : ∀ i : ι, A i ≃ₜ+ B i) (i : ι) (a : A i) :
    mapEquiv e (of i a) = of i (e i a) := map_of (fun j ↦ (e j : A j →ₜ+ B j)) i a

@[simp]
theorem mapEquiv_refl :
    mapEquiv (fun i : ι ↦ ContinuousAddEquiv.refl (A i)) =
      ContinuousAddEquiv.refl (TopologicalDirectSum ι A) :=
  ContinuousAddEquiv.ext fun _ ↦ ext fun _ ↦ rfl

@[simp]
theorem mapEquiv_trans (e₁ : ∀ i : ι, A i ≃ₜ+ B i) (e₂ : ∀ i : ι, B i ≃ₜ+ C i) :
    mapEquiv (fun i ↦ (e₁ i).trans (e₂ i)) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  ContinuousAddEquiv.ext fun _ ↦ ext fun _ ↦ rfl

theorem mapEquiv_toContinuousAddMonoidHom (e : ∀ i : ι, A i ≃ₜ+ B i) :
    (mapEquiv e : TopologicalDirectSum ι A →ₜ+ TopologicalDirectSum ι B) =
      map fun i ↦ (e i : A i →ₜ+ B i) := rfl

/-- Reindexing topological additive group isomorphism along a bijection `e : ι ≃ κ`. -/
@[expose]
def congrLeft {κ : Type*} (e : ι ≃ κ) :
    TopologicalDirectSum ι A ≃ₜ+ TopologicalDirectSum κ (fun k ↦ A (e.symm k)) where
  toAddEquiv := toDirectSum.trans ((DirectSum.equivCongrLeft e).trans ofDirectSum)
  continuous_toFun := by
    let φ : TopologicalDirectSum ι A →+ TopologicalDirectSum κ (fun k ↦ A (e.symm k)) :=
      (toDirectSum.trans ((DirectSum.equivCongrLeft e).trans ofDirectSum)).toAddMonoidHom
    refine (continuous_iff_continuous_comp_of φ).mpr fun i ↦ ?_
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    have hcomp : (⇑φ ∘ ⇑(of (A := A) (e.symm k))) =
        ⇑(of (A := fun j ↦ A (e.symm j)) k) := funext fun a ↦ by
      ext j
      change of (A := A) (e.symm k) a (e.symm j) = of (A := fun l ↦ A (e.symm l)) k a j
      by_cases hjk : j = k
      · subst hjk; simp only [of_apply_same]
      · simp only [of_apply_ne (fun h ↦ hjk (e.symm.injective h)), of_apply_ne hjk]
    exact hcomp ▸ (of (A := fun j ↦ A (e.symm j)) k).continuous
  continuous_invFun := by
    let ψ : TopologicalDirectSum κ (fun k ↦ A (e.symm k)) →+ TopologicalDirectSum ι A :=
      (toDirectSum.trans ((DirectSum.equivCongrLeft e).trans ofDirectSum)).symm.toAddMonoidHom
    refine (continuous_iff_continuous_comp_of ψ).mpr fun k ↦ ?_
    have hcomp : (⇑ψ ∘ ⇑(of (A := fun j ↦ A (e.symm j)) k)) =
        ⇑(of (A := A) (e.symm k)) := funext fun a ↦ by
      ext i
      obtain ⟨j, rfl⟩ := e.symm.surjective i
      have hval : ψ (of (A := fun l ↦ A (e.symm l)) k a) (e.symm j) =
          of (A := fun l ↦ A (e.symm l)) k a j := by
        have h := DirectSum.equivCongrLeft_apply e
          (toDirectSum (ψ (of (A := fun l ↦ A (e.symm l)) k a))) j
        have hcancel : DirectSum.equivCongrLeft e
            (toDirectSum (ψ (of (A := fun l ↦ A (e.symm l)) k a))) =
            toDirectSum (of (A := fun l ↦ A (e.symm l)) k a) :=
          AddEquiv.apply_symm_apply (DirectSum.equivCongrLeft e)
            (toDirectSum (of (A := fun l ↦ A (e.symm l)) k a))
        rw [hcancel] at h
        exact h.symm
      change ψ (of (A := fun l ↦ A (e.symm l)) k a) (e.symm j) =
        of (A := A) (e.symm k) a (e.symm j)
      rw [hval]
      by_cases hjk : j = k
      · subst hjk; simp only [of_apply_same]
      · simp only [of_apply_ne hjk, of_apply_ne (fun h ↦ hjk (e.symm.injective h))]
    exact hcomp ▸ (of (A := A) (e.symm k)).continuous

@[simp, grind =] theorem congrLeft_apply {κ : Type*} (e : ι ≃ κ) (x : TopologicalDirectSum ι A)
    (k : κ) : congrLeft e x k = x (e.symm k) := DirectSum.equivCongrLeft_apply e (toDirectSum x) k

@[simp, grind =]
theorem congrLeft_symm_apply {κ : Type*} (e : ι ≃ κ)
    (y : TopologicalDirectSum κ (fun k ↦ A (e.symm k))) (k : κ) :
    (congrLeft e).symm y (e.symm k) = y k := by
  have h := congrLeft_apply e ((congrLeft e).symm y) k
  rw [ContinuousAddEquiv.apply_symm_apply] at h; exact h.symm

private lemma isOpenMap_coinduced_addMonoidHom {G H : Type*} [AddGroup G] [AddGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (φ : G →+ H) :
    @IsOpenMap G H _ (TopologicalSpace.coinduced φ inferInstance) φ := by
  intro U hU
  change IsOpen (φ ⁻¹' (φ '' U))
  have hpre : φ ⁻¹' (φ '' U) = ⋃ k : φ.ker, (fun x : G ↦ x + (k : G)) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨⟨-x + u, by simp [AddMonoidHom.mem_ker, hux]⟩, ?_⟩,
      fun ⟨k, hk⟩ ↦ ⟨x + (k : G), hk, by rw [map_add, k.2, add_zero]⟩⟩
    simpa only [add_neg_cancel_left] using hu
  rw [hpre]
  exact isOpen_iUnion fun k ↦ hU.preimage (continuous_id.add continuous_const)

private lemma isTopologicalAddGroup_coinduced_of_surjective {G H : Type*} [AddGroup G]
    [AddGroup H] [TopologicalSpace G] [IsTopologicalAddGroup G] (φ : G →+ H)
    (hφ : Function.Surjective φ) :
    @IsTopologicalAddGroup H (TopologicalSpace.coinduced φ inferInstance) _ := by
  let _ : TopologicalSpace H := TopologicalSpace.coinduced φ inferInstance
  have hcont : Continuous φ := continuous_coinduced_rng
  have hopen : IsOpenMap φ := isOpenMap_coinduced_addMonoidHom φ
  have hquot : IsQuotientMap φ := ⟨⟨rfl⟩, hφ⟩
  have hquot₂ : IsQuotientMap (Prod.map φ φ) :=
    (hopen.prodMap hopen).isQuotientMap (hcont.prodMap hcont) (hφ.prodMap hφ)
  refine
    { continuous_add := hquot₂.continuous_iff.mpr ?_
      continuous_neg := hquot.continuous_iff.mpr ?_ }
  · have hadd : (fun p : H × H ↦ p.1 + p.2) ∘ Prod.map φ φ = φ ∘ fun p : G × G ↦ p.1 + p.2 :=
      funext fun p ↦ (map_add φ p.1 p.2).symm
    exact hadd ▸ hcont.comp continuous_add
  · have hneg : (Neg.neg : H → H) ∘ φ = φ ∘ (Neg.neg : G → G) :=
      funext fun g ↦ (map_neg φ g).symm
    exact hneg ▸ hcont.comp continuous_neg

/-- **Quotient-map permanence**: if every `f i : A i →ₜ+ B i` is a topological quotient map, then
`map f : TopologicalDirectSum ι A →ₜ+ TopologicalDirectSum ι B` is a topological quotient map. -/
theorem isQuotientMap_map (f : ∀ i : ι, A i →ₜ+ B i) (hf : ∀ i : ι, IsQuotientMap (f i)) :
    IsQuotientMap (map f) := by
  have hsurj : Function.Surjective (map f) :=
    (map_surjective_iff f).mpr fun i ↦ (hf i).surjective
  have htq_grp : @IsTopologicalAddGroup (TopologicalDirectSum ι B)
      (TopologicalSpace.coinduced (map f) inferInstance) _ :=
    isTopologicalAddGroup_coinduced_of_surjective (map f).toAddMonoidHom hsurj
  have htq_of : ∀ i : ι, @Continuous (B i) (TopologicalDirectSum ι B) _
      (TopologicalSpace.coinduced (map f) inferInstance) (single i) := fun i ↦ by
    rw [continuous_iff_coinduced_le, (hf i).eq_coinduced, coinduced_compose]
    have hcomp : (single (ι := ι) (A := B) i ∘ f i) = (map f ∘ of i) :=
      funext fun a ↦ (map_of f i a).symm
    rw [hcomp, ← coinduced_compose]
    exact coinduced_mono (continuous_iff_coinduced_le.mp (of i).continuous)
  have hle : instTopologicalSpace ≤ TopologicalSpace.coinduced (map f) inferInstance :=
    topologicalSpace_le _ htq_grp htq_of
  have hge : TopologicalSpace.coinduced (map f) inferInstance ≤ instTopologicalSpace :=
    continuous_iff_coinduced_le.mp (map f).continuous
  exact ⟨⟨le_antisymm hle hge⟩, hsurj⟩

/-- **Open-map permanence**: if every `f i : A i →ₜ+ B i` is a topological quotient map, then
`map f : TopologicalDirectSum ι A →ₜ+ TopologicalDirectSum ι B` is an open map. -/
theorem isOpenMap_map (f : ∀ i : ι, A i →ₜ+ B i) (hf : ∀ i : ι, IsQuotientMap (f i)) :
    IsOpenMap (map f) := by
  let F : TopologicalDirectSum ι A →+ TopologicalDirectSum ι B := (map f).toAddMonoidHom
  have hq : instTopologicalSpace = TopologicalSpace.coinduced F inferInstance :=
    (isQuotientMap_map f hf).eq_coinduced
  have hopen := isOpenMap_coinduced_addMonoidHom F
  change @IsOpenMap _ _ instTopologicalSpace instTopologicalSpace F
  rw [hq]; exact hopen

end Functoriality

/-! ### Projections, Product Comparison, Separation, Discreteness, and Finite Coproducts -/

section ProductAndSeparation

variable {ι : Type u} {A : ι → Type v} [∀ i, AddCommGroup (A i)] [∀ i, TopologicalSpace (A i)]

/-- Continuous `i`-th coordinate projection `TopologicalDirectSum ι A →ₜ+ A i`, requiring
`IsTopologicalAddGroup (A i)` only on the `i`-th summand. -/
@[expose]
def proj (i : ι) [IsTopologicalAddGroup (A i)] : TopologicalDirectSum ι A →ₜ+ A i where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := by
    let φ : TopologicalDirectSum ι A →+ A i :=
      { toFun := fun x ↦ x i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine (continuous_iff_continuous_comp_of φ).mpr fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      exact (show (⇑φ ∘ ⇑(of j)) = id from funext (of_apply_same j)) ▸ continuous_id
    · exact (show (⇑φ ∘ ⇑(of j)) = fun _ ↦ (0 : A i) from
        funext (of_apply_ne (Ne.symm hji))) ▸ continuous_const

theorem proj_def (i : ι) [IsTopologicalAddGroup (A i)] :
    (proj (ι := ι) (A := A) i : TopologicalDirectSum ι A → A i) = fun x ↦ x i := rfl

@[simp, grind =] theorem proj_apply (i : ι) [IsTopologicalAddGroup (A i)]
    (x : TopologicalDirectSum ι A) : proj i x = x i := rfl

theorem proj_of_same (i : ι) [IsTopologicalAddGroup (A i)] (a : A i) : proj i (of i a) = a :=
  of_apply_same i a

theorem proj_of_ne {i j : ι} [IsTopologicalAddGroup (A j)] (h : j ≠ i) (a : A i) :
    proj j (of i a) = 0 := of_apply_ne h a

/-- Each coordinate projection `proj i` is surjective. -/
theorem proj_surjective (i : ι) [IsTopologicalAddGroup (A i)] :
    Function.Surjective (proj (ι := ι) (A := A) i) := fun a ↦ ⟨of i a, proj_of_same i a⟩

/-- Whenever `A i` is a topological additive group, the canonical inclusion
`of i : A i →ₜ+ TopologicalDirectSum ι A` is a topological embedding. -/
theorem isEmbedding_of (i : ι) [IsTopologicalAddGroup (A i)] :
    IsEmbedding (of (ι := ι) (A := A) i) :=
  Function.LeftInverse.isEmbedding (proj_of_same i) (proj i).continuous (of i).continuous

/-- Whenever every `A j` is a $T_1$ topological additive group, each canonical inclusion
`of i : A i →ₜ+ TopologicalDirectSum ι A` is a closed topological embedding. -/
theorem isClosedEmbedding_of [∀ j, IsTopologicalAddGroup (A j)] [∀ j, T1Space (A j)] (i : ι) :
    IsClosedEmbedding (of (ι := ι) (A := A) i) := by
  refine ⟨isEmbedding_of i, ?_⟩
  have hrange : Set.range (of (ι := ι) (A := A) i) =
      ⋂ (j : ι) (_ : j ≠ i), (proj j) ⁻¹' {(0 : A j)} := by
    ext x
    simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, proj_apply]
    refine ⟨fun ⟨a, ha⟩ j hj ↦ by rw [← ha, of_apply_ne hj], fun hx ↦ ⟨x i, ext fun j ↦ ?_⟩⟩
    by_cases hji : j = i
    · subst hji; exact of_apply_same j (x j)
    · rw [of_apply_ne hji, hx j hji]
  rw [hrange]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (proj j).continuous

/-- Canonical continuous additive inclusion `TopologicalDirectSum ι A →ₜ+ (∀ i, A i)` into the
Tychonoff product of the summands. -/
@[expose]
def toPi [∀ i, IsTopologicalAddGroup (A i)] : TopologicalDirectSum ι A →ₜ+ (∀ i : ι, A i) where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun i ↦ (proj i).continuous

theorem toPi_def [∀ i, IsTopologicalAddGroup (A i)] :
    (toPi (ι := ι) (A := A) : TopologicalDirectSum ι A → ∀ i, A i) = fun x i ↦ x i := rfl

@[simp, grind =] theorem toPi_apply [∀ i, IsTopologicalAddGroup (A i)]
    (x : TopologicalDirectSum ι A) (i : ι) : toPi x i = x i := rfl

/-- The canonical comparison map `toPi : TopologicalDirectSum ι A →ₜ+ (∀ i, A i)` is injective. -/
theorem toPi_injective [∀ i, IsTopologicalAddGroup (A i)] :
    Function.Injective (toPi (ι := ι) (A := A)) := fun _ _ h ↦ ext fun i ↦ congrFun h i

/-- `toPi : TopologicalDirectSum ι A →ₜ+ (∀ i, A i)` is surjective if and only if only finitely
many summands `A i` are nontrivial. -/
theorem toPi_surjective_iff [∀ i, IsTopologicalAddGroup (A i)] :
    Function.Surjective (toPi (ι := ι) (A := A)) ↔ Finite { i : ι // Nontrivial (A i) } := by
  classical
  refine ⟨fun hsurj ↦ ?_, fun hfin f ↦ ?_⟩
  · have hex : ∀ i : { i : ι // Nontrivial (A i) }, ∃ a : A i.1, a ≠ 0 := fun i ↦
      let _ := i.2; exists_ne 0
    choose a ha using hex
    obtain ⟨x, hx⟩ := hsurj fun i ↦ if h : Nontrivial (A i) then a ⟨i, h⟩ else 0
    let S := (toDirectSum x).support
    have hsub : ∀ i : { i : ι // Nontrivial (A i) }, i.1 ∈ S := fun i ↦ by
      refine DFinsupp.mem_support_iff.mpr ?_
      change x i.1 ≠ 0
      have hxi : x i.1 = if h : Nontrivial (A i.1) then a ⟨i.1, h⟩ else 0 := congrFun hx i.1
      rw [hxi]; simpa only [i.2, ↓reduceDIte] using ha i
    exact Finite.of_injective (fun i : { i : ι // Nontrivial (A i) } ↦ (⟨i.1, hsub i⟩ : S))
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : S ↦ (u : ι)) h)
  · let _ : Fintype { i : ι // Nontrivial (A i) } := Fintype.ofFinite _
    let S : Finset ι := (Finset.univ : Finset { i : ι // Nontrivial (A i) }).image Subtype.val
    refine ⟨∑ i ∈ S, of i (f i), funext fun j ↦ ?_⟩
    rw [toPi_apply]
    by_cases hj : j ∈ S
    · exact sum_of_apply_mem hj
    · rw [sum_of_apply_notMem hj]
      by_contra hfne
      exact hj (Finset.mem_image.mpr ⟨⟨j, ⟨⟨f j, 0, Ne.symm hfne⟩⟩⟩, Finset.mem_univ _, rfl⟩)

/-- `TopologicalDirectSum ι A` is Hausdorff whenever every summand `A i` is a Hausdorff
topological additive group. -/
instance instT2Space [∀ i, IsTopologicalAddGroup (A i)] [∀ i, T2Space (A i)] :
    T2Space (TopologicalDirectSum ι A) :=
  T2Space.of_injective_continuous toPi_injective toPi.continuous

/-- `TopologicalDirectSum ι A` of topological additive groups is Hausdorff if and only if every
summand `A i` is Hausdorff. -/
theorem t2Space_iff [∀ i, IsTopologicalAddGroup (A i)] :
    T2Space (TopologicalDirectSum ι A) ↔ ∀ i : ι, T2Space (A i) :=
  ⟨fun _ i ↦ T2Space.of_injective_continuous (of_injective i) (of i).continuous,
    fun _ ↦ instT2Space⟩

/-- **Discreteness characterization**: `TopologicalDirectSum ι A` is discrete if and only if every
summand `A i` is discrete. -/
theorem discreteTopology_iff :
    DiscreteTopology (TopologicalDirectSum ι A) ↔ ∀ i : ι, DiscreteTopology (A i) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · refine discreteTopology_iff_forall_isOpen.mpr fun s ↦ ?_
    rw [← Set.preimage_image_eq s (of_injective i)]
    exact (isOpen_discrete _).preimage (of i).continuous
  · refine ⟨le_antisymm (topologicalSpace_le ⊥ ?_ fun i ↦ ?_) bot_le⟩
    · let _ : TopologicalSpace (TopologicalDirectSum ι A) := ⊥
      have _ : DiscreteTopology (TopologicalDirectSum ι A) := ⟨rfl⟩
      exact inferInstance
    · let _ : TopologicalSpace (TopologicalDirectSum ι A) := ⊥
      exact continuous_of_discreteTopology

/-- `TopologicalDirectSum ι A` is discrete whenever every summand `A i` is discrete. -/
instance instDiscreteTopology [∀ i, DiscreteTopology (A i)] :
    DiscreteTopology (TopologicalDirectSum ι A) := discreteTopology_iff.mpr inferInstance

/-- **Finite coproducts coincide with products**: for a finite index type `[Fintype ι]`, the
coproduct `TopologicalDirectSum ι A` is canonically topologically isomorphic to the product
`∀ i, A i`. -/
@[expose]
noncomputable def continuousAddEquivPi [Fintype ι] [∀ i, IsTopologicalAddGroup (A i)] :
    TopologicalDirectSum ι A ≃ₜ+ (∀ i : ι, A i) where
  toFun := toPi
  invFun f := ∑ i : ι, of i (f i)
  left_inv x := ext fun j ↦ by
    rw [sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ of_apply_ne hij.symm _)
      (fun h ↦ (h (Finset.mem_univ j)).elim), of_apply_same, toPi_apply]
  right_inv f := funext fun j ↦ by
    rw [toPi_apply, sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ of_apply_ne hij.symm _)
      (fun h ↦ (h (Finset.mem_univ j)).elim), of_apply_same]
  map_add' _ _ := map_add toPi _ _
  continuous_toFun := toPi.continuous
  continuous_invFun := by
    classical
    have hsum : ∀ s : Finset ι, Continuous (fun f : ∀ i : ι, A i ↦ ∑ i ∈ s, of i (f i)) := fun s ↦
      Finset.induction_on s (by simpa only [Finset.sum_empty] using continuous_const)
        fun a s ha ih ↦ by
          simp_rw [Finset.sum_insert ha]
          exact ((of a).continuous.comp (continuous_apply a)).add ih
    exact hsum Finset.univ

@[simp, grind =] theorem continuousAddEquivPi_apply [Fintype ι] [∀ i, IsTopologicalAddGroup (A i)]
    (x : TopologicalDirectSum ι A) (i : ι) : continuousAddEquivPi x i = x i := rfl

@[simp, grind =]
theorem continuousAddEquivPi_symm_apply [Fintype ι] [∀ i, IsTopologicalAddGroup (A i)]
    (f : ∀ i : ι, A i) (i : ι) : continuousAddEquivPi.symm f i = f i := by
  change (∑ j : ι, of j (f j)) i = f i
  exact sum_of_apply_mem (Finset.mem_univ i)

/-- Topological additive group isomorphism `TopologicalDirectSum ι A ≃ₜ+ (∀ i, A i)` for any
`[Finite ι]`. -/
@[expose]
noncomputable def finiteContinuousAddEquivPi [Finite ι] [∀ i, IsTopologicalAddGroup (A i)] :
    TopologicalDirectSum ι A ≃ₜ+ (∀ i : ι, A i) :=
  let _ := Fintype.ofFinite ι; continuousAddEquivPi

@[simp, grind =]
theorem finiteContinuousAddEquivPi_apply [Finite ι] [∀ i, IsTopologicalAddGroup (A i)]
    (x : TopologicalDirectSum ι A) (i : ι) : finiteContinuousAddEquivPi x i = x i := rfl

@[simp, grind =]
theorem finiteContinuousAddEquivPi_symm_apply [Finite ι] [∀ i, IsTopologicalAddGroup (A i)]
    (f : ∀ i : ι, A i) (i : ι) : finiteContinuousAddEquivPi.symm f i = f i :=
  let _ := Fintype.ofFinite ι; continuousAddEquivPi_symm_apply f i

/-- Canonical topological additive group isomorphism `TopologicalDirectSum ι (fun _ ↦ G) ≃ₜ+ G`
over a singleton (`Unique`) index type `ι`. -/
@[expose]
noncomputable def uniqueContinuousAddEquiv (ι : Type u) [Unique ι] (G : Type v)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    TopologicalDirectSum ι (fun _ ↦ G) ≃ₜ+ G where
  toFun := proj (A := fun _ : ι ↦ G) default
  invFun := of (A := fun _ : ι ↦ G) default
  left_inv x := ext fun i ↦ by rw [Unique.eq_default i, of_apply_same, proj_apply]
  right_inv g := proj_of_same (A := fun _ : ι ↦ G) default g
  map_add' _ _ := map_add (proj (A := fun _ : ι ↦ G) default) _ _
  continuous_toFun := (proj (A := fun _ : ι ↦ G) default).continuous
  continuous_invFun := (of (A := fun _ : ι ↦ G) default).continuous

@[simp, grind =]
theorem uniqueContinuousAddEquiv_apply {ι : Type u} [Unique ι] {G : Type v}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (x : TopologicalDirectSum ι (fun _ ↦ G)) : uniqueContinuousAddEquiv ι G x = x default := rfl

@[simp, grind =]
theorem uniqueContinuousAddEquiv_symm_apply {ι : Type u} [Unique ι] {G : Type v}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] (g : G) (i : ι) :
    (uniqueContinuousAddEquiv ι G).symm g i = g := by
  rw [Unique.eq_default i]; exact of_apply_same (A := fun _ : ι ↦ G) default g

end ProductAndSeparation

/-! ### Examples and Counterexamples -/

section Examples

/-- The countable coproduct $\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ carries the discrete
topology. -/
theorem discreteTopology_nat_zmod_two :
    DiscreteTopology (TopologicalDirectSum ℕ (fun _ ↦ ZMod 2)) := instDiscreteTopology

/-- The countable coproduct $\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is nontrivial. -/
theorem nontrivial_nat_zmod_two :
    Nontrivial (TopologicalDirectSum ℕ (fun _ ↦ ZMod 2)) := instNontrivial

/-- The countable coproduct $\bigoplus_{\mathbb{N}} \mathbb{R}$ is Hausdorff. -/
theorem t2Space_nat_real : T2Space (TopologicalDirectSum ℕ (fun _ ↦ ℝ)) := instT2Space

/-- The countable coproduct $\bigoplus_{\mathbb{N}} \mathbb{R}$ is not discrete, since its summand
$\mathbb{R}$ is not discrete. -/
theorem not_discreteTopology_nat_real :
    ¬ DiscreteTopology (TopologicalDirectSum ℕ (fun _ ↦ ℝ)) := by
  intro hdisc
  have hreal : DiscreteTopology ℝ := (discreteTopology_iff.mp hdisc) 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({(0 : ℝ)} : Set ℝ)) 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have heq : ε / 2 = 0 := mem_singleton_iff.mp (hball hmem)
  linarith

/-- The canonical comparison map
$\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z} \to \prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
is not surjective. -/
theorem not_surjective_toPi_nat_zmod_two :
    ¬ Function.Surjective (toPi (ι := ℕ) (A := fun _ ↦ ZMod 2)) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (fun _ ↦ (1 : ZMod 2))
  let S := (toDirectSum x).support
  have hn_not : S.sup id + 1 ∉ S := fun hn ↦
    Nat.not_succ_le_self (S.sup id) (Finset.le_sup (f := id) hn)
  have hx0 : x (S.sup id + 1) = 0 := DFinsupp.notMem_support_iff.mp hn_not
  exact one_ne_zero ((congrFun hx (S.sup id + 1)).symm.trans hx0)

/-- On $\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, the coproduct group topology is strictly
finer than the subspace topology inherited from $\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, so
`toPi` is not topology-inducing. -/
theorem not_isInducing_toPi_nat_zmod_two :
    ¬ IsInducing (toPi (ι := ℕ) (A := fun _ ↦ ZMod 2)) := by
  intro hind
  obtain ⟨U, hUopen, hUpre⟩ := hind.isOpen_iff.mp
    (isOpen_discrete ({(0 : TopologicalDirectSum ℕ (fun _ ↦ ZMod 2))} : Set _))
  have h0U : (0 : ℕ → ZMod 2) ∈ U := by
    have : (0 : TopologicalDirectSum ℕ (fun _ ↦ ZMod 2)) ∈ toPi ⁻¹' U := hUpre.symm ▸ rfl
    exact this
  obtain ⟨F, u, hu, hFsub⟩ := isOpen_pi_iff.mp hUopen 0 h0U
  let n := F.sup id + 1
  have hn_not : n ∉ F := fun hn ↦ Nat.not_succ_le_self (F.sup id) (Finset.le_sup (f := id) hn)
  have hmemU : toPi (of (ι := ℕ) (A := fun _ ↦ ZMod 2) n 1) ∈ U := hFsub fun i hi ↦ by
    have hne : i ≠ n := fun h ↦ hn_not (h ▸ hi)
    rw [toPi_apply, of_apply_ne hne]; exact (hu i hi).2
  have hmem0 : of (ι := ℕ) (A := fun _ ↦ ZMod 2) n 1 = 0 := mem_singleton_iff.mp (hUpre ▸ hmemU)
  have h10 : (1 : ZMod 2) = 0 := by
    simpa only [of_apply_same, zero_apply] using
      congrArg (fun z : TopologicalDirectSum ℕ (fun _ ↦ ZMod 2) ↦ z n) hmem0
  exact one_ne_zero h10

end Examples

end TopologicalDirectSum
