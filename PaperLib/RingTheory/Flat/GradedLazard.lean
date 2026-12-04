/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Flat.Lazard
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# The Graded, Day-Convolution, and Bigraded Govorov–Lazard Theorems

Building on `PaperLib.RingTheory.Flat.Lazard`, this module develops graded finite free
presentations (`PaperLib.Module.GradedFiniteFreePresentation`), finitely generated free `κ`-graded
modules (`PaperLib.Module.IsFiniteFreeGraded`), Day-convolution tensor flatness
(`PaperLib.Module.IsDayConvolutionFlat`), and the `κ`-graded and `(ℕ × ℤ)`-bigraded Govorov–Lazard
theorems over a commutative ring `R`, together with nontrivial `(ℕ × ℤ)`-bigraded separation
witnesses over `ℤ`.

## Main definitions

* `PaperLib.Module.GradedFiniteFreePresentation`,
  `PaperLib.Module.GradedFiniteFreePresentation.Hom`,
  `PaperLib.Module.GradedFiniteFreePresentation.atDegreeFunctor`,
  `PaperLib.Module.GradedFiniteFreePresentation.diagram`,
  `PaperLib.Module.GradedFiniteFreePresentation.targetCocone`,
  `PaperLib.Module.GradedFiniteFreePresentation.isColimitTargetCocone`,
  `PaperLib.Module.GradedFiniteFreePresentation.colimitIso`.
* `PaperLib.Module.IsFiniteFreeGraded`, `PaperLib.Module.gradedDayTensor`,
  `PaperLib.Module.gradedDayTensorMap`, `PaperLib.Module.IsDayConvolutionFlat`.

## Main results

* `PaperLib.Module.GradedFiniteFreePresentation.instFinalAtDegreeFunctor`,
  `PaperLib.Module.GradedFiniteFreePresentation.bijective_pullbackLift`,
  `PaperLib.Module.GradedFiniteFreePresentation.directLimitLinearEquiv`: finality of degreewise
  projection and induced direct-limit linear equivalences.
* `PaperLib.Module.isFiniteFreeGraded_iff_finite_directSum_and_free`,
  `PaperLib.Module.isDayConvolutionFlat_iff_forall_flat`: criteria for graded finite freeness and
  Day-convolution flatness.
* `PaperLib.Module.GradedFiniteFreePresentation.exists_coeq_of_forall_flat`,
  `PaperLib.Module.GradedFiniteFreePresentation.instIsFiltered`,
  `PaperLib.Module.Flat.forall_flat_of_graded_isColimit`,
  `PaperLib.Module.Flat.iff_graded_exists_filtered_colimit_isFiniteFreeGraded`,
  `PaperLib.Module.Flat.tfae_weightedGraded_lazard`,
  `PaperLib.Module.Flat.iff_weightedGraded_lazard`: the `κ`-graded and `(ℕ × ℤ)`-bigraded
  Govorov–Lazard theorems.
* `PaperLib.Module.exists_nontrivial_isFiniteFreeGraded`,
  `PaperLib.Module.not_isFiniteFreeGraded_const_int`,
  `PaperLib.Module.isDayConvolutionFlat_dyadicWeighted`,
  `PaperLib.Module.not_isDayConvolutionFlat_torsionWeighted`: nontrivial `(ℕ × ℤ)`-bigraded
  separation witnesses over `ℤ`.

## References

* V. E. Govorov, *On flat modules*, Sibirsk. Mat. Ž. 6 (1965), 300–304.
* Daniel Lazard, *Autour de la platitude*, Bull. Soc. Math. France 97 (1969), 81–128,
  `doi:10.24033/bsmf.1675`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189, Springer,
  New York, 1999, `doi:10.1007/978-1-4612-0525-8`, ISBN 978-0-387-98428-5.

## Tags

Govorov–Lazard theorem, flat module, graded module, Day convolution, filtered colimit
-/

public section

namespace PaperLib

section GradedPresentations

open CategoryTheory Limits TensorProduct DirectSum

universe u v w z

/-- A finite free presentation of a `κ`-graded `R`-module `M : κ → Type w` with finitely supported
rank profile `ranks : κ →₀ ℕ` and degreewise maps `(Fin (ranks k) →₀ R) →ₗ[R] M k`. -/
structure Module.GradedFiniteFreePresentation (R : Type u) [Semiring R] (κ : Type v)
    (M : κ → Type w) [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)] : Type (max u v w) where
  /-- Finitely supported family of free ranks across grading degrees `k : κ`. -/
  ranks : κ →₀ ℕ
  /-- Presenting `R`-linear homomorphisms `(Fin (ranks k) →₀ R) →ₗ[R] M k` in each degree. -/
  hom : ∀ k : κ, (Fin (ranks k) →₀ R) →ₗ[R] M k

namespace Module.GradedFiniteFreePresentation

section Semiring

variable {R : Type u} [Semiring R] {κ : Type v} {M : κ → Type w}
  [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)]

/-- A morphism `P → Q` in `Module.GradedFiniteFreePresentation R κ M` is a degreewise `R`-linear
map between the finite free components commuting with the presenting maps into `M`. -/
@[ext]
structure Hom (P Q : GradedFiniteFreePresentation R κ M) : Type (max u v) where
  /-- Degreewise `R`-linear maps `(Fin (P.ranks k) →₀ R) →ₗ[R] (Fin (Q.ranks k) →₀ R)`. -/
  linearMap : ∀ k : κ, (Fin (P.ranks k) →₀ R) →ₗ[R] (Fin (Q.ranks k) →₀ R)
  /-- Commutativity `(Q.hom k).comp (linearMap k) = P.hom k` in every degree `k : κ`. -/
  comm : ∀ k : κ, (Q.hom k).comp (linearMap k) = P.hom k

/-- Category structure on `GradedFiniteFreePresentation R κ M`. -/
noncomputable instance instCategory : Category.{max u v} (GradedFiniteFreePresentation R κ M) where
  Hom := Hom
  id P := { linearMap := fun _ ↦ LinearMap.id, comm := fun k ↦ LinearMap.comp_id (P.hom k) }
  comp u v := { linearMap := fun k ↦ (v.linearMap k).comp (u.linearMap k)
                comm := fun k ↦ by rw [← LinearMap.comp_assoc, v.comm k, u.comm k] }

/-- Two morphisms of graded finite free presentations coincide if they coincide in every degree. -/
@[ext] lemma hom_ext {P Q : GradedFiniteFreePresentation R κ M} {u v : P ⟶ Q}
    (h : ∀ k : κ, u.linearMap k = v.linearMap k) : u = v := Hom.ext (funext h)

/-- The degree-`k` component of the identity morphism `𝟙 P` is `LinearMap.id`. -/
@[simp, grind =] lemma id_linearMap (P : GradedFiniteFreePresentation R κ M) (k : κ) :
    (𝟙 P : P ⟶ P).linearMap k = LinearMap.id := rfl

/-- The degree-`k` component of a composite morphism `u ≫ v` is
`(v.linearMap k).comp (u.linearMap k)`. -/
@[simp, grind =] lemma comp_linearMap {P Q W : GradedFiniteFreePresentation R κ M}
    (u : P ⟶ Q) (v : Q ⟶ W) (k : κ) : (u ≫ v).linearMap k = (v.linearMap k).comp (u.linearMap k) :=
  rfl

/-- Pointwise commutativity of a morphism `u : P ⟶ Q` with the presenting maps in degree `k`. -/
@[simp] lemma hom_comp_linearMap_apply {P Q : GradedFiniteFreePresentation R κ M} (u : P ⟶ Q)
    (k : κ) (x : Fin (P.ranks k) →₀ R) : Q.hom k (u.linearMap k x) = P.hom k x :=
  DFunLike.congr_fun (u.comm k) x

/-- Projection of `P` to `_root_.Module.FiniteFreePresentation R (M k)` at degree `k : κ`. -/
@[expose]
def atDegree (P : GradedFiniteFreePresentation R κ M) (k : κ) :
    _root_.Module.FiniteFreePresentation R (M k) := ⟨P.ranks k, P.hom k⟩

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.atDegree`. -/
lemma atDegree_def (P : GradedFiniteFreePresentation R κ M) (k : κ) :
    P.atDegree k = ⟨P.ranks k, P.hom k⟩ := rfl

/-- The rank of `P.atDegree k` is `P.ranks k`. -/
@[simp, grind =] lemma atDegree_rank (P : GradedFiniteFreePresentation R κ M) (k : κ) :
    (P.atDegree k).rank = P.ranks k := rfl

/-- The presenting map of `P.atDegree k` is `P.hom k`. -/
@[simp, grind =] lemma atDegree_hom (P : GradedFiniteFreePresentation R κ M) (k : κ) :
    (P.atDegree k).hom = P.hom k := rfl

/-- The degree-`k` projection functor from `GradedFiniteFreePresentation R κ M` to
`_root_.Module.FiniteFreePresentation R (M k)`. -/
@[expose]
def atDegreeFunctor (k : κ) :
    GradedFiniteFreePresentation R κ M ⥤ _root_.Module.FiniteFreePresentation R (M k) where
  obj P := P.atDegree k
  map u := ⟨u.linearMap k, u.comm k⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.atDegreeFunctor`. -/
lemma atDegreeFunctor_def (k : κ) :
    atDegreeFunctor (R := R) (M := M) k =
      { obj := fun P ↦ P.atDegree k
        map := fun u ↦ ⟨u.linearMap k, u.comm k⟩
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

/-- On objects, `atDegreeFunctor k` sends `P` to `P.atDegree k`. -/
@[simp, grind =] lemma atDegreeFunctor_obj (k : κ) (P : GradedFiniteFreePresentation R κ M) :
    (atDegreeFunctor (R := R) (M := M) k).obj P = P.atDegree k := rfl

/-- On morphisms, `atDegreeFunctor k` extracts the degree-`k` component `⟨u.linearMap k, u.comm k⟩`.
-/
@[simp, grind =] lemma atDegreeFunctor_map (k : κ) {P Q : GradedFiniteFreePresentation R κ M}
    (u : P ⟶ Q) :
    (atDegreeFunctor (R := R) (M := M) k).map u = ⟨u.linearMap k, u.comm k⟩ := rfl

/-- For every degree `k : κ`, the degree-`k` projection functor `atDegreeFunctor k` is final:
every comma category `StructuredArrow Q (atDegreeFunctor k)` has a weakly initial object obtained
by extending `Q` by zero in all degrees other than `k`. -/
instance instFinalAtDegreeFunctor (k : κ) :
    (atDegreeFunctor (R := R) (M := M) k).Final where
  out Q := by
    classical
    let r : κ →₀ ℕ := Finsupp.single k Q.rank
    have hrk : r k = Q.rank := Finsupp.single_eq_same
    let e : (Fin (r k) →₀ R) ≃ₗ[R] (Fin Q.rank →₀ R) :=
      Finsupp.domLCongr (finCongr hrk)
    let u₀ : GradedFiniteFreePresentation R κ M :=
      { ranks := r
        hom := fun k' ↦
          if h : k' = k then
            by subst h; exact Q.hom.comp e.toLinearMap
          else 0 }
    have hu₀_hom : u₀.hom k = Q.hom.comp e.toLinearMap := by
      simp [u₀, e]
    let η : Q ⟶ (atDegreeFunctor k).obj u₀ :=
      { linearMap := e.symm.toLinearMap
        comm := LinearMap.ext fun x ↦ by
          change u₀.hom k (e.symm x) = Q.hom x
          simp [hu₀_hom] }
    let initObj : StructuredArrow Q (atDegreeFunctor k) := StructuredArrow.mk η
    have hto : ∀ f : StructuredArrow Q (atDegreeFunctor k), Nonempty (initObj ⟶ f) := by
      intro f
      let liftMap : u₀ ⟶ f.right :=
        { linearMap := fun k' ↦
            if h : k' = k then
              by subst h; exact f.hom.linearMap.comp e.toLinearMap
            else 0
          comm := fun k' ↦ by
            by_cases hk : k' = k
            · subst hk
              exact LinearMap.ext fun x ↦ by
                simp only [↓reduceDIte, u₀, LinearMap.comp_apply]
                exact DFunLike.congr_fun f.hom.comm (e x)
            · simp [hk, u₀] }
      have hlk : liftMap.linearMap k = f.hom.linearMap.comp e.toLinearMap := by
        simp [liftMap, e]
      refine ⟨StructuredArrow.homMk liftMap ?_⟩
      apply _root_.Module.FiniteFreePresentation.hom_ext
      exact LinearMap.ext fun x ↦ by
        change liftMap.linearMap k (e.symm x) = f.hom.linearMap x
        rw [hlk]
        exact congrArg f.hom.linearMap (e.apply_symm_apply x)
    exact @zigzag_isConnected _ _ ⟨initObj⟩ fun f g ↦
      Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (Or.inr (hto f)))
        (Relation.ReflTransGen.single (Or.inl (hto g)))

variable (R κ M) in
/-- The zero graded finite free presentation with empty rank support. -/
@[expose]
noncomputable def zero : GradedFiniteFreePresentation R κ M := ⟨0, fun _ ↦ 0⟩

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.zero`. -/
lemma zero_def : zero R κ M = ⟨0, fun _ ↦ 0⟩ := rfl

/-- The rank profile of `zero R κ M` is `0`. -/
@[simp, grind =] lemma zero_ranks : (zero R κ M).ranks = 0 := rfl

/-- The presenting map of `zero R κ M` in degree `k` is `0`. -/
@[simp, grind =] lemma zero_hom (k : κ) : (zero R κ M).hom k = 0 := rfl

/-- `GradedFiniteFreePresentation R κ M` is inhabited by `zero R κ M`. -/
noncomputable instance instInhabited : Inhabited (GradedFiniteFreePresentation R κ M) :=
  ⟨zero R κ M⟩

variable (R M) in
/-- Single homogeneous generator presentation concentrated in degree `k₀ : κ` sending its unique
basis element to `m : M k₀`. -/
@[expose]
noncomputable def single [DecidableEq κ] (k₀ : κ) (m : M k₀) :
    GradedFiniteFreePresentation R κ M where
  ranks := Finsupp.single k₀ 1
  hom k := Finsupp.linearCombination R fun _ : Fin ((Finsupp.single k₀ 1 : κ →₀ ℕ) k) ↦
    if h : k = k₀ then h ▸ m else 0

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.single`. -/
lemma single_def [DecidableEq κ] (k₀ : κ) (m : M k₀) :
    single R M k₀ m = ⟨Finsupp.single k₀ 1, fun k ↦
      Finsupp.linearCombination R fun _ : Fin ((Finsupp.single k₀ 1 : κ →₀ ℕ) k) ↦
        if h : k = k₀ then h ▸ m else 0⟩ := rfl

-- Not `@[simp]`: rewriting `(single R M k₀ m).ranks` inside implicit `DFunLike.coe` types breaks
-- `simpNF` on `single_hom_singleGen` and `singleHom_linearMap_singleGen`.
/-- The rank profile of `single R M k₀ m` is `Finsupp.single k₀ 1`. -/
@[grind =]
lemma single_ranks [DecidableEq κ] (k₀ : κ) (m : M k₀) :
    (single R M k₀ m).ranks = Finsupp.single k₀ 1 := rfl

variable (R M) in
/-- Canonical homogeneous basis element of `single R M k₀ m` in degree `k₀`. -/
@[expose]
noncomputable def singleGen [DecidableEq κ] (k₀ : κ) (m : M k₀) :
    Fin ((single R M k₀ m).ranks k₀) →₀ R :=
  Finsupp.single ⟨0, by rw [single_ranks, Finsupp.single_eq_same]; exact Nat.zero_lt_one⟩ 1

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.singleGen`. -/
lemma singleGen_def [DecidableEq κ] (k₀ : κ) (m : M k₀) :
    singleGen R M k₀ m =
      Finsupp.single ⟨0, by rw [single_ranks, Finsupp.single_eq_same]; exact Nat.zero_lt_one⟩ 1 :=
  rfl

/-- Evaluating the degree-`k₀` presenting map of `single R M k₀ m` on `singleGen R M k₀ m` yields
`m`. -/
@[simp, grind =]
lemma single_hom_singleGen [DecidableEq κ] (k₀ : κ) (m : M k₀) :
    (single R M k₀ m).hom k₀ (singleGen R M k₀ m) = m := by
  change (Finsupp.linearCombination R
      fun _ : Fin ((Finsupp.single k₀ 1 : κ →₀ ℕ) k₀) ↦ if h : k₀ = k₀ then h ▸ m else 0)
    (Finsupp.single ⟨0, by rw [Finsupp.single_eq_same]; exact Nat.zero_lt_one⟩ 1) = m
  simp

/-- Canonical morphism from `single R M k₀ (P.hom k₀ x)` to `P` sending `singleGen` to `x` in
degree `k₀` and vanishing in all other degrees. -/
@[expose]
noncomputable def singleHom [DecidableEq κ] (P : GradedFiniteFreePresentation R κ M) (k₀ : κ)
    (x : Fin (P.ranks k₀) →₀ R) : single R M k₀ (P.hom k₀ x) ⟶ P where
  linearMap k :=
    if h : k = k₀ then
      Finsupp.linearCombination R fun _ : Fin ((single R M k₀ (P.hom k₀ x)).ranks k) ↦ h ▸ x
    else 0
  comm k := by
    by_cases hk : k = k₀
    · subst hk; simp only [↓reduceDIte]
      change (P.hom k).comp
          (Finsupp.linearCombination R fun _ : Fin ((Finsupp.single k 1 : κ →₀ ℕ) k) ↦ x) =
        Finsupp.linearCombination R fun _ : Fin ((Finsupp.single k 1 : κ →₀ ℕ) k) ↦
          if h : k = k then h ▸ P.hom k x else 0
      apply Finsupp.lhom_ext; intro _ _; simp
    · simp only [hk, ↓reduceDIte, LinearMap.comp_zero]
      change 0 = Finsupp.linearCombination R
        fun _ : Fin ((Finsupp.single k₀ 1 : κ →₀ ℕ) k) ↦
          if h : k = k₀ then h ▸ P.hom k₀ x else 0
      apply Finsupp.lhom_ext; intro i _
      exact False.elim (Nat.not_lt_zero i.val (by simpa [Ne.symm hk] using i.isLt))

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.singleHom`. -/
lemma singleHom_def [DecidableEq κ] (P : GradedFiniteFreePresentation R κ M) (k₀ : κ)
    (x : Fin (P.ranks k₀) →₀ R) :
    singleHom P k₀ x =
      ⟨fun k ↦ if h : k = k₀ then
          Finsupp.linearCombination R fun _ : Fin ((single R M k₀ (P.hom k₀ x)).ranks k) ↦ h ▸ x
        else 0, (singleHom P k₀ x).comm⟩ := rfl

/-- Applying `(singleHom P k₀ x).linearMap k₀` to `singleGen R M k₀ (P.hom k₀ x)` recovers `x`. -/
@[simp, grind =]
lemma singleHom_linearMap_singleGen [DecidableEq κ] (P : GradedFiniteFreePresentation R κ M)
    (k₀ : κ) (x : Fin (P.ranks k₀) →₀ R) :
    (singleHom P k₀ x).linearMap k₀ (singleGen R M k₀ (P.hom k₀ x)) = x := by
  have hlin : (singleHom P k₀ x).linearMap k₀ =
      Finsupp.linearCombination R fun _ : Fin ((single R M k₀ (P.hom k₀ x)).ranks k₀) ↦ x :=
    dite_eq_left_of_eq_true (eq_true rfl)
  rw [hlin]
  exact (Finsupp.linearCombination_single R
    (v := fun _ : Fin ((single R M k₀ (P.hom k₀ x)).ranks k₀) ↦ x)
    (1 : R) ⟨0, by rw [single_ranks, Finsupp.single_eq_same]; exact Nat.zero_lt_one⟩).trans
    (one_smul R x)

/-- Binary direct sum of two graded finite free presentations `P` and `Q`, with rank profile
`P.ranks + Q.ranks`. -/
@[expose]
noncomputable def coprod (P Q : GradedFiniteFreePresentation R κ M) :
    GradedFiniteFreePresentation R κ M where
  ranks := P.ranks + Q.ranks
  hom k := ((P.atDegree k).coprod (Q.atDegree k)).hom

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.coprod`. -/
lemma coprod_def (P Q : GradedFiniteFreePresentation R κ M) :
    P.coprod Q = ⟨P.ranks + Q.ranks, fun k ↦ ((P.atDegree k).coprod (Q.atDegree k)).hom⟩ := rfl

/-- The rank profile of `P.coprod Q` is `P.ranks + Q.ranks`. -/
@[simp, grind =] lemma coprod_ranks (P Q : GradedFiniteFreePresentation R κ M) :
    (P.coprod Q).ranks = P.ranks + Q.ranks := rfl

/-- In degree `k`, the presenting map of `P.coprod Q` agrees with
`((P.atDegree k).coprod (Q.atDegree k)).hom`. -/
lemma coprod_hom (P Q : GradedFiniteFreePresentation R κ M) (k : κ) :
    (P.coprod Q).hom k = ((P.atDegree k).coprod (Q.atDegree k)).hom := rfl

/-- Left canonical inclusion morphism `P ⟶ P.coprod Q` of graded finite free presentations. -/
@[expose]
noncomputable def inl (P Q : GradedFiniteFreePresentation R κ M) : P ⟶ P.coprod Q where
  linearMap k := ((P.atDegree k).inl (Q.atDegree k)).linearMap
  comm k := ((P.atDegree k).inl (Q.atDegree k)).comm

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.inl`. -/
lemma inl_def (P Q : GradedFiniteFreePresentation R κ M) :
    P.inl Q = ⟨fun k ↦ ((P.atDegree k).inl (Q.atDegree k)).linearMap,
      fun k ↦ ((P.atDegree k).inl (Q.atDegree k)).comm⟩ := rfl

/-- The degree-`k` component of `P.inl Q` is `((P.atDegree k).inl (Q.atDegree k)).linearMap`. -/
lemma inl_linearMap (P Q : GradedFiniteFreePresentation R κ M) (k : κ) :
    (P.inl Q).linearMap k = ((P.atDegree k).inl (Q.atDegree k)).linearMap := rfl

/-- Right canonical inclusion morphism `Q ⟶ P.coprod Q` of graded finite free presentations. -/
@[expose]
noncomputable def inr (P Q : GradedFiniteFreePresentation R κ M) : Q ⟶ P.coprod Q where
  linearMap k := ((P.atDegree k).inr (Q.atDegree k)).linearMap
  comm k := ((P.atDegree k).inr (Q.atDegree k)).comm

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.inr`. -/
lemma inr_def (P Q : GradedFiniteFreePresentation R κ M) :
    P.inr Q = ⟨fun k ↦ ((P.atDegree k).inr (Q.atDegree k)).linearMap,
      fun k ↦ ((P.atDegree k).inr (Q.atDegree k)).comm⟩ := rfl

/-- The degree-`k` component of `P.inr Q` is `((P.atDegree k).inr (Q.atDegree k)).linearMap`. -/
lemma inr_linearMap (P Q : GradedFiniteFreePresentation R κ M) (k : κ) :
    (P.inr Q).linearMap k = ((P.atDegree k).inr (Q.atDegree k)).linearMap := rfl

/-- Degree-`k` transition maps obtained by pulling back `GradedFiniteFreePresentation` along
`F : α ⥤ GradedFiniteFreePresentation R κ M` from a preordered type `α`. -/
@[expose]
noncomputable def pullbackTransition {α : Type z} [Preorder α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ) (a b : α) (hab : a ≤ b) :
    (Fin ((F.obj a).ranks k) →₀ R) →ₗ[R] (Fin ((F.obj b).ranks k) →₀ R) :=
  _root_.Module.FiniteFreePresentation.pullbackTransition (F ⋙ atDegreeFunctor k) a b hab

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.pullbackTransition`. -/
lemma pullbackTransition_def {α : Type z} [Preorder α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ) (a b : α) (hab : a ≤ b) :
    pullbackTransition F k a b hab = (F.map (homOfLE hab)).linearMap k := rfl

/-- Evaluating `pullbackTransition F k a b hab` on `x` equals `(F.map (homOfLE hab)).linearMap k x`.
-/
@[simp, grind =]
lemma pullbackTransition_apply {α : Type z} [Preorder α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ) (a b : α) (hab : a ≤ b)
    (x : Fin ((F.obj a).ranks k) →₀ R) :
    pullbackTransition F k a b hab x = (F.map (homOfLE hab)).linearMap k x := rfl

/-- `pullbackTransition F k` forms a `DirectedSystem` in each degree `k : κ`. -/
instance instDirectedSystemPullback {α : Type z} [Preorder α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ) :
    DirectedSystem (fun a ↦ Fin ((F.obj a).ranks k) →₀ R) (pullbackTransition F k · · ·) :=
  _root_.Module.FiniteFreePresentation.instDirectedSystemPullback (F ⋙ atDegreeFunctor k)

/-- Canonical `Module.DirectLimit` homomorphism in degree `k : κ` induced by a functor
`F : α ⥤ GradedFiniteFreePresentation R κ M`. -/
@[expose]
noncomputable def pullbackLift {α : Type z} [Preorder α] [DecidableEq α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ) :
    Module.DirectLimit (fun a ↦ Fin ((F.obj a).ranks k) →₀ R) (pullbackTransition F k) →ₗ[R] M k :=
  _root_.Module.FiniteFreePresentation.pullbackLift (F ⋙ atDegreeFunctor k)

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.pullbackLift`. -/
lemma pullbackLift_def {α : Type z} [Preorder α] [DecidableEq α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ) :
    pullbackLift F k = Module.DirectLimit.lift R α (fun a ↦ Fin ((F.obj a).ranks k) →₀ R)
      (pullbackTransition F k) (fun a ↦ (F.obj a).hom k)
      (fun _ _ hab x ↦ hom_comp_linearMap_apply (F.map (homOfLE hab)) k x) := rfl

/-- Evaluating `pullbackLift F k` on a direct-limit generator at stage `a` yields
`(F.obj a).hom k x`. -/
@[simp]
lemma pullbackLift_of {α : Type z} [Preorder α] [DecidableEq α]
    (F : α ⥤ GradedFiniteFreePresentation R κ M) (k : κ)
    (a : α) (x : Fin ((F.obj a).ranks k) →₀ R) :
    pullbackLift F k
      (Module.DirectLimit.of R α (fun b ↦ Fin ((F.obj b).ranks k) →₀ R)
        (pullbackTransition F k) a x) = (F.obj a).hom k x :=
  _root_.Module.FiniteFreePresentation.pullbackLift_of (F ⋙ atDegreeFunctor k) a x

/-- When `α` is a nonempty directed preorder and `F : α ⥤ GradedFiniteFreePresentation R κ M` is
final, `pullbackLift F k` is bijective in every degree `k : κ`. -/
theorem bijective_pullbackLift {α : Type z} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ GradedFiniteFreePresentation R κ M) [F.Final] (k : κ) :
    Function.Bijective (pullbackLift F k) :=
  _root_.Module.FiniteFreePresentation.bijective_pullbackLift (F ⋙ atDegreeFunctor k)

/-- Given a final functor `F : α ⥤ GradedFiniteFreePresentation R κ M` from a nonempty directed
preorder `α`, the canonical simultaneous graded `LinearEquiv` in each degree `k : κ`, forwarded
directly to `_root_.Module.FiniteFreePresentation.directLimitLinearEquiv` along
`atDegreeFunctor k`. -/
noncomputable abbrev directLimitLinearEquiv {α : Type z} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ GradedFiniteFreePresentation R κ M) [F.Final] (k : κ) :
    Module.DirectLimit (fun a ↦ Fin ((F.obj a).ranks k) →₀ R) (pullbackTransition F k) ≃ₗ[R] M k :=
  _root_.Module.FiniteFreePresentation.directLimitLinearEquiv (F ⋙ atDegreeFunctor k)

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.directLimitLinearEquiv`.
-/
lemma directLimitLinearEquiv_def {α : Type z} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ GradedFiniteFreePresentation R κ M) [F.Final] (k : κ) :
    directLimitLinearEquiv F k =
      LinearEquiv.ofBijective (pullbackLift F k) (bijective_pullbackLift F k) := rfl

/-- Evaluating `directLimitLinearEquiv F k` on a direct-limit generator at stage `a` yields
`(F.obj a).hom k x`. -/
@[simp]
lemma directLimitLinearEquiv_of_apply {α : Type z} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] [DecidableEq α] (F : α ⥤ GradedFiniteFreePresentation R κ M) [F.Final] (k : κ)
    (a : α) (x : Fin ((F.obj a).ranks k) →₀ R) :
    directLimitLinearEquiv F k
      (Module.DirectLimit.of R α (fun b ↦ Fin ((F.obj b).ranks k) →₀ R)
        (pullbackTransition F k) a x) = (F.obj a).hom k x :=
  _root_.Module.FiniteFreePresentation.directLimitLinearEquiv_of_apply (F ⋙ atDegreeFunctor k) a x

end Semiring

section RingColimit

variable (R : Type u) [Ring R] (κ : Type v) (M : κ → Type u)
  [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]

/-- The canonical diagram functor from `GradedFiniteFreePresentation R κ M` to
`Discrete κ ⥤ ModuleCat R`. -/
@[expose]
noncomputable def diagram :
    GradedFiniteFreePresentation R κ M ⥤ (Discrete κ ⥤ ModuleCat.{u} R) where
  obj P := Discrete.functor fun k ↦ ModuleCat.of R (Fin (P.ranks k) →₀ R)
  map u := Discrete.natTrans fun k ↦ ModuleCat.ofHom (u.linearMap k.as)

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.diagram`. -/
lemma diagram_def :
    diagram R κ M =
      { obj := fun P ↦ Discrete.functor fun k ↦ ModuleCat.of R (Fin (P.ranks k) →₀ R)
        map := fun u ↦ Discrete.natTrans fun k ↦ ModuleCat.ofHom (u.linearMap k.as) } := rfl

/-- On objects, `(diagram R κ M).obj P` sends `k : Discrete κ` to
`ModuleCat.of R (Fin (P.ranks k.as) →₀ R)`. -/
@[simp, grind =] lemma diagram_obj_app (P : GradedFiniteFreePresentation R κ M) (k : Discrete κ) :
    ((diagram R κ M).obj P).obj k = ModuleCat.of R (Fin (P.ranks k.as) →₀ R) := rfl

/-- On morphisms, `((diagram R κ M).map u).app k` is `ModuleCat.ofHom (u.linearMap k.as)`. -/
@[simp, grind =] lemma diagram_map_app {P Q : GradedFiniteFreePresentation R κ M} (u : P ⟶ Q)
    (k : Discrete κ) : ((diagram R κ M).map u).app k = ModuleCat.ofHom (u.linearMap k.as) := rfl

/-- The tautological cocone with vertex `k ↦ M k` over `diagram R κ M`. -/
@[expose]
noncomputable def targetCocone : Limits.Cocone (diagram R κ M) where
  pt := Discrete.functor fun k ↦ ModuleCat.of R (M k)
  ι :=
    { app := fun P ↦ Discrete.natTrans fun k ↦ ModuleCat.ofHom (P.hom k.as)
      naturality := fun _ _ u ↦ by ext ⟨k⟩ x; exact hom_comp_linearMap_apply u k x }

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.targetCocone`. -/
lemma targetCocone_def :
    targetCocone R κ M =
      { pt := Discrete.functor fun k ↦ ModuleCat.of R (M k)
        ι :=
          { app := fun P ↦ Discrete.natTrans fun k ↦ ModuleCat.ofHom (P.hom k.as)
            naturality := fun _ _ u ↦ by ext ⟨k⟩ x; exact hom_comp_linearMap_apply u k x } } :=
  rfl

/-- The cocone point of `targetCocone R κ M` is `Discrete.functor (fun k ↦ ModuleCat.of R (M k))`.
-/
@[simp, grind =] lemma targetCocone_pt :
    (targetCocone R κ M).pt = Discrete.functor fun k ↦ ModuleCat.of R (M k) := rfl

/-- The `(P, k)` component of `targetCocone R κ M` is `ModuleCat.ofHom (P.hom k.as)`. -/
@[simp, grind =] lemma targetCocone_iota_app_app (P : GradedFiniteFreePresentation R κ M)
    (k : Discrete κ) : ((targetCocone R κ M).ι.app P).app k = ModuleCat.ofHom (P.hom k.as) := rfl

variable {R κ M} in
private lemma cocone_app_eq_single_app [DecidableEq κ] (s : Limits.Cocone (diagram R κ M))
    (P : GradedFiniteFreePresentation R κ M) (k : κ) (x : Fin (P.ranks k) →₀ R) :
    ((s.ι.app P).app ⟨k⟩).hom x =
      ((s.ι.app (single R M k (P.hom k x))).app ⟨k⟩).hom (singleGen R M k (P.hom k x)) := by
  have hw := (NatTrans.comp_app ((diagram R κ M).map (singleHom P k x)) (s.ι.app P) ⟨k⟩).symm.trans
    (NatTrans.congr_app (s.w (singleHom P k x)) ⟨k⟩)
  exact (congrArg ((s.ι.app P).app ⟨k⟩).hom (singleHom_linearMap_singleGen P k x).symm).trans <|
    DFunLike.congr_fun
      ((ModuleCat.hom_comp (((diagram R κ M).map (singleHom P k x)).app ⟨k⟩)
        ((s.ι.app P).app ⟨k⟩)).symm.trans (ModuleCat.hom_ext_iff.mp hw))
      (singleGen R M k (P.hom k x))

/-- Universal cocone morphism out of `targetCocone R κ M` under a decidable equality on `κ`. -/
noncomputable def descTargetCocone [DecidableEq κ] (s : Limits.Cocone (diagram R κ M)) :
    (targetCocone R κ M).pt ⟶ s.pt :=
  Discrete.natTrans fun ⟨k⟩ ↦ ModuleCat.ofHom
    { toFun := fun m ↦ ((s.ι.app (single R M k m)).app ⟨k⟩).hom (singleGen R M k m)
      map_add' := fun m₁ m₂ ↦ by
        let P := coprod (single R M k m₁) (single R M k m₂)
        let x₁ := (inl (single R M k m₁) (single R M k m₂)).linearMap k (singleGen R M k m₁)
        let x₂ := (inr (single R M k m₁) (single R M k m₂)).linearMap k (singleGen R M k m₂)
        have hx₁ : P.hom k x₁ = m₁ :=
          (hom_comp_linearMap_apply (inl _ _) k _).trans (single_hom_singleGen k m₁)
        have hx₂ : P.hom k x₂ = m₂ :=
          (hom_comp_linearMap_apply (inr _ _) k _).trans (single_hom_singleGen k m₂)
        have hx12 : P.hom k (x₁ + x₂) = m₁ + m₂ :=
          ((P.hom k).map_add x₁ x₂).trans (congrArg₂ _ hx₁ hx₂)
        let φ : M k → s.pt.obj ⟨k⟩ :=
          fun m ↦ ((s.ι.app (single R M k m)).app ⟨k⟩).hom (singleGen R M k m)
        change φ (m₁ + m₂) = φ m₁ + φ m₂
        calc
          φ (m₁ + m₂) = φ (P.hom k (x₁ + x₂)) := congrArg φ hx12.symm
          _ = ((s.ι.app P).app ⟨k⟩).hom (x₁ + x₂) :=
            (cocone_app_eq_single_app s P k (x₁ + x₂)).symm
          _ = ((s.ι.app P).app ⟨k⟩).hom x₁ + ((s.ι.app P).app ⟨k⟩).hom x₂ :=
            ((s.ι.app P).app ⟨k⟩).hom.map_add x₁ x₂
          _ = φ (P.hom k x₁) + φ (P.hom k x₂) :=
            congrArg₂ _ (cocone_app_eq_single_app s P k x₁) (cocone_app_eq_single_app s P k x₂)
          _ = φ m₁ + φ m₂ := congrArg₂ _ (congrArg φ hx₁) (congrArg φ hx₂)
      map_smul' := fun r m ↦ by
        let P := single R M k m
        let x := r • singleGen R M k m
        have hx : P.hom k x = r • m :=
          ((P.hom k).map_smul r (singleGen R M k m)).trans
            (congrArg (r • ·) (single_hom_singleGen k m))
        let φ : M k → s.pt.obj ⟨k⟩ :=
          fun m' ↦ ((s.ι.app (single R M k m')).app ⟨k⟩).hom (singleGen R M k m')
        change φ (r • m) = r • φ m
        calc
          φ (r • m) = φ (P.hom k x) := congrArg φ hx.symm
          _ = ((s.ι.app P).app ⟨k⟩).hom x := (cocone_app_eq_single_app s P k x).symm
          _ = r • ((s.ι.app P).app ⟨k⟩).hom (singleGen R M k m) :=
            ((s.ι.app P).app ⟨k⟩).hom.map_smul r (singleGen R M k m)
          _ = r • φ m := rfl }

/-- For every `κ`-graded `R`-module `M`, `targetCocone R κ M` is a colimit cocone in
`Discrete κ ⥤ ModuleCat R`. -/
noncomputable def isColimitTargetCocone : Limits.IsColimit (targetCocone R κ M) := by
  classical
  exact
    { desc := fun s ↦ descTargetCocone R κ M s
      fac := fun s P ↦ by ext ⟨k⟩ x; exact (cocone_app_eq_single_app s P k x).symm
      uniq := fun s g hg ↦ NatTrans.ext <| funext fun ⟨k⟩ ↦
        ModuleCat.hom_ext <| LinearMap.ext fun m : M k ↦ by
          let P₀ := single R M k m
          let e₀ := singleGen R M k m
          have h1 : (g.app ⟨k⟩).hom m = (g.app ⟨k⟩).hom (P₀.hom k e₀) :=
            congrArg (g.app ⟨k⟩).hom (single_hom_singleGen k m).symm
          have hw := (NatTrans.comp_app ((targetCocone R κ M).ι.app P₀) g ⟨k⟩).symm.trans
            (NatTrans.congr_app (hg P₀) ⟨k⟩)
          exact h1.trans <| DFunLike.congr_fun
            ((ModuleCat.hom_comp (((targetCocone R κ M).ι.app P₀).app ⟨k⟩)
              (g.app ⟨k⟩)).symm.trans (ModuleCat.hom_ext_iff.mp hw)) e₀ }

/-- `diagram R κ M` always admits a colimit in `Discrete κ ⥤ ModuleCat R`. -/
instance instHasColimitDiagram : HasColimit (diagram R κ M) := ⟨_, isColimitTargetCocone R κ M⟩

/-- Canonical isomorphism `Limits.colimit (diagram R κ M) ≅ Discrete.functor (k ↦ M k)` in
`Discrete κ ⥤ ModuleCat R`. -/
@[expose]
noncomputable def colimitIso :
    Limits.colimit (diagram R κ M) ≅ Discrete.functor fun k ↦ ModuleCat.of R (M k) :=
  (Limits.colimit.isColimit (diagram R κ M)).coconePointUniqueUpToIso
    (isColimitTargetCocone R κ M)

/-- Definitional expansion of `PaperLib.Module.GradedFiniteFreePresentation.colimitIso`. -/
lemma colimitIso_def :
    colimitIso R κ M = (Limits.colimit.isColimit (diagram R κ M)).coconePointUniqueUpToIso
      (isColimitTargetCocone R κ M) := rfl

end RingColimit

end Module.GradedFiniteFreePresentation

section GradedPredicatesAndTheorems

variable {R : Type u} [CommRing R]

variable (R) in
/-- A `κ`-graded `R`-module `F : Discrete κ ⥤ ModuleCat R` is finitely generated free if there
exists a finitely supported rank profile `ranks : κ →₀ ℕ` such that
`F(k) ≃ₗ[R] (Fin (ranks k) →₀ R)` for every `k : κ`. -/
@[expose]
def Module.IsFiniteFreeGraded {κ : Type v} (F : Discrete κ ⥤ ModuleCat.{u} R) : Prop :=
  ∃ ranks : κ →₀ ℕ, Nonempty (∀ k : κ, (F.obj ⟨k⟩ : Type u) ≃ₗ[R] (Fin (ranks k) →₀ R))

/-- Definitional expansion of `PaperLib.Module.IsFiniteFreeGraded`. -/
lemma Module.isFiniteFreeGraded_def {κ : Type v} (F : Discrete κ ⥤ ModuleCat.{u} R) :
    Module.IsFiniteFreeGraded R F =
      (∃ ranks : κ →₀ ℕ, Nonempty (∀ k : κ, (F.obj ⟨k⟩ : Type u) ≃ₗ[R] (Fin (ranks k) →₀ R))) :=
  rfl

/-- Logical equivalence characterization of `Module.IsFiniteFreeGraded`. -/
lemma Module.isFiniteFreeGraded_iff {κ : Type v} (F : Discrete κ ⥤ ModuleCat.{u} R) :
    Module.IsFiniteFreeGraded R F ↔
      ∃ ranks : κ →₀ ℕ, Nonempty (∀ k : κ, (F.obj ⟨k⟩ : Type u) ≃ₗ[R] (Fin (ranks k) →₀ R)) :=
  Iff.rfl

/-- `Module.IsFiniteFreeGraded` is invariant under natural isomorphism in
`Discrete κ ⥤ ModuleCat R`. -/
theorem Module.IsFiniteFreeGraded.of_iso {κ : Type v} {F G : Discrete κ ⥤ ModuleCat.{u} R}
    (hF : Module.IsFiniteFreeGraded R F) (e : F ≅ G) : Module.IsFiniteFreeGraded R G := by
  obtain ⟨ranks, ⟨φ⟩⟩ := hF
  exact ⟨ranks, ⟨fun k ↦ (e.app ⟨k⟩).symm.toLinearEquiv.trans (φ k)⟩⟩

/-- Every object in the image of `Module.GradedFiniteFreePresentation.diagram` is a finitely
generated free `κ`-graded `R`-module. -/
theorem Module.GradedFiniteFreePresentation.isFiniteFreeGraded_diagram_obj {κ : Type v}
    {M : κ → Type u} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (P : Module.GradedFiniteFreePresentation R κ M) :
    Module.IsFiniteFreeGraded R ((Module.GradedFiniteFreePresentation.diagram R κ M).obj P) :=
  ⟨P.ranks, ⟨fun k ↦ LinearEquiv.refl R (Fin (P.ranks k) →₀ R)⟩⟩

/-- A `κ`-graded `R`-module `F` satisfies `Module.IsFiniteFreeGraded` if and only if its
underlying total direct sum `⨁ k : κ, F(k)` is finitely generated as an `R`-module and each
homogeneous component `F(k)` is a free `R`-module. -/
theorem Module.isFiniteFreeGraded_iff_finite_directSum_and_free {κ : Type v}
    (F : Discrete κ ⥤ ModuleCat.{u} R) :
    Module.IsFiniteFreeGraded R F ↔
      Module.Finite R (⨁ k : κ, (F.obj ⟨k⟩ : Type u)) ∧
        ∀ k : κ, Module.Free R (F.obj ⟨k⟩) := by
  classical
  let G : κ → Type u := fun k ↦ F.obj ⟨k⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨ranks, ⟨e⟩⟩
    refine ⟨⟨?_⟩, fun k ↦ Module.Free.of_equiv (e k).symm⟩
    let S : Finset (⨁ k : κ, G k) :=
      ranks.support.biUnion fun k ↦ Finset.univ.image fun i : Fin (ranks k) ↦
        DirectSum.lof R κ G k ((e k).symm (Finsupp.single i 1))
    refine ⟨S, Submodule.eq_top_iff'.mpr fun z ↦ ?_⟩
    induction z using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add _ _ hx hy => exact add_mem hx hy
    | of k m =>
      rw [← DirectSum.lof_eq_of R]
      by_cases hk : k ∈ ranks.support
      · have hexp : e k m = ∑ i : Fin (ranks k), (e k m i) • Finsupp.single i 1 := by ext j; simp
        have hm' : m = ∑ i : Fin (ranks k), (e k m i) • (e k).symm (Finsupp.single i 1) := by
          apply (e k).injective; rw [hexp, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
        rw [hm', map_sum]
        refine sum_mem fun i _ ↦ ?_; rw [LinearMap.map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
      · have hr0 : ranks k = 0 := Finsupp.notMem_support_iff.mp hk
        have hsub : Subsingleton (Fin (ranks k) →₀ R) := by rw [hr0]; infer_instance
        have hm0 : m = 0 := (e k).injective (hsub.elim _ _)
        rw [hm0, map_zero]; exact Submodule.zero_mem _
  · rintro ⟨hfin, hfree⟩
    obtain ⟨S, hS⟩ := hfin.fg_top
    let K : Finset κ := S.biUnion DFinsupp.support
    let proj : ∀ k : κ, (⨁ j : κ, G j) →ₗ[R] G k := DirectSum.component R κ G
    have hzero_outside : ∀ k ∉ K, Subsingleton (G k) := fun k hk ↦ ⟨fun m₁ m₂ ↦ by
      suffices ∀ m : G k, m = 0 by rw [this m₁, this m₂]
      intro m
      have hmem : DirectSum.lof R κ G k m ∈
          Submodule.span R (S : Set (⨁ j : κ, G j)) := by rw [hS]; trivial
      have hvanish : ∀ z ∈ Submodule.span R (S : Set (⨁ j : κ, G j)), proj k z = 0 := fun z hz ↦
        Submodule.span_induction
          (fun s hs ↦ DFinsupp.notMem_support_iff.mp fun hms ↦
            hk (Finset.mem_biUnion.mpr ⟨s, hs, hms⟩))
          (map_zero (proj k))
          (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
          (fun r x _ hx ↦ by rw [LinearMap.map_smul, hx, smul_zero]) hz
      simpa [proj] using hvanish (DirectSum.lof R κ G k m) hmem⟩
    have hfin_at : ∀ k : κ, Module.Finite R (G k) := fun k ↦
      Module.Finite.of_surjective (proj k) fun m ↦
        ⟨DirectSum.lof R κ G k m, DirectSum.component.lof_self R k m⟩
    let sol : ∀ k : κ, Σ' r : ℕ, Nonempty (G k ≃ₗ[R] (Fin r →₀ R)) := fun k ↦
      if hk : k ∈ K then
        let _ := hfree k; let _ := hfin_at k
        let b := Module.Free.chooseBasis R (G k)
        ⟨Fintype.card _, ⟨b.repr.trans (Finsupp.domLCongr (Fintype.equivFin _))⟩⟩
      else
        let _ := hzero_outside k hk
        ⟨0, ⟨{ toFun := 0, invFun := 0, left_inv := fun _ ↦ Subsingleton.elim _ _
               right_inv := fun _ ↦ Subsingleton.elim _ _
               map_add' := fun _ _ ↦ Subsingleton.elim _ _
               map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩⟩
    have hrFun : ∀ k : κ, (sol k).1 ≠ 0 → k ∈ K := fun k hne ↦ by
      by_contra hk; exact hne (by simp [sol, hk])
    exact ⟨Finsupp.onFinset K (fun k ↦ (sol k).1) hrFun, ⟨fun k ↦ (sol k).2.some⟩⟩

variable (R) in
/-- Day-convolution tensor product
`⨁ p : { ab : κ × κ // ab.1 + ab.2 = d }, (M p.1.1 ⊗[R] N p.1.2)` of two `κ`-graded `R`-modules
over an additive monoid `κ`. -/
abbrev Module.gradedDayTensor {κ : Type v} [AddMonoid κ]
    (M N : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    [∀ k, AddCommGroup (N k)] [∀ k, Module R (N k)] (d : κ) : Type (max u v) :=
  ⨁ p : { ab : κ × κ // ab.1 + ab.2 = d }, (M p.1.1 ⊗[R] N p.1.2)

variable (R) in
/-- Induced `R`-linear map `(M ⊗_Day f)_d` in degree `d : κ` along a graded `R`-linear
homomorphism `f : ∀ k : κ, A k →ₗ[R] B k`. -/
@[expose]
noncomputable def Module.gradedDayTensorMap {κ : Type v} [AddMonoid κ]
    (M : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    {A B : κ → Type u} [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)]
    (f : ∀ k : κ, A k →ₗ[R] B k) (d : κ) :
    Module.gradedDayTensor R M A d →ₗ[R] Module.gradedDayTensor R M B d :=
  DirectSum.lmap fun p : { ab : κ × κ // ab.1 + ab.2 = d } ↦ (f p.1.2).lTensor (M p.1.1)

/-- Definitional expansion of `PaperLib.Module.gradedDayTensorMap`. -/
lemma Module.gradedDayTensorMap_def {κ : Type v} [AddMonoid κ] (M : κ → Type u)
    [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] {A B : κ → Type u}
    [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)] [∀ k, AddCommGroup (B k)]
    [∀ k, Module R (B k)] (f : ∀ k : κ, A k →ₗ[R] B k) (d : κ) :
    Module.gradedDayTensorMap R M f d =
      DirectSum.lmap fun p : { ab : κ × κ // ab.1 + ab.2 = d } ↦ (f p.1.2).lTensor (M p.1.1) := rfl

/-- Evaluating `Module.gradedDayTensorMap R M f d` on a summand inclusion `DirectSum.lof` applies
`(f p.1.2).lTensor (M p.1.1)` on the `p`-th summand. -/
@[simp] lemma Module.gradedDayTensorMap_lof {κ : Type v} [AddMonoid κ] [DecidableEq κ]
    (M : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] {A B : κ → Type u}
    [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)] [∀ k, AddCommGroup (B k)]
    [∀ k, Module R (B k)] (f : ∀ k : κ, A k →ₗ[R] B k) (d : κ)
    (p : { ab : κ × κ // ab.1 + ab.2 = d }) (z : M p.1.1 ⊗[R] A p.1.2) :
    Module.gradedDayTensorMap R M f d
      (DirectSum.lof R { ab : κ × κ // ab.1 + ab.2 = d }
        (fun q ↦ M q.1.1 ⊗[R] A q.1.2) p z) =
      DirectSum.lof R { ab : κ × κ // ab.1 + ab.2 = d }
        (fun q ↦ M q.1.1 ⊗[R] B q.1.2) p ((f p.1.2).lTensor (M p.1.1) z) :=
  DirectSum.lmap_lof
    (f := fun q : { ab : κ × κ // ab.1 + ab.2 = d } ↦ (f q.1.2).lTensor (M q.1.1)) p z

variable (R) in
/-- A `κ`-graded `R`-module `M` is Day-convolution flat if tensoring on the left with `M` under
`Module.gradedDayTensor` preserves degreewise injective graded `R`-linear maps. -/
@[expose]
def Module.IsDayConvolutionFlat {κ : Type v} [AddMonoid κ]
    (M : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] : Prop :=
  ∀ ⦃A B : κ → Type u⦄ [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)] (f : ∀ k : κ, A k →ₗ[R] B k),
      (∀ k : κ, Function.Injective (f k)) →
        ∀ d : κ, Function.Injective (Module.gradedDayTensorMap R M f d)

/-- Definitional expansion of `PaperLib.Module.IsDayConvolutionFlat`. -/
lemma Module.isDayConvolutionFlat_def {κ : Type v} [AddMonoid κ] (M : κ → Type u)
    [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] : Module.IsDayConvolutionFlat R M =
      (∀ ⦃A B : κ → Type u⦄ [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)]
        [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)] (f : ∀ k : κ, A k →ₗ[R] B k),
        (∀ k : κ, Function.Injective (f k)) →
          ∀ d : κ, Function.Injective (Module.gradedDayTensorMap R M f d)) := rfl

/-- Logical equivalence characterization of `PaperLib.Module.IsDayConvolutionFlat`. -/
lemma Module.isDayConvolutionFlat_iff {κ : Type v} [AddMonoid κ] (M : κ → Type u)
    [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] : Module.IsDayConvolutionFlat R M ↔
      ∀ ⦃A B : κ → Type u⦄ [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)]
        [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)] (f : ∀ k : κ, A k →ₗ[R] B k),
        (∀ k : κ, Function.Injective (f k)) →
          ∀ d : κ, Function.Injective (Module.gradedDayTensorMap R M f d) := Iff.rfl

/-- Over an additive monoid `κ`, a `κ`-graded `R`-module `M` is Day-convolution flat if and only
if every homogeneous component `M k` is flat over `R`. -/
theorem Module.isDayConvolutionFlat_iff_forall_flat {κ : Type v} [AddMonoid κ]
    (M : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] :
    Module.IsDayConvolutionFlat R M ↔ ∀ k : κ, Module.Flat R (M k) := by
  classical
  refine ⟨fun h k₀ ↦ ?_, fun hflat ↦ ?_⟩
  · rw [Module.Flat.iff_rTensor_injective']; intro I; rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    let idx0 : κ → Type u := fun k ↦ ULift.{u} (PLift (k = 0))
    let f0 : ∀ k : κ, (idx0 k →₀ I) →ₗ[R] (idx0 k →₀ R) :=
      fun k ↦ Finsupp.mapRange.linearMap (α := idx0 k) I.subtype
    have hday := @h (fun k ↦ idx0 k →₀ I) (fun k ↦ idx0 k →₀ R)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) f0
      (fun _ ↦ Finsupp.mapRange_injective I.subtype (map_zero _) I.injective_subtype) k₀
    let p₀ : { ab : κ × κ // ab.1 + ab.2 = k₀ } := ⟨(k₀, 0), add_zero k₀⟩
    let famA : { ab : κ × κ // ab.1 + ab.2 = k₀ } → Type u :=
      fun p ↦ M p.1.1 ⊗[R] (idx0 p.1.2 →₀ I)
    have hp₀ : Function.Injective ((f0 0).lTensor (M k₀)) := by
      intro z₁ z₂ hz
      have hday_eq :
          Module.gradedDayTensorMap R M f0 k₀ (DirectSum.lof R _ famA p₀ z₁) =
            Module.gradedDayTensorMap R M f0 k₀ (DirectSum.lof R _ famA p₀ z₂) := by
        simp only [famA, Module.gradedDayTensorMap_lof]
        exact congrArg (DirectSum.lof R _ _ p₀) hz
      have hcomp := congrArg (DirectSum.component R _ famA p₀) (hday hday_eq)
      rwa [DirectSum.component.lof_self, DirectSum.component.lof_self] at hcomp
    let u₀ : idx0 0 := ULift.up (PLift.up rfl)
    let eI : I →ₗ[R] (idx0 0 →₀ I) := Finsupp.lsingle u₀
    intro x y hxy
    have heI_inj : Function.Injective (eI.lTensor (M k₀)) := by
      have hleftI : (Finsupp.lapply (R := R) (M := I) u₀).comp eI = LinearMap.id := by
        ext n; simp [eI]
      refine Function.LeftInverse.injective (g := (Finsupp.lapply u₀).lTensor (M k₀)) fun z ↦ ?_
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hleftI, LinearMap.lTensor_id,
        LinearMap.id_apply]
    apply heI_inj; apply hp₀
    have hcomm : (f0 0).lTensor (M k₀) ∘ₗ eI.lTensor (M k₀) =
        (Finsupp.lsingle (R := R) (M := R) u₀).lTensor (M k₀) ∘ₗ I.subtype.lTensor (M k₀) := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]; congr 1; ext n; simp [f0, eI]
    have hx' := DFunLike.congr_fun hcomm x
    have hy' := DFunLike.congr_fun hcomm y
    simp only [LinearMap.coe_comp, Function.comp_apply] at hx' hy'
    rw [hx', hy', hxy]
  · intro A B _ _ _ _ f hinj d z₁ z₂ hz
    ext p; have := hflat p.1.1
    apply Module.Flat.lTensor_preserves_injective_linearMap (f p.1.2) (hinj p.1.2)
    have hp := congrArg
      (fun z : ⨁ q : { ab : κ × κ // ab.1 + ab.2 = d }, M q.1.1 ⊗[R] B q.1.2 ↦ z p) hz
    simpa [Module.gradedDayTensorMap_def] using hp

/-- When every component `M k` of a `κ`-graded `R`-module is flat over `R`, every parallel pair
`u, v : P ⟶ Q` in `GradedFiniteFreePresentation R κ M` admits a coequalizing morphism
`w : Q ⟶ W`. -/
theorem Module.GradedFiniteFreePresentation.exists_coeq_of_forall_flat {κ : Type v}
    {M : κ → Type w} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (hM : ∀ k : κ, Module.Flat R (M k))
    {P Q : Module.GradedFiniteFreePresentation R κ M} (u v : P ⟶ Q) :
    ∃ (W : Module.GradedFiniteFreePresentation R κ M) (w : Q ⟶ W), u ≫ w = v ≫ w := by
  let sol : ∀ k : κ,
      Σ' (r : ℕ) (a : (Fin (Q.ranks k) →₀ R) →ₗ[R] (Fin r →₀ R))
        (y : (Fin r →₀ R) →ₗ[R] M k),
          y ∘ₗ a = Q.hom k ∧ a ∘ₗ u.linearMap k = a ∘ₗ v.linearMap k := fun k ↦
    if hk : Q.ranks k = 0 then
      ⟨0, 0, 0, by
        apply Finsupp.lhom_ext; intro i _
        exact False.elim (by rw [hk] at i; exact i.elim0), by simp⟩
    else
      let _ := hM k
      let cw := _root_.Module.FiniteFreePresentation.exists_coeq_of_flat
        (P := P.atDegree k) (Q := Q.atDegree k)
        ⟨u.linearMap k, u.comm k⟩ ⟨v.linearMap k, v.comm k⟩
      ⟨cw.choose.rank, cw.choose_spec.choose.linearMap, cw.choose.hom,
        cw.choose_spec.choose.comm,
        congrArg _root_.Module.FiniteFreePresentation.Hom.linearMap cw.choose_spec.choose_spec⟩
  have hrFun : ∀ k : κ, (sol k).1 ≠ 0 → k ∈ Q.ranks.support := fun k hne ↦ by
    rw [Finsupp.mem_support_iff]; intro hk; exact hne (by simp [sol, hk])
  exact ⟨{ ranks := Finsupp.onFinset Q.ranks.support (fun k ↦ (sol k).1) hrFun
           hom := fun k ↦ (sol k).2.2.1 },
    { linearMap := fun k ↦ (sol k).2.1, comm := fun k ↦ (sol k).2.2.2.1 },
    Module.GradedFiniteFreePresentation.hom_ext fun k ↦ (sol k).2.2.2.2⟩

namespace Module.GradedFiniteFreePresentation

/-- When every component `M k` is flat over `R`, the graded presentation category
`GradedFiniteFreePresentation R κ M` is filtered (`CategoryTheory.IsFiltered`). -/
instance instIsFiltered {κ : Type v}
    {M : κ → Type w} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    [∀ k : κ, Module.Flat R (M k)] :
    IsFiltered (GradedFiniteFreePresentation R κ M) where
  cocone_objs P Q := ⟨P.coprod Q, P.inl Q, P.inr Q, trivial⟩
  cocone_maps _ _ u v :=
    exists_coeq_of_forall_flat (fun _ ↦ inferInstance) u v
  nonempty := ⟨zero R κ M⟩

end Module.GradedFiniteFreePresentation

/-- Any colimit in `Discrete κ ⥤ ModuleCat R` of a small filtered diagram of degreewise flat
`κ`-graded `R`-modules is degreewise flat over `R`. -/
theorem Module.Flat.forall_flat_of_graded_isColimit {κ : Type v}
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ Discrete κ ⥤ ModuleCat.{u} R}
    (hD : ∀ (j : J) (k : κ), Module.Flat R ((D.obj j).obj ⟨k⟩))
    {c : Cocone D} (hc : IsColimit c) :
    ∀ k : κ, Module.Flat R (c.pt.obj ⟨k⟩) := fun k ↦ by
  have : ∀ j : J,
      Module.Flat R ((D ⋙ (evaluation (Discrete κ) (ModuleCat.{u} R)).obj ⟨k⟩).obj j) :=
    fun j ↦ hD j k
  exact Module.Flat.of_isColimit
    (isColimitOfPreserves ((evaluation (Discrete κ) (ModuleCat.{u} R)).obj ⟨k⟩) hc)

private lemma forall_flat_of_exists_filtered_colimit {κ : Type v}
    (M : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (h : ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ Discrete κ ⥤ ModuleCat.{u} R),
        (∀ j : J, Module.IsFiniteFreeGraded R (D.obj j)) ∧
          Nonempty (Limits.colimit D ≅ Discrete.functor fun k ↦ ModuleCat.of R (M k))) :
    ∀ k : κ, Module.Flat R (M k) := by
  rintro k
  obtain ⟨J, _, _, D, hfree, ⟨e⟩⟩ := h
  have hD_flat : ∀ j k', Module.Flat R ((D.obj j).obj ⟨k'⟩) := fun j k' ↦
    let ⟨_, ⟨φ⟩⟩ := hfree j; Module.Flat.of_linearEquiv (φ k')
  have : Module.Flat R ((Limits.colimit D).obj ⟨k⟩) :=
    Module.Flat.forall_flat_of_graded_isColimit hD_flat (Limits.colimit.isColimit D) k
  exact Module.Flat.of_linearEquiv (e.app ⟨k⟩).symm.toLinearEquiv

/-- **Graded Govorov–Lazard Theorem**: for any grading type `κ : Type u` and `κ`-graded `R`-module
`M : κ → Type u` over a commutative ring `R`, every component `M k` is flat over `R` if and only if
`M` is isomorphic in `Discrete κ ⥤ ModuleCat R` to the colimit of a small filtered diagram of
finitely generated free `κ`-graded `R`-modules (`PaperLib.Module.IsFiniteFreeGraded`). -/
theorem Module.Flat.iff_graded_exists_filtered_colimit_isFiniteFreeGraded {κ : Type u}
    (M : κ → Type u) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] :
    (∀ k : κ, Module.Flat R (M k)) ↔
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
        (D : J ⥤ Discrete κ ⥤ ModuleCat.{u} R),
          (∀ j : J, Module.IsFiniteFreeGraded R (D.obj j)) ∧
            Nonempty (Limits.colimit D ≅ Discrete.functor fun k ↦ ModuleCat.of R (M k)) :=
  ⟨fun _ ↦ ⟨Module.GradedFiniteFreePresentation R κ M, inferInstance, inferInstance,
      Module.GradedFiniteFreePresentation.diagram R κ M,
      Module.GradedFiniteFreePresentation.isFiniteFreeGraded_diagram_obj,
      ⟨Module.GradedFiniteFreePresentation.colimitIso R κ M⟩⟩,
    forall_flat_of_exists_filtered_colimit M⟩

/-- **Weighted Bigraded Govorov–Lazard Theorem** (`List.TFAE` combined form): for an
`(ℕ × ℤ)`-bigraded (weighted `ℤ`-graded) `R`-module `M : ℕ × ℤ → Type u` over a commutative ring
`R`, Day-convolution flatness, bidegreewise flatness, filteredness of
`PaperLib.Module.GradedFiniteFreePresentation R (ℕ × ℤ) M`, small filtered colimit presentation by
`PaperLib.Module.IsFiniteFreeGraded` objects in `Discrete (ℕ × ℤ) ⥤ ModuleCat R`, and simultaneous
poset `Module.DirectLimit` presentation with finitely supported rank profiles are all equivalent.
-/
theorem Module.Flat.tfae_weightedGraded_lazard
    (M : ℕ × ℤ → Type u) [∀ idx, AddCommGroup (M idx)] [∀ idx, Module R (M idx)] :
    List.TFAE [
      Module.IsDayConvolutionFlat R M,
      ∀ idx : ℕ × ℤ, Module.Flat R (M idx),
      IsFiltered (Module.GradedFiniteFreePresentation R (ℕ × ℤ) M),
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
        (D : J ⥤ Discrete (ℕ × ℤ) ⥤ ModuleCat.{u} R),
          (∀ j : J, Module.IsFiniteFreeGraded R (D.obj j)) ∧
            Nonempty (Limits.colimit D ≅ Discrete.functor fun idx ↦ ModuleCat.of R (M idx)),
      ∃ (ι : Type u) (_ : PartialOrder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
        (_ : DecidableEq ι) (ranks : ι → ((ℕ × ℤ) →₀ ℕ))
        (f : ∀ i j, i ≤ j → ∀ idx : ℕ × ℤ,
          (Fin (ranks i idx) →₀ R) →ₗ[R] (Fin (ranks j idx) →₀ R))
        (_ : ∀ idx : ℕ × ℤ,
          DirectedSystem (fun i ↦ Fin (ranks i idx) →₀ R) (fun i j h ↦ f i j h idx)),
          Nonempty (∀ idx : ℕ × ℤ,
            Module.DirectLimit (fun i ↦ Fin (ranks i idx) →₀ R)
              (fun i j h ↦ f i j h idx) ≃ₗ[R] M idx)] := by
  tfae_have 1 ↔ 2 := Module.isDayConvolutionFlat_iff_forall_flat M
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 4 := fun hfilt ↦
    ⟨Module.GradedFiniteFreePresentation R (ℕ × ℤ) M, inferInstance, hfilt,
      Module.GradedFiniteFreePresentation.diagram R (ℕ × ℤ) M,
      Module.GradedFiniteFreePresentation.isFiniteFreeGraded_diagram_obj,
      ⟨Module.GradedFiniteFreePresentation.colimitIso R (ℕ × ℤ) M⟩⟩
  tfae_have 4 → 2 := forall_flat_of_exists_filtered_colimit M
  tfae_have 3 → 5 := fun hfilt ↦ by
    let _ : IsFiltered (Module.GradedFiniteFreePresentation R (ℕ × ℤ) M) := hfilt
    obtain ⟨α, hpo, hdir_rel, hne, F, hfinal⟩ :=
      IsFiltered.exists_directed (Module.GradedFiniteFreePresentation R (ℕ × ℤ) M)
    let _ : PartialOrder α := hpo; have hdir : IsDirectedOrder α := ⟨hdir_rel.directed⟩
    let _ : Nonempty α := hne; let _ : F.Final := hfinal
    classical
    exact ⟨α, hpo, hdir, hne, inferInstance, fun a ↦ (F.obj a).ranks,
      fun a b hab idx ↦ Module.GradedFiniteFreePresentation.pullbackTransition F idx a b hab,
      fun idx ↦ Module.GradedFiniteFreePresentation.instDirectedSystemPullback F idx,
      ⟨fun idx ↦ Module.GradedFiniteFreePresentation.directLimitLinearEquiv F idx⟩⟩
  tfae_have 5 → 2 := by
    rintro ⟨ι, hpo, hdir, _, hdec, ranks, f, hsys, ⟨e⟩⟩ idx
    let _ : PartialOrder ι := hpo; let _ : IsDirectedOrder ι := hdir; let _ : DecidableEq ι := hdec
    let _ : DirectedSystem (fun i ↦ Fin (ranks i idx) →₀ R) (fun i j h ↦ f i j h idx) := hsys idx
    exact Module.Flat.of_directLimit_linearEquiv (fun i j h ↦ f i j h idx) (e idx)
  tfae_finish

/-- Direct `iff` statement of the weighted `ℤ`-graded Govorov–Lazard theorem: a weighted
`ℤ`-graded `R`-module `M` is Day-convolution flat if and only if it is isomorphic in
`Discrete (ℕ × ℤ) ⥤ ModuleCat R` to a small filtered colimit of finitely generated free weighted
`ℤ`-graded `R`-modules. -/
theorem Module.Flat.iff_weightedGraded_lazard
    (M : ℕ × ℤ → Type u) [∀ idx, AddCommGroup (M idx)] [∀ idx, Module R (M idx)] :
    Module.IsDayConvolutionFlat R M ↔
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
        (D : J ⥤ Discrete (ℕ × ℤ) ⥤ ModuleCat.{u} R),
          (∀ j : J, Module.IsFiniteFreeGraded R (D.obj j)) ∧
            Nonempty (Limits.colimit D ≅ Discrete.functor fun idx ↦ ModuleCat.of R (M idx)) :=
  (Module.Flat.tfae_weightedGraded_lazard M).out 1 4

end GradedPredicatesAndTheorems

end GradedPresentations

section NonVacuityWitnesses

open CategoryTheory

/-- Positive witness on a nontrivial weighted `ℤ`-graded module for `Module.IsFiniteFreeGraded`. -/
theorem Module.exists_nontrivial_isFiniteFreeGraded :
    ∃ (F : Discrete (ℕ × ℤ) ⥤ ModuleCat.{0} ℤ) (_ : Nontrivial (F.obj ⟨(1, 2)⟩)),
      Module.IsFiniteFreeGraded ℤ F := by
  let P := Module.GradedFiniteFreePresentation.single ℤ (fun _ : ℕ × ℤ ↦ ℤ) (1, 2) 1
  refine ⟨(Module.GradedFiniteFreePresentation.diagram ℤ (ℕ × ℤ) (fun _ ↦ ℤ)).obj P, ?_,
    Module.GradedFiniteFreePresentation.isFiniteFreeGraded_diagram_obj P⟩
  refine ⟨(0 : Fin (P.ranks (1, 2)) →₀ ℤ),
    Module.GradedFiniteFreePresentation.singleGen ℤ (fun _ : ℕ × ℤ ↦ ℤ) (1, 2) 1, fun h ↦ ?_⟩
  change (0 : Fin (P.ranks (1, 2)) →₀ ℤ) =
    Module.GradedFiniteFreePresentation.singleGen ℤ (fun _ : ℕ × ℤ ↦ ℤ) (1, 2) 1 at h
  have h0 := congrArg (fun v : Fin (P.ranks (1, 2)) →₀ ℤ ↦
    v ⟨0, by simp [P, Module.GradedFiniteFreePresentation.single_ranks]⟩) h
  simp [Module.GradedFiniteFreePresentation.singleGen_def] at h0

/-- Negative non-tautology witness on a nontrivial weighted `ℤ`-graded module: the constant graded
`ℤ`-module `(w, i) ↦ ℤ` does not satisfy `Module.IsFiniteFreeGraded` because its support across
weights is infinite. -/
theorem Module.not_isFiniteFreeGraded_const_int :
    ¬ Module.IsFiniteFreeGraded ℤ (Discrete.functor fun _ : ℕ × ℤ ↦ ModuleCat.of ℤ ℤ) := by
  rintro ⟨ranks, ⟨e⟩⟩
  let n : ℕ := (ranks.support.image Prod.fst).sup id + 1
  have hmem : (n, (0 : ℤ)) ∉ ranks.support := fun hm ↦ by
    have hle : n ≤ (ranks.support.image Prod.fst).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hm)
    omega
  have hsub : Subsingleton (Fin (ranks (n, 0)) →₀ ℤ) := by
    rw [Finsupp.notMem_support_iff.mp hmem]; infer_instance
  let x₁ : ((Discrete.functor fun _ : ℕ × ℤ ↦ ModuleCat.of ℤ ℤ).obj ⟨(n, 0)⟩ : Type) := (1 : ℤ)
  let x₀ : ((Discrete.functor fun _ : ℕ × ℤ ↦ ModuleCat.of ℤ ℤ).obj ⟨(n, 0)⟩ : Type) := (0 : ℤ)
  exact Int.one_ne_zero ((e (n, 0)).injective (hsub.elim (e (n, 0) x₁) (e (n, 0) x₀)))

/-- Positive non-free flat weighted bigraded witness: the constant dyadic family
`(w, i) ↦ Localization.Away (2 : ℤ)` is Day-convolution flat over `ℤ`. -/
theorem Module.isDayConvolutionFlat_dyadicWeighted :
    Module.IsDayConvolutionFlat ℤ (fun _ : ℕ × ℤ ↦ Localization.Away (2 : ℤ)) :=
  (Module.isDayConvolutionFlat_iff_forall_flat _).mpr fun _ ↦
    Module.flat_int_localizationAway_two

/-- Negative non-tautology witness on a nontrivial weighted bigraded module: the torsion family
`(w, i) ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}` is not Day-convolution flat over `ℤ`. -/
theorem Module.not_isDayConvolutionFlat_torsionWeighted :
    ¬ Module.IsDayConvolutionFlat ℤ (fun _ : ℕ × ℤ ↦ ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  rw [Module.isDayConvolutionFlat_iff_forall_flat]; intro hall
  exact Module.not_flat_int_quot_two (hall (0, 0))

end NonVacuityWitnesses

end PaperLib

end
