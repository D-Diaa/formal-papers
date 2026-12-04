/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.Rank
public import PaperLib.GroupTheory.Semigroup.StarredGreen
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Group.ULift
import PaperLib.GroupTheory.Semigroup.QuasiIdeal

/-!
# Starred Ideals, Abundant Semigroups, and Inverse-Ideals

This module develops starred ideals, Fountain's chain characterization of the principal
$*$-ideal relation $\mathcal{J}^*$, abundant and $0$-${}^*$bisimple semigroups, inverse-ideals,
$\mathcal{R}$-triviality, and minimal-generating-set bounds for `Semigroup.rank`, proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Semigroup.IsLeftStarIdeal`, `PaperLib.Semigroup.IsRightStarIdeal`,
  `PaperLib.Semigroup.IsStarIdeal`, `PaperLib.Semigroup.principalStarIdeal`,
  `PaperLib.Semigroup.GreenJStar`, `PaperLib.Semigroup.StarIdealStep`: left, right, and
  two-sided $*$-ideals, principal $*$-ideals $J^*(a)$, and Fountain's starred ideal relation
  $\mathcal{J}^*$.
* `PaperLib.Semigroup.IsLeftAbundant`, `PaperLib.Semigroup.IsRightAbundant`,
  `PaperLib.Semigroup.IsAbundant`: semigroups in which every $\mathcal{L}^*$-class (resp.
  $\mathcal{R}^*$-class, resp. both) contains an idempotent.
* `PaperLib.Semigroup.IsZeroStarBisimple`: semigroups with an absorbing zero in which all nonzero
  elements lie in a single $\mathcal{D}^*$-class.
* `PaperLib.Semigroup.IsInverseIdeal`: subsemigroups $A \le S$ such that every $a \in A$ has an
  inner inverse $a' \in S$ with $a' a, a a' \in A$.
* `PaperLib.Semigroup.IsRTrivial`: $\mathcal{R}$-trivial semigroups.

## Main results

* `PaperLib.Semigroup.mem_principalStarIdeal_iff`: Fountain's finite-chain characterization of
  membership in `principalStarIdeal a`.
* `PaperLib.Semigroup.greenJStar_equivalence`, `PaperLib.Semigroup.GreenDStar.greenJStar`,
  `PaperLib.Semigroup.GreenJ.greenJStar`, `PaperLib.Semigroup.IsRegular.greenJStar_iff_greenJ`:
  equivalence and comparison properties of $\mathcal{J}^*$, collapsing to $\mathcal{J}$ in
  regular semigroups.
* `PaperLib.Semigroup.IsRegular.isAbundant`: every regular semigroup is abundant.
* `PaperLib.Semigroup.IsInverseIdeal.isAbundant`,
  `PaperLib.Semigroup.IsInverseIdeal.greenLStar_iff`,
  `PaperLib.Semigroup.IsInverseIdeal.greenRStar_iff`,
  `PaperLib.Semigroup.IsInverseIdeal.greenHStar_iff`: every inverse-ideal is abundant and its
  starred Green's relations coincide with the restrictions of the ambient Green's relations.
* `PaperLib.Semigroup.IsRTrivial.greenH_iff_greenR`,
  `PaperLib.Semigroup.IsRTrivial.greenD_iff_greenL`,
  `PaperLib.Semigroup.IsRTrivial.isRegularElem_iff_isIdempotentElem`: structural consequences of
  $\mathcal{R}$-triviality.
* `PaperLib.Semigroup.rank_le_of_closure_eq_top`,
  `PaperLib.Semigroup.le_rank_of_forall_closure_eq_top`,
  `PaperLib.Semigroup.rank_eq_of_minimal_lower_bound`: finite-generating-set bounds on
  `Semigroup.rank`.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`, ISBN 0-19-851194-9.
* P. M. Higgins, *Techniques of Semigroup Theory*, Oxford University Press, 1992,
  `doi:10.1093/oso/9780198535775.001.0001`, ISBN 978-0-19-853577-5.
* J. B. Fountain, *Adequate semigroups*, Proc. Edinburgh Math. Soc. **22** (1979), 113–125,
  `doi:10.1017/s0013091500016230`.
* J. B. Fountain, *Abundant semigroups*, Proc. London Math. Soc. (3) **44** (1982), 103–129,
  `doi:10.1112/plms/s3-44.1.103`.
* A. El-Qallali and J. B. Fountain, *Idempotent-connected abundant semigroups*, Proc. Roy. Soc.
  Edinburgh Sect. A **91** (1981), 79–90, `doi:10.1017/s0308210500012646`.
* M. V. Lawson, *The natural partial order on an abundant semigroup*, Proc. Edinburgh Math. Soc.
  **30** (1987), 169–186, `doi:10.1017/s001309150002825x`.

## Tags

semigroup theory, starred Green relations, abundant semigroup, inverse-ideal, R-trivial
-/

public section

universe u

open Semigroup

namespace PaperLib.Semigroup

private lemma isIdempotentElem_op {S : Type*} [Mul S] {e : S} (he : IsIdempotentElem e) :
    IsIdempotentElem (MulOpposite.op e) := by
  rw [isIdempotentElem_iff, ← MulOpposite.op_mul, he.eq]

private lemma isIdempotentElem_unop {S : Type*} [Mul S] {e : Sᵐᵒᵖ} (he : IsIdempotentElem e) :
    IsIdempotentElem e.unop := by
  rw [isIdempotentElem_iff, ← MulOpposite.unop_mul, he.eq]

/-! ### 1. Starred Ideals and $\mathcal{J}^*$ -/

section StarIdeals

variable {S : Type*} [Semigroup S]

/-- A subset $I \subseteq S$ is a *left $*$-ideal* if it is a left ideal closed under
$\mathcal{L}^*$-equivalence. -/
def IsLeftStarIdeal (I : Set S) : Prop :=
  (∀ s x, x ∈ I → s * x ∈ I) ∧ ∀ ⦃a b : S⦄, a ∈ I → GreenLStar a b → b ∈ I

/-- Characterization of `PaperLib.Semigroup.IsLeftStarIdeal`. -/
theorem isLeftStarIdeal_iff {I : Set S} :
    IsLeftStarIdeal I ↔
      (∀ s x, x ∈ I → s * x ∈ I) ∧ ∀ ⦃a b : S⦄, a ∈ I → GreenLStar a b → b ∈ I :=
  Iff.rfl

/-- A left $*$-ideal is closed under left multiplication. -/
theorem IsLeftStarIdeal.mul_mem_left {I : Set S} (hI : IsLeftStarIdeal I) (s : S) {x : S}
    (hx : x ∈ I) : s * x ∈ I :=
  hI.1 s x hx

/-- A left $*$-ideal is closed under $\mathcal{L}^*$-equivalence. -/
theorem IsLeftStarIdeal.mem_of_greenLStar {I : Set S} (hI : IsLeftStarIdeal I) {a b : S}
    (ha : a ∈ I) (hab : GreenLStar a b) : b ∈ I :=
  hI.2 ha hab

/-- A subset $I \subseteq S$ is a *right $*$-ideal* if it is a right ideal closed under
$\mathcal{R}^*$-equivalence. -/
def IsRightStarIdeal (I : Set S) : Prop :=
  (∀ x s, x ∈ I → x * s ∈ I) ∧ ∀ ⦃a b : S⦄, a ∈ I → GreenRStar a b → b ∈ I

/-- Characterization of `PaperLib.Semigroup.IsRightStarIdeal`. -/
theorem isRightStarIdeal_iff {I : Set S} :
    IsRightStarIdeal I ↔
      (∀ x s, x ∈ I → x * s ∈ I) ∧ ∀ ⦃a b : S⦄, a ∈ I → GreenRStar a b → b ∈ I :=
  Iff.rfl

/-- A right $*$-ideal is closed under right multiplication. -/
theorem IsRightStarIdeal.mul_mem_right {I : Set S} (hI : IsRightStarIdeal I) {x : S} (s : S)
    (hx : x ∈ I) : x * s ∈ I :=
  hI.1 x s hx

/-- A right $*$-ideal is closed under $\mathcal{R}^*$-equivalence. -/
theorem IsRightStarIdeal.mem_of_greenRStar {I : Set S} (hI : IsRightStarIdeal I) {a b : S}
    (ha : a ∈ I) (hab : GreenRStar a b) : b ∈ I :=
  hI.2 ha hab

/-- A subset $I \subseteq S$ is a *$*$-ideal* if it is both a left $*$-ideal and a right $*$-ideal.
-/
def IsStarIdeal (I : Set S) : Prop := IsLeftStarIdeal I ∧ IsRightStarIdeal I

/-- Characterization of `PaperLib.Semigroup.IsStarIdeal`. -/
theorem isStarIdeal_iff {I : Set S} :
    IsStarIdeal I ↔ IsLeftStarIdeal I ∧ IsRightStarIdeal I :=
  Iff.rfl

/-- Every $*$-ideal is a left $*$-ideal. -/
theorem IsStarIdeal.isLeftStarIdeal {I : Set S} (hI : IsStarIdeal I) : IsLeftStarIdeal I :=
  hI.1

/-- Every $*$-ideal is a right $*$-ideal. -/
theorem IsStarIdeal.isRightStarIdeal {I : Set S} (hI : IsStarIdeal I) : IsRightStarIdeal I :=
  hI.2

/-- Every $*$-ideal is a two-sided ideal of $S$. -/
theorem IsStarIdeal.isTwoSidedIdeal {I : Set S} (hI : IsStarIdeal I) : IsTwoSidedIdeal I :=
  ⟨hI.isLeftStarIdeal.1, hI.isRightStarIdeal.1⟩

/-- Arbitrary intersections of $*$-ideals are $*$-ideals. -/
theorem isStarIdeal_sInter {𝒞 : Set (Set S)} (h : ∀ I ∈ 𝒞, IsStarIdeal I) :
    IsStarIdeal (⋂₀ 𝒞) :=
  ⟨⟨fun s _ hx I hI ↦ (h I hI).isLeftStarIdeal.mul_mem_left s (hx I hI),
      fun _ _ ha hab I hI ↦ (h I hI).isLeftStarIdeal.mem_of_greenLStar (ha I hI) hab⟩,
    ⟨fun _ s hx I hI ↦ (h I hI).isRightStarIdeal.mul_mem_right s (hx I hI),
      fun _ _ ha hab I hI ↦ (h I hI).isRightStarIdeal.mem_of_greenRStar (ha I hI) hab⟩⟩

private lemma IsStarIdeal.mem_iff_of_greenDStar {I : Set S} (hI : IsStarIdeal I)
    {a b : S} (h : GreenDStar a b) : a ∈ I ↔ b ∈ I := by
  induction h with
  | rel _ _ hxy =>
    exact hxy.elim
      (fun hL ↦ ⟨fun hx ↦ hI.isLeftStarIdeal.mem_of_greenLStar hx hL,
        fun hy ↦ hI.isLeftStarIdeal.mem_of_greenLStar hy hL.symm⟩)
      (fun hR ↦ ⟨fun hx ↦ hI.isRightStarIdeal.mem_of_greenRStar hx hR,
        fun hy ↦ hI.isRightStarIdeal.mem_of_greenRStar hy hR.symm⟩)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The principal $*$-ideal $J^*(a)$ generated by $a \in S$, defined as the intersection of all
$*$-ideals containing $a$. -/
def principalStarIdeal (a : S) : Set S := ⋂₀ {I : Set S | IsStarIdeal I ∧ a ∈ I}

/-- Definitional unfolding of `PaperLib.Semigroup.principalStarIdeal`. -/
theorem principalStarIdeal_def (a : S) :
    principalStarIdeal a = ⋂₀ {I : Set S | IsStarIdeal I ∧ a ∈ I} := by
  rfl

/-- `principalStarIdeal a` is a $*$-ideal of $S$. -/
@[simp]
theorem isStarIdeal_principalStarIdeal (a : S) : IsStarIdeal (principalStarIdeal a) :=
  isStarIdeal_sInter fun _ hI ↦ hI.1

/-- Every element $a \in S$ belongs to `principalStarIdeal a`. -/
@[simp]
theorem mem_principalStarIdeal_self (a : S) : a ∈ principalStarIdeal a :=
  Set.mem_sInter.mpr fun _ hI ↦ hI.2

/-- `principalStarIdeal a` is the smallest $*$-ideal containing `a`. -/
theorem IsStarIdeal.principalStarIdeal_subset {I : Set S} (hI : IsStarIdeal I)
    {a : S} (ha : a ∈ I) : principalStarIdeal a ⊆ I :=
  Set.sInter_subset_of_mem ⟨hI, ha⟩

/-- Green's starred $\mathcal{J}^*$ relation $a \mathrel{\mathcal{J}^*} b$ on $S$:
$J^*(a) = J^*(b)$. -/
def GreenJStar (a b : S) : Prop := principalStarIdeal a = principalStarIdeal b

/-- Characterization of `PaperLib.Semigroup.GreenJStar` by equality of principal $*$-ideals. -/
theorem greenJStar_iff {a b : S} :
    GreenJStar a b ↔ principalStarIdeal a = principalStarIdeal b :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Semigroup.GreenJStar`. -/
@[simp, refl]
theorem GreenJStar.refl (a : S) : GreenJStar a a := greenJStar_iff.mpr rfl

/-- Symmetry of `PaperLib.Semigroup.GreenJStar`. -/
@[symm]
theorem GreenJStar.symm {a b : S} (h : GreenJStar a b) : GreenJStar b a :=
  greenJStar_iff.mpr (greenJStar_iff.mp h).symm

/-- Transitivity of `PaperLib.Semigroup.GreenJStar`. -/
theorem GreenJStar.trans {a b c : S} (hab : GreenJStar a b) (hbc : GreenJStar b c) :
    GreenJStar a c :=
  greenJStar_iff.mpr ((greenJStar_iff.mp hab).trans (greenJStar_iff.mp hbc))

/-- `PaperLib.Semigroup.GreenJStar` is an equivalence relation on $S$. -/
theorem greenJStar_equivalence : Equivalence (GreenJStar (S := S)) := ⟨.refl, .symm, .trans⟩

/-- One step in Fountain's chain characterization of principal $*$-ideals:
$b \mathrel{\mathcal{D}^*} c$ for some $c = x a y$ with $x, y \in S^1$. -/
def StarIdealStep (a b : S) : Prop :=
  ∃ x y : WithOne S, ∃ c : S, x * (a : WithOne S) * y = (c : WithOne S) ∧ GreenDStar b c

/-- Characterization of `PaperLib.Semigroup.StarIdealStep`. -/
theorem starIdealStep_iff {a b : S} :
    StarIdealStep a b ↔
      ∃ x y : WithOne S, ∃ c : S, x * (a : WithOne S) * y = (c : WithOne S) ∧ GreenDStar b c :=
  Iff.rfl

/-- Fountain's chain characterization of membership in `principalStarIdeal a`:
$b \in J^*(a)$ iff $b$ is reachable from $a$ by finite chains of `StarIdealStep`. -/
theorem mem_principalStarIdeal_iff {a b : S} :
    b ∈ principalStarIdeal a ↔ Relation.ReflTransGen StarIdealStep a b := by
  refine ⟨fun hb ↦ ?_, fun hab I ⟨hI, ha⟩ ↦ ?_⟩
  · let R : Set S := {z : S | Relation.ReflTransGen StarIdealStep a z}
    have hR : IsStarIdeal R :=
      ⟨⟨fun s x hx ↦ Relation.ReflTransGen.tail hx
          ⟨(s : WithOne S), 1, s * x, by rw [mul_one, WithOne.coe_mul], GreenDStar.refl _⟩,
        fun u _ hu huv ↦ Relation.ReflTransGen.tail hu
          ⟨1, 1, u, by rw [one_mul, mul_one], huv.symm.greenDStar⟩⟩,
       ⟨fun x s hx ↦ Relation.ReflTransGen.tail hx
          ⟨1, (s : WithOne S), x * s, by rw [one_mul, WithOne.coe_mul], GreenDStar.refl _⟩,
        fun u _ hu huv ↦ Relation.ReflTransGen.tail hu
          ⟨1, 1, u, by rw [one_mul, mul_one], GreenRStar.greenDStar huv.symm⟩⟩⟩
    exact hR.principalStarIdeal_subset Relation.ReflTransGen.refl hb
  · induction hab with
    | refl => exact ha
    | tail _ hstep ih =>
      obtain ⟨x, y, c, hxy, hbc⟩ := hstep
      exact (hI.mem_iff_of_greenDStar hbc).mpr
        (hI.isTwoSidedIdeal.twoSidedPrincipalIdeal_subset ih ⟨x, y, hxy⟩)

/-- `PaperLib.Semigroup.GreenDStar` implies `PaperLib.Semigroup.GreenJStar`. -/
theorem GreenDStar.greenJStar {a b : S} (h : GreenDStar a b) : GreenJStar a b := by
  have hsub : ∀ {u v : S}, GreenDStar u v → principalStarIdeal u ⊆ principalStarIdeal v :=
    fun huv ↦ (isStarIdeal_principalStarIdeal _).principalStarIdeal_subset
      (((isStarIdeal_principalStarIdeal _).mem_iff_of_greenDStar huv).mpr
        (mem_principalStarIdeal_self _))
  exact le_antisymm (hsub h) (hsub h.symm)

/-- Green's $\mathcal{J}$ relation is contained in $\mathcal{J}^*$. -/
theorem GreenJ.greenJStar {a b : S} (h : GreenJ a b) : GreenJStar a b := by
  obtain ⟨⟨x₁, y₁, h₁⟩, ⟨x₂, y₂, h₂⟩⟩ := greenJ_iff.mp h
  have ha : a ∈ principalStarIdeal b := mem_principalStarIdeal_iff.mpr
    (Relation.ReflTransGen.single ⟨x₁, y₁, a, h₁, GreenDStar.refl a⟩)
  have hb : b ∈ principalStarIdeal a := mem_principalStarIdeal_iff.mpr
    (Relation.ReflTransGen.single ⟨x₂, y₂, b, h₂, GreenDStar.refl b⟩)
  exact le_antisymm ((isStarIdeal_principalStarIdeal b).principalStarIdeal_subset ha)
    ((isStarIdeal_principalStarIdeal a).principalStarIdeal_subset hb)

/-- In any regular semigroup $S$, Green's relations $\mathcal{J}^*$ and $\mathcal{J}$ coincide. -/
theorem IsRegular.greenJStar_iff_greenJ (hS : IsRegular S) {a b : S} :
    GreenJStar a b ↔ GreenJ a b := by
  refine ⟨fun h ↦ ?_, GreenJ.greenJStar⟩
  have hstar : ∀ z : S, IsStarIdeal (twoSidedPrincipalIdeal z) := fun z ↦
    ⟨⟨fun s _ hx ↦ (isTwoSidedIdeal_twoSidedPrincipalIdeal z).1 s _ hx,
        fun _ _ ha hab ↦ ((greenLLE_iff_leftPrincipalIdeal_subset.mp
          ((IsRegular.greenLStar_iff_greenL hS).mp hab).2) (GreenLLE.refl _)).greenJLE.trans ha⟩,
      ⟨fun _ s hx ↦ (isTwoSidedIdeal_twoSidedPrincipalIdeal z).2 _ s hx,
        fun _ _ ha hab ↦ ((greenRLE_iff_rightPrincipalIdeal_subset.mp
          (hS.greenRStar_iff_greenR.mp hab).2) (GreenRLE.refl _)).greenJLE.trans ha⟩⟩
  exact greenJ_iff.mpr
    ⟨(hstar b).principalStarIdeal_subset (GreenJLE.refl b) (h ▸ mem_principalStarIdeal_self a),
     (hstar a).principalStarIdeal_subset (GreenJLE.refl a) (h ▸ mem_principalStarIdeal_self b)⟩

end StarIdeals

/-! ### 2. Abundant and $0$-${}^*$Bisimple Semigroups -/

section AbundantAndZeroStarBisimple

/-- A semigroup $S$ is *left abundant* if every $\mathcal{L}^*$-class contains an idempotent. -/
def IsLeftAbundant (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenLStar a e

/-- A semigroup $S$ is *right abundant* if every $\mathcal{R}^*$-class contains an idempotent. -/
def IsRightAbundant (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRStar a e

/-- A semigroup $S$ is *abundant* if it is both left abundant and right abundant. -/
def IsAbundant (S : Type*) [Semigroup S] : Prop := IsLeftAbundant S ∧ IsRightAbundant S

/-- A semigroup $S$ is *$0$-${}^*$bisimple* if it has a two-sided absorbing zero $z$, contains at
least one nonzero element, and all nonzero elements of $S$ lie in a single
$\mathcal{D}^*$-class. -/
def IsZeroStarBisimple (S : Type*) [Semigroup S] : Prop :=
  ∃ z : S, IsZeroElem z ∧ (∃ a : S, a ≠ z) ∧ ∀ a b : S, a ≠ z → b ≠ z → GreenDStar a b

variable {S : Type*} [Semigroup S]

/-- Characterization of `PaperLib.Semigroup.IsLeftAbundant`. -/
theorem isLeftAbundant_iff :
    IsLeftAbundant S ↔ ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenLStar a e :=
  Iff.rfl

/-- Every element of a left abundant semigroup is $\mathcal{L}^*$-related to an idempotent. -/
theorem IsLeftAbundant.exists_idempotent_greenLStar (hS : IsLeftAbundant S) (a : S) :
    ∃ e : S, IsIdempotentElem e ∧ GreenLStar a e :=
  hS a

/-- Characterization of `PaperLib.Semigroup.IsRightAbundant`. -/
theorem isRightAbundant_iff :
    IsRightAbundant S ↔ ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenRStar a e :=
  Iff.rfl

/-- Every element of a right abundant semigroup is $\mathcal{R}^*$-related to an idempotent. -/
theorem IsRightAbundant.exists_idempotent_greenRStar (hS : IsRightAbundant S) (a : S) :
    ∃ e : S, IsIdempotentElem e ∧ GreenRStar a e :=
  hS a

/-- Characterization of `PaperLib.Semigroup.IsAbundant`. -/
theorem isAbundant_iff :
    IsAbundant S ↔ IsLeftAbundant S ∧ IsRightAbundant S :=
  Iff.rfl

/-- Every abundant semigroup is left abundant. -/
theorem IsAbundant.isLeftAbundant (hS : IsAbundant S) : IsLeftAbundant S := hS.1

/-- Every abundant semigroup is right abundant. -/
theorem IsAbundant.isRightAbundant (hS : IsAbundant S) : IsRightAbundant S := hS.2

/-- Passing to `MulOpposite` swaps `IsLeftAbundant` and `IsRightAbundant`. -/
@[simp]
theorem isLeftAbundant_op_iff_isRightAbundant :
    IsLeftAbundant Sᵐᵒᵖ ↔ IsRightAbundant S :=
  ⟨fun h a ↦ let ⟨e, he, hae⟩ := h (MulOpposite.op a)
      ⟨e.unop, isIdempotentElem_unop he, greenLStar_op_iff_greenRStar.mp hae⟩,
    fun h a ↦ let ⟨e, he, hae⟩ := h a.unop
      ⟨MulOpposite.op e, isIdempotentElem_op he, greenLStar_op_iff_greenRStar.mpr hae⟩⟩

/-- Passing to `MulOpposite` swaps `IsRightAbundant` and `IsLeftAbundant`. -/
@[simp]
theorem isRightAbundant_op_iff_isLeftAbundant :
    IsRightAbundant Sᵐᵒᵖ ↔ IsLeftAbundant S :=
  ⟨fun h a ↦ let ⟨e, he, hae⟩ := h (MulOpposite.op a)
      ⟨e.unop, isIdempotentElem_unop he, greenRStar_op_iff_greenLStar.mp hae⟩,
    fun h a ↦ let ⟨e, he, hae⟩ := h a.unop
      ⟨MulOpposite.op e, isIdempotentElem_op he, greenRStar_op_iff_greenLStar.mpr hae⟩⟩

/-- Passing to `MulOpposite` preserves `IsAbundant`. -/
@[simp]
theorem isAbundant_op_iff : IsAbundant Sᵐᵒᵖ ↔ IsAbundant S :=
  (and_congr isLeftAbundant_op_iff_isRightAbundant
    isRightAbundant_op_iff_isLeftAbundant).trans and_comm

/-- Every regular semigroup is abundant. -/
theorem IsRegular.isAbundant (hS : IsRegular S) : IsAbundant S := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (Semigroup.isRegular_iff.mp hS a)
    exact ⟨x * a, isIdempotentElem_iff.mpr
        (by calc (x * a) * (x * a) = x * (a * x * a) := by simp only [mul_assoc]
          _ = x * a := by rw [hx.eq]),
      GreenL.greenLStar ⟨⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, hx.eq]⟩,
        greenLLE_mul_left x a⟩⟩
  · obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (Semigroup.isRegular_iff.mp hS a)
    exact ⟨a * x, isIdempotentElem_iff.mpr
        (by calc (a * x) * (a * x) = (a * x * a) * x := by simp only [mul_assoc]
          _ = a * x := by rw [hx.eq]),
      GreenR.greenRStar ⟨⟨a, by rw [← WithOne.coe_mul, hx.eq]⟩, greenRLE_mul_right a x⟩⟩

/-- Characterization of `PaperLib.Semigroup.IsZeroStarBisimple`. -/
theorem isZeroStarBisimple_iff :
    IsZeroStarBisimple S ↔
      ∃ z : S, IsZeroElem z ∧ (∃ a : S, a ≠ z) ∧ ∀ a b : S, a ≠ z → b ≠ z → GreenDStar a b :=
  Iff.rfl

/-- Every $0$-${}^*$bisimple semigroup with zero $z$ contains an element distinct from $z$. -/
theorem IsZeroStarBisimple.exists_ne (hS : IsZeroStarBisimple S)
    {z : S} (hz : IsZeroElem z) : ∃ a : S, a ≠ z := by
  obtain ⟨z', hz', hne, _⟩ := hS
  obtain rfl := hz.unique hz'
  exact hne

/-- In a $0$-${}^*$bisimple semigroup with zero $z$, any two elements distinct from $z$ are
$\mathcal{D}^*$-related. -/
theorem IsZeroStarBisimple.greenDStar_of_ne (hS : IsZeroStarBisimple S)
    {z a b : S} (hz : IsZeroElem z) (ha : a ≠ z) (hb : b ≠ z) : GreenDStar a b := by
  obtain ⟨z', hz', _, hD⟩ := hS
  obtain rfl := hz.unique hz'
  exact hD a b ha hb

end AbundantAndZeroStarBisimple

/-! ### 3. Inverse-Ideals -/

section InverseIdeals

variable {S : Type*} [Semigroup S]

/-- A subsemigroup $A \le S$ is an *inverse-ideal* of $S$ if every $a \in A$ admits an inner
inverse $a' \in S$ ($a a' a = a$) with $a' a \in A$ and $a a' \in A$. -/
def IsInverseIdeal (A : Subsemigroup S) : Prop :=
  ∀ a ∈ A, ∃ a' : S, a * a' * a = a ∧ a' * a ∈ A ∧ a * a' ∈ A

/-- Characterization of `PaperLib.Semigroup.IsInverseIdeal`. -/
theorem isInverseIdeal_iff {A : Subsemigroup S} :
    IsInverseIdeal A ↔ ∀ a ∈ A, ∃ a' : S, a * a' * a = a ∧ a' * a ∈ A ∧ a * a' ∈ A :=
  Iff.rfl

/-- Every element of an inverse-ideal admits an inner inverse whose left and right idempotent
products stay inside the subsemigroup. -/
theorem IsInverseIdeal.exists_innerInverse {A : Subsemigroup S} (hA : IsInverseIdeal A)
    {a : S} (ha : a ∈ A) : ∃ a' : S, a * a' * a = a ∧ a' * a ∈ A ∧ a * a' ∈ A :=
  hA a ha

private lemma IsInverseIdeal.exists_idempotent_greenLStar {A : Subsemigroup S}
    (hA : IsInverseIdeal A) (a : A) :
    ∃ e : A, IsIdempotentElem e ∧ GreenLStar a e := by
  obtain ⟨a', ha1, haL, _⟩ := hA.exists_innerInverse a.2
  let e : A := ⟨a' * a.1, haL⟩
  have he : IsIdempotentElem e := isIdempotentElem_iff.mpr <| Subtype.ext <| by
    calc (a' * a.1) * (a' * a.1) = a' * (a.1 * a' * a.1) := by simp only [mul_assoc]
      _ = a' * a.1 := by rw [ha1]
  refine ⟨e, he, (greenLStar_idempotent_iff he).mpr
    ⟨Subtype.ext (by simpa [e, mul_assoc] using ha1), fun x y hxy ↦ ?_⟩⟩
  cases x <;> cases y
  · rfl
  · rename_i v
    have h1 : a.1 = a.1 * v.1 :=
      Subtype.ext_iff.mp (WithOne.coe_inj.mp ((mul_one _).symm.trans hxy))
    exact (mul_one _).trans (congrArg WithOne.coe <| Subtype.ext <|
      by change a' * a.1 = (a' * a.1) * v.1; rw [mul_assoc, ← h1])
  · rename_i u
    have h1 : a.1 * u.1 = a.1 := Subtype.ext_iff.mp (WithOne.coe_inj.mp (hxy.trans (mul_one _)))
    exact (congrArg WithOne.coe <| Subtype.ext <|
      by change (a' * a.1) * u.1 = a' * a.1; rw [mul_assoc, h1]).trans (mul_one _).symm
  · rename_i u v
    have h1 : a.1 * u.1 = a.1 * v.1 := Subtype.ext_iff.mp (WithOne.coe_inj.mp hxy)
    exact congrArg WithOne.coe <| Subtype.ext <|
      by change (a' * a.1) * u.1 = (a' * a.1) * v.1; rw [mul_assoc, mul_assoc, h1]

/-- For an inverse-ideal $A \le S$, Green's $\mathcal{L}^*$ relation on $A$ coincides with the
restriction of Green's $\mathcal{L}$ relation on $S$. -/
theorem IsInverseIdeal.greenLStar_iff {A : Subsemigroup S} (hA : IsInverseIdeal A) {a b : A} :
    GreenLStar a b ↔ GreenL (a : S) (b : S) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    greenLStar_of_injective_map (f := MulMemClass.subtype A) Subtype.coe_injective
      (GreenL.greenLStar h)⟩
  have hle : ∀ {u v : A}, GreenLStar u v → GreenLLE (v : S) (u : S) := fun {u v} huv ↦ by
    obtain ⟨u', hu1, huL, _⟩ := hA.exists_innerInverse u.2
    let e : A := ⟨u' * u.1, huL⟩
    have heu : (u : WithOne A) * 1 = (u : WithOne A) * (e : WithOne A) := by
      rw [mul_one, ← WithOne.coe_mul]
      exact congrArg WithOne.coe <| Subtype.ext (by simpa [e, mul_assoc] using hu1.symm)
    have hev := Subtype.ext_iff.mp
      (WithOne.coe_inj.mp
        ((mul_one _).symm.trans ((PaperLib.Semigroup.greenLStar_iff.mp huv 1 e).mp heu)))
    exact ⟨((v.1 * u' : S) : WithOne S), by
      rw [← WithOne.coe_mul, mul_assoc]; exact congrArg WithOne.coe hev.symm⟩
  exact greenL_iff.mpr ⟨hle h.symm, hle h⟩

private def mulEquivOpSubsemigroup (A : Subsemigroup S) : Aᵐᵒᵖ ≃* A.op where
  toFun x := ⟨MulOpposite.op x.unop.1, Subsemigroup.mem_op.mpr x.unop.2⟩
  invFun y := MulOpposite.op ⟨y.1.unop, Subsemigroup.mem_op.mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma IsInverseIdeal.op {A : Subsemigroup S} (hA : IsInverseIdeal A) :
    IsInverseIdeal A.op := fun x hx ↦ by
  obtain ⟨a', ha1, haL, haR⟩ := hA.exists_innerInverse (Subsemigroup.mem_op.mp hx)
  refine ⟨MulOpposite.op a', MulOpposite.unop_injective
      (by simpa [mul_assoc] using ha1), ?_, ?_⟩
  · simpa [Subsemigroup.mem_op] using haR
  · simpa [Subsemigroup.mem_op] using haL

/-- For an inverse-ideal $A \le S$, Green's $\mathcal{R}^*$ relation on $A$ coincides with the
restriction of Green's $\mathcal{R}$ relation on $S$. -/
theorem IsInverseIdeal.greenRStar_iff {A : Subsemigroup S} (hA : IsInverseIdeal A) {a b : A} :
    GreenRStar a b ↔ GreenR (a : S) (b : S) := by
  let e := mulEquivOpSubsemigroup A
  rw [← greenLStar_op_iff_greenRStar, ← PaperLib.MulEquiv.greenLStar_iff e]
  exact hA.op.greenLStar_iff.trans (greenL_op_iff_greenR (a := (a : S)) (b := (b : S)))

/-- For an inverse-ideal $A \le S$, Green's $\mathcal{H}^*$ relation on $A$ coincides with the
restriction of Green's $\mathcal{H}$ relation on $S$. -/
theorem IsInverseIdeal.greenHStar_iff {A : Subsemigroup S} (hA : IsInverseIdeal A) {a b : A} :
    GreenHStar a b ↔ GreenH (a : S) (b : S) :=
  PaperLib.Semigroup.greenHStar_iff.trans
    ((and_congr hA.greenLStar_iff hA.greenRStar_iff).trans greenH_iff.symm)

/-- Every inverse-ideal of a semigroup is an abundant semigroup. -/
theorem IsInverseIdeal.isAbundant {A : Subsemigroup S} (hA : IsInverseIdeal A) :
    IsAbundant A := by
  refine ⟨hA.exists_idempotent_greenLStar, ?_⟩
  rw [← isLeftAbundant_op_iff_isRightAbundant]
  let e := mulEquivOpSubsemigroup A
  intro x
  obtain ⟨f, hf, hxf⟩ := hA.op.exists_idempotent_greenLStar (e x)
  exact ⟨e.symm f, isIdempotentElem_iff.mpr (by rw [← map_mul, hf.eq]),
    (PaperLib.MulEquiv.greenLStar_iff e).mp (by simpa only [MulEquiv.apply_symm_apply] using hxf)⟩

end InverseIdeals

/-! ### 4. $\mathcal{R}$-Triviality and Semigroup Rank -/

section RTrivialAndRank

/-- A semigroup $S$ is *$\mathcal{R}$-trivial* if $a \mathrel{\mathcal{R}} b \implies a = b$ for
all $a, b \in S$. -/
def IsRTrivial (S : Type*) [Semigroup S] : Prop := ∀ ⦃a b : S⦄, GreenR a b → a = b

variable {S : Type*} [Semigroup S]

/-- Characterization of `PaperLib.Semigroup.IsRTrivial`. -/
theorem isRTrivial_iff :
    IsRTrivial S ↔ ∀ ⦃a b : S⦄, GreenR a b → a = b :=
  Iff.rfl

/-- In an $\mathcal{R}$-trivial semigroup, $\mathcal{R}$-related elements are equal. -/
theorem IsRTrivial.eq_of_greenR (hS : IsRTrivial S) {a b : S} (h : GreenR a b) : a = b :=
  hS h

/-- In an $\mathcal{R}$-trivial semigroup, Green's $\mathcal{H}$ and $\mathcal{R}$ relations
coincide. -/
theorem IsRTrivial.greenH_iff_greenR (hS : IsRTrivial S) {a b : S} :
    GreenH a b ↔ GreenR a b :=
  ⟨GreenH.greenR, fun h ↦ (hS.eq_of_greenR h) ▸ GreenH.refl b⟩

/-- In an $\mathcal{R}$-trivial semigroup, Green's $\mathcal{D}$ and $\mathcal{L}$ relations
coincide. -/
theorem IsRTrivial.greenD_iff_greenL (hS : IsRTrivial S) {a b : S} :
    GreenD a b ↔ GreenL a b :=
  ⟨fun h ↦ let ⟨_, hac, hcb⟩ := greenD_iff.mp h; (hS.eq_of_greenR hcb) ▸ hac, GreenL.greenD⟩

/-- In an $\mathcal{R}$-trivial semigroup, an element is von Neumann regular if and only if it is
idempotent. -/
theorem IsRTrivial.isRegularElem_iff_isIdempotentElem (hS : IsRTrivial S) {a : S} :
    IsVonNeumannRegularElem a ↔ IsIdempotentElem a := by
  refine ⟨fun ha ↦ ?_, IsIdempotentElem.isVonNeumannRegularElem⟩
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp ha
  have hax : a = a * x :=
    hS.eq_of_greenR (greenR_iff.mpr ⟨⟨a, by rw [← WithOne.coe_mul, hx]⟩, greenRLE_mul_right a x⟩)
  exact isIdempotentElem_iff.mpr (by calc a * a = (a * x) * a := by rw [← hax]
    _ = a := hx)

/-- Every subsemigroup of an $\mathcal{R}$-trivial semigroup is $\mathcal{R}$-trivial. -/
theorem IsRTrivial.subsemigroup (hS : IsRTrivial S) (T : Subsemigroup S) : IsRTrivial T :=
  fun _ _ h ↦ Subtype.ext (hS.eq_of_greenR (h.map (MulMemClass.subtype T)))

/-- Any finite generating set $T$ of $S$ bounds `Semigroup.rank S` from above by `T.card`. -/
theorem rank_le_of_closure_eq_top {T : Finset S}
    (hT : Subsemigroup.closure (T : Set S) = ⊤) : rank S ≤ T.card :=
  rank_le hT

/-- In a finitely generated semigroup, any lower bound on finite generating set cardinalities
bounds `Semigroup.rank S` from below. -/
theorem le_rank_of_forall_closure_eq_top [IsMulFG S] {m : ℕ}
    (hm : ∀ T : Finset S, Subsemigroup.closure (T : Set S) = ⊤ → m ≤ T.card) :
    m ≤ rank S := by
  obtain ⟨T₀, hT₀⟩ := exists_of_isMulFG (M := S)
  exact le_csInf ⟨T₀.card, T₀, rfl, hT₀⟩ fun _ ⟨T, hcard, hT⟩ ↦ hcard ▸ hm T hT

/-- If a finite generating set $T$ has minimal cardinality among all finite generating sets of $S$,
then `Semigroup.rank S = T.card`. -/
theorem rank_eq_of_minimal_lower_bound {T : Finset S}
    (hT : Subsemigroup.closure (T : Set S) = ⊤)
    (hm : ∀ U : Finset S, Subsemigroup.closure (U : Set S) = ⊤ → T.card ≤ U.card) :
    rank S = T.card := by
  have : IsMulFG S := isMulFG_iff.mpr ⟨T, hT⟩
  exact le_antisymm (rank_le_of_closure_eq_top hT) (le_rank_of_forall_closure_eq_top hm)

end RTrivialAndRank

/-! ### 5. Concrete Examples and Separation Witnesses -/

section Witnesses

/-- The multiplicative monoid `Multiplicative ℕ` is an abundant semigroup. -/
theorem isAbundant_multiplicative_nat : IsAbundant (Multiplicative ℕ) := by
  refine ⟨fun a ↦ ⟨1, IsIdempotentElem.one, ?_⟩, fun a ↦ ⟨1, IsIdempotentElem.one, ?_⟩⟩
  · rw [greenLStar_monoid_iff]; intro x y; simp only [mul_left_cancel_iff]
  · rw [greenRStar_monoid_iff]; intro x y; simp only [mul_right_cancel_iff]

/-- Every right-zero semigroup `RightZeroSemigroup α` is regular. -/
theorem isRegular_rightZeroSemigroup (α : Type*) : IsRegular (RightZeroSemigroup α) := by
  rw [Semigroup.isRegular_iff]
  intro a
  exact isVonNeumannRegularElem_iff.mpr ⟨a, rfl⟩

/-- The two-element right-zero semigroup `RightZeroSemigroup (Fin 2)` is not
$\mathcal{R}$-trivial. -/
theorem not_isRTrivial_rightZeroSemigroup : ¬ IsRTrivial (RightZeroSemigroup (Fin 2)) := by
  intro hR
  have h01 : GreenR (⟨0⟩ : RightZeroSemigroup (Fin 2)) ⟨1⟩ :=
    greenR_iff.mpr ⟨⟨((⟨0⟩ : RightZeroSemigroup (Fin 2)) : WithOne _), rfl⟩,
      ⟨((⟨1⟩ : RightZeroSemigroup (Fin 2)) : WithOne _), rfl⟩⟩
  exact absurd (congrArg RightZeroSemigroup.val (hR.eq_of_greenR h01)) Fin.zero_ne_one

private lemma isAbundant_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsAbundant S) : IsAbundant T := by
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨f, hf, hbf⟩ := hS.isLeftAbundant (e.symm b)
    exact ⟨e f, isIdempotentElem_iff.mpr (by rw [← map_mul, hf.eq]),
      (PaperLib.MulEquiv.greenLStar_iff e.symm (a := b) (b := e f)).mp
        (by rwa [e.symm_apply_apply])⟩
  · obtain ⟨f, hf, hbf⟩ := hS.isRightAbundant (e.symm b)
    exact ⟨e f, isIdempotentElem_iff.mpr (by rw [← map_mul, hf.eq]),
      (e.symm.greenRStar_iff (a := b) (b := e f)).mp (by rwa [e.symm_apply_apply])⟩

private lemma mulEquiv_isAbundant {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsAbundant S ↔ IsAbundant T :=
  ⟨isAbundant_of_mulEquiv e, isAbundant_of_mulEquiv e.symm⟩

private lemma mulEquiv_isRegular {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsRegular S ↔ IsRegular T := by
  simp only [Semigroup.isRegular_iff, isVonNeumannRegularElem_iff, isInnerInverse_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (e.symm b)
    exact ⟨e x, e.symm.injective (by simp only [map_mul, e.symm_apply_apply, hx])⟩
  · obtain ⟨y, hy⟩ := h (e a)
    exact ⟨e.symm y, e.injective (by simp only [map_mul, e.apply_symm_apply, hy])⟩

private lemma mulEquiv_isRTrivial {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    IsRTrivial S ↔ IsRTrivial T :=
  ⟨fun h _ _ hab ↦ e.symm.injective (h.eq_of_greenR (hab.map e.symm.toMulHom)),
    fun h _ _ hab ↦ e.injective (h.eq_of_greenR (hab.map e.toMulHom))⟩

private theorem exists_nontrivial_abundant_and_rTrivial_witnesses :
    (∃ (S : Type u) (hS : Semigroup S),
        Nontrivial S ∧ @IsAbundant S hS ∧ ¬ @IsRegular S hS) ∧
      (∃ (S : Type u) (hS : Semigroup S),
        Nontrivial S ∧ @IsRegular S hS ∧ @IsAbundant S hS ∧ ¬ @IsRTrivial S hS) :=
  ⟨⟨ULift.{u} (Multiplicative ℕ), inferInstance, inferInstance,
      (mulEquiv_isAbundant MulEquiv.ulift).mpr isAbundant_multiplicative_nat,
      fun h ↦ not_isRegular_multiplicative_nat ((mulEquiv_isRegular MulEquiv.ulift).mp h)⟩,
    ⟨ULift.{u} (RightZeroSemigroup (Fin 2)), inferInstance, inferInstance,
      (mulEquiv_isRegular MulEquiv.ulift).mpr (isRegular_rightZeroSemigroup (Fin 2)),
      (mulEquiv_isAbundant MulEquiv.ulift).mpr
        (IsRegular.isAbundant (isRegular_rightZeroSemigroup (Fin 2))),
      fun h ↦ not_isRTrivial_rightZeroSemigroup ((mulEquiv_isRTrivial MulEquiv.ulift).mp h)⟩⟩

end Witnesses

end PaperLib.Semigroup
