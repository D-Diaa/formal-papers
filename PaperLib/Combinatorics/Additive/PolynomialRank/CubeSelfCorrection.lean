/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.Basic

import Mathlib.Data.ZMod.Basic

/-!
# Boolean-Cube Möbius Inversion and Self-Correction over Prime Fields

This module develops Möbius inversion on Boolean cubes `Finset (Fin K)` with values in
`Fin M → ZMod p` and self-correction of functions whose alternating cube sums vanish on almost all
degree-bounded cubes.

## Main definitions

* `PaperLib.Combinatorics.PolynomialRank.mobiusCube`,
  `PaperLib.Combinatorics.PolynomialRank.evalMobiusCube`: Möbius transform and inverse on
  `Finset (Fin K) → Fin M → ZMod p`.
* `PaperLib.Combinatorics.PolynomialRank.IsDegCube`: predicate that every coordinate `j` of a cube
  `y : Finset (Fin K) → Fin M → ZMod p` has Boolean degree at most `d j`.
* `PaperLib.Combinatorics.PolynomialRank.DegCubeCoeff`,
  `PaperLib.Combinatorics.PolynomialRank.cubeOfCoeff`,
  `PaperLib.Combinatorics.PolynomialRank.degCubeEquiv`: coefficient parametrization of
  degree-bounded Boolean cubes.
* `PaperLib.Combinatorics.PolynomialRank.altCubeSum`: alternating sum
  `∑ I, (-1)^#I * G (y I)` on a Boolean cube.

## Main results

* `PaperLib.Combinatorics.PolynomialRank.evalMobiusCube_mobiusCube`,
  `PaperLib.Combinatorics.PolynomialRank.mobiusCube_evalMobiusCube`: Möbius inversion on Boolean
  cubes.
* `PaperLib.Combinatorics.PolynomialRank.exists_degCube_selfCorrection`: Rubinfeld–Sudan /
  Kaufman–Lovett self-correction on degree-bounded cubes.

## References

* T. Kaufman and S. Lovett, *Worst case to average case reductions for polynomials*, Proc. 49th
  Annual IEEE Symposium on Foundations of Computer Science (FOCS 2008), 166–175,
  doi:10.1109/FOCS.2008.17.
* B. Green and T. Tao, *The distribution of polynomials over finite fields, with applications to
  the Gowers norms*, Contrib. Discrete Math. 4(2) (2009), 1–36,
  doi:10.11575/cdm.v4i2.62086.

## Tags

Boolean cube, Möbius inversion, self-correction, ZMod
-/

public section

open Finset

namespace PaperLib.Combinatorics.PolynomialRank

section MobiusCube

variable {p M K : ℕ}

/-- Möbius transform on the Boolean cube `Finset (Fin K)` with values in `Fin M → ZMod p`. -/
@[expose]
def mobiusCube (y : Finset (Fin K) → Fin M → ZMod p) (J : Finset (Fin K)) (j : Fin M) : ZMod p :=
  ∑ I ∈ J.powerset, (-1 : ZMod p) ^ (#J - #I) * y I j

/-- Explicit formula for `mobiusCube`. -/
theorem mobiusCube_apply (y : Finset (Fin K) → Fin M → ZMod p) (J : Finset (Fin K)) (j : Fin M) :
    mobiusCube y J j = ∑ I ∈ J.powerset, (-1 : ZMod p) ^ (#J - #I) * y I j := rfl

/-- Inverse Möbius evaluation on the Boolean cube `Finset (Fin K)`. -/
@[expose]
def evalMobiusCube (c : Finset (Fin K) → Fin M → ZMod p) (I : Finset (Fin K)) (j : Fin M) :
    ZMod p :=
  ∑ J ∈ I.powerset, c J j

/-- Explicit formula for `evalMobiusCube`. -/
theorem evalMobiusCube_apply (c : Finset (Fin K) → Fin M → ZMod p) (I : Finset (Fin K))
    (j : Fin M) :
    evalMobiusCube c I j = ∑ J ∈ I.powerset, c J j := rfl

/-- Alternating sum `∑ I : Finset (Fin K), (-1)^#I * G (y I)` on a Boolean cube. -/
@[expose]
def altCubeSum (G : (Fin M → ZMod p) → ZMod p) (y : Finset (Fin K) → Fin M → ZMod p) : ZMod p :=
  ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (y I)

/-- Explicit formula for `altCubeSum`. -/
theorem altCubeSum_apply (G : (Fin M → ZMod p) → ZMod p)
    (y : Finset (Fin K) → Fin M → ZMod p) :
    altCubeSum G y = ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (y I) := rfl

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ T ∈ S.powerset, (-1 : ZMod p) ^ #T = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte]
    have hprod : ∑ T ∈ S.powerset, (-1 : ZMod p) ^ #T = ∏ _x ∈ S, ((-1 : ZMod p) + 1) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp
    rw [hprod, neg_add_cancel]
    exact Finset.prod_eq_zero (Finset.nonempty_iff_ne_empty.mpr hS).choose_spec rfl

private lemma sum_filter_subset_neg_one_pow {α : Type*} [DecidableEq α]
    {A I : Finset α} (hAI : A ⊆ I) :
    ∑ J ∈ I.powerset with A ⊆ J, (-1 : ZMod p) ^ (#J - #A) = if A = I then 1 else 0 := by
  have hbij :
      ∑ J ∈ I.powerset with A ⊆ J, (-1 : ZMod p) ^ (#J - #A) =
        ∑ T ∈ (I \ A).powerset, (-1 : ZMod p) ^ #T := by
    refine Finset.sum_bij (fun J _ ↦ J \ A) (fun J hJ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ h ↦ ?_)
      (fun T hT ↦ ?_) (fun J hJ ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hJ.1 Subset.rfl)
    · rw [Finset.mem_filter] at hJ₁ hJ₂
      calc J₁ = (J₁ \ A) ∪ A := (Finset.sdiff_union_of_subset hJ₁.2).symm
        _ = (J₂ \ A) ∪ A := by rw [h]
        _ = J₂ := Finset.sdiff_union_of_subset hJ₂.2
    · rw [Finset.mem_powerset] at hT
      refine ⟨T ∪ A, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hT.trans Finset.sdiff_subset) hAI, Finset.subset_union_right⟩
      · exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint)
    · rw [Finset.mem_filter] at hJ
      rw [Finset.card_sdiff_of_subset hJ.2]
  rw [hbij, sum_powerset_neg_one_pow]
  by_cases h : A = I
  · subst h; simp
  · have hne : I \ A ≠ ∅ := by
      intro hemp
      exact h (Subset.antisymm hAI (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [h, hne]

/-- Möbius inversion on Boolean cubes: `evalMobiusCube (mobiusCube y) = y`. -/
@[simp]
theorem evalMobiusCube_mobiusCube (y : Finset (Fin K) → Fin M → ZMod p)
    (I : Finset (Fin K)) (j : Fin M) :
    evalMobiusCube (mobiusCube y) I j = y I j := by
  simp only [evalMobiusCube, mobiusCube]
  have hrewrite (J : Finset (Fin K)) (hJ : J ∈ I.powerset) :
      ∑ A ∈ J.powerset, (-1 : ZMod p) ^ (#J - #A) * y A j =
        ∑ A ∈ I.powerset, if A ⊆ J then (-1 : ZMod p) ^ (#J - #A) * y A j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hAJ ↦ ⟨hAJ.trans (Finset.mem_powerset.mp hJ), hAJ⟩, fun h ↦ h.2⟩
  have hswap :
      ∑ J ∈ I.powerset, ∑ A ∈ J.powerset, (-1 : ZMod p) ^ (#J - #A) * y A j =
        ∑ A ∈ I.powerset, (∑ J ∈ I.powerset with A ⊆ J, (-1 : ZMod p) ^ (#J - #A)) * y A j := by
    calc ∑ J ∈ I.powerset, ∑ A ∈ J.powerset, (-1 : ZMod p) ^ (#J - #A) * y A j
        = ∑ J ∈ I.powerset, ∑ A ∈ I.powerset,
            if A ⊆ J then (-1 : ZMod p) ^ (#J - #A) * y A j else 0 :=
          Finset.sum_congr rfl fun J hJ ↦ hrewrite J hJ
      _ = ∑ A ∈ I.powerset, ∑ J ∈ I.powerset,
            if A ⊆ J then (-1 : ZMod p) ^ (#J - #A) * y A j else 0 := Finset.sum_comm
      _ = ∑ A ∈ I.powerset, ∑ J ∈ I.powerset with A ⊆ J,
            (-1 : ZMod p) ^ (#J - #A) * y A j :=
          Finset.sum_congr rfl fun A _ ↦ (Finset.sum_filter _ _).symm
      _ = ∑ A ∈ I.powerset, (∑ J ∈ I.powerset with A ⊆ J, (-1 : ZMod p) ^ (#J - #A)) * y A j := by
          simp_rw [Finset.sum_mul]
  rw [hswap]
  have hterm (A : Finset (Fin K)) (hA : A ∈ I.powerset) :
      (∑ J ∈ I.powerset with A ⊆ J, (-1 : ZMod p) ^ (#J - #A)) * y A j =
        if A = I then y I j else 0 := by
    rw [sum_filter_subset_neg_one_pow (Finset.mem_powerset.mp hA)]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' I.powerset I]
  simp

/-- Dual Möbius inversion on Boolean cubes: `mobiusCube (evalMobiusCube c) = c`. -/
@[simp]
theorem mobiusCube_evalMobiusCube (c : Finset (Fin K) → Fin M → ZMod p)
    (J : Finset (Fin K)) (j : Fin M) :
    mobiusCube (evalMobiusCube c) J j = c J j := by
  simp only [mobiusCube, evalMobiusCube]
  have hrewrite (I : Finset (Fin K)) (hI : I ∈ J.powerset) :
      ∑ A ∈ I.powerset, (-1 : ZMod p) ^ (#J - #I) * c A j =
        ∑ A ∈ J.powerset, if A ⊆ I then (-1 : ZMod p) ^ (#J - #I) * c A j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hAI ↦ ⟨hAI.trans (Finset.mem_powerset.mp hI), hAI⟩, fun h ↦ h.2⟩
  have hswap :
      ∑ I ∈ J.powerset, (-1 : ZMod p) ^ (#J - #I) * ∑ A ∈ I.powerset, c A j =
        ∑ A ∈ J.powerset, (∑ I ∈ J.powerset with A ⊆ I, (-1 : ZMod p) ^ (#J - #I)) * c A j := by
    simp_rw [Finset.mul_sum]
    calc ∑ I ∈ J.powerset, ∑ A ∈ I.powerset, (-1 : ZMod p) ^ (#J - #I) * c A j
        = ∑ I ∈ J.powerset, ∑ A ∈ J.powerset,
            if A ⊆ I then (-1 : ZMod p) ^ (#J - #I) * c A j else 0 :=
          Finset.sum_congr rfl fun I hI ↦ hrewrite I hI
      _ = ∑ A ∈ J.powerset, ∑ I ∈ J.powerset,
            if A ⊆ I then (-1 : ZMod p) ^ (#J - #I) * c A j else 0 := Finset.sum_comm
      _ = ∑ A ∈ J.powerset, ∑ I ∈ J.powerset with A ⊆ I,
            (-1 : ZMod p) ^ (#J - #I) * c A j :=
          Finset.sum_congr rfl fun A _ ↦ (Finset.sum_filter _ _).symm
      _ = ∑ A ∈ J.powerset, (∑ I ∈ J.powerset with A ⊆ I, (-1 : ZMod p) ^ (#J - #I)) * c A j := by
          simp_rw [Finset.sum_mul]
  rw [hswap]
  have hinner (A : Finset (Fin K)) (hA : A ∈ J.powerset) :
      ∑ I ∈ J.powerset with A ⊆ I, (-1 : ZMod p) ^ (#J - #I) = if A = J then 1 else 0 := by
    have hAJ : A ⊆ J := Finset.mem_powerset.mp hA
    have hbij :
        ∑ I ∈ J.powerset with A ⊆ I, (-1 : ZMod p) ^ (#J - #I) =
          ∑ T ∈ (J \ A).powerset, (-1 : ZMod p) ^ #T := by
      refine Finset.sum_bij (fun I _ ↦ J \ I) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ h ↦ ?_)
        (fun T hT ↦ ?_) (fun I hI ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_powerset] at hI
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl hI.2)
      · rw [Finset.mem_filter, Finset.mem_powerset] at hI₁ hI₂
        rw [← Finset.sdiff_sdiff_eq_self hI₁.1, ← Finset.sdiff_sdiff_eq_self hI₂.1, h]
      · rw [Finset.mem_powerset] at hT
        refine ⟨J \ T, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.sdiff_subset, Finset.subset_sdiff.mpr
            ⟨hAJ, Finset.disjoint_of_subset_right hT Finset.sdiff_disjoint.symm⟩⟩
        · exact Finset.sdiff_sdiff_eq_self (hT.trans Finset.sdiff_subset)
      · rw [Finset.mem_filter, Finset.mem_powerset] at hI
        rw [Finset.card_sdiff_of_subset hI.1]
    rw [hbij, sum_powerset_neg_one_pow]
    by_cases h : A = J
    · subst h; simp
    · have hne : J \ A ≠ ∅ := by
        intro hemp
        exact h (Subset.antisymm hAJ (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [h, hne]
  have hterm (A : Finset (Fin K)) (hA : A ∈ J.powerset) :
      (∑ I ∈ J.powerset with A ⊆ I, (-1 : ZMod p) ^ (#J - #I)) * c A j =
        if A = J then c J j else 0 := by
    rw [hinner A hA]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' J.powerset J]
  simp

/-- Predicate that a Boolean cube `y : Finset (Fin K) → Fin M → ZMod p` has Boolean degree at most
`d j` in coordinate `j`. -/
@[expose]
def IsDegCube (d : Fin M → ℕ) (y : Finset (Fin K) → Fin M → ZMod p) : Prop :=
  ∀ (j : Fin M) (J : Finset (Fin K)), d j < #J → mobiusCube y J j = 0

/-- Coefficient space of degree-bounded Boolean cubes with coordinate degree bounds `d`. -/
abbrev DegCubeCoeff (p M K : ℕ) (d : Fin M → ℕ) : Type :=
  ∀ j : Fin M, { J : Finset (Fin K) // #J ≤ d j } → ZMod p

/-- Evaluate a coefficient vector in `DegCubeCoeff p M K d` to a Boolean cube. -/
@[expose]
def cubeOfCoeff {d : Fin M → ℕ} (c : DegCubeCoeff p M K d) : Finset (Fin K) → Fin M → ZMod p :=
  fun I j ↦ ∑ J : { J : Finset (Fin K) // #J ≤ d j }, if J.1 ⊆ I then c j J else 0

/-- Explicit formula for `cubeOfCoeff`. -/
theorem cubeOfCoeff_apply {d : Fin M → ℕ} (c : DegCubeCoeff p M K d)
    (I : Finset (Fin K)) (j : Fin M) :
    cubeOfCoeff c I j =
      ∑ J : { J : Finset (Fin K) // #J ≤ d j }, if J.1 ⊆ I then c j J else 0 := rfl

private lemma cubeOfCoeff_eq_evalMobiusCube {d : Fin M → ℕ} (c : DegCubeCoeff p M K d)
    (I : Finset (Fin K)) (j : Fin M) :
    cubeOfCoeff c I j =
      evalMobiusCube (fun J j' ↦ if h : #J ≤ d j' then c j' ⟨J, h⟩ else 0) I j := by
  simp only [cubeOfCoeff, evalMobiusCube]
  let S := Finset.univ.filter (fun J : Finset (Fin K) ↦ #J ≤ d j)
  have hsub :
      (∑ J : { J : Finset (Fin K) // #J ≤ d j }, if J.1 ⊆ I then c j J else 0) =
        ∑ J ∈ S, if h : #J ≤ d j then (if J ⊆ I then c j ⟨J, h⟩ else 0) else 0 := by
    refine Finset.sum_bij (fun J _ ↦ J.1)
      (fun J _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun J hJ ↦ ⟨⟨J, (Finset.mem_filter.mp hJ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun J _ ↦ by simp [J.2])
  rw [hsub, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ I.powerset)]
  · refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
    split_ifs <;> simp [*]
  · intro J _ hJ
    have hnot : ¬ J ⊆ I := fun h ↦ hJ (Finset.mem_powerset.mpr h)
    split_ifs <;> simp

/-- Every cube produced by `cubeOfCoeff` satisfies `IsDegCube d`. -/
theorem isDegCube_cubeOfCoeff {d : Fin M → ℕ} (c : DegCubeCoeff p M K d) :
    IsDegCube d (cubeOfCoeff c) := by
  intro j J hJ
  have hfun : cubeOfCoeff c =
      evalMobiusCube (fun J' j' ↦ if h : #J' ≤ d j' then c j' ⟨J', h⟩ else 0) := by
    funext I j'; exact cubeOfCoeff_eq_evalMobiusCube c I j'
  rw [hfun, mobiusCube_evalMobiusCube]
  simp [not_le.mpr hJ]

/-- The Möbius transform of `cubeOfCoeff c` recovers `c` on `{ J // #J ≤ d j }`. -/
@[simp]
theorem mobiusCube_cubeOfCoeff {d : Fin M → ℕ} (c : DegCubeCoeff p M K d) (j : Fin M)
    (J : { J : Finset (Fin K) // #J ≤ d j }) :
    mobiusCube (cubeOfCoeff c) J.1 j = c j J := by
  have hfun : cubeOfCoeff c =
      evalMobiusCube (fun J' j' ↦ if h : #J' ≤ d j' then c j' ⟨J', h⟩ else 0) := by
    funext I j'; exact cubeOfCoeff_eq_evalMobiusCube c I j'
  rw [hfun, mobiusCube_evalMobiusCube]
  simp [J.2]

/-- A degree-bounded cube `y` is recovered by `cubeOfCoeff` from its truncated Möbius
coefficients. -/
theorem cubeOfCoeff_mobiusCube {d : Fin M → ℕ} {y : Finset (Fin K) → Fin M → ZMod p}
    (hy : IsDegCube d y) :
    cubeOfCoeff (fun j (J : { J : Finset (Fin K) // #J ≤ d j }) ↦ mobiusCube y J.1 j) = y := by
  funext I j
  rw [cubeOfCoeff_eq_evalMobiusCube]
  have hcongr :
      evalMobiusCube (fun J j' ↦ if h : #J ≤ d j' then mobiusCube y J j' else 0) I j =
        evalMobiusCube (mobiusCube y) I j := by
    simp only [evalMobiusCube]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (hy j J (lt_of_not_ge h)).symm
  exact hcongr.trans (evalMobiusCube_mobiusCube y I j)

/-- Equivalence between degree-bounded cubes `{ y // IsDegCube d y }` and `DegCubeCoeff p M K d`. -/
@[expose]
def degCubeEquiv (d : Fin M → ℕ) :
    { y : Finset (Fin K) → Fin M → ZMod p // IsDegCube d y } ≃ DegCubeCoeff p M K d where
  toFun y j J := mobiusCube y.1 J.1 j
  invFun c := ⟨cubeOfCoeff c, isDegCube_cubeOfCoeff c⟩
  left_inv y := Subtype.ext (cubeOfCoeff_mobiusCube y.2)
  right_inv c := by
    funext j J
    exact mobiusCube_cubeOfCoeff c j J

/-- The inverse of `degCubeEquiv d` evaluates a coefficient vector via `cubeOfCoeff`. -/
@[simp]
theorem degCubeEquiv_symm_val (d : Fin M → ℕ) (c : DegCubeCoeff p M K d) :
    ((degCubeEquiv d).symm c).1 = cubeOfCoeff c := rfl

/-- Value of `cubeOfCoeff c` at the empty set `∅`. -/
@[simp]
theorem cubeOfCoeff_empty {d : Fin M → ℕ} (c : DegCubeCoeff p M K d) (j : Fin M) :
    cubeOfCoeff c ∅ j = c j ⟨∅, by simp⟩ := by
  simp only [cubeOfCoeff]
  rw [Finset.sum_eq_single (⟨∅, by simp⟩ : { J : Finset (Fin K) // #J ≤ d j })]
  · simp
  · intro J _ hJ
    have hne : J.1 ≠ ∅ := fun h ↦ hJ (Subtype.ext h)
    simp [Finset.subset_empty, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end MobiusCube

section SelfCorrection

private lemma card_filter_add_card_filter_not {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    #{a : α | P a} + #{a : α | ¬ P a} = Fintype.card α := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ a : α, (if P a then 1 else 0) + (if ¬ P a then 1 else 0) = 1 := fun a ↦ by
    by_cases h : P a <;> simp [h]
  simp_rw [h1]
  simp

private lemma card_ne_argmax_le_of_pair_disagree {α β : Type*} [Fintype α]
    [DecidableEq β] (f : α → β) (b₀ : β)
    (hb₀ : ∀ b : β, #{a : α | f a = b} ≤ #{a : α | f a = b₀}) :
    #{a : α | f a ≠ b₀} * Fintype.card α ≤ #{q : α × α | f q.1 ≠ f q.2} := by
  let s : Finset β := Finset.univ.image f
  let N (b : β) : ℕ := #{a : α | f a = b}
  have hsum_N : ∑ b ∈ s, N b = Fintype.card α := by
    simp only [N, Finset.card_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ a : α, (∑ b ∈ s, if f a = b then 1 else 0) = 1 := fun a ↦ by
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ a)) h
    simp [h1]
  have hagree_eq : #{q : α × α | f q.1 = f q.2} = ∑ b ∈ s, N b ^ 2 := by
    simp only [N, sq, Finset.card_filter]
    have h1 (b : β) :
        (∑ a : α, if f a = b then 1 else 0) * (∑ a : α, if f a = b then 1 else 0) =
        ∑ q : α × α, if f q.1 = b ∧ f q.2 = b then 1 else 0 := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by
        split_ifs <;> simp_all
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : f q.1 = f q.2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h, Finset.sum_eq_single (f q.1)]
      · simp [hq]
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_image_of_mem f (Finset.mem_univ q.1)) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq]
      symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hq
      · rfl
  have hsq_le : ∑ b ∈ s, N b ^ 2 ≤ N b₀ * Fintype.card α := by
    calc ∑ b ∈ s, N b ^ 2
        = ∑ b ∈ s, N b * N b := by simp [sq]
      _ ≤ ∑ b ∈ s, N b₀ * N b := Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul_right (N b) (hb₀ b)
      _ = N b₀ * ∑ b ∈ s, N b := (Finset.mul_sum ..).symm
      _ = N b₀ * Fintype.card α := by rw [hsum_N]
  have hpart_pair :
      #{q : α × α | f q.1 = f q.2} + #{q : α × α | f q.1 ≠ f q.2} = Fintype.card α ^ 2 := by
    have h := card_filter_add_card_filter_not (fun q : α × α ↦ f q.1 = f q.2)
    simpa [Fintype.card_prod, sq, ne_eq] using h
  have hpart_a : N b₀ + #{a : α | f a ≠ b₀} = Fintype.card α := by
    have h := card_filter_add_card_filter_not (fun a : α ↦ f a = b₀)
    simpa [N, ne_eq] using h
  have hmul_eq : N b₀ * Fintype.card α + #{a : α | f a ≠ b₀} * Fintype.card α =
      Fintype.card α ^ 2 := by
    rw [← add_mul, hpart_a, sq]
  rw [hagree_eq] at hpart_pair
  omega

private lemma card_filter_comp_of_add_shift {α β : Type*} [Fintype α] [Fintype β]
    [AddCommGroup α] [AddCommGroup β]
    (f : α → β) (g : β → α) (hfg : ∀ a b, f (a + g b) = f a + b)
    (P : β → Prop) [DecidablePred P] :
    #{a : α | P (f a)} * Fintype.card β = Fintype.card α * #{b : β | P b} := by
  have h1 : ∀ b : β, #{a : α | P (f a)} = #{a : α | P (f a + b)} := fun b ↦ by
    refine Finset.card_bij (fun a _ ↦ a - g b) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
      (fun a ha ↦ ?_)
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : f (a - g b) + b = f a := by rw [← hfg (a - g b) b, sub_add_cancel]
      simpa [heq] using ha.2
    · exact sub_left_inj.mp h
    · refine ⟨a + g b, ?_, add_sub_cancel_right a (g b)⟩
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, by rw [hfg]; exact ha.2⟩
  have h2 : ∀ a : α, #{b : β | P (f a + b)} = #{b : β | P b} := fun a ↦ by
    refine Finset.card_bij (fun b _ ↦ f a + b) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ ?_)
      (fun b hb ↦ ?_)
    · rw [Finset.mem_filter] at hb ⊢; exact ⟨Finset.mem_univ _, hb.2⟩
    · exact add_left_cancel h
    · refine ⟨b - f a, ?_, add_sub_cancel (f a) b⟩
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, by simpa [add_sub_cancel] using hb.2⟩
  calc #{a : α | P (f a)} * Fintype.card β
      = ∑ _b : β, #{a : α | P (f a)} := by simp [mul_comm]
    _ = ∑ b : β, #{a : α | P (f a + b)} := Finset.sum_congr rfl fun b _ ↦ h1 b
    _ = ∑ b : β, ∑ a : α, if P (f a + b) then 1 else 0 := by simp_rw [Finset.card_filter]
    _ = ∑ a : α, ∑ b : β, if P (f a + b) then 1 else 0 := Finset.sum_comm
    _ = ∑ a : α, #{b : β | P (f a + b)} := by simp_rw [Finset.card_filter]
    _ = ∑ _a : α, #{b : β | P b} := Finset.sum_congr rfl fun a _ ↦ h2 a
    _ = Fintype.card α * #{b : β | P b} := by simp

private abbrev RootedCoeff (p M K : ℕ) (d : Fin M → ℕ) : Type :=
  ∀ j : Fin M, { J : Finset (Fin K) // 1 ≤ #J ∧ #J ≤ d j } → ZMod p

private def mkCubeCoeff {p M K : ℕ} {d : Fin M → ℕ}
    (a : Fin M → ZMod p) (r : RootedCoeff p M K d) : DegCubeCoeff p M K d :=
  fun j J ↦ if h : J.1 = ∅ then a j else r j ⟨J.1, Finset.one_le_card.mpr
    (Finset.nonempty_iff_ne_empty.mpr h), J.2⟩

private def degCubeCoeffEquivProd {p M K : ℕ} (d : Fin M → ℕ) :
    DegCubeCoeff p M K d ≃ (Fin M → ZMod p) × RootedCoeff p M K d where
  toFun c := (fun j ↦ c j ⟨∅, by simp⟩, fun j J ↦ c j ⟨J.1, J.2.2⟩)
  invFun p_in := mkCubeCoeff p_in.1 p_in.2
  left_inv c := by
    funext j J
    simp only [mkCubeCoeff]
    split_ifs with h
    · congr 1; exact Subtype.ext h.symm
    · rfl
  right_inv p_in := by
    rcases p_in with ⟨a, r⟩
    ext j J
    · simp [mkCubeCoeff]
    · have hne : J.1 ≠ ∅ := (Finset.one_le_card.mp J.2.1).ne_empty
      simp [mkCubeCoeff, hne]

private def voteVal {p M K : ℕ} (G : (Fin M → ZMod p) → ZMod p)
    (y : Finset (Fin K) → Fin M → ZMod p) : ZMod p :=
  -∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅, (-1 : ZMod p) ^ #I * G (y I)

private lemma altCubeSum_eq_sub_voteVal {p M K : ℕ} (G : (Fin M → ZMod p) → ZMod p)
    (y : Finset (Fin K) → Fin M → ZMod p) :
    altCubeSum G y = G (y ∅) - voteVal G y := by
  simp only [altCubeSum, voteVal]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin K)))]
  simp

private lemma altCubeSum_eq_zero_iff_voteVal {p M K : ℕ} (G : (Fin M → ZMod p) → ZMod p)
    (y : Finset (Fin K) → Fin M → ZMod p) :
    altCubeSum G y = 0 ↔ voteVal G y = G (y ∅) := by
  rw [altCubeSum_eq_sub_voteVal, sub_eq_zero, eq_comm]

/-- Unconstrained product-grid coefficient space (`g j ∅ ∅` is ignored and replaced by `a j`). -/
private abbrev Grid2Coeff (p M K : ℕ) (d : Fin M → ℕ) : Type :=
  ∀ j : Fin M,
    { A : Finset (Fin K) // #A ≤ d j } → { B : Finset (Fin K) // #B ≤ d j } → ZMod p

private def grid2Entry {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) (j : Fin M)
    (A : { A : Finset (Fin K) // #A ≤ d j }) (B : { B : Finset (Fin K) // #B ≤ d j }) : ZMod p :=
  if A.1 = ∅ ∧ B.1 = ∅ then a j else g j A B

private def grid2Eval {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) (I J : Finset (Fin K)) (j : Fin M) : ZMod p :=
  ∑ A : { A : Finset (Fin K) // #A ≤ d j }, ∑ B : { B : Finset (Fin K) // #B ≤ d j },
    if A.1 ⊆ I ∧ B.1 ⊆ J then grid2Entry a g j A B else 0

private def grid2RowCoeff {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) (I : Finset (Fin K)) : DegCubeCoeff p M K d :=
  fun j B ↦ ∑ A : { A : Finset (Fin K) // #A ≤ d j },
    if A.1 ⊆ I then grid2Entry a g j A B else 0

private def grid2ColCoeff {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) (J : Finset (Fin K)) : DegCubeCoeff p M K d :=
  fun j A ↦ ∑ B : { B : Finset (Fin K) // #B ≤ d j },
    if B.1 ⊆ J then grid2Entry a g j A B else 0

private lemma cubeOfCoeff_grid2RowCoeff {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) (I J : Finset (Fin K)) (j : Fin M) :
    cubeOfCoeff (grid2RowCoeff a g I) J j = grid2Eval a g I J j := by
  simp only [cubeOfCoeff, grid2RowCoeff, grid2Eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hBJ : B.1 ⊆ J
  · simp only [hBJ, ↓reduceIte, and_true]
  · simp only [hBJ, ↓reduceIte, and_false]
    exact (Finset.sum_const_zero).symm

private lemma cubeOfCoeff_grid2ColCoeff {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) (I J : Finset (Fin K)) (j : Fin M) :
    cubeOfCoeff (grid2ColCoeff a g J) I j = grid2Eval a g I J j := by
  simp only [cubeOfCoeff, grid2ColCoeff, grid2Eval]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hAI : A.1 ⊆ I
  · simp only [hAI, ↓reduceIte, true_and]
  · simp only [hAI, ↓reduceIte, false_and]
    exact (Finset.sum_const_zero).symm

private lemma grid2RowCoeff_empty {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) :
    grid2RowCoeff a g ∅ = mkCubeCoeff a (fun j B ↦ g j ⟨∅, by simp⟩ ⟨B.1, B.2.2⟩) := by
  funext j B
  simp only [grid2RowCoeff, mkCubeCoeff]
  rw [Finset.sum_eq_single (⟨∅, by simp⟩ : { A : Finset (Fin K) // #A ≤ d j })]
  · simp only [Finset.empty_subset, ↓reduceIte, grid2Entry, true_and]
    split_ifs <;> rfl
  · intro A _ hA
    have hne : A.1 ≠ ∅ := fun h ↦ hA (Subtype.ext h)
    simp [Finset.subset_empty, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma grid2ColCoeff_empty {p M K : ℕ} {d : Fin M → ℕ} (a : Fin M → ZMod p)
    (g : Grid2Coeff p M K d) :
    grid2ColCoeff a g ∅ = mkCubeCoeff a (fun j A ↦ g j ⟨A.1, A.2.2⟩ ⟨∅, by simp⟩) := by
  funext j A
  simp only [grid2ColCoeff, mkCubeCoeff]
  rw [Finset.sum_eq_single (⟨∅, by simp⟩ : { B : Finset (Fin K) // #B ≤ d j })]
  · simp only [Finset.empty_subset, ↓reduceIte, grid2Entry, and_true]
    split_ifs <;> rfl
  · intro B _ hB
    have hne : B.1 ≠ ∅ := fun h ↦ hB (Subtype.ext h)
    simp [Finset.subset_empty, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_filter_grid2RowCoeff {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (hd : ∀ j, 1 ≤ d j) (a : Fin M → ZMod p) {I : Finset (Fin K)} (hI : I.Nonempty)
    (P : DegCubeCoeff p M K d → Prop) [DecidablePred P] :
    #{g : Grid2Coeff p M K d | P (grid2RowCoeff a g I)} * Fintype.card (DegCubeCoeff p M K d) =
      Fintype.card (Grid2Coeff p M K d) * #{c : DegCubeCoeff p M K d | P c} := by
  obtain ⟨i₀, hi₀⟩ := hI
  let shift : DegCubeCoeff p M K d → Grid2Coeff p M K d := fun s j A B ↦
    if A.1 = {i₀} ∧ B.1 = ∅ then s j ⟨∅, by simp⟩
    else if A.1 = ∅ ∧ B.1 ≠ ∅ then s j B
    else 0
  refine card_filter_comp_of_add_shift (grid2RowCoeff a · I) shift (fun g s ↦ ?_) P
  funext j B
  simp only [grid2RowCoeff, Pi.add_apply]
  have hsum :
      (∑ A : { A : Finset (Fin K) // #A ≤ d j },
        if A.1 ⊆ I then grid2Entry a (g + shift s) j A B else 0) =
      (∑ A : { A : Finset (Fin K) // #A ≤ d j }, if A.1 ⊆ I then grid2Entry a g j A B else 0) +
      (∑ A : { A : Finset (Fin K) // #A ≤ d j },
        if A.1 ⊆ I then (if A.1 = ∅ ∧ B.1 = ∅ then 0 else shift s j A B) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [grid2Entry, Pi.add_apply]
    split_ifs <;> simp
  rw [hsum]
  congr 1
  by_cases hB : B.1 = ∅
  · have hmem : #{i₀} ≤ d j := by simpa using hd j
    rw [Finset.sum_eq_single (⟨{i₀}, hmem⟩ : { A : Finset (Fin K) // #A ≤ d j })]
    · have hne : ({i₀} : Finset (Fin K)) ≠ ∅ := Finset.singleton_ne_empty i₀
      have hsub : ({i₀} : Finset (Fin K)) ⊆ I := Finset.singleton_subset_iff.mpr hi₀
      have hBeq : B = ⟨∅, by simp⟩ := Subtype.ext hB
      simp [shift, hne, hsub, hBeq]
    · intro A _ hA
      have hAne : A.1 ≠ {i₀} := fun h ↦ hA (Subtype.ext h)
      simp [shift, hAne, hB]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (⟨∅, by simp⟩ : { A : Finset (Fin K) // #A ≤ d j })]
    · have hne : (∅ : Finset (Fin K)) ≠ {i₀} := (Finset.singleton_ne_empty i₀).symm
      simp [shift, hne, hB]
    · intro A _ hA
      have hAne : A.1 ≠ ∅ := fun h ↦ hA (Subtype.ext h)
      simp [shift, hAne, hB]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_filter_grid2ColCoeff {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (hd : ∀ j, 1 ≤ d j) (a : Fin M → ZMod p) {J : Finset (Fin K)} (hJ : J.Nonempty)
    (P : DegCubeCoeff p M K d → Prop) [DecidablePred P] :
    #{g : Grid2Coeff p M K d | P (grid2ColCoeff a g J)} * Fintype.card (DegCubeCoeff p M K d) =
      Fintype.card (Grid2Coeff p M K d) * #{c : DegCubeCoeff p M K d | P c} := by
  obtain ⟨j₀, hj₀⟩ := hJ
  let shift : DegCubeCoeff p M K d → Grid2Coeff p M K d := fun s j A B ↦
    if A.1 = ∅ ∧ B.1 = {j₀} then s j ⟨∅, by simp⟩
    else if A.1 ≠ ∅ ∧ B.1 = ∅ then s j A
    else 0
  refine card_filter_comp_of_add_shift (grid2ColCoeff a · J) shift (fun g s ↦ ?_) P
  funext j A
  simp only [grid2ColCoeff, Pi.add_apply]
  have hsum :
      (∑ B : { B : Finset (Fin K) // #B ≤ d j },
        if B.1 ⊆ J then grid2Entry a (g + shift s) j A B else 0) =
      (∑ B : { B : Finset (Fin K) // #B ≤ d j }, if B.1 ⊆ J then grid2Entry a g j A B else 0) +
      (∑ B : { B : Finset (Fin K) // #B ≤ d j },
        if B.1 ⊆ J then (if A.1 = ∅ ∧ B.1 = ∅ then 0 else shift s j A B) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [grid2Entry, Pi.add_apply]
    split_ifs <;> simp
  rw [hsum]
  congr 1
  by_cases hA : A.1 = ∅
  · have hmem : #{j₀} ≤ d j := by simpa using hd j
    rw [Finset.sum_eq_single (⟨{j₀}, hmem⟩ : { B : Finset (Fin K) // #B ≤ d j })]
    · have hne : ({j₀} : Finset (Fin K)) ≠ ∅ := Finset.singleton_ne_empty j₀
      have hsub : ({j₀} : Finset (Fin K)) ⊆ J := Finset.singleton_subset_iff.mpr hj₀
      have hAeq : A = ⟨∅, by simp⟩ := Subtype.ext hA
      simp [shift, hne, hsub, hAeq]
    · intro B _ hB
      have hBne : B.1 ≠ {j₀} := fun h ↦ hB (Subtype.ext h)
      simp [shift, hBne, hA]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (⟨∅, by simp⟩ : { B : Finset (Fin K) // #B ≤ d j })]
    · have hne : (∅ : Finset (Fin K)) ≠ {j₀} := (Finset.singleton_ne_empty j₀).symm
      simp [shift, hne, hA]
    · intro B _ hB
      have hBne : B.1 ≠ ∅ := fun h ↦ hB (Subtype.ext h)
      simp [shift, hBne, hA]
    · intro h; exact absurd (Finset.mem_univ _) h

private def grid2Axes {p M K : ℕ} {d : Fin M → ℕ} (g : Grid2Coeff p M K d) :
    RootedCoeff p M K d × RootedCoeff p M K d :=
  (fun j B ↦ g j ⟨∅, by simp⟩ ⟨B.1, B.2.2⟩, fun j A ↦ g j ⟨A.1, A.2.2⟩ ⟨∅, by simp⟩)

private lemma card_filter_grid2Axes {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (P : RootedCoeff p M K d × RootedCoeff p M K d → Prop) [DecidablePred P] :
    #{g : Grid2Coeff p M K d | P (grid2Axes g)} *
        Fintype.card (RootedCoeff p M K d × RootedCoeff p M K d) =
      Fintype.card (Grid2Coeff p M K d) *
        #{r : RootedCoeff p M K d × RootedCoeff p M K d | P r} := by
  let shift : RootedCoeff p M K d × RootedCoeff p M K d → Grid2Coeff p M K d := fun s j A B ↦
    if h1 : A.1 = ∅ ∧ B.1 ≠ ∅ then
      s.1 j ⟨B.1, Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h1.2), B.2⟩
    else if h2 : A.1 ≠ ∅ ∧ B.1 = ∅ then
      s.2 j ⟨A.1, Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h2.1), A.2⟩
    else 0
  refine card_filter_comp_of_add_shift grid2Axes shift (fun g s ↦ ?_) P
  ext j B
  · have hB : B.1 ≠ ∅ := (Finset.one_le_card.mp B.2.1).ne_empty
    simp [grid2Axes, shift, hB]
  · have hA : B.1 ≠ ∅ := (Finset.one_le_card.mp B.2.1).ne_empty
    simp [grid2Axes, shift, hA]

private abbrev Grid3Coeff (p M K : ℕ) (d : Fin M → ℕ) : Type :=
  ∀ j : Fin M,
    { A : Finset (Fin K) // #A ≤ d j } → { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j } → ZMod p

private def grid3Eval {p M K : ℕ} {d : Fin M → ℕ} (y : DegCubeCoeff p M K d)
    (g : Grid3Coeff p M K d) (I J : Finset (Fin K)) (j : Fin M) : ZMod p :=
  cubeOfCoeff y I j +
    ∑ A : { A : Finset (Fin K) // #A ≤ d j },
      ∑ B : { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j },
        if A.1 ⊆ I ∧ B.1 ⊆ J then g j A B else 0

private def grid3RowRooted {p M K : ℕ} {d : Fin M → ℕ} (g : Grid3Coeff p M K d)
    (I : Finset (Fin K)) : RootedCoeff p M K d :=
  fun j B ↦ ∑ A : { A : Finset (Fin K) // #A ≤ d j }, if A.1 ⊆ I then g j A B else 0

private def grid3ColCoeff {p M K : ℕ} {d : Fin M → ℕ} (y : DegCubeCoeff p M K d)
    (g : Grid3Coeff p M K d) (J : Finset (Fin K)) : DegCubeCoeff p M K d :=
  fun j A ↦ y j A +
    ∑ B : { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j }, if B.1 ⊆ J then g j A B else 0

private lemma cubeOfCoeff_grid3Row {p M K : ℕ} {d : Fin M → ℕ} (y : DegCubeCoeff p M K d)
    (g : Grid3Coeff p M K d) (I J : Finset (Fin K)) (j : Fin M) :
    cubeOfCoeff (mkCubeCoeff (cubeOfCoeff y I) (grid3RowRooted g I)) J j = grid3Eval y g I J j := by
  unfold grid3Eval
  conv_lhs => rw [cubeOfCoeff]
  simp only [mkCubeCoeff, grid3RowRooted]
  let e0 : { B : Finset (Fin K) // #B ≤ d j } := ⟨∅, by simp⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
  have h0 : (if e0.1 ⊆ J then
      if h : e0.1 = ∅ then cubeOfCoeff y I j
      else ∑ A : { A : Finset (Fin K) // #A ≤ d j },
        if A.1 ⊆ I then g j A ⟨e0.1, Finset.one_le_card.mpr
          (Finset.nonempty_iff_ne_empty.mpr h), e0.2⟩ else 0
      else 0) = cubeOfCoeff y I j := by simp [e0]
  rw [h0]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_bij
    (fun B hB ↦ ⟨B.1, Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun h ↦ (Finset.mem_erase.mp hB).1 (Subtype.ext h)), B.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun B _ ↦ ⟨⟨B.1, B.2.2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.one_le_card.mp B.2.1).ne_empty (congrArg Subtype.val h),
        Finset.mem_univ _⟩, rfl⟩)
    (fun B hB ↦ ?_)
  have hne : B.1 ≠ ∅ := fun h ↦ (Finset.mem_erase.mp hB).1 (Subtype.ext h)
  by_cases hBJ : B.1 ⊆ J
  · simp only [hBJ, hne, ↓reduceIte, ↓reduceDIte, and_true]
  · simp only [hBJ, ↓reduceIte, and_false]
    exact (Finset.sum_const_zero).symm

private lemma cubeOfCoeff_grid3Col {p M K : ℕ} {d : Fin M → ℕ} (y : DegCubeCoeff p M K d)
    (g : Grid3Coeff p M K d) (I J : Finset (Fin K)) (j : Fin M) :
    cubeOfCoeff (grid3ColCoeff y g J) I j = grid3Eval y g I J j := by
  simp only [cubeOfCoeff, grid3ColCoeff, grid3Eval]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hAI : A.1 ⊆ I
  · simp only [hAI, ↓reduceIte, true_and]
  · simp only [hAI, ↓reduceIte, false_and, Finset.sum_const_zero, add_zero]

private lemma card_filter_grid3Row {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (I : Finset (Fin K)) (P : RootedCoeff p M K d → Prop) [DecidablePred P] :
    #{g : Grid3Coeff p M K d | P (grid3RowRooted g I)} * Fintype.card (RootedCoeff p M K d) =
      Fintype.card (Grid3Coeff p M K d) * #{r : RootedCoeff p M K d | P r} := by
  let shift : RootedCoeff p M K d → Grid3Coeff p M K d := fun s j A B ↦
    if A.1 = ∅ then s j B else 0
  refine card_filter_comp_of_add_shift (grid3RowRooted · I) shift (fun g s ↦ ?_) P
  funext j B
  simp only [grid3RowRooted, Pi.add_apply]
  have hsum :
      (∑ A : { A : Finset (Fin K) // #A ≤ d j },
        if A.1 ⊆ I then g j A B + shift s j A B else 0) =
      (∑ A : { A : Finset (Fin K) // #A ≤ d j }, if A.1 ⊆ I then g j A B else 0) +
      (∑ A : { A : Finset (Fin K) // #A ≤ d j }, if A.1 ⊆ I then shift s j A B else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp
  rw [hsum]
  congr 1
  rw [Finset.sum_eq_single (⟨∅, by simp⟩ : { A : Finset (Fin K) // #A ≤ d j })]
  · simp [shift]
  · intro A _ hA
    have hAne : A.1 ≠ ∅ := fun h ↦ hA (Subtype.ext h)
    simp [shift, hAne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_filter_grid3Col {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (hd : ∀ j, 1 ≤ d j) (y : DegCubeCoeff p M K d) {J : Finset (Fin K)} (hJ : J.Nonempty)
    (P : DegCubeCoeff p M K d → Prop) [DecidablePred P] :
    #{g : Grid3Coeff p M K d | P (grid3ColCoeff y g J)} * Fintype.card (DegCubeCoeff p M K d) =
      Fintype.card (Grid3Coeff p M K d) * #{c : DegCubeCoeff p M K d | P c} := by
  obtain ⟨j₀, hj₀⟩ := hJ
  let shift : DegCubeCoeff p M K d → Grid3Coeff p M K d := fun s j A B ↦
    if B.1 = {j₀} then s j A else 0
  refine card_filter_comp_of_add_shift (grid3ColCoeff y · J) shift (fun g s ↦ ?_) P
  funext j A
  simp only [grid3ColCoeff, Pi.add_apply]
  rw [add_assoc]
  congr 1
  have hsum :
      (∑ B : { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j },
        if B.1 ⊆ J then g j A B + shift s j A B else 0) =
      (∑ B : { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j }, if B.1 ⊆ J then g j A B else 0) +
      (∑ B : { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j },
        if B.1 ⊆ J then shift s j A B else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> simp
  rw [hsum]
  congr 1
  have hmem : 1 ≤ #({j₀} : Finset (Fin K)) ∧ #({j₀} : Finset (Fin K)) ≤ d j := by
    simpa using hd j
  rw [Finset.sum_eq_single (⟨{j₀}, hmem⟩ : { B : Finset (Fin K) // 1 ≤ #B ∧ #B ≤ d j })]
  · simp [shift, Finset.singleton_subset_iff.mpr hj₀]
  · intro B _ hB
    have hBne : B.1 ≠ {j₀} := fun h ↦ hB (Subtype.ext h)
    simp [shift, hBne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Fact 1 of cube self-correction: the plurality voter `G'` disagrees with `G` on at most a
`2 * τ` fraction of `Fin M → ZMod p`. -/
private lemma selfCorrection_fact1 {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (G G' : (Fin M → ZMod p) → ZMod p)
    (hG'_max : ∀ a w,
      #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = w} ≤
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = G' a})
    {τ : ℝ}
    (hbad : (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) ≤
      τ * Fintype.card (DegCubeCoeff p M K d)) :
    (#{a : Fin M → ZMod p | G' a ≠ G a} : ℝ) ≤ 2 * τ * Fintype.card (Fin M → ZMod p) := by
  classical
  have hcardR_pos : 0 < (Fintype.card (RootedCoeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardC_eq : Fintype.card (DegCubeCoeff p M K d) =
      Fintype.card (Fin M → ZMod p) * Fintype.card (RootedCoeff p M K d) := by
    rw [Fintype.card_congr (degCubeCoeffEquivProd d), Fintype.card_prod]
  have hsum_bad :
      ∑ a : Fin M → ZMod p,
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} =
      #{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} := by
    have hprod :
        #{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} =
        #{q : (Fin M → ZMod p) × RootedCoeff p M K d |
          altCubeSum G (cubeOfCoeff (mkCubeCoeff q.1 q.2)) ≠ 0} := by
      refine Finset.card_bij (fun c _ ↦ degCubeCoeffEquivProd d c) (fun c hc ↦ ?_)
        (fun _ _ _ _ h ↦ (degCubeCoeffEquivProd d).injective h) (fun q hq ↦ ?_)
      · rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : mkCubeCoeff (degCubeCoeffEquivProd d c).1 (degCubeCoeffEquivProd d c).2 = c :=
          (degCubeCoeffEquivProd d).left_inv c
        simpa [heq] using hc.2
      · refine ⟨(degCubeCoeffEquivProd d).symm q, ?_, (degCubeCoeffEquivProd d).right_inv q⟩
        rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2⟩
    rw [hprod, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hroot : cubeOfCoeff (mkCubeCoeff a r) ∅ = a := by
      funext j; rw [cubeOfCoeff_empty]; simp [mkCubeCoeff]
    have hiff : altCubeSum G (cubeOfCoeff (mkCubeCoeff a r)) ≠ 0 ↔
        voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a := by
      rw [ne_eq, altCubeSum_eq_zero_iff_voteVal, hroot]
    simp [hiff]
  have hhalf (a : Fin M → ZMod p) (hne : G' a ≠ G a) :
      Fintype.card (RootedCoeff p M K d) ≤
        2 * #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} := by
    have hle := hG'_max a (G a)
    have hsub : #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = G' a} ≤
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} :=
      Finset.card_le_card fun r hr ↦ by
        rw [Finset.mem_filter] at hr ⊢; exact ⟨Finset.mem_univ _, hr.2 ▸ hne⟩
    have hpart :
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = G a} +
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} =
        Fintype.card (RootedCoeff p M K d) := by
      simpa [ne_eq] using card_filter_add_card_filter_not
        (fun r : RootedCoeff p M K d ↦ voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = G a)
    omega
  have hnat :
      #{a : Fin M → ZMod p | G' a ≠ G a} * Fintype.card (RootedCoeff p M K d) ≤
        2 * #{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} := by
    calc #{a : Fin M → ZMod p | G' a ≠ G a} * Fintype.card (RootedCoeff p M K d)
        = ∑ _a ∈ Finset.univ.filter (fun a ↦ G' a ≠ G a),
            Fintype.card (RootedCoeff p M K d) := by simp
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ G' a ≠ G a),
            2 * #{r : RootedCoeff p M K d |
              voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} :=
          Finset.sum_le_sum fun a ha ↦ hhalf a (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : Fin M → ZMod p,
            2 * #{r : RootedCoeff p M K d |
              voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * ∑ a : Fin M → ZMod p,
            #{r : RootedCoeff p M K d |
              voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G a} := (Finset.mul_sum ..).symm
      _ = 2 * #{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} := by rw [hsum_bad]
  have hreal :
      (#{a : Fin M → ZMod p | G' a ≠ G a} : ℝ) * Fintype.card (RootedCoeff p M K d) ≤
        2 * τ * Fintype.card (Fin M → ZMod p) * Fintype.card (RootedCoeff p M K d) := by
    have h1 : (#{a : Fin M → ZMod p | G' a ≠ G a} : ℝ) * Fintype.card (RootedCoeff p M K d) ≤
        2 * (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) := by
      exact_mod_cast hnat
    have h2 : (Fintype.card (DegCubeCoeff p M K d) : ℝ) =
        (Fintype.card (Fin M → ZMod p) : ℝ) * Fintype.card (RootedCoeff p M K d) := by
      exact_mod_cast hcardC_eq
    rw [h2] at hbad
    linarith
  exact le_of_mul_le_mul_right hreal hcardR_pos

/-- Fact 2 of cube self-correction: at every point `a`, at most a `2^(K+1) * τ` fraction of
rooted cubes vote differently from `G' a`. -/
private lemma selfCorrection_fact2 {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (hd : ∀ j, 1 ≤ d j) (G G' : (Fin M → ZMod p) → ZMod p)
    (hG'_max : ∀ a w,
      #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = w} ≤
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = G' a})
    {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hbad : (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) ≤
      τ * Fintype.card (DegCubeCoeff p M K d))
    (a : Fin M → ZMod p) :
    (#{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G' a} : ℝ) ≤
      (2 : ℝ) ^ (K + 1) * τ * Fintype.card (RootedCoeff p M K d) := by
  classical
  have hcardR_pos : 0 < (Fintype.card (RootedCoeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardC_pos : 0 < (Fintype.card (DegCubeCoeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardG2_pos : 0 < (Fintype.card (Grid2Coeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdisagree_sub :
      Finset.univ.filter (fun g : Grid2Coeff p M K d ↦
          voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1)) ≠
            voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2))) ⊆
      (((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion fun I ↦
        Finset.univ.filter (fun g : Grid2Coeff p M K d ↦
          altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) ≠ 0)) ∪
      (((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion fun J ↦
        Finset.univ.filter (fun g : Grid2Coeff p M K d ↦
          altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) ≠ 0)) := by
    intro g hg
    by_contra hnot
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hnot
    push Not at hnot
    have hrows : ∀ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
        altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) = 0 := fun I hI ↦ by
      have h := hnot.1 I hI; rw [Finset.mem_filter] at h; simpa using h
    have hcols : ∀ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
        altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) = 0 := fun J hJ ↦ by
      have h := hnot.2 J hJ; rw [Finset.mem_filter] at h; simpa using h
    have hsum1 :
        ∑ I : Finset (Fin K), ∑ J : Finset (Fin K),
          (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #J * G (grid2Eval a g I J)) =
        altCubeSum G (cubeOfCoeff (grid2RowCoeff a g ∅)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin K)))]
      have h0 : ∑ J : Finset (Fin K),
          (-1 : ZMod p) ^ #(∅ : Finset (Fin K)) *
            ((-1 : ZMod p) ^ #J * G (grid2Eval a g ∅ J)) =
          altCubeSum G (cubeOfCoeff (grid2RowCoeff a g ∅)) := by
        simp only [altCubeSum, Finset.card_empty, pow_zero, one_mul]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        congr 2; funext j; exact (cubeOfCoeff_grid2RowCoeff a g ∅ J j).symm
      have hrest : ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          ∑ J : Finset (Fin K),
            (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #J * G (grid2Eval a g I J)) = 0 := by
        refine Finset.sum_eq_zero fun I hI ↦ ?_
        rw [← Finset.mul_sum]
        have hI0 : ∑ J : Finset (Fin K), (-1 : ZMod p) ^ #J * G (grid2Eval a g I J) = 0 := by
          have heq : (∑ J : Finset (Fin K), (-1 : ZMod p) ^ #J * G (grid2Eval a g I J)) =
              altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) := by
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            congr 2; funext j; exact (cubeOfCoeff_grid2RowCoeff a g I J j).symm
          rw [heq]; exact hrows I hI
        rw [hI0, mul_zero]
      rw [h0, hrest, add_zero]
    have hsum2 :
        ∑ I : Finset (Fin K), ∑ J : Finset (Fin K),
          (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #J * G (grid2Eval a g I J)) =
        altCubeSum G (cubeOfCoeff (grid2ColCoeff a g ∅)) := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin K)))]
      have h0 : ∑ I : Finset (Fin K),
          (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #(∅ : Finset (Fin K)) * G (grid2Eval a g I ∅)) =
          altCubeSum G (cubeOfCoeff (grid2ColCoeff a g ∅)) := by
        simp only [altCubeSum, Finset.card_empty, pow_zero, one_mul]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        congr 2; funext j; exact (cubeOfCoeff_grid2ColCoeff a g I ∅ j).symm
      have hrest : ∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          ∑ I : Finset (Fin K),
            (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #J * G (grid2Eval a g I J)) = 0 := by
        refine Finset.sum_eq_zero fun J hJ ↦ ?_
        have hJ0 : ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (grid2Eval a g I J) = 0 := by
          have heq : (∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (grid2Eval a g I J)) =
              altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            congr 2; funext j; exact (cubeOfCoeff_grid2ColCoeff a g I J j).symm
          rw [heq]; exact hcols J hJ
        calc ∑ I : Finset (Fin K),
              (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #J * G (grid2Eval a g I J))
            = (-1 : ZMod p) ^ #J *
                ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (grid2Eval a g I J) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ by ring
          _ = 0 := by rw [hJ0, mul_zero]
      rw [h0, hrest, add_zero]
    have heq_alt : altCubeSum G (cubeOfCoeff (grid2RowCoeff a g ∅)) =
        altCubeSum G (cubeOfCoeff (grid2ColCoeff a g ∅)) := hsum1.symm.trans hsum2
    rw [grid2RowCoeff_empty, grid2ColCoeff_empty, altCubeSum_eq_sub_voteVal,
      altCubeSum_eq_sub_voteVal] at heq_alt
    have hroot1 : cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1) ∅ = a := by
      funext j; rw [cubeOfCoeff_empty]; simp [mkCubeCoeff]
    have hroot2 : cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2) ∅ = a := by
      funext j; rw [cubeOfCoeff_empty]; simp [mkCubeCoeff]
    change G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1) ∅) -
        voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1)) =
      G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2) ∅) -
        voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2)) at heq_alt
    rw [hroot1, hroot2] at heq_alt
    exact (Finset.mem_filter.mp hg).2 (sub_right_inj.mp heq_alt)
  have hdisagree_card :
      (#{g : Grid2Coeff p M K d |
        voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1)) ≠
          voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2))} : ℝ) ≤
      (2 : ℝ) ^ (K + 1) * τ * Fintype.card (Grid2Coeff p M K d) := by
    have hle_nat :
        #{g : Grid2Coeff p M K d |
          voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1)) ≠
            voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2))} ≤
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          #{g : Grid2Coeff p M K d | altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) ≠ 0}) +
        (∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          #{g : Grid2Coeff p M K d | altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) ≠ 0}) :=
      (Finset.card_le_card hdisagree_sub).trans
        ((Finset.card_union_le _ _).trans
          (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
    have hrow_le (I : Finset (Fin K))
        (hI : I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅) :
        (#{g : Grid2Coeff p M K d | altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) ≠ 0} : ℝ) ≤
          τ * Fintype.card (Grid2Coeff p M K d) := by
      have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
      have hmul := card_filter_grid2RowCoeff hd a hI_ne (fun c ↦ altCubeSum G (cubeOfCoeff c) ≠ 0)
      have h1 :
          (#{g : Grid2Coeff p M K d |
            altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) ≠ 0} : ℝ) *
            Fintype.card (DegCubeCoeff p M K d) =
          Fintype.card (Grid2Coeff p M K d) *
            (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) := by
        exact_mod_cast hmul
      exact le_of_mul_le_mul_right (by nlinarith) hcardC_pos
    have hcol_le (J : Finset (Fin K))
        (hJ : J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅) :
        (#{g : Grid2Coeff p M K d | altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) ≠ 0} : ℝ) ≤
          τ * Fintype.card (Grid2Coeff p M K d) := by
      have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
      have hmul := card_filter_grid2ColCoeff hd a hJ_ne (fun c ↦ altCubeSum G (cubeOfCoeff c) ≠ 0)
      have h1 :
          (#{g : Grid2Coeff p M K d |
            altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) ≠ 0} : ℝ) *
            Fintype.card (DegCubeCoeff p M K d) =
          Fintype.card (Grid2Coeff p M K d) *
            (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) := by
        exact_mod_cast hmul
      exact le_of_mul_le_mul_right (by nlinarith) hcardC_pos
    have hcard_erase : (#((Finset.univ : Finset (Finset (Fin K))).erase ∅) : ℝ) ≤ (2 : ℝ) ^ K := by
      have h1 : #((Finset.univ : Finset (Finset (Fin K))).erase ∅) ≤ 2 ^ K :=
        (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by
          simp [Fintype.card_finset, Fintype.card_fin])
      exact_mod_cast h1
    calc (#{g : Grid2Coeff p M K d |
            voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1)) ≠
              voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2))} : ℝ)
        ≤ (∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            (#{g : Grid2Coeff p M K d |
              altCubeSum G (cubeOfCoeff (grid2RowCoeff a g I)) ≠ 0} : ℝ)) +
          (∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            (#{g : Grid2Coeff p M K d |
              altCubeSum G (cubeOfCoeff (grid2ColCoeff a g J)) ≠ 0} : ℝ)) := by
          exact_mod_cast hle_nat
      _ ≤ (∑ _I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            τ * Fintype.card (Grid2Coeff p M K d)) +
          (∑ _J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            τ * Fintype.card (Grid2Coeff p M K d)) :=
          add_le_add (Finset.sum_le_sum hrow_le) (Finset.sum_le_sum hcol_le)
      _ = 2 * (#((Finset.univ : Finset (Finset (Fin K))).erase ∅) : ℝ) *
            (τ * Fintype.card (Grid2Coeff p M K d)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (2 : ℝ) ^ K * (τ * Fintype.card (Grid2Coeff p M K d)) := by
          have hnn : 0 ≤ τ * Fintype.card (Grid2Coeff p M K d) := by positivity
          nlinarith
      _ = (2 : ℝ) ^ (K + 1) * τ * Fintype.card (Grid2Coeff p M K d) := by rw [pow_succ]; ring
  have hpair_disagree :
      (#{q : RootedCoeff p M K d × RootedCoeff p M K d |
        voteVal G (cubeOfCoeff (mkCubeCoeff a q.1)) ≠
          voteVal G (cubeOfCoeff (mkCubeCoeff a q.2))} : ℝ) ≤
      (2 : ℝ) ^ (K + 1) * τ * (Fintype.card (RootedCoeff p M K d) : ℝ) ^ 2 := by
    have hax := card_filter_grid2Axes (p := p) (M := M) (K := K) (d := d)
      (fun q ↦ voteVal G (cubeOfCoeff (mkCubeCoeff a q.1)) ≠
        voteVal G (cubeOfCoeff (mkCubeCoeff a q.2)))
    have h1 :
        (Fintype.card (Grid2Coeff p M K d) : ℝ) *
          (#{q : RootedCoeff p M K d × RootedCoeff p M K d |
            voteVal G (cubeOfCoeff (mkCubeCoeff a q.1)) ≠
              voteVal G (cubeOfCoeff (mkCubeCoeff a q.2))} : ℝ) =
        (#{g : Grid2Coeff p M K d |
          voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).1)) ≠
            voteVal G (cubeOfCoeff (mkCubeCoeff a (grid2Axes g).2))} : ℝ) *
          ((Fintype.card (RootedCoeff p M K d) : ℝ) ^ 2) := by
      have h2 : Fintype.card (RootedCoeff p M K d × RootedCoeff p M K d) =
          (Fintype.card (RootedCoeff p M K d)) ^ 2 := by rw [Fintype.card_prod, sq]
      rw [h2] at hax
      exact_mod_cast hax.symm
    have hsq : 0 ≤ (Fintype.card (RootedCoeff p M K d) : ℝ) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by nlinarith) hcardG2_pos
  have hbound_nat := card_ne_argmax_le_of_pair_disagree
    (fun r : RootedCoeff p M K d ↦ voteVal G (cubeOfCoeff (mkCubeCoeff a r)))
    (G' a) (hG'_max a)
  have hbound_R :
      (#{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) ≠ G' a} : ℝ) *
        Fintype.card (RootedCoeff p M K d) ≤
      (#{q : RootedCoeff p M K d × RootedCoeff p M K d |
        voteVal G (cubeOfCoeff (mkCubeCoeff a q.1)) ≠
          voteVal G (cubeOfCoeff (mkCubeCoeff a q.2))} : ℝ) := by
    exact_mod_cast hbound_nat
  exact le_of_mul_le_mul_right (by nlinarith) hcardR_pos

/-- Self-correction on degree-bounded cubes: if `G : (Fin M → ZMod p) → ZMod p` satisfies
`∑ I, (-1)^#I * G (y I) = 0` on at least a `1 - τ` fraction of degree-bounded cubes `y` with
`2 ^ (2 * K + 2) * τ < 1`, then there exists `G'` agreeing with `G` on at least a `1 - 2 * τ`
fraction of `Fin M → ZMod p` whose alternating cube sum vanishes identically on all degree-bounded
cubes. -/
theorem exists_degCube_selfCorrection {p M K : ℕ} [NeZero p] {d : Fin M → ℕ}
    (hd : ∀ j, 1 ≤ d j) (G : (Fin M → ZMod p) → ZMod p) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ_small : (2 : ℝ) ^ (2 * K + 2) * τ < 1)
    (hbad : (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) ≤
      τ * Fintype.card (DegCubeCoeff p M K d)) :
    ∃ G' : (Fin M → ZMod p) → ZMod p,
      (#{a : Fin M → ZMod p | G' a ≠ G a} : ℝ) ≤ 2 * τ * Fintype.card (Fin M → ZMod p) ∧
      ∀ y : Finset (Fin K) → Fin M → ZMod p, IsDegCube d y →
        ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G' (y I) = 0 := by
  classical
  have hcardR_pos : 0 < (Fintype.card (RootedCoeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardC_pos : 0 < (Fintype.card (DegCubeCoeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcardG3_pos : 0 < (Fintype.card (Grid3Coeff p M K d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmax_ex (a : Fin M → ZMod p) :
      ∃ v : ZMod p, ∀ w : ZMod p,
        #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = w} ≤
          #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = v} := by
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
      (fun w ↦ #{r : RootedCoeff p M K d | voteVal G (cubeOfCoeff (mkCubeCoeff a r)) = w})
      Finset.univ_nonempty
    exact ⟨v, fun w ↦ hv w (Finset.mem_univ w)⟩
  choose G' hG'_max using hmax_ex
  refine ⟨G', selfCorrection_fact1 G G' hG'_max hbad, fun y hy ↦ ?_⟩
  let yc : DegCubeCoeff p M K d := degCubeEquiv d ⟨y, hy⟩
  have hy_eq : cubeOfCoeff yc = y := cubeOfCoeff_mobiusCube hy
  rw [← hy_eq]
  let badRows : Finset (Grid3Coeff p M K d) :=
    Finset.univ.biUnion fun I : Finset (Fin K) ↦
      Finset.univ.filter fun g : Grid3Coeff p M K d ↦
        voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) (grid3RowRooted g I))) ≠
          G' (cubeOfCoeff yc I)
  let badCols : Finset (Grid3Coeff p M K d) :=
    ((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion fun J ↦
      Finset.univ.filter fun g : Grid3Coeff p M K d ↦
        altCubeSum G (cubeOfCoeff (grid3ColCoeff yc g J)) ≠ 0
  have hbad_lt : (#(badRows ∪ badCols) : ℝ) < Fintype.card (Grid3Coeff p M K d) := by
    have hrow3 (I : Finset (Fin K)) :
        (#{g : Grid3Coeff p M K d |
          voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) (grid3RowRooted g I))) ≠
            G' (cubeOfCoeff yc I)} : ℝ) ≤
        (2 : ℝ) ^ (K + 1) * τ * Fintype.card (Grid3Coeff p M K d) := by
      have hmul := card_filter_grid3Row (p := p) (M := M) (K := K) (d := d) I
        (fun r ↦ voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) r)) ≠
          G' (cubeOfCoeff yc I))
      have h1 :
          (#{g : Grid3Coeff p M K d |
            voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) (grid3RowRooted g I))) ≠
              G' (cubeOfCoeff yc I)} : ℝ) * Fintype.card (RootedCoeff p M K d) =
          Fintype.card (Grid3Coeff p M K d) *
            (#{r : RootedCoeff p M K d |
              voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) r)) ≠
                G' (cubeOfCoeff yc I)} : ℝ) := by exact_mod_cast hmul
      have hf2 := selfCorrection_fact2 hd G G' hG'_max hτ0 hbad (cubeOfCoeff yc I)
      exact le_of_mul_le_mul_right (by nlinarith) hcardR_pos
    have hcol3 (J : Finset (Fin K))
        (hJ : J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅) :
        (#{g : Grid3Coeff p M K d | altCubeSum G (cubeOfCoeff (grid3ColCoeff yc g J)) ≠ 0} : ℝ) ≤
        τ * Fintype.card (Grid3Coeff p M K d) := by
      have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
      have hmul := card_filter_grid3Col hd yc hJ_ne (fun c ↦ altCubeSum G (cubeOfCoeff c) ≠ 0)
      have h1 :
          (#{g : Grid3Coeff p M K d |
            altCubeSum G (cubeOfCoeff (grid3ColCoeff yc g J)) ≠ 0} : ℝ) *
            Fintype.card (DegCubeCoeff p M K d) =
          Fintype.card (Grid3Coeff p M K d) *
            (#{c : DegCubeCoeff p M K d | altCubeSum G (cubeOfCoeff c) ≠ 0} : ℝ) := by
        exact_mod_cast hmul
      exact le_of_mul_le_mul_right (by nlinarith) hcardC_pos
    have hle_nat :
        #(badRows ∪ badCols) ≤
        (∑ I : Finset (Fin K),
          #{g : Grid3Coeff p M K d |
            voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) (grid3RowRooted g I))) ≠
              G' (cubeOfCoeff yc I)}) +
        (∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          #{g : Grid3Coeff p M K d | altCubeSum G (cubeOfCoeff (grid3ColCoeff yc g J)) ≠ 0}) :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    have hcard_univ : (#(Finset.univ : Finset (Finset (Fin K))) : ℝ) = (2 : ℝ) ^ K := by
      simp [Fintype.card_finset, Fintype.card_fin]
    have hcard_erase : (#((Finset.univ : Finset (Finset (Fin K))).erase ∅) : ℝ) ≤ (2 : ℝ) ^ K := by
      have h1 : #((Finset.univ : Finset (Finset (Fin K))).erase ∅) ≤ 2 ^ K :=
        (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by
          simp [Fintype.card_finset, Fintype.card_fin])
      exact_mod_cast h1
    have hpow_le : (2 : ℝ) ^ K * (2 : ℝ) ^ (K + 1) + (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (2 * K + 2) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 1) := one_le_pow₀ (by norm_num)
      have h1 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (K + 1) := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
      have h2 : 2 * ((2 : ℝ) ^ K * (2 : ℝ) ^ (K + 1)) = (2 : ℝ) ^ (2 * K + 2) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      linarith
    calc (#(badRows ∪ badCols) : ℝ)
        ≤ (∑ I : Finset (Fin K),
            (#{g : Grid3Coeff p M K d |
              voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) (grid3RowRooted g I))) ≠
                G' (cubeOfCoeff yc I)} : ℝ)) +
          (∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            (#{g : Grid3Coeff p M K d |
              altCubeSum G (cubeOfCoeff (grid3ColCoeff yc g J)) ≠ 0} : ℝ)) := by
          exact_mod_cast hle_nat
      _ ≤ (∑ _I : Finset (Fin K), (2 : ℝ) ^ (K + 1) * τ * Fintype.card (Grid3Coeff p M K d)) +
          (∑ _J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            τ * Fintype.card (Grid3Coeff p M K d)) :=
          add_le_add (Finset.sum_le_sum fun I _ ↦ hrow3 I) (Finset.sum_le_sum hcol3)
      _ = ((2 : ℝ) ^ K * (2 : ℝ) ^ (K + 1) +
            (#((Finset.univ : Finset (Finset (Fin K))).erase ∅) : ℝ)) *
            τ * Fintype.card (Grid3Coeff p M K d) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_univ]; ring
      _ ≤ ((2 : ℝ) ^ K * (2 : ℝ) ^ (K + 1) + (2 : ℝ) ^ K) *
            τ * Fintype.card (Grid3Coeff p M K d) := by gcongr
      _ ≤ (2 : ℝ) ^ (2 * K + 2) * τ * Fintype.card (Grid3Coeff p M K d) := by gcongr
      _ < 1 * Fintype.card (Grid3Coeff p M K d) := by nlinarith
      _ = Fintype.card (Grid3Coeff p M K d) := one_mul _
  have hex_good : ∃ g : Grid3Coeff p M K d, g ∉ badRows ∪ badCols := by
    by_contra h
    push Not at h
    have hge : Fintype.card (Grid3Coeff p M K d) ≤ #(badRows ∪ badCols) :=
      (Finset.card_univ.symm).trans_le (Finset.card_le_card fun g _ ↦ h g)
    have hgeR : (Fintype.card (Grid3Coeff p M K d) : ℝ) ≤ #(badRows ∪ badCols) := by
      exact_mod_cast hge
    linarith
  obtain ⟨g, hg⟩ := hex_good
  rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hg
  push Not at hg
  have hrow_ok (I : Finset (Fin K)) :
      G' (cubeOfCoeff yc I) =
        -∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          (-1 : ZMod p) ^ #J * G (grid3Eval yc g I J) := by
    have h1 := hg.1 I (Finset.mem_univ I)
    rw [Finset.mem_filter] at h1
    have h2 : voteVal G (cubeOfCoeff (mkCubeCoeff (cubeOfCoeff yc I) (grid3RowRooted g I))) =
        G' (cubeOfCoeff yc I) := by simpa using h1
    rw [← h2, voteVal]
    congr 1
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    congr 2; funext j; exact cubeOfCoeff_grid3Row yc g I J j
  have hcol_ok (J : Finset (Fin K))
      (hJ : J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅) :
      ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (grid3Eval yc g I J) = 0 := by
    have h1 := hg.2 J hJ
    rw [Finset.mem_filter] at h1
    have h2 : altCubeSum G (cubeOfCoeff (grid3ColCoeff yc g J)) = 0 := by simpa using h1
    rw [← h2, altCubeSum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    congr 2; funext j; exact (cubeOfCoeff_grid3Col yc g I J j).symm
  calc ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G' (cubeOfCoeff yc I)
      = ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I *
          (-∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            (-1 : ZMod p) ^ #J * G (grid3Eval yc g I J)) :=
        Finset.sum_congr rfl fun I _ ↦ by rw [hrow_ok I]
    _ = -∑ I : Finset (Fin K),
          ∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            (-1 : ZMod p) ^ #I * ((-1 : ZMod p) ^ #J * G (grid3Eval yc g I J)) := by
        simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    _ = -∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
          (-1 : ZMod p) ^ #J *
            ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (grid3Eval yc g I J) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ by ring
    _ = 0 := by
        have h0 : ∑ J ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            (-1 : ZMod p) ^ #J *
              ∑ I : Finset (Fin K), (-1 : ZMod p) ^ #I * G (grid3Eval yc g I J) = 0 :=
          Finset.sum_eq_zero fun J hJ ↦ by rw [hcol_ok J hJ, mul_zero]
        rw [h0, neg_zero]

end SelfCorrection

end PaperLib.Combinatorics.PolynomialRank
