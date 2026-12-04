/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.IntrinsicEquivalence
public import PaperLib.GroupTheory.FreeGroup.FreeGroupBoundary

import Mathlib.Topology.Instances.Discrete

/-!
# Algebraic Laminations on Free Groups, Symbolic Coding, and Cooper Factor Transfer

Formalizes basis-free algebraic laminations on finitely generated free groups, their canonical
symbolic realizations across free bases, Cooper's bounded-cancellation factor transfer, and
Lustig's intrinsic equivalence conjectures, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SymbolicDynamics.FullShift.reducedSubshift`,
  `PaperLib.SymbolicDynamics.FullShift.IsReducedSubshift`,
  `PaperLib.SymbolicDynamics.FullShift.IsFlipInvariantSubshift`,
  `PaperLib.SymbolicDynamics.FullShift.doubleSubshift`: reduced, flip-invariant, and oriented
  double two-sided subshifts.
- `PaperLib.FreeGroup.ReducedLamination`,
  `PaperLib.FreeGroup.reducedLaminationEquivSubshift`: basis-dependent reduced algebraic
  laminations and their equivalence with reduced flip-invariant subshifts.
- `PaperLib.FreeGroup.DoubleBoundaryGroup`, `PaperLib.FreeGroup.DoubleBoundaryGroup.flip`,
  `PaperLib.FreeGroup.doubleBoundaryHomeomorph`: basis-free double boundary of a free group and
  its basis-induced equivariant homeomorphisms.
- `PaperLib.FreeGroup.AlgebraicLamination`,
  `PaperLib.FreeGroup.AlgebraicLamination.equivReducedLamination`,
  `PaperLib.FreeGroup.AlgebraicLamination.equivReducedSubshift`,
  `PaperLib.FreeGroup.AlgebraicLamination.subshift`: basis-free algebraic laminations and their
  symbolic subshift realizations.
- `PaperLib.FreeGroup.orientedFullLaminationFinTwo`,
  `PaperLib.FreeGroup.imageLaminationSubshift`,
  `PaperLib.FreeGroup.IsHomomorphismRecognizableIn`,
  `PaperLib.FreeGroup.BasisChangeIntrinsicEquivConjecture`,
  `PaperLib.FreeGroup.HomomorphismLaminationIntrinsicEquivConjecture`: rank-`2` oriented full
  lamination, homomorphism image subshifts, recognizability, and intrinsic equivalence conjectures.

## Main results

- `PaperLib.SymbolicDynamics.FullShift.isReduced_of_mem_biLanguage_of_isReducedSubshift`,
  `PaperLib.SymbolicDynamics.FullShift.isFlipInvariantSubshift_iff_invRev_mem_biLanguage`,
  `PaperLib.SymbolicDynamics.FullShift.biComplexity_doubleSubshift`: language characterizations and
  factor complexity `2 * X.biComplexity n` of oriented double subshifts.
- `PaperLib.FreeGroup.continuous_rayPairOfBiWord`,
  `PaperLib.FreeGroup.reducedLaminationEquivSubshift_le_iff`: continuity and order isomorphism of
  the reduced lamination correspondence.
- `PaperLib.FreeGroup.doubleBoundaryHomeomorph_smul`,
  `PaperLib.FreeGroup.doubleBoundaryHomeomorph_flip`,
  `PaperLib.FreeGroup.AlgebraicLamination.isReducedSubshift_subshift`,
  `PaperLib.FreeGroup.AlgebraicLamination.isFlipInvariantSubshift_subshift`: equivariance and
  invariance of symbolic lamination realizations.
- `PaperLib.FreeGroup.cooper_factor_mem_biLanguage`,
  `PaperLib.FreeGroup.bot_lt_orientedFullLaminationFinTwo`,
  `PaperLib.FreeGroup.orientedFullLaminationFinTwo_lt_top`,
  `PaperLib.FreeGroup.cooper_witness_finTwo`: Cooper factor inclusion and rank-`2` separation.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, Berlin, 1999,
  `doi:10.1007/978-3-662-12494-9`.
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, `doi:10.1017/9781108899727`.
- D. Cooper, *Automorphisms of free groups have finitely generated fixed point sets*, J. Algebra
  **111** (1987), 453–456, `doi:10.1016/0021-8693(87)90229-8`.
- T. Coulbois, A. Hilion, and M. Lustig, *R-trees and laminations for free groups I: algebraic
  laminations*, J. London Math. Soc. **78** (2008), 723–736, `doi:10.1112/jlms/jdn052`.

## Tags

free group, algebraic lamination, symbolic dynamics, subshift, bounded cancellation,
intrinsic equivalence
-/

public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace PaperLib.SymbolicDynamics.FullShift

open _root_.SymbolicDynamics.FullShift

section ReducedAndDoubleSubshifts

/-- The two-sided subshift over `A × Bool` of bi-infinite reduced words. -/
def reducedSubshift (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    Subshift (A × Bool) ℤ where
  carrier := {x : ℤ → A × Bool | ∀ i : ℤ, x (i + 1) ≠ _root_.FreeGroup.invLetter (x i)}
  isClosed := by
    rw [show {x : ℤ → A × Bool | ∀ i : ℤ, x (i + 1) ≠ _root_.FreeGroup.invLetter (x i)} =
        ⋂ i : ℤ, {x : ℤ → A × Bool | x (i + 1) ≠ _root_.FreeGroup.invLetter (x i)} by
      ext x; simp]
    exact isClosed_iInter fun i ↦ by
      have hcl : IsClosed
          ((fun x : ℤ → A × Bool ↦ (x (i + 1), x i)) ⁻¹'
            {p : (A × Bool) × (A × Bool) | p.1 ≠ _root_.FreeGroup.invLetter p.2}) :=
        (isClosed_discrete _).preimage ((continuous_apply (i + 1)).prodMk (continuous_apply i))
      exact hcl
  mapsTo g x hx i := by simpa [shift_apply, add_assoc] using hx (g + i)

/-- Definitional carrier formula for `reducedSubshift`. -/
lemma reducedSubshift_def (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    (reducedSubshift A : Set (ℤ → A × Bool)) =
      {x : ℤ → A × Bool | ∀ i : ℤ, x (i + 1) ≠ _root_.FreeGroup.invLetter (x i)} := by
  rw [reducedSubshift]; rfl

/-- Membership characterization for `reducedSubshift`. -/
@[grind =] theorem mem_reducedSubshift_iff (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    {x : ℤ → A × Bool} :
    x ∈ reducedSubshift A ↔ ∀ i : ℤ, x (i + 1) ≠ _root_.FreeGroup.invLetter (x i) := by
  rw [← SetLike.mem_coe, reducedSubshift_def]; rfl

/-- A subshift `X : Subshift (A × Bool) ℤ` is **reduced** if `X ≤ reducedSubshift A`. -/
def IsReducedSubshift {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Subshift (A × Bool) ℤ) : Prop := X ≤ reducedSubshift A

/-- Definitional expansion of `IsReducedSubshift`. -/
lemma isReducedSubshift_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Subshift (A × Bool) ℤ) :
    IsReducedSubshift X = (X ≤ reducedSubshift A) := by
  rw [IsReducedSubshift]

/-- Characterization of `IsReducedSubshift X` in terms of coordinates. -/
@[grind =] theorem isReducedSubshift_iff {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift (A × Bool) ℤ} :
    IsReducedSubshift X ↔ ∀ x ∈ X, ∀ i : ℤ, x (i + 1) ≠ _root_.FreeGroup.invLetter (x i) := by
  rw [IsReducedSubshift]; exact ⟨fun h x hx ↦ (mem_reducedSubshift_iff A).mp (h hx),
    fun h x hx ↦ (mem_reducedSubshift_iff A).mpr (h x hx)⟩

/-- A subshift is reduced if and only if it is contained in `reducedSubshift A`. -/
theorem isReducedSubshift_iff_le {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift (A × Bool) ℤ} :
    IsReducedSubshift X ↔ X ≤ reducedSubshift A := by
  rw [IsReducedSubshift]

/-- Every coordinate pair in a configuration of a reduced subshift is non-cancelling. -/
theorem IsReducedSubshift.apply_add_one_ne {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift (A × Bool) ℤ} (hX : IsReducedSubshift X) {x : ℤ → A × Bool} (hx : x ∈ X)
    (i : ℤ) : x (i + 1) ≠ _root_.FreeGroup.invLetter (x i) :=
  (isReducedSubshift_iff.mp hX) x hx i

/-- Every finite factor in the language of a reduced subshift is a reduced word. -/
theorem isReduced_of_mem_biLanguage_of_isReducedSubshift {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {X : Subshift (A × Bool) ℤ}
    (hX : IsReducedSubshift X) {w : List (A × Bool)} (hw : w ∈ X.biLanguage) :
    _root_.FreeGroup.IsReduced w := by
  obtain ⟨x, hx, i, hw_eq⟩ := hw
  rw [← hw_eq, _root_.FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro k hk
  rw [InfiniteWord.length_biSlice] at hk
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  have h1 := hX.apply_add_one_ne hx (i + (k : ℤ))
  rw [show i + ((k + 1 : ℕ) : ℤ) = i + (k : ℤ) + 1 by omega]
  rcases hxy : x (i + (k : ℤ)) with ⟨a₁, b₁⟩
  rcases hxy' : x (i + (k : ℤ) + 1) with ⟨a₂, b₂⟩
  rw [hxy, hxy'] at h1
  intro heq
  by_contra hne
  apply h1
  cases b₁ <;> cases b₂ <;>
    first | exact absurd rfl hne | exact Prod.ext heq.symm rfl

/-- A subshift `X : Subshift (A × Bool) ℤ` is **flip-invariant** if closed under
`x ↦ (fun i ↦ FreeGroup.invLetter (x (-1 - i)))`. -/
def IsFlipInvariantSubshift {A : Type*} [TopologicalSpace A] (X : Subshift (A × Bool) ℤ) : Prop :=
  ∀ x ∈ X, (fun i ↦ _root_.FreeGroup.invLetter (x (-1 - i))) ∈ X

/-- Definitional expansion of `IsFlipInvariantSubshift`. -/
lemma isFlipInvariantSubshift_def {A : Type*} [TopologicalSpace A] (X : Subshift (A × Bool) ℤ) :
    IsFlipInvariantSubshift X =
      (∀ x ∈ X, (fun i ↦ _root_.FreeGroup.invLetter (x (-1 - i))) ∈ X) := by
  rw [IsFlipInvariantSubshift]

/-- Coordinatewise characterization of `IsFlipInvariantSubshift`. -/
@[grind =] theorem isFlipInvariantSubshift_iff {A : Type*} [TopologicalSpace A]
    {X : Subshift (A × Bool) ℤ} :
    IsFlipInvariantSubshift X ↔
      ∀ x ∈ X, (fun i ↦ _root_.FreeGroup.invLetter (x (-1 - i))) ∈ X := by
  rw [IsFlipInvariantSubshift]

/-- Applying the coordinate flip to a configuration in a flip-invariant subshift stays in `X`. -/
theorem IsFlipInvariantSubshift.flip_mem {A : Type*} [TopologicalSpace A]
    {X : Subshift (A × Bool) ℤ} (hX : IsFlipInvariantSubshift X) {x : ℤ → A × Bool} (hx : x ∈ X) :
    (fun i ↦ _root_.FreeGroup.invLetter (x (-1 - i))) ∈ X :=
  hX x hx

/-- The full reduced subshift `reducedSubshift A` is flip-invariant. -/
theorem isFlipInvariantSubshift_reducedSubshift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] : IsFlipInvariantSubshift (reducedSubshift A) := by
  rw [isFlipInvariantSubshift_iff]
  intro x hx
  rw [mem_reducedSubshift_iff] at hx ⊢
  intro i
  have h : x (-2 - i + 1) ≠ _root_.FreeGroup.invLetter (x (-2 - i)) := hx (-2 - i)
  rw [show -2 - i + 1 = -1 - i by omega] at h
  change _root_.FreeGroup.invLetter (x (-1 - (i + 1))) ≠
    _root_.FreeGroup.invLetter (_root_.FreeGroup.invLetter (x (-1 - i)))
  rw [_root_.FreeGroup.invLetter_invLetter, show -1 - (i + 1) = -2 - i by omega]
  exact fun heq ↦ h heq.symm

private lemma biSlice_flip_eq_invRev {A : Type*} (x : ℤ → A × Bool) (j : ℤ) (n : ℕ) :
    InfiniteWord.biSlice (fun k ↦ _root_.FreeGroup.invLetter (x (-1 - k))) j n =
      _root_.FreeGroup.invRev (InfiniteWord.biSlice x (-j - (n : ℤ)) n) := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [InfiniteWord.length_biSlice] at hk
  simp only [InfiniteWord.getElem_biSlice, _root_.FreeGroup.invRev_eq_reverse_map_invLetter,
    List.getElem_reverse, List.getElem_map, List.length_map, InfiniteWord.length_biSlice]
  congr 2; omega

/-- A subshift over `A × Bool` is flip-invariant if and only if its bi-infinite factor language is
closed under `FreeGroup.invRev`. -/
theorem isFlipInvariantSubshift_iff_invRev_mem_biLanguage {A : Type*} [TopologicalSpace A]
    (X : Subshift (A × Bool) ℤ) :
    IsFlipInvariantSubshift X ↔
      ∀ w ∈ X.biLanguage, _root_.FreeGroup.invRev w ∈ X.biLanguage := by
  rw [isFlipInvariantSubshift_iff]
  refine ⟨fun hflip w hw ↦ ?_, fun hinv x hx ↦ ?_⟩
  -- Step 1: Forward direction by slicing the flipped configuration.
  · obtain ⟨x, hx, i, hw_eq⟩ := hw
    refine ⟨fun k ↦ _root_.FreeGroup.invLetter (x (-1 - k)), hflip x hx, -i - (w.length : ℤ),
      ?_⟩
    rw [← hw_eq, _root_.FreeGroup.invRev_length, InfiniteWord.length_biSlice,
      biSlice_flip_eq_invRev, show -(-i - (w.length : ℤ)) - (w.length : ℤ) = i by omega]
  -- Step 2: Converse direction by closedness of `X` and matching symmetric cylinders.
  · let y : ℤ → A × Bool := fun k ↦ _root_.FreeGroup.invLetter (x (-1 - k))
    change y ∈ X
    rw [← Subshift.mem_carrier, ← X.isClosed.closure_eq, mem_closure_iff]
    intro V hVo hyV
    obtain ⟨U, u, hu, hpi⟩ := isOpen_pi_iff.mp hVo y hyV
    let M : ℕ := U.sup Int.natAbs
    have hy_slice : InfiniteWord.biSlice y (-(M : ℤ)) (2 * M + 1) ∈ X.biLanguage := by
      dsimp only [y]
      rw [biSlice_flip_eq_invRev]
      exact hinv _ ⟨x, hx, -(-(M : ℤ)) - ((2 * M + 1 : ℕ) : ℤ), by simp⟩
    obtain ⟨z, hzX, i, hzi⟩ := hy_slice
    refine ⟨shift (i + (M : ℤ)) z, hpi ?_, X.mapsTo (i + (M : ℤ)) hzX⟩
    intro j hjU
    have hj_abs : j.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hjU
    let k : ℕ := (j + (M : ℤ)).toNat
    have hk_lt : k < 2 * M + 1 := by omega
    have hget := congrArg (·[k]?) hzi
    rw [List.getElem?_eq_getElem (by simp only [InfiniteWord.length_biSlice]; exact hk_lt),
      List.getElem?_eq_getElem (by simp only [InfiniteWord.length_biSlice]; exact hk_lt),
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
    have hz_eq : shift (i + (M : ℤ)) z j = y j := by
      simp only [shift_apply]
      rw [show i + (M : ℤ) + j = i + (k : ℤ) by omega,
        show j = -(M : ℤ) + (k : ℤ) by omega]
      exact Option.some.inj hget
    rw [hz_eq]
    exact (hu j hjU).2

/-- The oriented double subshift of `X : Subshift A ℤ`, consisting of `i ↦ (x i, true)` and
`i ↦ (x (-1 - i), false)` for `x ∈ X`. -/
def doubleSubshift {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) : Subshift (A × Bool) ℤ where
  carrier := {y : ℤ → A × Bool | ∃ x ∈ X,
    y = (fun i ↦ (x i, true)) ∨ y = (fun i ↦ (x (-1 - i), false))}
  isClosed := by
    let S₁ : Set (ℤ → A × Bool) := {y | (∀ i : ℤ, (y i).2 = true) ∧ (fun i ↦ (y i).1) ∈ X}
    let S₂ : Set (ℤ → A × Bool) :=
      {y | (∀ i : ℤ, (y i).2 = false) ∧ (fun i ↦ (y (-1 - i)).1) ∈ X}
    have hEq : {y : ℤ → A × Bool | ∃ x ∈ X,
        y = (fun i ↦ (x i, true)) ∨ y = (fun i ↦ (x (-1 - i), false))} = S₁ ∪ S₂ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl | rfl⟩
        · exact Or.inl ⟨fun _ ↦ rfl, hx⟩
        · exact Or.inr ⟨fun _ ↦ rfl, by simpa [show ∀ i : ℤ, -1 - (-1 - i) = i by omega] using hx⟩
      · rintro (⟨hb, hx⟩ | ⟨hb, hx⟩)
        · exact ⟨fun i ↦ (y i).1, hx, Or.inl (funext fun i ↦ Prod.ext rfl (hb i))⟩
        · exact ⟨fun i ↦ (y (-1 - i)).1, hx, Or.inr (funext fun i ↦
            Prod.ext (by simp [show (-1 : ℤ) - (-1 - i) = i by omega]) (hb i))⟩
    have hconst : ∀ b : Bool, IsClosed {y : ℤ → A × Bool | ∀ i : ℤ, (y i).2 = b} := fun b ↦ by
      rw [show {y : ℤ → A × Bool | ∀ i : ℤ, (y i).2 = b} =
          ⋂ i : ℤ, (fun y : ℤ → A × Bool ↦ (y i).2) ⁻¹' {b} by ext y; simp]
      exact isClosed_iInter fun i ↦ isClosed_singleton.preimage
        (continuous_snd.comp (continuous_apply i))
    rw [hEq]
    exact ((hconst true).inter (X.isClosed.preimage
        (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)))).union
      ((hconst false).inter (X.isClosed.preimage
        (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply (-1 - i)))))
  mapsTo g y hy := by
    rcases hy with ⟨x, hx, rfl | rfl⟩
    · exact ⟨shift g x, X.mapsTo g hx, Or.inl (funext fun i ↦ by simp [shift_apply])⟩
    · refine ⟨shift (-g) x, X.mapsTo (-g) hx, Or.inr (funext fun i ↦ ?_)⟩
      simp only [shift_apply]; congr 2; omega

/-- Definitional carrier formula for `doubleSubshift`. -/
lemma doubleSubshift_def {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) :
    (doubleSubshift X : Set (ℤ → A × Bool)) = {y : ℤ → A × Bool | ∃ x ∈ X,
      y = (fun i ↦ (x i, true)) ∨ y = (fun i ↦ (x (-1 - i), false))} := by
  rw [doubleSubshift]; rfl

/-- Membership characterization for `doubleSubshift`. -/
@[grind =] theorem mem_doubleSubshift_iff {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {y : ℤ → A × Bool} :
    y ∈ doubleSubshift X ↔ ∃ x ∈ X,
      y = (fun i ↦ (x i, true)) ∨ y = (fun i ↦ (x (-1 - i), false)) := by
  rw [← SetLike.mem_coe, doubleSubshift_def]; rfl

/-- The positive orientation embedding `i ↦ (x i, true)` lies in `doubleSubshift X`. -/
theorem pos_mem_doubleSubshift {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ}
    {x : ℤ → A} (hx : x ∈ X) : (fun i ↦ (x i, true)) ∈ doubleSubshift X :=
  (mem_doubleSubshift_iff).mpr ⟨x, hx, Or.inl rfl⟩

/-- The reversed negative orientation embedding `i ↦ (x (-1 - i), false)` lies in
`doubleSubshift X`. -/
theorem neg_mem_doubleSubshift {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ}
    {x : ℤ → A} (hx : x ∈ X) : (fun i ↦ (x (-1 - i), false)) ∈ doubleSubshift X :=
  (mem_doubleSubshift_iff).mpr ⟨x, hx, Or.inr rfl⟩

/-- Every oriented double subshift is reduced. -/
theorem isReducedSubshift_doubleSubshift {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (X : Subshift A ℤ) :
    IsReducedSubshift (doubleSubshift X) := by
  rw [isReducedSubshift_iff]
  intro y hy
  rw [mem_doubleSubshift_iff] at hy
  rcases hy with ⟨x, _, rfl | rfl⟩ <;> intro i <;> simp [_root_.FreeGroup.invLetter_def]

/-- Every oriented double subshift is flip-invariant. -/
theorem isFlipInvariantSubshift_doubleSubshift {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℤ) :
    IsFlipInvariantSubshift (doubleSubshift X) := by
  rw [isFlipInvariantSubshift_iff]
  intro y hy
  rw [mem_doubleSubshift_iff] at hy ⊢
  rcases hy with ⟨x, hx, rfl | rfl⟩
  · exact ⟨x, hx, Or.inr (funext fun i ↦ by simp [_root_.FreeGroup.invLetter_def])⟩
  · exact ⟨x, hx, Or.inl (funext fun i ↦ by
      simp [_root_.FreeGroup.invLetter_def, show -1 - (-1 - i) = i by omega])⟩

/-- The `0`-factor complexity of `doubleSubshift X` is `1` whenever `X` is nonempty. -/
theorem biComplexity_doubleSubshift_zero {A : Type*} [TopologicalSpace A] {X : Subshift A ℤ}
    (hX : (X : Set (ℤ → A)).Nonempty) : (doubleSubshift X).biComplexity 0 = 1 := by
  obtain ⟨x, hx⟩ := hX
  exact Subshift.biComplexity_zero ⟨fun i ↦ (x i, true), pos_mem_doubleSubshift hx⟩

private lemma biSlice_neg_double {A : Type*} (x : ℤ → A) (i : ℤ) (n : ℕ) :
    InfiniteWord.biSlice (fun j ↦ (x (-1 - j), false)) i n =
      (InfiniteWord.biSlice x (-i - (n : ℤ)) n).reverse.map fun a ↦ (a, false) := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hk' : k < n := by simpa using hk
  simp only [List.getElem_map, List.getElem_reverse, InfiniteWord.length_biSlice,
    InfiniteWord.getElem_biSlice]
  congr 2; omega

/-- For every `n ≥ 1`, the factor complexity of `doubleSubshift X` equals `2 * X.biComplexity n`. -/
theorem biComplexity_doubleSubshift {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) {n : ℕ}
    (hn : 1 ≤ n) : (doubleSubshift X).biComplexity n = 2 * X.biComplexity n := by
  let fPos : List A → List (A × Bool) := List.map fun a ↦ (a, true)
  let fNeg : List A → List (A × Bool) := fun w ↦ w.reverse.map fun a ↦ (a, false)
  have hfPos_inj : Function.Injective fPos := fun _ _ h ↦ by
    simpa [fPos, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) h
  have hfNeg_inj : Function.Injective fNeg := fun _ _ h ↦ by
    have h' := congrArg (List.map Prod.fst) h
    simp only [fNeg, List.map_map, Function.comp_def, List.map_id'] at h'
    exact List.reverse_injective h'
  -- Step 1: Decompose length-`n` factors into positive and inverted images of `X`-factors.
  have hLang : (doubleSubshift X).biLanguageOfLength n =
      (fPos '' X.biLanguageOfLength n) ∪ (fNeg '' X.biLanguageOfLength n) := by
    ext u
    simp only [Subshift.mem_biLanguageOfLength_iff, mem_doubleSubshift_iff, Set.mem_union,
      Set.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl | rfl⟩, i, rfl⟩
      · exact Or.inl ⟨InfiniteWord.biSlice x i n, ⟨x, hx, i, rfl⟩,
          List.ext_getElem (by simp [fPos]) fun _ _ _ ↦ by simp [fPos]⟩
      · exact Or.inr ⟨InfiniteWord.biSlice x (-i - (n : ℤ)) n, ⟨x, hx, -i - (n : ℤ), rfl⟩,
          (biSlice_neg_double x i n).symm⟩
    · rintro (⟨w, ⟨x, hx, i, rfl⟩, rfl⟩ | ⟨w, ⟨x, hx, i, rfl⟩, rfl⟩)
      · exact ⟨fun j ↦ (x j, true), ⟨x, hx, Or.inl rfl⟩, i,
          List.ext_getElem (by simp [fPos]) fun _ _ _ ↦ by simp [fPos]⟩
      · refine ⟨fun j ↦ (x (-1 - j), false), ⟨x, hx, Or.inr rfl⟩, -i - (n : ℤ), ?_⟩
        rw [biSlice_neg_double, show -(-i - (n : ℤ)) - (n : ℤ) = i by omega]
  -- Step 2: Positive and negative length-`n` factors (`n ≥ 1`) are disjoint by their first sign.
  have hDisj : Disjoint (fPos '' X.biLanguageOfLength n) (fNeg '' X.biLanguageOfLength n) := by
    rw [Set.disjoint_left]
    rintro u ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hu⟩
    have h0 := congrArg (·[0]?) hu
    have hl₁ : 0 < (fPos w₁).length := by
      change 0 < (List.map (fun a ↦ (a, true)) w₁).length
      rw [List.length_map, Subshift.length_eq_of_mem_biLanguageOfLength hw₁]; omega
    have hl₂ : 0 < (fNeg w₂).length := by
      change 0 < (w₂.reverse.map (fun a ↦ (a, false))).length
      rw [List.length_map, List.length_reverse,
        Subshift.length_eq_of_mem_biLanguageOfLength hw₂]; omega
    rw [List.getElem?_eq_getElem hl₁, List.getElem?_eq_getElem hl₂] at h0
    simp only [fPos, fNeg, List.getElem_map, Option.some.injEq, Prod.mk.injEq] at h0
    exact Bool.false_ne_true h0.2
  -- Step 3: Conclude by cardinality of the disjoint union (finite and infinite cases).
  rw [Subshift.biComplexity_def, Subshift.biComplexity_def, hLang]
  by_cases hfin : (X.biLanguageOfLength n).Finite
  · rw [Set.ncard_union_eq hDisj (hfin.image fPos) (hfin.image fNeg),
      Set.ncard_image_of_injective _ hfPos_inj, Set.ncard_image_of_injective _ hfNeg_inj, two_mul]
  · have hinf : ((fPos '' X.biLanguageOfLength n) ∪
        (fNeg '' X.biLanguageOfLength n)).Infinite := fun hU ↦
      hfin ((hU.subset Set.subset_union_left).of_finite_image hfPos_inj.injOn)
    rw [Set.Infinite.ncard hinf, Set.Infinite.ncard hfin, mul_zero]

end ReducedAndDoubleSubshifts

end PaperLib.SymbolicDynamics.FullShift

namespace PaperLib.FreeGroup

universe u v w

open _root_.FreeGroup _root_.SymbolicDynamics.FullShift PaperLib.SymbolicDynamics.FullShift

section ReducedLamination

variable {A : Type*}

/-- The ray-pair map `rayPairOfBiWord` is continuous on the reduced subshift `reducedSubshift A`. -/
@[fun_prop] theorem continuous_rayPairOfBiWord [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (fun x : reducedSubshift A ↦
      rayPairOfBiWord x.1 ((mem_reducedSubshift_iff A).mp x.2)) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · rw [isInducing_reducedRay_seq.continuous_iff]
    change Continuous (fun (x : reducedSubshift A) (n : ℕ) ↦
      (rayPairOfBiWord x.1 ((mem_reducedSubshift_iff A).mp x.2)).1.1.seq n)
    rw [continuous_pi_iff]; intro n
    exact (continuous_of_discreteTopology (f := invLetter)).comp
      ((continuous_apply (-1 - (n : ℤ))).comp continuous_subtype_val)
  · rw [isInducing_reducedRay_seq.continuous_iff]
    change Continuous (fun (x : reducedSubshift A) (n : ℕ) ↦
      (rayPairOfBiWord x.1 ((mem_reducedSubshift_iff A).mp x.2)).1.2.seq n)
    rw [continuous_pi_iff]; intro n
    exact (continuous_apply (n : ℤ)).comp continuous_subtype_val

/-- A reduced algebraic lamination over alphabet `A`: a closed, `FreeGroup A`-invariant,
flip-invariant subset of `DoubleBoundary A`. -/
@[ext]
structure ReducedLamination (A : Type*) [TopologicalSpace A] where
  /-- The underlying set of pairs of distinct reduced rays. -/
  carrier : Set (DoubleBoundary A)
  /-- Topological closedness in `DoubleBoundary A`. -/
  isClosed : IsClosed carrier
  /-- Invariance under left multiplication by `FreeGroup A`. -/
  smul_mem : ∀ (g : _root_.FreeGroup A) {p : DoubleBoundary A}, p ∈ carrier → g • p ∈ carrier
  /-- Invariance under swapping the two boundary endpoints. -/
  flip_mem : ∀ {p : DoubleBoundary A}, p ∈ carrier → DoubleBoundary.flip p ∈ carrier

namespace ReducedLamination

variable [TopologicalSpace A]

instance instSetLike : SetLike (ReducedLamination A) (DoubleBoundary A) where
  coe L := L.carrier; coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

instance instPartialOrder : PartialOrder (ReducedLamination A) :=
  .ofSetLike (ReducedLamination A)

@[simp] theorem mem_mk {s : Set (DoubleBoundary A)} {hcl hsm hfl} {p : DoubleBoundary A} :
    p ∈ (⟨s, hcl, hsm, hfl⟩ : ReducedLamination A) ↔ p ∈ s := Iff.rfl

@[simp] theorem coe_mk {s : Set (DoubleBoundary A)} {hcl hsm hfl} :
    ((⟨s, hcl, hsm, hfl⟩ : ReducedLamination A) : Set (DoubleBoundary A)) = s := rfl

/-- Left multiplication by `g : FreeGroup A` preserves membership in `L`. -/
theorem smul_mem' (L : ReducedLamination A) (g : _root_.FreeGroup A) {p : DoubleBoundary A}
    (hp : p ∈ L) : g • p ∈ L :=
  L.smul_mem g hp

/-- Swapping the two boundary endpoints preserves membership in `L`. -/
theorem flip_mem' (L : ReducedLamination A) {p : DoubleBoundary A} (hp : p ∈ L) :
    DoubleBoundary.flip p ∈ L :=
  L.flip_mem hp

noncomputable instance instCompleteLattice [DiscreteTopology A] :
    CompleteLattice (ReducedLamination A) where
  sup L₁ L₂ := ⟨L₁ ∪ L₂, L₁.isClosed.union L₂.isClosed,
    fun g {_} hp ↦ hp.elim (fun h ↦ Or.inl (L₁.smul_mem g h)) (fun h ↦ Or.inr (L₂.smul_mem g h)),
    fun {_} hp ↦ hp.elim (fun h ↦ Or.inl (L₁.flip_mem h)) (fun h ↦ Or.inr (L₂.flip_mem h))⟩
  le_sup_left _ _ := subset_union_left; le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf L₁ L₂ := ⟨L₁ ∩ L₂, L₁.isClosed.inter L₂.isClosed,
    fun g {_} hp ↦ ⟨L₁.smul_mem g hp.1, L₂.smul_mem g hp.2⟩,
    fun {_} hp ↦ ⟨L₁.flip_mem hp.1, L₂.flip_mem hp.2⟩⟩
  inf_le_left _ _ := inter_subset_left; inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  sSup S :=
    { carrier := closure (⋃ L ∈ S, (L : Set (DoubleBoundary A)))
      isClosed := isClosed_closure
      smul_mem := fun g {_} hp ↦ MapsTo.closure (fun _ hq ↦ by
        rcases mem_iUnion₂.mp hq with ⟨L, hL, hpL⟩
        exact mem_iUnion₂.mpr ⟨L, hL, L.smul_mem g hpL⟩) (continuous_const_smul g) hp
      flip_mem := fun {_} hp ↦ MapsTo.closure (fun _ hq ↦ by
        rcases mem_iUnion₂.mp hq with ⟨L, hL, hpL⟩
        exact mem_iUnion₂.mpr ⟨L, hL, L.flip_mem hpL⟩) DoubleBoundary.continuous_flip hp }
  isLUB_sSup _ := ⟨fun _ hL ↦ (subset_biUnion_of_mem hL).trans subset_closure,
    fun M hM ↦ closure_minimal (iUnion₂_subset hM) M.isClosed⟩
  sInf S := ⟨⋂ L ∈ S, (L : Set (DoubleBoundary A)), isClosed_biInter fun L _ ↦ L.isClosed,
    fun g {_} hp ↦ mem_iInter₂.mpr fun L hL ↦ L.smul_mem g (mem_iInter₂.mp hp L hL),
    fun {_} hp ↦ mem_iInter₂.mpr fun L hL ↦ L.flip_mem (mem_iInter₂.mp hp L hL)⟩
  isGLB_sInf _ := ⟨fun _ hL ↦ biInter_subset_of_mem hL, fun _ hM ↦ subset_iInter₂ hM⟩
  top := ⟨Set.univ, isClosed_univ, fun _ {_} _ ↦ trivial, fun {_} _ ↦ trivial⟩
  le_top _ := subset_univ _
  bot := ⟨∅, isClosed_empty, fun _ {_} h ↦ h, fun {_} h ↦ h⟩
  bot_le _ := empty_subset _

@[simp] theorem mem_sup [DiscreteTopology A] {L₁ L₂ : ReducedLamination A} {p : DoubleBoundary A} :
    p ∈ L₁ ⊔ L₂ ↔ p ∈ L₁ ∨ p ∈ L₂ := Iff.rfl

@[simp] theorem mem_inf [DiscreteTopology A] {L₁ L₂ : ReducedLamination A} {p : DoubleBoundary A} :
    p ∈ L₁ ⊓ L₂ ↔ p ∈ L₁ ∧ p ∈ L₂ := Iff.rfl

@[simp] theorem mem_top [DiscreteTopology A] {p : DoubleBoundary A} :
    p ∈ (⊤ : ReducedLamination A) := trivial

@[simp] theorem notMem_bot [DiscreteTopology A] {p : DoubleBoundary A} :
    p ∉ (⊥ : ReducedLamination A) := id

end ReducedLamination

private lemma rayPairOfBiWord_shift_one {A : Type*} (y : ℤ → A × Bool)
    (hy : ∀ i : ℤ, y (i + 1) ≠ invLetter (y i))
    (hy1 : ∀ i : ℤ, shift (1 : ℤ) y (i + 1) ≠ invLetter (shift (1 : ℤ) y i)) :
    rayPairOfBiWord (shift (1 : ℤ) y) hy1 = mk [invLetter (y 0)] • rayPairOfBiWord y hy := by
  apply Subtype.ext; apply Prod.ext <;> apply ReducedRay.ext <;> funext n
  · have hneq : (rayPairOfBiWord y hy).1.1.seq 0 ≠ invLetter (invLetter (y 0)) := by
      rw [invLetter_invLetter, rayPairOfBiWord_fst_seq]
      exact fun h ↦ hy (-1) (by simpa using h.symm)
    change invLetter (y (1 + (-1 - (n : ℤ)))) =
      (mulLetterRay (invLetter (y 0)) (rayPairOfBiWord y hy).1.1).seq n
    rw [mulLetterRay_seq_of_ne hneq]; cases n with
    | zero => simp
    | succ n => simp only [rayPairOfBiWord_fst_seq]; congr 2; omega
  · have heq0 : (rayPairOfBiWord y hy).1.2.seq 0 = invLetter (invLetter (y 0)) := by simp
    change y (1 + (n : ℤ)) = (mulLetterRay (invLetter (y 0)) (rayPairOfBiWord y hy).1.2).seq n
    rw [mulLetterRay_seq_of_eq heq0]; simp [add_comm]

private lemma rayPairOfBiWord_shift_neg_one {A : Type*} (y : ℤ → A × Bool)
    (hy : ∀ i : ℤ, y (i + 1) ≠ invLetter (y i))
    (hy1 : ∀ i : ℤ, shift (-1 : ℤ) y (i + 1) ≠ invLetter (shift (-1 : ℤ) y i)) :
    rayPairOfBiWord (shift (-1 : ℤ) y) hy1 = mk [y (-1)] • rayPairOfBiWord y hy := by
  apply Subtype.ext; apply Prod.ext <;> apply ReducedRay.ext <;> funext n
  · have heq0 : (rayPairOfBiWord y hy).1.1.seq 0 = invLetter (y (-1)) := by simp
    change invLetter (y (-1 + (-1 - (n : ℤ)))) =
      (mulLetterRay (y (-1)) (rayPairOfBiWord y hy).1.1).seq n
    rw [mulLetterRay_seq_of_eq heq0]; simp only [rayPairOfBiWord_fst_seq]; congr 2; omega
  · have hneq : (rayPairOfBiWord y hy).1.2.seq 0 ≠ invLetter (y (-1)) := by simpa using hy (-1)
    change y (-1 + (n : ℤ)) = (mulLetterRay (y (-1)) (rayPairOfBiWord y hy).1.2).seq n
    rw [mulLetterRay_seq_of_ne hneq]; cases n with
    | zero => simp
    | succ n => simp only [rayPairOfBiWord_snd_seq]; congr 1; omega

private lemma exists_smul_rayPairOfBiWord_shift {A : Type*} (k : ℤ) (x : ℤ → A × Bool)
    (hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i))
    (hxk : ∀ i : ℤ, shift k x (i + 1) ≠ invLetter (shift k x i)) :
    ∃ g : _root_.FreeGroup A, rayPairOfBiWord (shift k x) hxk = g • rayPairOfBiWord x hx := by
  induction k using Int.induction_on generalizing x with
  | zero =>
    refine ⟨1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;> apply ReducedRay.ext <;> funext n <;> simp
  | succ k ih =>
    have hxk' : ∀ i : ℤ, shift (k : ℤ) x (i + 1) ≠ invLetter (shift (k : ℤ) x i) := fun i ↦ by
      simpa [shift_apply, add_assoc] using hx ((k : ℤ) + i)
    obtain ⟨g, hg⟩ := ih x hx hxk'
    have hshift : shift ((k : ℤ) + 1) x = shift (1 : ℤ) (shift (k : ℤ) x) := by
      funext i; simp [shift_apply, add_assoc]
    have hxk1 : ∀ i : ℤ, shift (1 : ℤ) (shift (k : ℤ) x) (i + 1) ≠
        invLetter (shift (1 : ℤ) (shift (k : ℤ) x) i) := fun i ↦ by
      simpa only [← hshift] using hxk i
    refine ⟨mk [invLetter (shift (k : ℤ) x 0)] * g, ?_⟩
    have hsub : rayPairOfBiWord (shift ((k : ℤ) + 1) x) hxk =
        rayPairOfBiWord (shift (1 : ℤ) (shift (k : ℤ) x)) hxk1 := by
      apply Subtype.ext; apply Prod.ext <;> apply ReducedRay.ext <;> funext n <;> simp [hshift]
    rw [hsub, rayPairOfBiWord_shift_one _ hxk' hxk1, hg, mul_smul]
  | pred k ih =>
    have hxk' : ∀ i : ℤ, shift (-k : ℤ) x (i + 1) ≠ invLetter (shift (-k : ℤ) x i) := fun i ↦ by
      simpa [shift_apply, add_assoc] using hx ((-k : ℤ) + i)
    obtain ⟨g, hg⟩ := ih x hx hxk'
    have hshift : shift ((-k : ℤ) - 1) x = shift (-1 : ℤ) (shift (-k : ℤ) x) := by
      funext i; simp only [shift_apply]; congr 1; omega
    have hxk1 : ∀ i : ℤ, shift (-1 : ℤ) (shift (-k : ℤ) x) (i + 1) ≠
        invLetter (shift (-1 : ℤ) (shift (-k : ℤ) x) i) := fun i ↦ by
      simpa only [← hshift] using hxk i
    refine ⟨mk [shift (-k : ℤ) x (-1)] * g, ?_⟩
    have hsub : rayPairOfBiWord (shift ((-k : ℤ) - 1) x) hxk =
        rayPairOfBiWord (shift (-1 : ℤ) (shift (-k : ℤ) x)) hxk1 := by
      apply Subtype.ext; apply Prod.ext <;> apply ReducedRay.ext <;> funext n <;> simp [hshift]
    rw [hsub, rayPairOfBiWord_shift_neg_one _ hxk' hxk1, hg, mul_smul]

/-- Canonical equivalence between reduced algebraic laminations over `A` and reduced
flip-invariant two-sided subshifts over `A × Bool`. -/
noncomputable def reducedLaminationEquivSubshift
    (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    ReducedLamination A ≃
      {X : Subshift (A × Bool) ℤ // IsReducedSubshift X ∧ IsFlipInvariantSubshift X} where
  toFun L :=
    ⟨{ carrier := {x : ℤ → A × Bool | ∃ hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i),
          rayPairOfBiWord x hx ∈ L}
       isClosed := by
         let f : reducedSubshift A → DoubleBoundary A :=
           fun x ↦ rayPairOfBiWord x.1 ((mem_reducedSubshift_iff A).mp x.2)
         have hEmb :
             Topology.IsClosedEmbedding (Subtype.val : reducedSubshift A → (ℤ → A × Bool)) :=
           (reducedSubshift A).isClosed.isClosedEmbedding_subtypeVal
         have hEq : {x : ℤ → A × Bool | ∃ hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i),
             rayPairOfBiWord x hx ∈ L} = Subtype.val '' (f ⁻¹' L.carrier) := by
           ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
           exact ⟨fun ⟨hx, hL⟩ ↦ ⟨x, (mem_reducedSubshift_iff A).mpr hx, hL, rfl⟩,
             fun ⟨_, hx, hL, rfl⟩ ↦ ⟨(mem_reducedSubshift_iff A).mp hx, hL⟩⟩
         rw [hEq]; exact hEmb.isClosedMap _ (L.isClosed.preimage continuous_rayPairOfBiWord)
       mapsTo := fun g x ⟨hx, hL⟩ ↦ by
         have hgx : ∀ i : ℤ, shift g x (i + 1) ≠ invLetter (shift g x i) :=
           (mem_reducedSubshift_iff A).mp
             ((reducedSubshift A).mapsTo g ((mem_reducedSubshift_iff A).mpr hx))
         obtain ⟨h, hh⟩ := exists_smul_rayPairOfBiWord_shift g x hx hgx
         exact ⟨hgx, hh ▸ L.smul_mem h hL⟩ },
     ⟨fun _ ⟨hx, _⟩ ↦ (mem_reducedSubshift_iff A).mpr hx, fun x ⟨hx, hL⟩ ↦ by
       have hfx : ∀ i : ℤ, invLetter (x (-1 - (i + 1))) ≠ invLetter (invLetter (x (-1 - i))) :=
         (mem_reducedSubshift_iff A).mp
           (isFlipInvariantSubshift_reducedSubshift A x ((mem_reducedSubshift_iff A).mpr hx))
       exact ⟨hfx, by rw [rayPairOfBiWord_flip x hx hfx]; exact L.flip_mem hL⟩⟩⟩
  invFun X :=
    { carrier := biWord ⁻¹' (X.1 : Set (ℤ → A × Bool))
      isClosed := X.1.isClosed.preimage continuous_biWord
      smul_mem := fun g {_} hp ↦ by
        obtain ⟨k, hk⟩ := DoubleBoundary.exists_shift_biWord_eq_biWord_smul g _
        change biWord (g • _) ∈ X.1; rw [hk]; exact X.1.mapsTo k hp
      flip_mem := fun {_} hp ↦ by
        change biWord (DoubleBoundary.flip _) ∈ X.1; rw [biWord_flip]
        exact (isFlipInvariantSubshift_iff.mp X.2.2) _ hp }
  left_inv L := by
    ext p
    change (∃ hx : ∀ i : ℤ, biWord p (i + 1) ≠ invLetter (biWord p i),
      rayPairOfBiWord (biWord p) hx ∈ L) ↔ p ∈ L
    refine ⟨fun ⟨_, hL⟩ ↦ ?_, fun hp ↦ ⟨biWord_reduced p, ?_⟩⟩
    · rw [DoubleBoundary.rayPairOfBiWord_biWord_eq_smul] at hL
      have hm := L.smul_mem (mk (p.1.1.prefixWord (lcpRay p.1.1 p.1.2 p.2))) hL
      rwa [← mul_smul, mul_inv_cancel, one_smul] at hm
    · rw [DoubleBoundary.rayPairOfBiWord_biWord_eq_smul]; exact L.smul_mem _ hp
  right_inv X := by
    apply Subtype.ext; ext x
    change (∃ hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i),
      biWord (rayPairOfBiWord x hx) ∈ X.1) ↔ x ∈ X.1
    simp only [biWord_rayPairOfBiWord]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨(mem_reducedSubshift_iff A).mp (X.2.1 hx), hx⟩⟩

/-- Membership characterization for the subshift corresponding to a `ReducedLamination`. -/
theorem mem_reducedLaminationEquivSubshift_iff [TopologicalSpace A] [DiscreteTopology A]
    (L : ReducedLamination A) {x : ℤ → A × Bool} :
    x ∈ (reducedLaminationEquivSubshift A L).1 ↔
      ∃ hx : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i), rayPairOfBiWord x hx ∈ L := by
  rw [reducedLaminationEquivSubshift]; rfl

/-- The bi-infinite word `biWord p` of any ray pair `p ∈ L` belongs to the subshift of `L`. -/
theorem biWord_mem_reducedLaminationEquivSubshift [TopologicalSpace A] [DiscreteTopology A]
    {L : ReducedLamination A} {p : DoubleBoundary A} (hp : p ∈ L) :
    biWord p ∈ (reducedLaminationEquivSubshift A L).1 := by
  rw [mem_reducedLaminationEquivSubshift_iff]
  exact ⟨biWord_reduced p,
    by rw [DoubleBoundary.rayPairOfBiWord_biWord_eq_smul]; exact L.smul_mem _ hp⟩

/-- The equivalence `reducedLaminationEquivSubshift A` is an order isomorphism. -/
theorem reducedLaminationEquivSubshift_le_iff [TopologicalSpace A] [DiscreteTopology A]
    {L₁ L₂ : ReducedLamination A} :
    (reducedLaminationEquivSubshift A L₁).1 ≤
      (reducedLaminationEquivSubshift A L₂).1 ↔ L₁ ≤ L₂ := by
  refine ⟨fun h p hp ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨_, hp'⟩ := (mem_reducedLaminationEquivSubshift_iff L₂).mp
      (h (biWord_mem_reducedLaminationEquivSubshift hp))
    rw [DoubleBoundary.rayPairOfBiWord_biWord_eq_smul] at hp'
    have hm := L₂.smul_mem (mk (p.1.1.prefixWord (lcpRay p.1.1 p.1.2 p.2))) hp'
    rwa [← mul_smul, mul_inv_cancel, one_smul] at hm
  · rw [mem_reducedLaminationEquivSubshift_iff] at hx ⊢
    exact ⟨hx.1, h hx.2⟩

end ReducedLamination

section AlgebraicLaminationSection

/-- Pairs of distinct points in the basis-free boundary `FreeGroupBoundary F`. -/
@[ext]
structure DoubleBoundaryGroup (F : Type*) [Group F] where
  /-- The first (negative/backward) boundary endpoint. -/
  fst : FreeGroupBoundary F
  /-- The second (positive/forward) boundary endpoint. -/
  snd : FreeGroupBoundary F
  /-- The two boundary endpoints are distinct. -/
  ne : fst ≠ snd

namespace DoubleBoundaryGroup

variable {F : Type*} [Group F]

/-- Forgetful embedding `DoubleBoundaryGroup F → FreeGroupBoundary F × FreeGroupBoundary F`. -/
@[expose] def toProd (p : DoubleBoundaryGroup F) :
    FreeGroupBoundary F × FreeGroupBoundary F :=
  (p.fst, p.snd)

/-- The projection `DoubleBoundaryGroup.toProd` is injective. -/
theorem toProd_injective : Function.Injective (toProd (F := F)) := fun _ _ h ↦
  DoubleBoundaryGroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance instTopologicalSpace : TopologicalSpace (DoubleBoundaryGroup F) :=
  TopologicalSpace.induced toProd inferInstance

lemma isInducing_toProd : Topology.IsInducing (toProd (F := F)) := ⟨rfl⟩

lemma isEmbedding_toProd : Topology.IsEmbedding (toProd (F := F)) :=
  ⟨isInducing_toProd, toProd_injective⟩

/-- `toProd` is continuous. -/
@[fun_prop] theorem continuous_toProd : Continuous (toProd (F := F)) :=
  isInducing_toProd.continuous

/-- The first endpoint projection `DoubleBoundaryGroup.fst` is continuous. -/
@[fun_prop] theorem continuous_fst : Continuous (fst (F := F)) :=
  _root_.continuous_fst.comp continuous_toProd

/-- The second endpoint projection `DoubleBoundaryGroup.snd` is continuous. -/
@[fun_prop] theorem continuous_snd : Continuous (snd (F := F)) :=
  _root_.continuous_snd.comp continuous_toProd

/-- A map into `DoubleBoundaryGroup F` is continuous iff both endpoint maps are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → DoubleBoundaryGroup F} :
    Continuous f ↔ Continuous (fun x ↦ (f x).fst) ∧ Continuous (fun x ↦ (f x).snd) := by
  rw [isInducing_toProd.continuous_iff, continuous_prodMk]; rfl

instance instT2Space : T2Space (DoubleBoundaryGroup F) := isEmbedding_toProd.t2Space

/-- Swap the two boundary endpoints of a `DoubleBoundaryGroup` pair. -/
@[expose] def flip (p : DoubleBoundaryGroup F) : DoubleBoundaryGroup F :=
  ⟨p.snd, p.fst, p.ne.symm⟩

@[simp, grind =] lemma flip_fst (p : DoubleBoundaryGroup F) : (flip p).fst = p.snd := rfl

@[simp, grind =] lemma flip_snd (p : DoubleBoundaryGroup F) : (flip p).snd = p.fst := rfl

/-- `DoubleBoundaryGroup.flip` is an involution. -/
@[simp, grind =] theorem flip_flip (p : DoubleBoundaryGroup F) : flip (flip p) = p := rfl

/-- `DoubleBoundaryGroup.flip` is involutive. -/
theorem flip_involutive : Function.Involutive (flip (F := F)) := flip_flip

/-- `DoubleBoundaryGroup.flip` is injective. -/
theorem flip_injective : Function.Injective (flip (F := F)) := flip_involutive.injective

/-- Swapping the two endpoints on `DoubleBoundaryGroup F` is continuous. -/
@[fun_prop] theorem continuous_flip : Continuous (flip (F := F)) :=
  continuous_iff.mpr ⟨continuous_snd, continuous_fst⟩

noncomputable instance instSMul : SMul F (DoubleBoundaryGroup F) where
  smul g p := ⟨g • p.fst, g • p.snd, fun h ↦
    p.ne (by simpa [← mul_smul] using congrArg (g⁻¹ • ·) h)⟩

@[simp] theorem smul_fst (g : F) (p : DoubleBoundaryGroup F) : (g • p).fst = g • p.fst := rfl

@[simp] theorem smul_snd (g : F) (p : DoubleBoundaryGroup F) : (g • p).snd = g • p.snd := rfl

noncomputable instance instMulAction : MulAction F (DoubleBoundaryGroup F) where
  one_smul _ := DoubleBoundaryGroup.ext (one_smul _ _) (one_smul _ _)
  mul_smul g₁ g₂ _ := DoubleBoundaryGroup.ext (mul_smul g₁ g₂ _) (mul_smul g₁ g₂ _)

instance instContinuousConstSMul : ContinuousConstSMul F (DoubleBoundaryGroup F) where
  continuous_const_smul g :=
    continuous_iff.mpr
      ⟨(continuous_const_smul g).comp continuous_fst,
        (continuous_const_smul g).comp continuous_snd⟩

end DoubleBoundaryGroup

/-- Basis-induced homeomorphism `DoubleBoundaryGroup F ≃ₜ DoubleBoundary A`. -/
noncomputable def doubleBoundaryHomeomorph {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) : DoubleBoundaryGroup F ≃ₜ DoubleBoundary A where
  toFun p := ⟨(boundaryHomeomorph b p.fst, boundaryHomeomorph b p.snd),
    fun h ↦ p.ne ((boundaryHomeomorph b).injective h)⟩
  invFun p := ⟨(boundaryHomeomorph b).symm p.1.1, (boundaryHomeomorph b).symm p.1.2,
    fun h ↦ p.2 ((boundaryHomeomorph b).symm.injective h)⟩
  left_inv _ := DoubleBoundaryGroup.ext ((boundaryHomeomorph b).symm_apply_apply _)
    ((boundaryHomeomorph b).symm_apply_apply _)
  right_inv _ := Subtype.ext (Prod.ext ((boundaryHomeomorph b).apply_symm_apply _)
    ((boundaryHomeomorph b).apply_symm_apply _))
  continuous_toFun :=
    (((boundaryHomeomorph b).continuous.comp DoubleBoundaryGroup.continuous_fst).prodMk
      ((boundaryHomeomorph b).continuous.comp DoubleBoundaryGroup.continuous_snd)).subtype_mk _
  continuous_invFun := DoubleBoundaryGroup.continuous_iff.mpr
    ⟨(boundaryHomeomorph b).symm.continuous.comp
        (_root_.continuous_fst.comp continuous_subtype_val),
      (boundaryHomeomorph b).symm.continuous.comp
        (_root_.continuous_snd.comp continuous_subtype_val)⟩

@[simp] theorem doubleBoundaryHomeomorph_apply_fst {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (p : DoubleBoundaryGroup F) :
    (doubleBoundaryHomeomorph b p).1.1 = boundaryEquiv b p.fst := by
  rw [doubleBoundaryHomeomorph]; rfl

@[simp] theorem doubleBoundaryHomeomorph_apply_snd {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (p : DoubleBoundaryGroup F) :
    (doubleBoundaryHomeomorph b p).1.2 = boundaryEquiv b p.snd := by
  rw [doubleBoundaryHomeomorph]; rfl

@[simp] theorem doubleBoundaryHomeomorph_symm_apply_fst {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (p : DoubleBoundary A) :
    ((doubleBoundaryHomeomorph b).symm p).fst = (boundaryEquiv b).symm p.1.1 := by
  rw [doubleBoundaryHomeomorph]; rfl

@[simp] theorem doubleBoundaryHomeomorph_symm_apply_snd {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (p : DoubleBoundary A) :
    ((doubleBoundaryHomeomorph b).symm p).snd = (boundaryEquiv b).symm p.1.2 := by
  rw [doubleBoundaryHomeomorph]; rfl

/-- `doubleBoundaryHomeomorph b` intertwines the left `F`-action with the `FreeGroup A`-action
via `b.repr`. -/
theorem doubleBoundaryHomeomorph_smul {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (g : F) (p : DoubleBoundaryGroup F) :
    doubleBoundaryHomeomorph b (g • p) = (b.repr g) • doubleBoundaryHomeomorph b p := by
  apply Subtype.ext; apply Prod.ext
  · change (doubleBoundaryHomeomorph b (g • p)).1.1 = b.repr g • (doubleBoundaryHomeomorph b p).1.1
    rw [doubleBoundaryHomeomorph_apply_fst, DoubleBoundaryGroup.smul_fst, boundaryEquiv_smul,
      doubleBoundaryHomeomorph_apply_fst]
  · change (doubleBoundaryHomeomorph b (g • p)).1.2 = b.repr g • (doubleBoundaryHomeomorph b p).1.2
    rw [doubleBoundaryHomeomorph_apply_snd, DoubleBoundaryGroup.smul_snd, boundaryEquiv_smul,
      doubleBoundaryHomeomorph_apply_snd]

/-- `doubleBoundaryHomeomorph b` commutes with endpoint flipping. -/
theorem doubleBoundaryHomeomorph_flip {F : Type u} [Group F] {A : Type v}
    [Finite A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (b : FreeGroupBasis A F) (p : DoubleBoundaryGroup F) :
    doubleBoundaryHomeomorph b (DoubleBoundaryGroup.flip p) =
      DoubleBoundary.flip (doubleBoundaryHomeomorph b p) := by
  apply Subtype.ext; apply Prod.ext
  · change (doubleBoundaryHomeomorph b (DoubleBoundaryGroup.flip p)).1.1 =
      (doubleBoundaryHomeomorph b p).1.2
    rw [doubleBoundaryHomeomorph_apply_fst, DoubleBoundaryGroup.flip_fst,
      doubleBoundaryHomeomorph_apply_snd]
  · change (doubleBoundaryHomeomorph b (DoubleBoundaryGroup.flip p)).1.2 =
      (doubleBoundaryHomeomorph b p).1.1
    rw [doubleBoundaryHomeomorph_apply_snd, DoubleBoundaryGroup.flip_snd,
      doubleBoundaryHomeomorph_apply_fst]

/-- A basis-free algebraic lamination of a group `F`: a closed, `F`-invariant, flip-invariant
subset of `DoubleBoundaryGroup F`. -/
@[ext]
structure AlgebraicLamination (F : Type*) [Group F] where
  /-- The underlying set of pairs of distinct boundary points. -/
  carrier : Set (DoubleBoundaryGroup F)
  /-- Topological closedness in `DoubleBoundaryGroup F`. -/
  isClosed : IsClosed carrier
  /-- Invariance under the left `F`-action. -/
  smul_mem : ∀ (g : F) {p : DoubleBoundaryGroup F}, p ∈ carrier → g • p ∈ carrier
  /-- Invariance under swapping the two boundary endpoints. -/
  flip_mem : ∀ {p : DoubleBoundaryGroup F}, p ∈ carrier → DoubleBoundaryGroup.flip p ∈ carrier

namespace AlgebraicLamination

variable {F : Type*} [Group F]

instance instSetLike : SetLike (AlgebraicLamination F) (DoubleBoundaryGroup F) where
  coe L := L.carrier; coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr

instance instPartialOrder : PartialOrder (AlgebraicLamination F) :=
  .ofSetLike (AlgebraicLamination F)

@[simp] theorem mem_mk {s : Set (DoubleBoundaryGroup F)} {hcl hsm hfl} {p : DoubleBoundaryGroup F} :
    p ∈ (⟨s, hcl, hsm, hfl⟩ : AlgebraicLamination F) ↔ p ∈ s := Iff.rfl

@[simp] theorem coe_mk {s : Set (DoubleBoundaryGroup F)} {hcl hsm hfl} :
    ((⟨s, hcl, hsm, hfl⟩ : AlgebraicLamination F) : Set (DoubleBoundaryGroup F)) = s := rfl

/-- Left multiplication by `g : F` preserves membership in `L`. -/
theorem smul_mem' (L : AlgebraicLamination F) (g : F) {p : DoubleBoundaryGroup F} (hp : p ∈ L) :
    g • p ∈ L :=
  L.smul_mem g hp

/-- Swapping the two boundary endpoints preserves membership in `L`. -/
theorem flip_mem' (L : AlgebraicLamination F) {p : DoubleBoundaryGroup F} (hp : p ∈ L) :
    DoubleBoundaryGroup.flip p ∈ L :=
  L.flip_mem hp

noncomputable instance instCompleteLattice : CompleteLattice (AlgebraicLamination F) where
  sup L₁ L₂ := ⟨L₁ ∪ L₂, L₁.isClosed.union L₂.isClosed,
    fun g {_} hp ↦ hp.elim (fun h ↦ Or.inl (L₁.smul_mem g h)) (fun h ↦ Or.inr (L₂.smul_mem g h)),
    fun {_} hp ↦ hp.elim (fun h ↦ Or.inl (L₁.flip_mem h)) (fun h ↦ Or.inr (L₂.flip_mem h))⟩
  le_sup_left _ _ := subset_union_left; le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf L₁ L₂ := ⟨L₁ ∩ L₂, L₁.isClosed.inter L₂.isClosed,
    fun g {_} hp ↦ ⟨L₁.smul_mem g hp.1, L₂.smul_mem g hp.2⟩,
    fun {_} hp ↦ ⟨L₁.flip_mem hp.1, L₂.flip_mem hp.2⟩⟩
  inf_le_left _ _ := inter_subset_left; inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  sSup S :=
    { carrier := closure (⋃ L ∈ S, (L : Set (DoubleBoundaryGroup F)))
      isClosed := isClosed_closure
      smul_mem := fun g {_} hp ↦ MapsTo.closure (fun _ hq ↦ by
        rcases mem_iUnion₂.mp hq with ⟨L, hL, hpL⟩
        exact mem_iUnion₂.mpr ⟨L, hL, L.smul_mem g hpL⟩) (continuous_const_smul g) hp
      flip_mem := fun {_} hp ↦ MapsTo.closure (fun _ hq ↦ by
        rcases mem_iUnion₂.mp hq with ⟨L, hL, hpL⟩
        exact mem_iUnion₂.mpr ⟨L, hL, L.flip_mem hpL⟩) DoubleBoundaryGroup.continuous_flip hp }
  isLUB_sSup _ := ⟨fun _ hL ↦ (subset_biUnion_of_mem hL).trans subset_closure,
    fun M hM ↦ closure_minimal (iUnion₂_subset hM) M.isClosed⟩
  sInf S := ⟨⋂ L ∈ S, (L : Set (DoubleBoundaryGroup F)), isClosed_biInter fun L _ ↦ L.isClosed,
    fun g {_} hp ↦ mem_iInter₂.mpr fun L hL ↦ L.smul_mem g (mem_iInter₂.mp hp L hL),
    fun {_} hp ↦ mem_iInter₂.mpr fun L hL ↦ L.flip_mem (mem_iInter₂.mp hp L hL)⟩
  isGLB_sInf _ := ⟨fun _ hL ↦ biInter_subset_of_mem hL, fun _ hM ↦ subset_iInter₂ hM⟩
  top := ⟨Set.univ, isClosed_univ, fun _ {_} _ ↦ trivial, fun {_} _ ↦ trivial⟩
  le_top _ := subset_univ _
  bot := ⟨∅, isClosed_empty, fun _ {_} h ↦ h, fun {_} h ↦ h⟩
  bot_le _ := empty_subset _

@[simp] theorem mem_sup {L₁ L₂ : AlgebraicLamination F} {p : DoubleBoundaryGroup F} :
    p ∈ L₁ ⊔ L₂ ↔ p ∈ L₁ ∨ p ∈ L₂ := Iff.rfl

@[simp] theorem mem_inf {L₁ L₂ : AlgebraicLamination F} {p : DoubleBoundaryGroup F} :
    p ∈ L₁ ⊓ L₂ ↔ p ∈ L₁ ∧ p ∈ L₂ := Iff.rfl

@[simp] theorem mem_top {p : DoubleBoundaryGroup F} :
    p ∈ (⊤ : AlgebraicLamination F) := trivial

@[simp] theorem notMem_bot {p : DoubleBoundaryGroup F} :
    p ∉ (⊥ : AlgebraicLamination F) := id

/-- Transfer an `AlgebraicLamination F` to a `ReducedLamination A` via basis `b`. -/
noncomputable def equivReducedLamination {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F) :
    AlgebraicLamination F ≃ ReducedLamination A where
  toFun L :=
    { carrier := (doubleBoundaryHomeomorph b).symm ⁻¹' L.carrier
      isClosed := L.isClosed.preimage (doubleBoundaryHomeomorph b).symm.continuous
      smul_mem := fun g {p} hp ↦ by
        have h := L.smul_mem (b.repr.symm g) hp
        have heq : (doubleBoundaryHomeomorph b).symm (g • p) =
            b.repr.symm g • (doubleBoundaryHomeomorph b).symm p := by
          apply (doubleBoundaryHomeomorph b).injective
          simp [doubleBoundaryHomeomorph_smul]
        change (doubleBoundaryHomeomorph b).symm (g • p) ∈ L.carrier; rwa [heq]
      flip_mem := fun {p} hp ↦ by
        change DoubleBoundaryGroup.flip ((doubleBoundaryHomeomorph b).symm p) ∈ L.carrier
        have heq : DoubleBoundaryGroup.flip ((doubleBoundaryHomeomorph b).symm p) =
            (doubleBoundaryHomeomorph b).symm (DoubleBoundary.flip p) := by
          apply (doubleBoundaryHomeomorph b).injective
          simp [doubleBoundaryHomeomorph_flip]
        rw [heq]
        exact L.flip_mem hp }
  invFun L :=
    { carrier := (doubleBoundaryHomeomorph b) ⁻¹' L.carrier
      isClosed := L.isClosed.preimage (doubleBoundaryHomeomorph b).continuous
      smul_mem := fun g {p} hp ↦ by
        have h := L.smul_mem (b.repr g) hp
        change doubleBoundaryHomeomorph b (g • p) ∈ L.carrier
        rwa [doubleBoundaryHomeomorph_smul]
      flip_mem := fun {p} hp ↦ by
        change DoubleBoundary.flip (doubleBoundaryHomeomorph b p) ∈ L.carrier
        rw [← doubleBoundaryHomeomorph_flip]
        exact L.flip_mem hp }
  left_inv L := by
    ext p; change (doubleBoundaryHomeomorph b).symm (doubleBoundaryHomeomorph b p) ∈ L ↔ p ∈ L
    simp
  right_inv L := by
    ext p; change doubleBoundaryHomeomorph b ((doubleBoundaryHomeomorph b).symm p) ∈ L ↔ p ∈ L
    simp

@[simp] theorem mem_equivReducedLamination_iff {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F)
    {L : AlgebraicLamination F} {p : DoubleBoundary A} :
    p ∈ equivReducedLamination b L ↔ (doubleBoundaryHomeomorph b).symm p ∈ L := by
  rw [equivReducedLamination]; rfl

@[simp] theorem mem_equivReducedLamination_symm_iff {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F)
    {L : ReducedLamination A} {p : DoubleBoundaryGroup F} :
    p ∈ (equivReducedLamination b).symm L ↔ doubleBoundaryHomeomorph b p ∈ L := by
  rw [equivReducedLamination]; rfl

/-- Equivalence between `AlgebraicLamination F` and reduced flip-invariant subshifts over
`A × Bool` for a chosen basis `b : FreeGroupBasis A F`. -/
@[expose] noncomputable def equivReducedSubshift {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F) :
    AlgebraicLamination F ≃
      {X : Subshift (A × Bool) ℤ // IsReducedSubshift X ∧ IsFlipInvariantSubshift X} :=
  (equivReducedLamination b).trans (reducedLaminationEquivSubshift A)

/-- Evaluation formula for `AlgebraicLamination.equivReducedSubshift`. -/
@[simp] theorem equivReducedSubshift_apply {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F)
    (L : AlgebraicLamination F) :
    equivReducedSubshift b L =
      reducedLaminationEquivSubshift A (equivReducedLamination b L) := rfl

/-- Inverse evaluation formula for `AlgebraicLamination.equivReducedSubshift`. -/
@[simp] theorem equivReducedSubshift_symm_apply {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F)
    (X : {X : Subshift (A × Bool) ℤ // IsReducedSubshift X ∧ IsFlipInvariantSubshift X}) :
    (equivReducedSubshift b).symm X =
      (equivReducedLamination b).symm ((reducedLaminationEquivSubshift A).symm X) := rfl

/-- The symbolic subshift over `A × Bool` representing `L : AlgebraicLamination F` in basis `b`. -/
noncomputable def subshift (L : AlgebraicLamination F) {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F) :
    Subshift (A × Bool) ℤ :=
  (equivReducedSubshift b L).1

/-- Definitional formula for `AlgebraicLamination.subshift`. -/
lemma subshift_def (L : AlgebraicLamination F) {A : Type v} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F) :
    L.subshift b = (equivReducedSubshift b L).1 := by
  rw [subshift]

/-- Every symbolic realization `L.subshift b` of an algebraic lamination is reduced. -/
theorem isReducedSubshift_subshift (L : AlgebraicLamination F) {A : Type v} [Finite A]
    [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F) :
    IsReducedSubshift (L.subshift b) :=
  (equivReducedSubshift b L).2.1

/-- Every symbolic realization `L.subshift b` of an algebraic lamination is flip-invariant. -/
theorem isFlipInvariantSubshift_subshift (L : AlgebraicLamination F) {A : Type v} [Finite A]
    [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] (b : FreeGroupBasis A F) :
    IsFlipInvariantSubshift (L.subshift b) :=
  (equivReducedSubshift b L).2.2

end AlgebraicLamination

private lemma lcp_mk_prefixWord_fst_rayPairOfBiWord_eq_zero {A : Type*} [DecidableEq A]
    {x₀ : ℤ → A × Bool} (hx₀ : ∀ i : ℤ, x₀ (i + 1) ≠ invLetter (x₀ i))
    {w : List (A × Bool)} (hw_ne : w ≠ []) (hw_red : IsReduced w)
    (hx₀_get : ∀ (k : ℕ) (hk : k < w.length), x₀ (k : ℤ) = w[k])
    {m : ℕ} (hm : 1 ≤ m) :
    lcp (mk ((rayPairOfBiWord x₀ hx₀).1.1.prefixWord m)) (mk w) = 0 := by
  set uₘ := mk ((rayPairOfBiWord x₀ hx₀).1.1.prefixWord m)
  by_contra hpos
  have h1 : 1 ≤ lcp uₘ (mk w) := Nat.pos_of_ne_zero hpos
  have htake := congrArg (·[0]?) (take_lcp_eq uₘ (mk w))
  have hlen_w : 0 < w.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hw_ne)
  have hlen_u : 0 < uₘ.toWord.length := by
    simp only [uₘ, ReducedRay.toWord_mk_prefixWord, ReducedRay.length_prefixWord]; omega
  have hmk_w : (mk w).toWord = w := by rw [toWord_mk, hw_red.reduce_eq]
  rw [List.getElem?_take_of_lt h1, List.getElem?_take_of_lt h1,
    List.getElem?_eq_getElem hlen_u, hmk_w, List.getElem?_eq_getElem hlen_w] at htake
  have h0 := Option.some.inj htake
  simp only [uₘ, ReducedRay.toWord_mk_prefixWord, ReducedRay.getElem_prefixWord] at h0
  have h_eq : x₀ (0 : ℕ) = invLetter (x₀ (-1)) := by
    rw [hx₀_get 0 hlen_w]
    simpa using h0.symm
  exact hx₀ (-1) (by simpa using h_eq)

private lemma lcp_inv_mk_prefixWord_drop_eq_zero {A : Type*} [DecidableEq A]
    {x₀ : ℤ → A × Bool} (hx₀ : ∀ i : ℤ, x₀ (i + 1) ≠ invLetter (x₀ i))
    {w : List (A × Bool)} (hw_ne : w ≠ []) (hw_red : IsReduced w)
    (hx₀_get : ∀ (k : ℕ) (hk : k < w.length), x₀ (k : ℤ) = w[k])
    {m : ℕ} (hm : 1 ≤ m) :
    let qA := (rayPairOfBiWord x₀ hx₀).1.2.drop w.length
    lcp (mk w)⁻¹ (mk (qA.prefixWord m)) = 0 := by
  intro qA
  set vₘ := mk (qA.prefixWord m)
  by_contra hpos
  have h1 : 1 ≤ lcp (mk w)⁻¹ vₘ := Nat.pos_of_ne_zero hpos
  have h0 := congrArg (·[0]?) (take_lcp_eq (mk w)⁻¹ vₘ)
  have hlen_w : 0 < w.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hw_ne)
  have hlen_v : 0 < vₘ.toWord.length := by
    dsimp only [vₘ]; rw [qA.toWord_mk_prefixWord, ReducedRay.length_prefixWord]; omega
  rw [List.getElem?_take_of_lt h1, List.getElem?_take_of_lt h1, toWord_inv, toWord_mk,
    hw_red.reduce_eq, invRev_eq_reverse_map_invLetter,
    List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hlen_v,
    List.getElem_reverse (by simp; omega), List.getElem_map] at h0
  simp only [List.length_map, vₘ, qA.toWord_mk_prefixWord, ReducedRay.getElem_prefixWord,
    Option.some.injEq, Nat.sub_zero] at h0
  have hlast : w[w.length - 1] = x₀ ((w.length - 1 : ℕ) : ℤ) :=
    (hx₀_get (w.length - 1) (by omega)).symm
  rw [hlast] at h0
  exact hx₀ ((w.length - 1 : ℕ) : ℤ) (by
    change invLetter (x₀ ((w.length - 1 : ℕ) : ℤ)) = x₀ ((w.length : ℤ)) at h0
    rw [show ((w.length - 1 : ℕ) : ℤ) + 1 = (w.length : ℤ) by omega]
    exact h0.symm)

private lemma prefixWord_boundaryEquiv_snd_eq_take {F : Type u} [Group F]
    {A : Type v} [Fintype A] [Nonempty A] [DecidableEq A] (bA : FreeGroupBasis A F)
    {B : Type w} [Fintype B] [Nonempty B] [DecidableEq B] (bB : FreeGroupBasis B F)
    {x₀ : ℤ → A × Bool} (hx₀ : ∀ i : ℤ, x₀ (i + 1) ≠ invLetter (x₀ i))
    {w : List (A × Bool)} (hw_ne : w ≠ []) (hw_red : IsReduced w)
    (hx₀_get : ∀ (k : ℕ) (hk : k < w.length), x₀ (k : ℤ) = w[k]) :
    let φ := bA.repr.symm.trans bB.repr
    let C := cooperBound φ
    let L₀ := (φ (mk w)).toWord
    let pA := rayPairOfBiWord x₀ hx₀
    let rB2 := (boundaryEquiv bB) ((boundaryEquiv bA).symm pA.1.2)
    rB2.prefixWord (L₀.length - C) = L₀.take (L₀.length - C) := by
  intro φ C L₀ pA rB2
  let qA := pA.1.2.drop w.length
  have hpA_split : ∀ m : ℕ, pA.1.2.prefixWord (w.length + m) = w ++ qA.prefixWord m := fun m ↦
    List.ext_getElem (by simp) fun k hk _ ↦ by
      rw [ReducedRay.getElem_prefixWord, List.getElem_append]
      split_ifs with hkw
      · simp [pA, hx₀_get k hkw]
      · simp [pA, qA, Nat.cast_add]; congr 2; omega
  obtain ⟨M₂, hM₂⟩ := boundaryEquiv_transition_prefix bA bB pA.1.2 (L₀.length - C)
  set m₂ := max M₂ 1
  have hp_B := hM₂ (w.length + m₂) (by omega)
  have h_mul : (φ (mk (pA.1.2.prefixWord (w.length + m₂)))).toWord =
      (φ (mk w) * φ (mk (qA.prefixWord m₂))).toWord := by
    rw [hpA_split m₂, ← mul_mk, φ.map_mul]
  have h_take := take_sub_lcp_prefix_toWord_mul (φ (mk w)) (φ (mk (qA.prefixWord m₂)))
  have hc2 : lcp (φ (mk w))⁻¹ (φ (mk (qA.prefixWord m₂))) ≤ C :=
    lcp_inv_map_le_cooperBound φ
      (lcp_inv_mk_prefixWord_drop_eq_zero hx₀ hw_ne hw_red hx₀_get (le_max_right _ _))
  have hL₀ :
      L₀.take (L₀.length - C) <+: (φ (mk (pA.1.2.prefixWord (w.length + m₂)))).toWord := by
    rw [h_mul, ← show (L₀.take (L₀.length - lcp (φ (mk w))⁻¹ (φ (mk (qA.prefixWord m₂))))).take
        (L₀.length - C) = L₀.take (L₀.length - C) by
          rw [List.take_take, Nat.min_eq_left (by omega)]]
    exact (List.take_prefix _ _).trans h_take
  obtain ⟨t₁, ht₁⟩ := hp_B
  obtain ⟨t₂, ht₂⟩ := hL₀
  have hlen₁ : (rB2.prefixWord (L₀.length - C)).length = L₀.length - C := by simp
  have hlen₂ : (L₀.take (L₀.length - C)).length = L₀.length - C :=
    List.length_take_of_le (Nat.sub_le _ _)
  have l1 : (rB2.prefixWord (L₀.length - C) ++ t₁).take (L₀.length - C) =
      rB2.prefixWord (L₀.length - C) := by
    conv_lhs => arg 1; rw [← hlen₁]
    exact List.take_left
  have l2 : (L₀.take (L₀.length - C) ++ t₂).take (L₀.length - C) = L₀.take (L₀.length - C) := by
    conv_lhs => arg 1; rw [← hlen₂]
    exact List.take_left
  exact l1.symm.trans ((congrArg (List.take (L₀.length - C)) (ht₁.trans ht₂.symm)).trans l2)

private lemma lcpRay_boundaryEquiv_pair_le_cooperBound {F : Type u} [Group F]
    {A : Type v} [Fintype A] [Nonempty A] [DecidableEq A] (bA : FreeGroupBasis A F)
    {B : Type w} [Fintype B] [Nonempty B] [DecidableEq B] (bB : FreeGroupBasis B F)
    {x₀ : ℤ → A × Bool} (hx₀ : ∀ i : ℤ, x₀ (i + 1) ≠ invLetter (x₀ i))
    {w : List (A × Bool)} (hw_ne : w ≠ []) (hw_red : IsReduced w)
    (hx₀_get : ∀ (k : ℕ) (hk : k < w.length), x₀ (k : ℤ) = w[k])
    (hN : 2 * cooperBound (bA.repr.symm.trans bB.repr) <
      ((bA.repr.symm.trans bB.repr) (mk w)).toWord.length)
    {pB : DoubleBoundary B}
    (hpB_fst : pB.1.1 = (boundaryEquiv bB) ((boundaryEquiv bA).symm (rayPairOfBiWord x₀ hx₀).1.1))
    (hpref_B2 : pB.1.2.prefixWord (((bA.repr.symm.trans bB.repr) (mk w)).toWord.length -
      cooperBound (bA.repr.symm.trans bB.repr)) =
        ((bA.repr.symm.trans bB.repr) (mk w)).toWord.take
          (((bA.repr.symm.trans bB.repr) (mk w)).toWord.length -
            cooperBound (bA.repr.symm.trans bB.repr))) :
    lcpRay pB.1.1 pB.1.2 pB.2 ≤ cooperBound (bA.repr.symm.trans bB.repr) := by
  set φ := bA.repr.symm.trans bB.repr
  set C := cooperBound φ
  set L₀ := (φ (mk w)).toWord
  set N := L₀.length
  set pA := rayPairOfBiWord x₀ hx₀
  by_contra hgt
  push Not at hgt
  have hC1 : C + 1 ≤ lcpRay pB.1.1 pB.1.2 pB.2 := hgt
  have hpref_eq : pB.1.1.prefixWord (C + 1) = pB.1.2.prefixWord (C + 1) :=
    prefixWord_eq_of_le_lcpRay pB.2 hC1
  have hC1_le : C + 1 ≤ N - C := by omega
  have hpref2 : pB.1.2.prefixWord (C + 1) = L₀.take (C + 1) := by
    have ht := congrArg (List.take (C + 1)) hpref_B2
    rwa [pB.1.2.take_prefixWord (C + 1) (N - C), Nat.min_eq_left hC1_le, List.take_take,
      Nat.min_eq_left hC1_le] at ht
  obtain ⟨M₁, hM₁⟩ := boundaryEquiv_transition_prefix bA bB pA.1.1 (C + 1)
  set m₁ := max M₁ 1
  have hp_B1 := hpB_fst ▸ hM₁ m₁ (le_max_left _ _)
  rw [hpref_eq, hpref2] at hp_B1
  have hp_B1_len := List.IsPrefix.length_le hp_B1
  obtain ⟨t, ht⟩ := hp_B1
  have hlcp_ge : C + 1 ≤ lcp (φ (mk (pA.1.1.prefixWord m₁))) (φ (mk w)) := by
    rw [le_lcp_iff]; refine ⟨?_, ?_, ?_⟩
    · rwa [List.length_take_of_le (by omega)] at hp_B1_len
    · change C + 1 ≤ N; omega
    · have hlen : (L₀.take (C + 1)).length = C + 1 := List.length_take_of_le (by omega)
      have l1 : (L₀.take (C + 1) ++ t).take (C + 1) = L₀.take (C + 1) := by
        conv_lhs => arg 1; rw [← hlen]
        exact List.take_left
      rw [← ht, l1]
  have hlcp_le : lcp (φ (mk (pA.1.1.prefixWord m₁))) (φ (mk w)) ≤ C := by
    have hlcp0 := lcp_mk_prefixWord_fst_rayPairOfBiWord_eq_zero hx₀ hw_ne hw_red hx₀_get
      (le_max_right M₁ 1)
    have hlcp_inv := lcp_inv_map_le_cooperBound φ (u := (mk (pA.1.1.prefixWord m₁))⁻¹) (v := mk w)
      (by simpa only [inv_inv] using hlcp0)
    rwa [φ.map_inv, inv_inv] at hlcp_inv
  omega

/-- **Cooper Factor-Inclusion Theorem** `(5.1)`:
if `w ∈ (L.subshift bA).biLanguage`, then chopping `cooperBound (bA.repr.symm.trans bB.repr)`
letters from both ends of `(φ (mk w)).toWord` yields a factor in `(L.subshift bB).biLanguage`. -/
theorem cooper_factor_mem_biLanguage {F : Type u} [Group F]
    {A : Type v} [Fintype A] [Nonempty A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    (bA : FreeGroupBasis A F)
    {B : Type w} [Fintype B] [Nonempty B] [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B]
    (bB : FreeGroupBasis B F)
    (L : AlgebraicLamination F) {w : List (A × Bool)}
    (hw : w ∈ (L.subshift bA).biLanguage) :
    let φ := bA.repr.symm.trans bB.repr
    let C := cooperBound φ
    ((φ (mk w)).toWord.drop C).take ((φ (mk w)).toWord.length - 2 * C) ∈
      (L.subshift bB).biLanguage := by
  intro φ C
  -- Step 1: Realize `w` at index `0` of a shifted configuration `x₀ ∈ L.subshift bA` and
  -- transport the associated boundary pair `p` to `pB : DoubleBoundary B`.
  obtain ⟨x, hx, i, hw_eq⟩ := hw
  let x₀ := _root_.SymbolicDynamics.FullShift.shift i x
  have hx₀_mem : x₀ ∈ L.subshift bA := (L.subshift bA).mapsTo i hx
  rw [AlgebraicLamination.subshift_def, AlgebraicLamination.equivReducedSubshift_apply,
    mem_reducedLaminationEquivSubshift_iff] at hx₀_mem
  obtain ⟨hx₀_red, hpA⟩ := hx₀_mem
  let pA := rayPairOfBiWord x₀ hx₀_red
  let p := (doubleBoundaryHomeomorph bA).symm pA
  have hp_mem : p ∈ L := by
    simpa [p, AlgebraicLamination.mem_equivReducedLamination_iff] using hpA
  let pB := doubleBoundaryHomeomorph bB p
  have hpB_mem : pB ∈ AlgebraicLamination.equivReducedLamination bB L := by
    rw [AlgebraicLamination.mem_equivReducedLamination_iff, Homeomorph.symm_apply_apply]
    exact hp_mem
  let y := biWord pB
  have hy_mem : y ∈ L.subshift bB := by
    rw [AlgebraicLamination.subshift_def, AlgebraicLamination.equivReducedSubshift_apply]
    exact biWord_mem_reducedLaminationEquivSubshift hpB_mem
  set L₀ := (φ (mk w)).toWord
  set N := L₀.length
  -- Step 2: Handle the degenerate case `N ≤ 2 * C`, where the chopped word is empty.
  by_cases hN : N ≤ 2 * C
  · rw [Nat.sub_eq_zero_of_le hN, List.take_zero]
    exact ⟨y, hy_mem, 0, rfl⟩
  -- Step 3: For `2 * C < N`, match `L₀.take (N - C)` with `pB.1.2` and bound `d ≤ C`.
  · have hw_ne : w ≠ [] := by
      rintro rfl; have h0 : L₀ = [] := by simp [L₀, ← one_eq_mk]
      simp [N, h0] at hN
    have hw_red : IsReduced w :=
      isReduced_of_mem_biLanguage_of_isReducedSubshift (L.isReducedSubshift_subshift bA)
        ⟨x, hx, i, hw_eq⟩
    have hx₀_get : ∀ (k : ℕ) (hk : k < w.length), x₀ (k : ℤ) = w[k] := fun k hk ↦ by
      have hget := congrArg (·[k]?) hw_eq
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hk,
        InfiniteWord.getElem_biSlice] at hget
      simpa [x₀, _root_.SymbolicDynamics.FullShift.shift_apply] using Option.some.inj hget
    have hpB_fst : pB.1.1 = (boundaryEquiv bB) ((boundaryEquiv bA).symm pA.1.1) := by
      rw [doubleBoundaryHomeomorph_apply_fst, doubleBoundaryHomeomorph_symm_apply_fst]
    have hpB_snd : pB.1.2 = (boundaryEquiv bB) ((boundaryEquiv bA).symm pA.1.2) := by
      rw [doubleBoundaryHomeomorph_apply_snd, doubleBoundaryHomeomorph_symm_apply_snd]
    have hpref_B2 : pB.1.2.prefixWord (N - C) = L₀.take (N - C) := by
      rw [hpB_snd]
      exact prefixWord_boundaryEquiv_snd_eq_take bA bB hx₀_red hw_ne hw_red hx₀_get
    have hd_le : lcpRay pB.1.1 pB.1.2 pB.2 ≤ C :=
      lcpRay_boundaryEquiv_pair_le_cooperBound bA bB hx₀_red hw_ne hw_red hx₀_get
        (Nat.lt_of_not_ge hN) hpB_fst hpref_B2
    -- Step 4: Extract `(L₀.drop C).take (N - 2 * C)` from `y` at index `C - d`.
    set d := lcpRay pB.1.1 pB.1.2 pB.2
    refine ⟨y, hy_mem, ((C - d : ℕ) : ℤ), List.ext_getElem (by
      simp only [InfiniteWord.length_biSlice, List.length_take, List.length_drop, N])
      fun k hk _ ↦ ?_⟩
    simp only [InfiniteWord.length_biSlice, List.length_take, List.length_drop, N] at hk
    rw [InfiniteWord.getElem_biSlice, List.getElem_take, List.getElem_drop]
    have hnn : 0 ≤ ((C - d : ℕ) : ℤ) + (k : ℤ) := by omega
    rw [show y (((C - d : ℕ) : ℤ) + (k : ℤ)) = biWord pB _ from rfl, biWord_of_nonneg pB hnn]
    have hidx_nat : d + (((C - d : ℕ) : ℤ) + (k : ℤ)).toNat = C + k := by omega
    rw [hidx_nat]
    have hck : C + k < N - C := by omega
    have hget := congrArg (·[C + k]?) hpref_B2
    rw [List.getElem?_eq_getElem (by simp [hck]), List.getElem?_eq_getElem (by
      rw [List.length_take_of_le (Nat.sub_le _ _)]; exact hck), ReducedRay.getElem_prefixWord,
      List.getElem_take] at hget
    exact Option.some.inj hget

end AlgebraicLaminationSection

/-! ### 5. Rank-2 Separation and Quasi-Isometry Verification on `FreeGroup (Fin 2)` -/

section NonVacuityWitnesses

/-- A canonical two-sided full subshift on `Fin 2` lifted via `doubleSubshift` to a reduced
flip-invariant lamination strictly below `⊤ : AlgebraicLamination (FreeGroup (Fin 2))`. -/
noncomputable def orientedFullLaminationFinTwo :
    AlgebraicLamination (_root_.FreeGroup (Fin 2)) :=
  (AlgebraicLamination.equivReducedSubshift (FreeGroupBasis.ofFreeGroup (Fin 2))).symm
    ⟨doubleSubshift (⊤ : Subshift (Fin 2) ℤ),
      isReducedSubshift_doubleSubshift _, isFlipInvariantSubshift_doubleSubshift _⟩

/-- Subshift realization of `orientedFullLaminationFinTwo` in the standard basis. -/
@[simp] theorem subshift_orientedFullLaminationFinTwo :
    orientedFullLaminationFinTwo.subshift (FreeGroupBasis.ofFreeGroup (Fin 2)) =
      doubleSubshift (⊤ : Subshift (Fin 2) ℤ) := by
  rw [orientedFullLaminationFinTwo, AlgebraicLamination.subshift_def, Equiv.apply_symm_apply]

/-- `orientedFullLaminationFinTwo` is strictly larger than `⊥`. -/
theorem bot_lt_orientedFullLaminationFinTwo :
    (⊥ : AlgebraicLamination (_root_.FreeGroup (Fin 2))) < orientedFullLaminationFinTwo := by
  rw [lt_iff_le_and_ne]; refine ⟨bot_le, fun h ↦ ?_⟩
  have hsub := congrArg (fun L : AlgebraicLamination (_root_.FreeGroup (Fin 2)) ↦
    L.subshift (FreeGroupBasis.ofFreeGroup (Fin 2))) h
  have hmem : (fun _ : ℤ ↦ ((0 : Fin 2), true)) ∈
      orientedFullLaminationFinTwo.subshift (FreeGroupBasis.ofFreeGroup (Fin 2)) := by
    rw [subshift_orientedFullLaminationFinTwo]
    exact pos_mem_doubleSubshift (trivial : (fun _ : ℤ ↦ (0 : Fin 2)) ∈ (⊤ : Subshift (Fin 2) ℤ))
  rw [← hsub, AlgebraicLamination.subshift_def, AlgebraicLamination.equivReducedSubshift_apply,
    mem_reducedLaminationEquivSubshift_iff] at hmem
  obtain ⟨_, hp⟩ := hmem
  rw [AlgebraicLamination.mem_equivReducedLamination_iff] at hp
  exact AlgebraicLamination.notMem_bot hp

/-- `orientedFullLaminationFinTwo` is strictly smaller than `⊤`. -/
theorem orientedFullLaminationFinTwo_lt_top :
    orientedFullLaminationFinTwo < (⊤ : AlgebraicLamination (_root_.FreeGroup (Fin 2))) := by
  rw [lt_iff_le_and_ne]; refine ⟨le_top, fun h ↦ ?_⟩
  have hsub := congrArg (fun L : AlgebraicLamination (_root_.FreeGroup (Fin 2)) ↦
    L.subshift (FreeGroupBasis.ofFreeGroup (Fin 2))) h
  let x : ℤ → Fin 2 × Bool := fun i ↦ if Even i then (0, true) else (1, false)
  have hx_red : ∀ i : ℤ, x (i + 1) ≠ invLetter (x i) := fun i ↦ by
    by_cases hi : Even i
    · have hne : ¬ Even (i + 1) := by rw [Int.even_add_one]; exact not_not.mpr hi
      simp [x, hi, hne, invLetter_def]
    · have hev : Even (i + 1) := by rw [Int.even_add_one]; exact hi
      simp [x, hi, hev, invLetter_def]
  have hx_mem : x ∈ (⊤ : AlgebraicLamination (_root_.FreeGroup (Fin 2))).subshift
      (FreeGroupBasis.ofFreeGroup (Fin 2)) := by
    rw [AlgebraicLamination.subshift_def, AlgebraicLamination.equivReducedSubshift_apply,
      mem_reducedLaminationEquivSubshift_iff]
    exact ⟨hx_red, Set.mem_univ _⟩
  rw [← hsub, subshift_orientedFullLaminationFinTwo, mem_doubleSubshift_iff] at hx_mem
  obtain ⟨_, _, hy | hy⟩ := hx_mem
  · have h1 := congrArg (fun f : ℤ → Fin 2 × Bool ↦ (f 1).2) hy
    simp [x] at h1
  · have h0 := congrArg (fun f : ℤ → Fin 2 × Bool ↦ (f 0).2) hy
    simp [x] at h0

/-- Explicit verification of the bilateral Nielsen quasi-isometry bound and nonemptiness of the
factor language of `orientedFullLaminationFinTwo` on `FreeGroup (Fin 2)`. -/
theorem cooper_witness_finTwo :
    (∀ x : _root_.FreeGroup (Fin 2), norm x ≤ 2 * norm (nielsenFinTwoEquiv x)) ∧
      (([(0, true)] : List (Fin 2 × Bool)) ∈
        (orientedFullLaminationFinTwo.subshift
          (FreeGroupBasis.ofFreeGroup (Fin 2))).biLanguage) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h := norm_le_mul_norm_map nielsenFinTwoEquiv x
    rwa [morphMaxNorm_nielsenFinTwoEquiv_symm] at h
  · refine ⟨fun _ ↦ (0, true), ?_, 0, rfl⟩
    rw [subshift_orientedFullLaminationFinTwo]
    exact pos_mem_doubleSubshift (trivial : (fun _ : ℤ ↦ (0 : Fin 2)) ∈ (⊤ : Subshift (Fin 2) ℤ))

end NonVacuityWitnesses

/-! ### 6. Lamination Homomorphism Images and Intrinsic Equivalence Conjectures -/

section IntrinsicEquivalenceConjectures

/-- Symbolic image subshift in `(B × Bool)^ℤ` induced by a free-group homomorphism
`φ : FreeGroup A →* FreeGroup B` acting on the reduced subshift `L.subshift bA` of an
algebraic lamination `L`. -/
noncomputable def imageLaminationSubshift {A : Type u} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] {B : Type v} [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B] (φ : _root_.FreeGroup A →* _root_.FreeGroup B)
    (L : AlgebraicLamination (_root_.FreeGroup A)) : Subshift (B × Bool) ℤ :=
  Subshift.ofBiFactors {u : List (B × Bool) |
    ∃ w ∈ (L.subshift (FreeGroupBasis.ofFreeGroup A)).biLanguage,
      u <:+: (φ (mk w)).toWord}

/-- Definitional expansion of `PaperLib.FreeGroup.imageLaminationSubshift`. -/
lemma imageLaminationSubshift_def {A : Type u} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] {B : Type v} [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B] (φ : _root_.FreeGroup A →* _root_.FreeGroup B)
    (L : AlgebraicLamination (_root_.FreeGroup A)) :
    imageLaminationSubshift φ L =
      Subshift.ofBiFactors {u : List (B × Bool) |
        ∃ w ∈ (L.subshift (FreeGroupBasis.ofFreeGroup A)).biLanguage,
          u <:+: (φ (mk w)).toWord} := by
  rw [imageLaminationSubshift]

/-- Recognizability predicate for a free-group homomorphism `φ : FreeGroup A →* FreeGroup B` on an
algebraic lamination `L : AlgebraicLamination (FreeGroup A)`: every configuration `x` in
`L.subshift (FreeGroupBasis.ofFreeGroup A)` induces a well-defined `DoubleBoundary B` image pair
`q` via ray-prefix convergence (yielding unbounded reduced image length and
`biWord q ∈ imageLaminationSubshift φ L`), distinct `ℤ`-shift orbits of `L.subshift bA` produce
distinct shift orbits of image configurations `biWord q`, and minimal-period words map to nontrivial
elements of `FreeGroup B` that are not proper powers (equivalently, primitive cyclically reduced
words). -/
@[expose] def IsHomomorphismRecognizableIn {A : Type u} [Finite A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] {B : Type v} [DecidableEq B]
    (φ : _root_.FreeGroup A →* _root_.FreeGroup B)
    (L : AlgebraicLamination (_root_.FreeGroup A)) : Prop :=
  let X := L.subshift (FreeGroupBasis.ofFreeGroup A)
  let hred := L.isReducedSubshift_subshift (FreeGroupBasis.ofFreeGroup A)
  (∀ (x : ℤ → A × Bool) (hx : x ∈ X),
    let p := rayPairOfBiWord x ((isReducedSubshift_iff.mp hred) x hx)
    ∃ q : DoubleBoundary B,
      (∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
        q.1.1.prefixWord K <+: (φ (mk (p.1.1.prefixWord m))).toWord) ∧
      (∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
        q.1.2.prefixWord K <+: (φ (mk (p.1.2.prefixWord m))).toWord)) ∧
  (∀ (x : ℤ → A × Bool) (hx : x ∈ X) (x' : ℤ → A × Bool) (hx' : x' ∈ X)
    (q q' : DoubleBoundary B),
    (∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      q.1.1.prefixWord K <+:
        (φ (mk ((rayPairOfBiWord x ((isReducedSubshift_iff.mp hred) x hx)).1.1.prefixWord
          m))).toWord) →
    (∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      q.1.2.prefixWord K <+:
        (φ (mk ((rayPairOfBiWord x ((isReducedSubshift_iff.mp hred) x hx)).1.2.prefixWord
          m))).toWord) →
    (∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      q'.1.1.prefixWord K <+:
        (φ (mk ((rayPairOfBiWord x' ((isReducedSubshift_iff.mp hred) x' hx')).1.1.prefixWord
          m))).toWord) →
    (∀ K : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      q'.1.2.prefixWord K <+:
        (φ (mk ((rayPairOfBiWord x' ((isReducedSubshift_iff.mp hred) x' hx')).1.2.prefixWord
          m))).toWord) →
    (∃ m : ℤ, shift m (biWord q) = biWord q') →
    ∃ k : ℤ, shift k x = x') ∧
  (∀ x ∈ X, ∀ p : ℕ, 0 < p → shift (p : ℤ) x = x →
    (∀ m : ℕ, 0 < m → shift (m : ℤ) x = x → p ≤ m) →
    let γ := φ (mk (InfiniteWord.biSlice x 0 p))
    γ ≠ 1 ∧ ∀ (h : _root_.FreeGroup B) (r : ℕ), 2 ≤ r → γ ≠ h ^ r)

/-- **Basis-Change Intrinsic Equivalence Conjecture** (Lustig): for any finitely generated free
group `F` of rank at least `2`, any two finite bases `bA` and `bB`, and any algebraic lamination
`L : AlgebraicLamination F`, the associated symbolic subshifts `L.subshift bA` and `L.subshift bB`
are intrinsically equivalent. -/
@[expose] def BasisChangeIntrinsicEquivConjecture : Prop :=
  ∀ {F : Type u} [Group F] {A : Type v} [Fintype A] [DecidableEq A] [TopologicalSpace A]
    [DiscreteTopology A] {B : Type w} [Finite B] [DecidableEq B] [TopologicalSpace B]
    [DiscreteTopology B] (bA : FreeGroupBasis A F) (bB : FreeGroupBasis B F),
    2 ≤ Fintype.card A → ∀ L : AlgebraicLamination F,
    IsIntrinsicallyEquiv (L.subshift bA) (L.subshift bB)

/-- **Homomorphism Lamination Intrinsic Equivalence Conjecture** (Lustig): for any homomorphism
`φ : FreeGroup A →* FreeGroup B` between finitely generated free groups recognizable on an
algebraic lamination `L : AlgebraicLamination (FreeGroup A)`, the symbolic subshifts
`L.subshift (FreeGroupBasis.ofFreeGroup A)` and `imageLaminationSubshift φ L` are intrinsically
equivalent. -/
@[expose] def HomomorphismLaminationIntrinsicEquivConjecture : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] [DecidableEq A] [TopologicalSpace A]
    [DiscreteTopology A] {B : Type v} [Finite B] [Nonempty B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B] (φ : _root_.FreeGroup A →* _root_.FreeGroup B)
    (L : AlgebraicLamination (_root_.FreeGroup A)),
    IsHomomorphismRecognizableIn φ L →
    IsIntrinsicallyEquiv (L.subshift (FreeGroupBasis.ofFreeGroup A))
      (imageLaminationSubshift φ L)

end IntrinsicEquivalenceConjectures

end PaperLib.FreeGroup
