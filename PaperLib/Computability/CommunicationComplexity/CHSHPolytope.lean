/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.NonlocalBox

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Binary CHSH Polytopes, Fine's Theorem, and Vertex Decomposition

This module establishes the polytope structure of two-input, two-output binary correlations
(`BinaryBox`) over $\mathbb{R}$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Extremal vertex characterizations**: the $16$ local extremal boxes `extr16Set` span the
   local correlation polytope
   (`PaperLib.CommunicationComplexity.localCorrelations_eq_convexHull_extr16`),
   and the union `extr24Set` of `extr16Set` and the $8$ Popescu--Rohrlich-type nonlocal vertices
   `extr8Set` spans the no-signaling polytope
   (`PaperLib.CommunicationComplexity.noSignalingSet_eq_convexHull_extr24`, following
   Barrett--Linden--Massar--Pironio--Popescu--Roberts 2005).
2. **Output-flipping CHSH symmetries**: the involutive linear automorphisms `relabelBox μ ν σ`
   preserve both `NoSignalingSet` and `LocalCorrelations`, map `prBox` to
   `nonlocalExtremeBox μ ν σ`, and relate `chshWinProb` to `chshVariantWinProb`.
3. **Fine's Theorem (1982)**: a binary box lies in `LocalCorrelations Bool Bool Bool Bool` if and
   only if it is no-signaling and satisfies all eight CHSH variant inequalities
   `chshVariantWinProb μ ν σ P ≤ 3 / 4`
   (`PaperLib.CommunicationComplexity.mem_localCorrelations_iff_chshVariants`), proved via an
   explicit $4$-bit joint distribution over $(a_0, a_1, b_0, b_1)$.
4. **Vector and affine dimensions**: `BinaryBox` has dimension $16$
   (`PaperLib.CommunicationComplexity.finrank_binaryBox`), while both
   `NoSignalingSet Bool Bool Bool Bool` and `LocalCorrelations Bool Bool Bool Bool` have affine
   dimension $8$ (`PaperLib.CommunicationComplexity.finrank_vectorSpan_noSignalingSet`,
   `PaperLib.CommunicationComplexity.finrank_vectorSpan_localCorrelations`).

## Main definitions

- `PaperLib.CommunicationComplexity.extr16Set`: the $16$ local extremal vertices
  `localExtremeBox μ ν σ τ`.
- `PaperLib.CommunicationComplexity.extr8Set`: the $8$ nonlocal extremal vertices
  `nonlocalExtremeBox μ ν σ`.
- `PaperLib.CommunicationComplexity.extr24Set`: the $24$-element union `extr16Set ∪ extr8Set`.
- `PaperLib.CommunicationComplexity.relabelBox`: output-relabeling linear involution on
  `BinaryBox`.

## Main results

- `PaperLib.CommunicationComplexity.localExtremeBox_mem_extr16Set`,
  `PaperLib.CommunicationComplexity.nonlocalExtremeBox_mem_extr8Set`,
  `PaperLib.CommunicationComplexity.localCorrelations_eq_convexHull_extr16`: vertex-set
  membership and $\mathcal{L} = \mathrm{conv}(V_{16})$.
- `PaperLib.CommunicationComplexity.relabelBox_involutive`,
  `PaperLib.CommunicationComplexity.relabelBox_add`,
  `PaperLib.CommunicationComplexity.relabelBox_sub`,
  `PaperLib.CommunicationComplexity.relabelBox_neg`,
  `PaperLib.CommunicationComplexity.relabelBox_smul`,
  `PaperLib.CommunicationComplexity.relabelBox_zero`,
  `PaperLib.CommunicationComplexity.relabelBox_mem_noSignalingSet`,
  `PaperLib.CommunicationComplexity.relabelBox_mem_localCorrelations`,
  `PaperLib.CommunicationComplexity.relabelBox_prBox`,
  `PaperLib.CommunicationComplexity.chshWinProb_relabelBox`,
  `PaperLib.CommunicationComplexity.relabelBox_mem_convexHull_extr24`: involution, linearity,
  and polytope preservation for `relabelBox`.
- `PaperLib.CommunicationComplexity.mem_localCorrelations_iff_chshVariants`: Fine's theorem.
- `PaperLib.CommunicationComplexity.noSignalingSet_eq_convexHull_extr24`:
  Barrett--Linden--Massar--Pironio--Popescu--Roberts $24$-vertex decomposition of $\mathcal{NS}$.
- `PaperLib.CommunicationComplexity.finrank_binaryBox`,
  `PaperLib.CommunicationComplexity.finrank_vectorSpan_noSignalingSet`,
  `PaperLib.CommunicationComplexity.finrank_vectorSpan_localCorrelations`: vector and affine
  dimensions ($16$ and $8$).

## References

- A. Fine, *Hidden Variables, Joint Probability, and the Bell Inequalities*, Phys. Rev. Lett.
  **48** (1982), no. 5, 291--295, `doi:10.1103/physrevlett.48.291`.
- J. Barrett, N. Linden, S. Massar, S. Pironio, S. Popescu, and D. Roberts, *Nonlocal
  correlations as an information-theoretic resource*, Phys. Rev. A **71** (2005), 022101,
  `doi:10.1103/physreva.71.022101`.
- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani, and S. Wehner, *Bell nonlocality*,
  Rev. Mod. Phys. **86** (2014), no. 2, 419--478, `doi:10.1103/revmodphys.86.419`.

## Tags

communication complexity, CHSH polytope, Fine's theorem, no-signaling polytope, nonlocal box
-/

public section

noncomputable section

namespace PaperLib.CommunicationComplexity

open _root_.CommunicationComplexity

section VertexSets

/-- The set of $16$ local extremal vertices `localExtremeBox μ ν σ τ` of the binary local
polytope. -/
@[expose] def extr16Set : Set BinaryBox :=
  {P | ∃ μ ν σ τ : Bool, localExtremeBox μ ν σ τ = P}

/-- Definitional unfolding of `extr16Set`. -/
theorem extr16Set_def :
    extr16Set = {P | ∃ μ ν σ τ : Bool, localExtremeBox μ ν σ τ = P} := by
  rfl

/-- Membership characterization of `extr16Set`. -/
theorem mem_extr16Set_iff {P : BinaryBox} :
    P ∈ extr16Set ↔ ∃ μ ν σ τ : Bool, localExtremeBox μ ν σ τ = P := by
  rfl

/-- The set of $8$ nonlocal extremal vertices `nonlocalExtremeBox μ ν σ` of the binary
no-signaling polytope. -/
@[expose] def extr8Set : Set BinaryBox :=
  {P | ∃ μ ν σ : Bool, nonlocalExtremeBox μ ν σ = P}

/-- Definitional unfolding of `extr8Set`. -/
theorem extr8Set_def :
    extr8Set = {P | ∃ μ ν σ : Bool, nonlocalExtremeBox μ ν σ = P} := by
  rfl

/-- Membership characterization of `extr8Set`. -/
theorem mem_extr8Set_iff {P : BinaryBox} :
    P ∈ extr8Set ↔ ∃ μ ν σ : Bool, nonlocalExtremeBox μ ν σ = P := by
  rfl

/-- The set of all $24$ extremal vertices (`16` local and `8` nonlocal) of the binary
no-signaling polytope. -/
@[expose] def extr24Set : Set BinaryBox :=
  extr16Set ∪ extr8Set

/-- Definitional unfolding of `extr24Set`. -/
theorem extr24Set_def : extr24Set = extr16Set ∪ extr8Set := by
  rfl

/-- Membership characterization of `extr24Set`. -/
@[simp, grind =] theorem mem_extr24Set_iff {P : BinaryBox} :
    P ∈ extr24Set ↔ P ∈ extr16Set ∨ P ∈ extr8Set := by
  rfl

/-- Every local extremal vertex lies in `extr16Set`. -/
theorem localExtremeBox_mem_extr16Set (μ ν σ τ : Bool) :
    localExtremeBox μ ν σ τ ∈ extr16Set :=
  ⟨μ, ν, σ, τ, rfl⟩

/-- Every nonlocal extremal vertex lies in `extr8Set`. -/
theorem nonlocalExtremeBox_mem_extr8Set (μ ν σ : Bool) :
    nonlocalExtremeBox μ ν σ ∈ extr8Set :=
  ⟨μ, ν, σ, rfl⟩

/-- The binary local correlation polytope equals the convex hull of the $16$ local extremal
vertices. -/
theorem localCorrelations_eq_convexHull_extr16 :
    LocalCorrelations Bool Bool Bool Bool = convexHull ℝ extr16Set := by
  rw [localCorrelations_def]
  congr 1
  ext P
  simp only [Set.mem_range, Function.uncurry, Prod.exists, mem_extr16Set_iff]
  constructor
  · rintro ⟨f, g, rfl⟩
    exact ⟨_, _, _, _, (localDetBox_eq_localExtremeBox f g).symm⟩
  · rintro ⟨μ, ν, σ, τ, rfl⟩
    exact ⟨fun x ↦ xor (μ && x) ν, fun y ↦ xor (σ && y) τ, (localExtremeBox_def μ ν σ τ).symm⟩

end VertexSets

section RelabelSymmetry

private lemma ns_nonneg {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    ∀ x y a b : Bool, 0 ≤ P x y a b :=
  (isNoSignaling_iff.mp (mem_noSignalingSet_iff.mp hP)).1

private lemma ns_sum {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    ∀ x y : Bool, ∑ a : Bool, ∑ b : Bool, P x y a b = 1 :=
  (isNoSignaling_iff.mp (mem_noSignalingSet_iff.mp hP)).2.1

private lemma ns_left {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    ∀ x y₁ y₂ a : Bool, ∑ b : Bool, P x y₁ a b = ∑ b : Bool, P x y₂ a b :=
  (isNoSignaling_iff.mp (mem_noSignalingSet_iff.mp hP)).2.2.1

private lemma ns_right {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    ∀ x₁ x₂ y b : Bool, ∑ a : Bool, P x₁ y a b = ∑ a : Bool, P x₂ y a b :=
  (isNoSignaling_iff.mp (mem_noSignalingSet_iff.mp hP)).2.2.2

private lemma mem_ns_mk {P : BinaryBox}
    (h1 : ∀ x y a b : Bool, 0 ≤ P x y a b)
    (h2 : ∀ x y : Bool, ∑ a : Bool, ∑ b : Bool, P x y a b = 1)
    (h3 : ∀ x y₁ y₂ a : Bool, ∑ b : Bool, P x y₁ a b = ∑ b : Bool, P x y₂ a b)
    (h4 : ∀ x₁ x₂ y b : Bool, ∑ a : Bool, P x₁ y a b = ∑ a : Bool, P x₂ y a b) :
    P ∈ NoSignalingSet Bool Bool Bool Bool :=
  mem_noSignalingSet_iff.mpr (isNoSignaling_iff.mpr ⟨h1, h2, h3, h4⟩)

/-- Output-relabeling symmetry of binary CHSH boxes flipping Alice's output by
$\mu x \oplus \sigma$ and Bob's output by $\nu y$. -/
@[expose] def relabelBox (μ ν σ : Bool) (P : BinaryBox) : BinaryBox :=
  fun x y a b ↦ P x y (xor a (xor (μ && x) σ)) (xor b (ν && y))

/-- Definitional unfolding of `relabelBox`. -/
theorem relabelBox_def (μ ν σ : Bool) (P : BinaryBox) :
    relabelBox μ ν σ P =
      fun x y a b ↦ P x y (xor a (xor (μ && x) σ)) (xor b (ν && y)) := by
  rfl

/-- Coordinate evaluation of `relabelBox`. -/
@[grind =] theorem relabelBox_apply (μ ν σ : Bool) (P : BinaryBox) (x y a b : Bool) :
    relabelBox μ ν σ P x y a b = P x y (xor a (xor (μ && x) σ)) (xor b (ν && y)) := by
  rfl

/-- `relabelBox μ ν σ` is an involution on `BinaryBox`. -/
theorem relabelBox_involutive (μ ν σ : Bool) (P : BinaryBox) :
    relabelBox μ ν σ (relabelBox μ ν σ P) = P := by
  ext x y a b
  rw [relabelBox_apply, relabelBox_apply]
  cases a <;> cases b <;> cases μ <;> cases ν <;> cases σ <;> cases x <;> cases y <;> rfl

/-- `relabelBox μ ν σ` commutes with addition of correlation boxes. -/
@[simp] theorem relabelBox_add (μ ν σ : Bool) (P Q : BinaryBox) :
    relabelBox μ ν σ (P + Q) = relabelBox μ ν σ P + relabelBox μ ν σ Q := by
  ext x y a b; rfl

/-- `relabelBox μ ν σ` commutes with scalar multiplication. -/
@[simp] theorem relabelBox_smul (μ ν σ : Bool) (c : ℝ) (P : BinaryBox) :
    relabelBox μ ν σ (c • P) = c • relabelBox μ ν σ P := by
  ext x y a b; rfl

/-- `relabelBox μ ν σ` commutes with negation. -/
@[simp] theorem relabelBox_neg (μ ν σ : Bool) (P : BinaryBox) :
    relabelBox μ ν σ (-P) = -relabelBox μ ν σ P := by
  ext x y a b; rfl

/-- `relabelBox μ ν σ` commutes with subtraction. -/
@[simp] theorem relabelBox_sub (μ ν σ : Bool) (P Q : BinaryBox) :
    relabelBox μ ν σ (P - Q) = relabelBox μ ν σ P - relabelBox μ ν σ Q := by
  ext x y a b; rfl

/-- `relabelBox μ ν σ` sends `0` to `0`. -/
@[simp] theorem relabelBox_zero (μ ν σ : Bool) : relabelBox μ ν σ 0 = 0 := by
  ext x y a b; rfl

private lemma relabelBox_sum {ι : Type*} (μ ν σ : Bool) (t : Finset ι) (f : ι → BinaryBox) :
    relabelBox μ ν σ (∑ i ∈ t, f i) = ∑ i ∈ t, relabelBox μ ν σ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [relabelBox_zero]
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

private lemma relabelBox_centerMass {ι : Type*} (μ ν σ : Bool) (t : Finset ι) (w : ι → ℝ)
    (z : ι → BinaryBox) :
    relabelBox μ ν σ (t.centerMass w z) = t.centerMass w (fun i ↦ relabelBox μ ν σ (z i)) := by
  simp only [Finset.centerMass, relabelBox_smul, relabelBox_sum]

private lemma sum_bool_xor (f : Bool → ℝ) (c : Bool) :
    ∑ a : Bool, f (xor a c) = ∑ a : Bool, f a := by
  cases c
  · simp only [Fintype.sum_bool, Bool.xor_false]
  · simp only [Fintype.sum_bool, Bool.xor_true, Bool.not_true, Bool.not_false]; ring

private lemma sum_bool_xor₂ (f : Bool → Bool → ℝ) (c₁ c₂ : Bool) :
    ∑ a : Bool, ∑ b : Bool, f (xor a c₁) (xor b c₂) = ∑ a : Bool, ∑ b : Bool, f a b := by
  calc ∑ a : Bool, ∑ b : Bool, f (xor a c₁) (xor b c₂)
      = ∑ a : Bool, ∑ b : Bool, f (xor a c₁) b :=
          Finset.sum_congr rfl fun a _ ↦ sum_bool_xor (fun b ↦ f (xor a c₁) b) c₂
    _ = ∑ a : Bool, ∑ b : Bool, f a b := sum_bool_xor (fun a ↦ ∑ b : Bool, f a b) c₁

/-- `relabelBox μ ν σ` preserves `NoSignalingSet Bool Bool Bool Bool`. -/
theorem relabelBox_mem_noSignalingSet (μ ν σ : Bool) {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    relabelBox μ ν σ P ∈ NoSignalingSet Bool Bool Bool Bool := by
  refine mem_ns_mk (fun x y a b ↦ ns_nonneg hP _ _ _ _) (fun x y ↦ ?_)
    (fun x y₁ y₂ a ↦ ?_) (fun x₁ x₂ y b ↦ ?_)
  · simp only [relabelBox_apply]
    rw [sum_bool_xor₂ (fun a b ↦ P x y a b) (xor (μ && x) σ) (ν && y)]
    exact ns_sum hP x y
  · simp only [relabelBox_apply]
    rw [sum_bool_xor (fun b ↦ P x y₁ (xor a (xor (μ && x) σ)) b),
        sum_bool_xor (fun b ↦ P x y₂ (xor a (xor (μ && x) σ)) b)]
    exact ns_left hP x y₁ y₂ _
  · simp only [relabelBox_apply]
    rw [sum_bool_xor (fun a ↦ P x₁ y a (xor b (ν && y))),
        sum_bool_xor (fun a ↦ P x₂ y a (xor b (ν && y)))]
    exact ns_right hP x₁ x₂ y _

private lemma relabelBox_localExtremeBox (μ ν σ μ' ν' σ' τ' : Bool) :
    relabelBox μ ν σ (localExtremeBox μ' ν' σ' τ') =
      localExtremeBox (xor μ μ') (xor σ ν') (xor ν σ') τ' := by
  ext x y a b
  simp only [relabelBox_apply, localExtremeBox_apply]
  cases μ <;> cases ν <;> cases σ <;> cases μ' <;> cases ν' <;> cases σ' <;> cases τ' <;>
    cases x <;> cases y <;> cases a <;> cases b <;> rfl

private lemma relabelBox_nonlocalExtremeBox (μ ν σ μ' ν' σ' : Bool) :
    relabelBox μ ν σ (nonlocalExtremeBox μ' ν' σ') =
      nonlocalExtremeBox (xor μ μ') (xor ν ν') (xor σ σ') := by
  ext x y a b
  simp only [relabelBox_apply, nonlocalExtremeBox_apply]
  cases μ <;> cases ν <;> cases σ <;> cases μ' <;> cases ν' <;> cases σ' <;>
    cases x <;> cases y <;> cases a <;> cases b <;> rfl

private lemma relabelBox_mem_convexHull_of_inv (μ ν σ : Bool) {S : Set BinaryBox}
    (hS : ∀ Q ∈ S, relabelBox μ ν σ Q ∈ S) {P : BinaryBox} (hP : P ∈ convexHull ℝ S) :
    relabelBox μ ν σ P ∈ convexHull ℝ S := by
  rw [convexHull_eq] at hP
  rcases hP with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
  rw [relabelBox_centerMass]
  exact Finset.centerMass_mem_convexHull t hw0 (by linarith) fun i hi ↦ hS _ (hz i hi)

/-- `relabelBox μ ν σ` preserves `LocalCorrelations Bool Bool Bool Bool`. -/
theorem relabelBox_mem_localCorrelations (μ ν σ : Bool) {P : BinaryBox}
    (hP : P ∈ LocalCorrelations Bool Bool Bool Bool) :
    relabelBox μ ν σ P ∈ LocalCorrelations Bool Bool Bool Bool := by
  rw [localCorrelations_eq_convexHull_extr16] at hP ⊢
  refine relabelBox_mem_convexHull_of_inv μ ν σ ?_ hP
  rintro Q ⟨μ', ν', σ', τ', rfl⟩
  exact ⟨_, _, _, _, (relabelBox_localExtremeBox μ ν σ μ' ν' σ' τ').symm⟩

/-- `relabelBox μ ν σ` maps `prBox` to `nonlocalExtremeBox μ ν σ`. -/
@[simp] theorem relabelBox_prBox (μ ν σ : Bool) :
    relabelBox μ ν σ prBox = nonlocalExtremeBox μ ν σ := by
  rw [prBox_eq_nonlocalExtremeBox, relabelBox_nonlocalExtremeBox]
  simp

/-- The standard CHSH winning probability of `relabelBox μ ν σ P` equals the variant winning
probability `chshVariantWinProb μ ν σ P`. -/
theorem chshWinProb_relabelBox (μ ν σ : Bool) (P : BinaryBox) :
    chshWinProb (relabelBox μ ν σ P) = chshVariantWinProb μ ν σ P := by
  rw [chshWinProb_def, chshVariantWinProb_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [relabelBox_apply, Fintype.sum_bool]
  cases μ <;> cases ν <;> cases σ <;> cases x <;> cases y <;> simp <;> ring

/-- `relabelBox μ ν σ` preserves the convex hull of the $24$ extremal vertices. -/
theorem relabelBox_mem_convexHull_extr24 (μ ν σ : Bool) {P : BinaryBox}
    (hP : P ∈ convexHull ℝ extr24Set) :
    relabelBox μ ν σ P ∈ convexHull ℝ extr24Set := by
  refine relabelBox_mem_convexHull_of_inv μ ν σ ?_ hP
  rintro Q (⟨μ', ν', σ', τ', rfl⟩ | ⟨μ', ν', σ', rfl⟩)
  · left; exact ⟨_, _, _, _, (relabelBox_localExtremeBox μ ν σ μ' ν' σ' τ').symm⟩
  · right; exact ⟨_, _, _, (relabelBox_nonlocalExtremeBox μ ν σ μ' ν' σ').symm⟩

end RelabelSymmetry

section FinesTheorem

private lemma chshVariantWinProb_000 (P : BinaryBox) :
    4 * chshVariantWinProb false false false P =
      (P false false false false + P false false true true) +
      (P false true false false + P false true true true) +
      (P true false false false + P true false true true) +
      (P true true false true + P true true true false) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_001 (P : BinaryBox) :
    4 * chshVariantWinProb false false true P =
      (P false false false true + P false false true false) +
      (P false true false true + P false true true false) +
      (P true false false true + P true false true false) +
      (P true true false false + P true true true true) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_010 (P : BinaryBox) :
    4 * chshVariantWinProb false true false P =
      (P false false false false + P false false true true) +
      (P false true false true + P false true true false) +
      (P true false false false + P true false true true) +
      (P true true false false + P true true true true) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_011 (P : BinaryBox) :
    4 * chshVariantWinProb false true true P =
      (P false false false true + P false false true false) +
      (P false true false false + P false true true true) +
      (P true false false true + P true false true false) +
      (P true true false true + P true true true false) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_100 (P : BinaryBox) :
    4 * chshVariantWinProb true false false P =
      (P false false false false + P false false true true) +
      (P false true false false + P false true true true) +
      (P true false false true + P true false true false) +
      (P true true false false + P true true true true) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_101 (P : BinaryBox) :
    4 * chshVariantWinProb true false true P =
      (P false false false true + P false false true false) +
      (P false true false true + P false true true false) +
      (P true false false false + P true false true true) +
      (P true true false true + P true true true false) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_110 (P : BinaryBox) :
    4 * chshVariantWinProb true true false P =
      (P false false false false + P false false true true) +
      (P false true false true + P false true true false) +
      (P true false false true + P true false true false) +
      (P true true false true + P true true true false) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma chshVariantWinProb_111 (P : BinaryBox) :
    4 * chshVariantWinProb true true true P =
      (P false false false true + P false false true false) +
      (P false true false false + P false true true true) +
      (P true false false false + P true false true true) +
      (P true true false false + P true true true true) := by
  rw [chshVariantWinProb_def]; simp only [Fintype.sum_bool]; simp; ring

private lemma ns_row_sum {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (x y : Bool) :
    P x y false false + P x y false true + P x y true false + P x y true true = 1 := by
  have h := ns_sum hP x y; simp only [Fintype.sum_bool] at h; linarith

private lemma ns_left_eq {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (x a : Bool) :
    P x false a false + P x false a true = P x true a false + P x true a true := by
  have h := ns_left hP x false true a; simp only [Fintype.sum_bool] at h; linarith

private lemma ns_right_eq {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (y b : Bool) :
    P false y false b + P false y true b = P true y false b + P true y true b := by
  have h := ns_right hP false true y b; simp only [Fintype.sum_bool] at h; linarith

private lemma ns_equations {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    (P false false false false + P false false false true + P false false true false +
       P false false true true = 1) ∧
    (P false true false false + P false true false true + P false true true false +
       P false true true true = 1) ∧
    (P true false false false + P true false false true + P true false true false +
       P true false true true = 1) ∧
    (P true true false false + P true true false true + P true true true false +
       P true true true true = 1) ∧
    (P false false false false + P false false false true = P false true false false +
       P false true false true) ∧
    (P false false true false + P false false true true = P false true true false +
       P false true true true) ∧
    (P true false false false + P true false false true = P true true false false +
       P true true false true) ∧
    (P true false true false + P true false true true = P true true true false +
       P true true true true) ∧
    (P false false false false + P false false true false = P true false false false +
       P true false true false) ∧
    (P false false false true + P false false true true = P true false false true +
       P true false true true) ∧
    (P false true false false + P false true true false = P true true false false +
       P true true true false) ∧
    (P false true false true + P false true true true = P true true false true +
       P true true true true) :=
  ⟨ns_row_sum hP false false, ns_row_sum hP false true,
   ns_row_sum hP true false, ns_row_sum hP true true,
   ns_left_eq hP false false, ns_left_eq hP false true,
   ns_left_eq hP true false, ns_left_eq hP true true,
   ns_right_eq hP false false, ns_right_eq hP false true,
   ns_right_eq hP true false, ns_right_eq hP true true⟩

private lemma ns_nonneg_tuple {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    (0 ≤ P false false false false ∧ 0 ≤ P false false false true ∧
     0 ≤ P false false true false ∧ 0 ≤ P false false true true) ∧
    (0 ≤ P false true false false ∧ 0 ≤ P false true false true ∧
     0 ≤ P false true true false ∧ 0 ≤ P false true true true) ∧
    (0 ≤ P true false false false ∧ 0 ≤ P true false false true ∧
     0 ≤ P true false true false ∧ 0 ≤ P true false true true) ∧
    (0 ≤ P true true false false ∧ 0 ≤ P true true false true ∧
     0 ≤ P true true true false ∧ 0 ≤ P true true true true) :=
  ⟨⟨ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _⟩,
   ⟨ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _⟩,
   ⟨ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _⟩,
   ⟨ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _, ns_nonneg hP _ _ _ _⟩⟩

private lemma chsh_variant_4_le {P : BinaryBox}
    (hCHSH : ∀ μ ν σ : Bool, chshVariantWinProb μ ν σ P ≤ 3 / 4) (μ ν σ : Bool) :
    4 * chshVariantWinProb μ ν σ P ≤ 3 := by
  linarith [hCHSH μ ν σ]

private lemma fine_exists_r00 {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (hCHSH : ∀ μ ν σ : Bool, chshVariantWinProb μ ν σ P ≤ 3 / 4) :
    let B₀ := P false false false false + P false false true false
    let B₁ := P false true false false + P false true true false
    ∃ r₀₀ : ℝ,
      (0 ≤ r₀₀ ∧ B₀ + B₁ - 1 ≤ r₀₀ ∧ P false true false false - P false false false true ≤ r₀₀ ∧
       B₀ + B₁ - 1 + P false false false true - P false true false false ≤ r₀₀ ∧
       P true true false false - P true false false true ≤ r₀₀ ∧
       B₀ + B₁ - 1 + P true false false true - P true true false false ≤ r₀₀) ∧
      (r₀₀ ≤ B₀ ∧ r₀₀ ≤ B₁ ∧ r₀₀ ≤ B₀ + P false true false false - P false false false false ∧
       r₀₀ ≤ B₁ + P false false false false - P false true false false ∧
       r₀₀ ≤ B₀ + P true true false false - P true false false false ∧
       r₀₀ ≤ B₁ + P true false false false - P true true false false) := by
  intro B₀ B₁
  -- Step 1: Unpack no-signaling linear equations, nonnegativity, and the eight CHSH bounds.
  rcases ns_equations hP with ⟨hs00, hs01, hs10, hs11, hl00, _, hl10, _, hr00, _, hr10, _⟩
  rcases ns_nonneg_tuple hP with
    ⟨⟨hn0000, hn0001, hn0010, hn0011⟩, ⟨hn0100, hn0101, hn0110, hn0111⟩,
     ⟨hn1000, hn1001, hn1010, hn1011⟩, ⟨hn1100, hn1101, hn1110, hn1111⟩⟩
  let L₁ : ℝ := 0
  let L₂ : ℝ := B₀ + B₁ - 1
  let L₃ : ℝ := P false true false false - P false false false true
  let L₄ : ℝ := B₀ + B₁ - 1 + P false false false true - P false true false false
  let L₅ : ℝ := P true true false false - P true false false true
  let L₆ : ℝ := B₀ + B₁ - 1 + P true false false true - P true true false false
  let U₁ : ℝ := B₀
  let U₂ : ℝ := B₁
  let U₃ : ℝ := B₀ + P false true false false - P false false false false
  let U₄ : ℝ := B₁ + P false false false false - P false true false false
  let U₅ : ℝ := B₀ + P true true false false - P true false false false
  let U₆ : ℝ := B₁ + P true false false false - P true true false false
  have hc000 := chsh_variant_4_le hCHSH false false false; rw [chshVariantWinProb_000] at hc000
  have hc001 := chsh_variant_4_le hCHSH false false true; rw [chshVariantWinProb_001] at hc001
  have hc010 := chsh_variant_4_le hCHSH false true false; rw [chshVariantWinProb_010] at hc010
  have hc011 := chsh_variant_4_le hCHSH false true true; rw [chshVariantWinProb_011] at hc011
  have hc100 := chsh_variant_4_le hCHSH true false false; rw [chshVariantWinProb_100] at hc100
  have hc101 := chsh_variant_4_le hCHSH true false true; rw [chshVariantWinProb_101] at hc101
  have hc110 := chsh_variant_4_le hCHSH true true false; rw [chshVariantWinProb_110] at hc110
  have hc111 := chsh_variant_4_le hCHSH true true true; rw [chshVariantWinProb_111] at hc111
  -- Step 2: Check all 36 pairwise inequalities `Lᵢ ≤ Uⱼ`.
  have hL1U : L₁ ≤ U₁ ∧ L₁ ≤ U₂ ∧ L₁ ≤ U₃ ∧ L₁ ≤ U₄ ∧ L₁ ≤ U₅ ∧ L₁ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL2U : L₂ ≤ U₁ ∧ L₂ ≤ U₂ ∧ L₂ ≤ U₃ ∧ L₂ ≤ U₄ ∧ L₂ ≤ U₅ ∧ L₂ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL3U : L₃ ≤ U₁ ∧ L₃ ≤ U₂ ∧ L₃ ≤ U₃ ∧ L₃ ≤ U₄ ∧ L₃ ≤ U₅ ∧ L₃ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL4U : L₄ ≤ U₁ ∧ L₄ ≤ U₂ ∧ L₄ ≤ U₃ ∧ L₄ ≤ U₄ ∧ L₄ ≤ U₅ ∧ L₄ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL5U : L₅ ≤ U₁ ∧ L₅ ≤ U₂ ∧ L₅ ≤ U₃ ∧ L₅ ≤ U₄ ∧ L₅ ≤ U₅ ∧ L₅ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL6U : L₆ ≤ U₁ ∧ L₆ ≤ U₂ ∧ L₆ ≤ U₃ ∧ L₆ ≤ U₄ ∧ L₆ ≤ U₅ ∧ L₆ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- Step 3: Set `r₀₀ := max {L₁, ..., L₆}` and verify both bound families.
  let r₀₀ : ℝ := max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆))))
  have hL : L₁ ≤ r₀₀ ∧ L₂ ≤ r₀₀ ∧ L₃ ≤ r₀₀ ∧ L₄ ≤ r₀₀ ∧ L₅ ≤ r₀₀ ∧ L₆ ≤ r₀₀ := by
    simp only [r₀₀, le_max_iff]
    exact ⟨Or.inl le_rfl, Or.inr (Or.inl le_rfl), Or.inr (Or.inr (Or.inl le_rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl le_rfl))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))⟩
  have hU : r₀₀ ≤ U₁ ∧ r₀₀ ≤ U₂ ∧ r₀₀ ≤ U₃ ∧ r₀₀ ≤ U₄ ∧ r₀₀ ≤ U₅ ∧ r₀₀ ≤ U₆ := by
    simp only [r₀₀, max_le_iff]
    exact ⟨⟨hL1U.1, hL2U.1, hL3U.1, hL4U.1, hL5U.1, hL6U.1⟩,
      ⟨hL1U.2.1, hL2U.2.1, hL3U.2.1, hL4U.2.1, hL5U.2.1, hL6U.2.1⟩,
      ⟨hL1U.2.2.1, hL2U.2.2.1, hL3U.2.2.1, hL4U.2.2.1, hL5U.2.2.1, hL6U.2.2.1⟩,
      ⟨hL1U.2.2.2.1, hL2U.2.2.2.1, hL3U.2.2.2.1, hL4U.2.2.2.1, hL5U.2.2.2.1, hL6U.2.2.2.1⟩,
      ⟨hL1U.2.2.2.2.1, hL2U.2.2.2.2.1, hL3U.2.2.2.2.1, hL4U.2.2.2.2.1, hL5U.2.2.2.2.1,
        hL6U.2.2.2.2.1⟩,
      ⟨hL1U.2.2.2.2.2, hL2U.2.2.2.2.2, hL3U.2.2.2.2.2, hL4U.2.2.2.2.2, hL5U.2.2.2.2.2,
        hL6U.2.2.2.2.2⟩⟩
  exact ⟨r₀₀, hL, hU⟩

private lemma fine_x_false_dist {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (r₀₀ : ℝ)
    (hL1 : 0 ≤ r₀₀)
    (hL2 : (P false false false false + P false false true false) +
      (P false true false false + P false true true false) - 1 ≤ r₀₀)
    (hL3 : P false true false false - P false false false true ≤ r₀₀)
    (hL4 : (P false false false false + P false false true false) +
      (P false true false false + P false true true false) - 1 +
      P false false false true - P false true false false ≤ r₀₀)
    (hU1 : r₀₀ ≤ P false false false false + P false false true false)
    (hU2 : r₀₀ ≤ P false true false false + P false true true false)
    (hU3 : r₀₀ ≤ (P false false false false + P false false true false) +
      P false true false false - P false false false false)
    (hU4 : r₀₀ ≤ (P false true false false + P false true true false) +
      P false false false false - P false true false false) :
    let B₀ := P false false false false + P false false true false
    let B₁ := P false true false false + P false true true false
    let r : Bool → Bool → ℝ := fun b₀ b₁ ↦ match b₀, b₁ with
      | false, false => r₀₀
      | false, true => B₀ - r₀₀
      | true, false => B₁ - r₀₀
      | true, true => 1 - B₀ - B₁ + r₀₀
    ∃ p₃ : Bool → Bool → Bool → ℝ,
      (∀ a₀ b₀ b₁, 0 ≤ p₃ a₀ b₀ b₁) ∧
      (∀ b₀ b₁, p₃ false b₀ b₁ + p₃ true b₀ b₁ = r b₀ b₁) ∧
      (∀ a₀ b₀, p₃ a₀ b₀ false + p₃ a₀ b₀ true = P false false a₀ b₀) ∧
      (∀ a₀ b₁, p₃ a₀ false b₁ + p₃ a₀ true b₁ = P false true a₀ b₁) := by
  intro B₀ B₁ r
  rcases ns_equations hP with ⟨hs00, hs01, _, _, hl00, _, _, _, _, _, _, _⟩
  rcases ns_nonneg_tuple hP with ⟨⟨hn0000, hn0001, hn0010, hn0011⟩,
    ⟨hn0100, hn0101, hn0110, hn0111⟩, _, _⟩
  let l₁ : ℝ := 0
  let l₂ : ℝ := P false false false false - (B₀ - r₀₀)
  let l₃ : ℝ := P false true false false - (B₁ - r₀₀)
  let l₄ : ℝ := P false true false false - P false false false true
  let u₁ : ℝ := r₀₀
  let u₂ : ℝ := P false false false false
  let u₃ : ℝ := P false true false false
  let u₄ : ℝ := (1 - B₀ - B₁ + r₀₀) + P false true false false - P false false false true
  let u : ℝ := max l₁ (max l₂ (max l₃ l₄))
  have hl_le : l₁ ≤ u ∧ l₂ ≤ u ∧ l₃ ≤ u ∧ l₄ ≤ u :=
    ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
     le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
     le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hu_le : u ≤ u₁ ∧ u ≤ u₂ ∧ u ≤ u₃ ∧ u ≤ u₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [u, max_le_iff] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  let p₃ : Bool → Bool → Bool → ℝ := fun a₀ b₀ b₁ ↦ match a₀, b₀, b₁ with
    | false, false, false => u
    | false, false, true => P false false false false - u
    | false, true, false => P false true false false - u
    | false, true, true => P false false false true - P false true false false + u
    | true, b₀, b₁ => r b₀ b₁ - match b₀, b₁ with
        | false, false => u
        | false, true => P false false false false - u
        | true, false => P false true false false - u
        | true, true => P false false false true - P false true false false + u
  refine ⟨p₃, fun a₀ b₀ b₁ ↦ ?_, fun b₀ b₁ ↦ ?_, fun a₀ b₀ ↦ ?_, fun a₀ b₁ ↦ ?_⟩
  · cases a₀ <;> cases b₀ <;> cases b₁ <;> dsimp only [p₃, r] <;> linarith
  · cases b₀ <;> cases b₁ <;> dsimp only [p₃, r] <;> ring
  · cases a₀ <;> cases b₀ <;> dsimp only [p₃, r, B₀, B₁] <;> linarith
  · cases a₀ <;> cases b₁ <;> dsimp only [p₃, r, B₀, B₁] <;> linarith

private lemma sum_bool_det (f : Bool → Bool → ℝ) (a b : Bool) :
    ∑ a₀ : Bool, ∑ b₀ : Bool, f a₀ b₀ * (if a = a₀ ∧ b = b₀ then 1 else 0) = f a b := by
  cases a <;> cases b <;> simp

private lemma fine_combine {P : BinaryBox}
    (r : Bool → Bool → ℝ) (p₃ q₃ : Bool → Bool → Bool → ℝ)
    (hr0 : ∀ b₀ b₁, 0 ≤ r b₀ b₁)
    (hr1 : ∑ b₀ : Bool, ∑ b₁ : Bool, r b₀ b₁ = 1)
    (hp0 : ∀ a₀ b₀ b₁, 0 ≤ p₃ a₀ b₀ b₁)
    (hpr : ∀ b₀ b₁, p₃ false b₀ b₁ + p₃ true b₀ b₁ = r b₀ b₁)
    (hp00 : ∀ a₀ b₀, p₃ a₀ b₀ false + p₃ a₀ b₀ true = P false false a₀ b₀)
    (hp01 : ∀ a₀ b₁, p₃ a₀ false b₁ + p₃ a₀ true b₁ = P false true a₀ b₁)
    (hq0 : ∀ a₁ b₀ b₁, 0 ≤ q₃ a₁ b₀ b₁)
    (hqr : ∀ b₀ b₁, q₃ false b₀ b₁ + q₃ true b₀ b₁ = r b₀ b₁)
    (hq10 : ∀ a₁ b₀, q₃ a₁ b₀ false + q₃ a₁ b₀ true = P true false a₁ b₀)
    (hq11 : ∀ a₁ b₁, q₃ a₁ false b₁ + q₃ a₁ true b₁ = P true true a₁ b₁) :
    P ∈ LocalCorrelations Bool Bool Bool Bool := by
  -- Step 1: Define the Markov gluing weights `w` over `Bool × Bool × Bool × Bool`.
  let w : Bool × Bool × Bool × Bool → ℝ := fun ⟨a₀, a₁, b₀, b₁⟩ ↦
    if r b₀ b₁ = 0 then 0 else p₃ a₀ b₀ b₁ * q₃ a₁ b₀ b₁ / r b₀ b₁
  let det : Bool × Bool × Bool × Bool → BinaryBox := fun ⟨a₀, a₁, b₀, b₁⟩ ↦
    localDetBox (fun x ↦ if x then a₁ else a₀) (fun y ↦ if y then b₁ else b₀)
  have hp_le (a₀ b₀ b₁ : Bool) : p₃ a₀ b₀ b₁ ≤ r b₀ b₁ := by
    cases a₀ <;> linarith [hp0 false b₀ b₁, hp0 true b₀ b₁, hpr b₀ b₁]
  have hq_le (a₁ b₀ b₁ : Bool) : q₃ a₁ b₀ b₁ ≤ r b₀ b₁ := by
    cases a₁ <;> linarith [hq0 false b₀ b₁, hq0 true b₀ b₁, hqr b₀ b₁]
  -- Step 2: Check nonnegativity and marginals over `a₁` and `a₀`.
  have hw0 (k : Bool × Bool × Bool × Bool) : 0 ≤ w k := by
    rcases k with ⟨a₀, a₁, b₀, b₁⟩
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hp0 a₀ b₀ b₁) (hq0 a₁ b₀ b₁)) (hr0 b₀ b₁)
  have hw_sum_a1 (a₀ b₀ b₁ : Bool) :
      w (a₀, false, b₀, b₁) + w (a₀, true, b₀, b₁) = p₃ a₀ b₀ b₁ := by
    dsimp only [w]
    by_cases h0 : r b₀ b₁ = 0
    · simp only [h0, ↓reduceIte, add_zero]
      linarith [hp0 a₀ b₀ b₁, hp_le a₀ b₀ b₁]
    · simp only [h0, ↓reduceIte]
      have hs := hqr b₀ b₁
      field_simp
      linear_combination p₃ a₀ b₀ b₁ * hs
  have hw_sum_a0 (a₁ b₀ b₁ : Bool) :
      w (false, a₁, b₀, b₁) + w (true, a₁, b₀, b₁) = q₃ a₁ b₀ b₁ := by
    dsimp only [w]
    by_cases h0 : r b₀ b₁ = 0
    · simp only [h0, ↓reduceIte, add_zero]
      linarith [hq0 a₁ b₀ b₁, hq_le a₁ b₀ b₁]
    · simp only [h0, ↓reduceIte]
      have hs := hpr b₀ b₁
      field_simp
      linear_combination q₃ a₁ b₀ b₁ * hs
  have hw1 : ∑ k : Bool × Bool × Bool × Bool, w k = 1 := by
    simp only [Fintype.sum_prod_type]
    calc ∑ a₀ : Bool, ∑ a₁ : Bool, ∑ b₀ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁)
        = ∑ b₀ : Bool, ∑ b₁ : Bool,
            ((w (false, false, b₀, b₁) + w (false, true, b₀, b₁)) +
             (w (true, false, b₀, b₁) + w (true, true, b₀, b₁))) := by
            simp only [Fintype.sum_bool]; ring
      _ = ∑ b₀ : Bool, ∑ b₁ : Bool, r b₀ b₁ := by
            refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
            rw [hw_sum_a1, hw_sum_a1, hpr]
      _ = 1 := hr1
  have hmem : (Finset.univ : Finset (Bool × Bool × Bool × Bool)).centerMass w det ∈
      LocalCorrelations Bool Bool Bool Bool := by
    rw [mem_localCorrelations_iff]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun k _ ↦ hw0 k) (by linarith)
      fun ⟨a₀, a₁, b₀, b₁⟩ _ ↦ ⟨_, _, rfl⟩
  -- Step 3: Match all four `(x, y)` conditional boxes of `P` with the `centerMass`.
  have hff (a₀ b₀ : Bool) :
      ∑ a₁ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁) = P false false a₀ b₀ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a1 a₀ b₀ false, hw_sum_a1 a₀ b₀ true, hp00 a₀ b₀]
  have hft (a₀ b₁ : Bool) :
      ∑ a₁ : Bool, ∑ b₀ : Bool, w (a₀, a₁, b₀, b₁) = P false true a₀ b₁ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a1 a₀ false b₁, hw_sum_a1 a₀ true b₁, hp01 a₀ b₁]
  have htf (a₁ b₀ : Bool) :
      ∑ a₀ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁) = P true false a₁ b₀ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a0 a₁ b₀ false, hw_sum_a0 a₁ b₀ true, hq10 a₁ b₀]
  have htt (a₁ b₁ : Bool) :
      ∑ a₀ : Bool, ∑ b₀ : Bool, w (a₀, a₁, b₀, b₁) = P true true a₁ b₁ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a0 a₁ false b₁, hw_sum_a0 a₁ true b₁, hq11 a₁ b₁]
  have hPeq : P = Finset.univ.centerMass w det := by
    ext x y a b
    rw [Finset.centerMass, hw1, inv_one, one_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, det,
      localDetBox_apply]
    cases x <;> cases y
    · calc P false false a b
          = ∑ a₀ : Bool, ∑ b₀ : Bool, (∑ a₁ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁)) *
              (if a = a₀ ∧ b = b₀ then 1 else 0) := by
            simp_rw [hff]; exact (sum_bool_det (P false false) a b).symm
        _ = _ := by simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
    · calc P false true a b
          = ∑ a₀ : Bool, ∑ b₁ : Bool, (∑ a₁ : Bool, ∑ b₀ : Bool, w (a₀, a₁, b₀, b₁)) *
              (if a = a₀ ∧ b = b₁ then 1 else 0) := by
            simp_rw [hft]; exact (sum_bool_det (P false true) a b).symm
        _ = _ := by simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
    · calc P true false a b
          = ∑ a₁ : Bool, ∑ b₀ : Bool, (∑ a₀ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁)) *
              (if a = a₁ ∧ b = b₀ then 1 else 0) := by
            simp_rw [htf]; exact (sum_bool_det (P true false) a b).symm
        _ = _ := by simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
    · calc P true true a b
          = ∑ a₁ : Bool, ∑ b₁ : Bool, (∑ a₀ : Bool, ∑ b₀ : Bool, w (a₀, a₁, b₀, b₁)) *
              (if a = a₁ ∧ b = b₁ then 1 else 0) := by
            simp_rw [htt]; exact (sum_bool_det (P true true) a b).symm
        _ = _ := by simp only [Fintype.sum_bool, ↓reduceIte]; ring
  rw [hPeq]
  exact hmem

/-- **Fine's Theorem (1982)**: a binary correlation box lies in `LocalCorrelations Bool Bool Bool
Bool` if and only if it is no-signaling and satisfies all eight CHSH variant inequalities
`chshVariantWinProb μ ν σ P ≤ 3 / 4`. -/
theorem mem_localCorrelations_iff_chshVariants {P : BinaryBox} :
    P ∈ LocalCorrelations Bool Bool Bool Bool ↔
      P ∈ NoSignalingSet Bool Bool Bool Bool ∧
        ∀ μ ν σ : Bool, chshVariantWinProb μ ν σ P ≤ 3 / 4 := by
  constructor
  · intro hP
    exact ⟨localCorrelations_subset_noSignalingSet _ _ _ _ hP,
      fun μ ν σ ↦ chshVariantWinProb_le_three_fourths_of_mem_local μ ν σ hP⟩
  · rintro ⟨hP, hCHSH⟩
    -- Step 1: Select Bob's joint marginal `r₀₀` satisfying the 36 Fine interval bounds.
    rcases fine_exists_r00 hP hCHSH with
      ⟨r₀₀, ⟨hL1, hL2, hL3, hL4, hL5, hL6⟩, ⟨hU1, hU2, hU3, hU4, hU5, hU6⟩⟩
    let B₀ : ℝ := P false false false false + P false false true false
    let B₁ : ℝ := P false true false false + P false true true false
    let r : Bool → Bool → ℝ := fun b₀ b₁ ↦ match b₀, b₁ with
      | false, false => r₀₀
      | false, true => B₀ - r₀₀
      | true, false => B₁ - r₀₀
      | true, true => 1 - B₀ - B₁ + r₀₀
    -- Step 2: Construct the 3-bit marginal `p₃` for `x = false` and `q₃` for `x = true`.
    rcases fine_x_false_dist hP r₀₀ hL1 hL2 hL3 hL4 hU1 hU2 hU3 hU4 with
      ⟨p₃, hp0, hpr, hp00, hp01⟩
    let P' : BinaryBox := fun x y a b ↦ P (!x) y a b
    have hP' : P' ∈ NoSignalingSet Bool Bool Bool Bool :=
      mem_ns_mk (fun x y a b ↦ ns_nonneg hP _ _ _ _) (fun x y ↦ ns_sum hP _ _)
        (fun x y₁ y₂ a ↦ ns_left hP _ _ _ _) (fun x₁ x₂ y b ↦ ns_right hP _ _ _ _)
    have hB0 : P' false false false false + P' false false true false = B₀ :=
      (ns_right_eq hP false false).symm
    have hB1 : P' false true false false + P' false true true false = B₁ :=
      (ns_right_eq hP true false).symm
    rcases fine_x_false_dist hP' r₀₀ hL1 (by rw [hB0, hB1]; exact hL2) hL5
        (by rw [hB0, hB1]; exact hL6) (by rw [hB0]; exact hU1) (by rw [hB1]; exact hU2)
        (by rw [hB0]; exact hU5) (by rw [hB1]; exact hU6) with
      ⟨q₃, hq0, hqr', hq10, hq11⟩
    -- Step 3: Glue `p₃` and `q₃` along `r` into a 4-bit local hidden-variable distribution.
    have hqr : ∀ b₀ b₁, q₃ false b₀ b₁ + q₃ true b₀ b₁ = r b₀ b₁ := by
      intro b₀ b₁; have h := hqr' b₀ b₁
      cases b₀ <;> cases b₁ <;> dsimp only [r] <;> linarith [hB0, hB1]
    have hr0 : ∀ b₀ b₁, 0 ≤ r b₀ b₁ := by
      intro b₀ b₁; cases b₀ <;> cases b₁ <;> dsimp only [r, B₀, B₁] <;> linarith
    have hr1 : ∑ b₀ : Bool, ∑ b₁ : Bool, r b₀ b₁ = 1 := by
      simp only [Fintype.sum_bool, r]; ring
    exact fine_combine r p₃ q₃ hr0 hr1 hp0 hpr hp00 hp01 hq0 hqr hq10 hq11

end FinesTheorem

section NoSignalingVertices

private lemma chshWinProb_le_one_of_mem_noSignaling {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    chshWinProb P ≤ 1 := by
  rw [chshWinProb_eq_chshVariantWinProb]
  have h4 := chshVariantWinProb_000 P
  rcases ns_equations hP with ⟨hs00, hs01, hs10, hs11, _⟩
  rcases ns_nonneg_tuple hP with ⟨⟨_, h0001, h0010, _⟩, ⟨_, h0101, h0110, _⟩,
    ⟨_, h1001, h1010, _⟩, ⟨h1100, _, _, h1111⟩⟩
  linarith

private lemma chshWinProb_margin_bound {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (x y a b : Bool) (hab : xor a b = (x && y)) :
    4 * chshWinProb P - 2 * P x y a b ≤ 3 := by
  rcases ns_equations hP with ⟨hs00, hs01, hs10, hs11, hl00, _, hl10, _,
    hr00, _, hr10, _⟩
  rcases ns_nonneg_tuple hP with
    ⟨⟨_, h0001, h0010, _⟩, ⟨_, h0101, h0110, _⟩,
     ⟨_, h1001, h1010, _⟩, ⟨h1100, _, _, h1111⟩⟩
  rw [chshWinProb_eq_chshVariantWinProb]
  have h4 := chshVariantWinProb_000 P
  cases x <;> cases y <;> cases a <;> cases b <;>
    (first | exact absurd hab (by decide) | linarith)

private lemma chshVariantWinProb_add_chshWinProb_le {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (μ ν σ : Bool)
    (hne : (μ, ν, σ) ≠ (false, false, false)) :
    chshVariantWinProb μ ν σ P + chshWinProb P ≤ 3 / 2 := by
  rcases ns_equations hP with ⟨hs00, hs01, hs10, hs11, _⟩
  rcases ns_nonneg_tuple hP with
    ⟨⟨_, h0001, h0010, _⟩, ⟨_, h0101, h0110, _⟩,
     ⟨_, h1001, h1010, _⟩, ⟨h1100, _, _, h1111⟩⟩
  rw [chshWinProb_eq_chshVariantWinProb]
  have h0 := chshVariantWinProb_000 P
  cases μ <;> cases ν <;> cases σ
  · exact (hne rfl).elim
  · have hv := chshVariantWinProb_001 P; linarith
  · have hv := chshVariantWinProb_010 P; linarith
  · have hv := chshVariantWinProb_011 P; linarith
  · have hv := chshVariantWinProb_100 P; linarith
  · have hv := chshVariantWinProb_101 P; linarith
  · have hv := chshVariantWinProb_110 P; linarith
  · have hv := chshVariantWinProb_111 P; linarith

private lemma chshVariantWinProb_prBox (μ ν σ : Bool) :
    chshVariantWinProb μ ν σ prBox =
      if (μ, ν, σ) = (false, false, false) then 1
      else if (μ, ν, σ) = (false, false, true) then 0
      else 1 / 2 := by
  rw [chshVariantWinProb_def]
  cases μ <;> cases ν <;> cases σ <;>
    simp [prBox_apply] <;> norm_num

private lemma chshVariantWinProb_001_add_chshWinProb {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    chshVariantWinProb false false true P + chshWinProb P = 1 := by
  rcases ns_equations hP with ⟨hs00, hs01, hs10, hs11, _⟩
  rw [chshWinProb_eq_chshVariantWinProb]
  have h0 := chshVariantWinProb_000 P
  have h1 := chshVariantWinProb_001 P
  linarith

private lemma mem_convexHull_extr24_of_three_fourths_lt {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (hgt : 3 / 4 < chshWinProb P) :
    P ∈ convexHull ℝ extr24Set := by
  have hle1 : chshWinProb P ≤ 1 := chshWinProb_le_one_of_mem_noSignaling hP
  by_cases h1 : chshWinProb P = 1
  · rw [eq_prBox_of_chshWinProb_eq_one hP h1]
    exact subset_convexHull ℝ _ (Or.inr (nonlocalExtremeBox_mem_extr8Set false false false
      |> fun h ↦ prBox_eq_nonlocalExtremeBox.symm ▸ h))
  · -- Step 1: Decompose `P = λ • prBox + (1 - λ) • Q` with `λ = 4 * CHSH(P) - 3 ∈ (0, 1)`.
    have hlt1 : chshWinProb P < 1 := lt_of_le_of_ne hle1 h1
    set lam : ℝ := 4 * chshWinProb P - 3
    have hlam0 : 0 < lam := by linarith
    have hlam1 : lam < 1 := by linarith
    have h1lam : 0 < 1 - lam := by linarith
    set Q : BinaryBox := (1 / (1 - lam)) • (P - lam • prBox)
    have hP_comb : P = lam • prBox + (1 - lam) • Q := by
      ext x y a b
      simp only [Q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    -- Step 2: Verify `Q ∈ NoSignalingSet` via the entrywise CHSH margin bound.
    have hQ_ns : Q ∈ NoSignalingSet Bool Bool Bool Bool := by
      have hPR := prBox_mem_noSignalingSet
      refine mem_ns_mk (fun x y a b ↦ ?_) (fun x y ↦ ?_) (fun x y₁ y₂ a ↦ ?_)
        (fun x₁ x₂ y b ↦ ?_)
      · simp only [Q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        refine mul_nonneg (one_div_nonneg.mpr h1lam.le) ?_
        by_cases hab : xor a b = (x && y)
        · have hpr : prBox x y a b = 1 / 2 := by simp [prBox_apply, hab]
          have hm := chshWinProb_margin_bound hP x y a b hab
          rw [hpr]
          linarith
        · have hpr : prBox x y a b = 0 := by simp [prBox_apply, hab]
          rw [hpr, mul_zero, sub_zero]
          exact ns_nonneg hP x y a b
      · simp only [Q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ns_sum hP x y, ns_sum hPR x y]
        field_simp
      · simp only [Q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ns_left hP x y₁ y₂ a, ns_left hPR x y₁ y₂ a]
      · simp only [Q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ns_right hP x₁ x₂ y b, ns_right hPR x₁ x₂ y b]
    -- Step 3: Check all eight CHSH variants on `Q` are `≤ 3 / 4`, placing `Q ∈ LocalCorrelations`.
    have hQ_chsh : chshWinProb Q = 3 / 4 := by
      have hsub : P - lam • prBox = P + (-lam) • prBox := by rw [sub_eq_add_neg, neg_smul]
      simp only [Q, hsub, chshWinProb_smul, chshWinProb_add, chshWinProb_prBox]
      field_simp
      linarith
    have hQ_var (μ' ν' σ' : Bool) : chshVariantWinProb μ' ν' σ' Q ≤ 3 / 4 := by
      by_cases h000 : (μ', ν', σ') = (false, false, false)
      · rcases Prod.ext_iff.mp h000 with ⟨rfl, h00⟩
        rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩
        rw [← chshWinProb_eq_chshVariantWinProb, hQ_chsh]
      · by_cases h001 : (μ', ν', σ') = (false, false, true)
        · rcases Prod.ext_iff.mp h001 with ⟨rfl, h01⟩
          rcases Prod.ext_iff.mp h01 with ⟨rfl, rfl⟩
          linarith [chshVariantWinProb_001_add_chshWinProb hQ_ns]
        · have hsub : P - lam • prBox = P + (-lam) • prBox := by rw [sub_eq_add_neg, neg_smul]
          have hlin : chshVariantWinProb μ' ν' σ' Q =
              (1 / (1 - lam)) * (chshVariantWinProb μ' ν' σ' P -
                lam * chshVariantWinProb μ' ν' σ' prBox) := by
            simp only [Q, hsub, chshVariantWinProb_smul, chshVariantWinProb_add]
            ring
          have hpr : chshVariantWinProb μ' ν' σ' prBox = 1 / 2 := by
            rw [chshVariantWinProb_prBox, ite_eq_right_iff.mpr (fun h ↦ absurd h h000),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h001)]
          have hsum := chshVariantWinProb_add_chshWinProb_le hP μ' ν' σ' h000
          rw [hlin, hpr, one_div, inv_mul_le_iff₀ h1lam]
          linarith
    have hQ_loc : Q ∈ LocalCorrelations Bool Bool Bool Bool :=
      mem_localCorrelations_iff_chshVariants.mpr ⟨hQ_ns, hQ_var⟩
    have hQ_hull : Q ∈ convexHull ℝ extr24Set := by
      rw [localCorrelations_eq_convexHull_extr16] at hQ_loc
      exact convexHull_mono Set.subset_union_left hQ_loc
    have hPR_hull : prBox ∈ convexHull ℝ extr24Set :=
      subset_convexHull ℝ _ (Or.inr ⟨false, false, false, prBox_eq_nonlocalExtremeBox.symm⟩)
    rw [hP_comb]
    exact (convex_convexHull ℝ extr24Set) hPR_hull hQ_hull hlam0.le h1lam.le (by ring)

/-- **Barrett--Linden--Massar--Pironio--Popescu--Roberts (2005)**: the binary no-signaling
polytope equals the convex hull of the $24$ extremal vertices (`16` local and `8` nonlocal). -/
theorem noSignalingSet_eq_convexHull_extr24 :
    NoSignalingSet Bool Bool Bool Bool = convexHull ℝ extr24Set := by
  apply Set.Subset.antisymm
  · intro P hP
    by_cases hall : ∀ μ ν σ : Bool, chshVariantWinProb μ ν σ P ≤ 3 / 4
    · have hloc : P ∈ LocalCorrelations Bool Bool Bool Bool :=
        mem_localCorrelations_iff_chshVariants.mpr ⟨hP, hall⟩
      rw [localCorrelations_eq_convexHull_extr16] at hloc
      exact convexHull_mono Set.subset_union_left hloc
    · push Not at hall
      rcases hall with ⟨μ, ν, σ, hgt⟩
      have hP' : relabelBox μ ν σ P ∈ NoSignalingSet Bool Bool Bool Bool :=
        relabelBox_mem_noSignalingSet μ ν σ hP
      have hgt' : 3 / 4 < chshWinProb (relabelBox μ ν σ P) := by
        rw [chshWinProb_relabelBox]; exact hgt
      have hmem' := mem_convexHull_extr24_of_three_fourths_lt hP' hgt'
      have hmem := relabelBox_mem_convexHull_extr24 μ ν σ hmem'
      rwa [relabelBox_involutive] at hmem
  · refine convexHull_min ?_ (convex_noSignalingSet Bool Bool Bool Bool)
    rintro Q (⟨μ, ν, σ, τ, rfl⟩ | ⟨μ, ν, σ, rfl⟩)
    · exact localExtremeBox_mem_noSignalingSet μ ν σ τ
    · exact nonlocalExtremeBox_mem_noSignalingSet μ ν σ

end NoSignalingVertices

section Dimensions

/-- The ambient space `BinaryBox` of two-input, two-output correlation tables has real dimension
$16$. -/
theorem finrank_binaryBox : Module.finrank ℝ BinaryBox = 16 := by
  change Module.finrank ℝ (Bool → Bool → Bool → Bool → ℝ) = 16
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, smul_eq_mul]

private def nsConstraintMap : BinaryBox →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun P i := match i with
    | 0 => ∑ a : Bool, ∑ b : Bool, P false false a b
    | 1 => ∑ a : Bool, ∑ b : Bool, P false true a b
    | 2 => ∑ a : Bool, ∑ b : Bool, P true false a b
    | 3 => ∑ a : Bool, ∑ b : Bool, P true true a b
    | 4 => (∑ b : Bool, P false false false b) - (∑ b : Bool, P false true false b)
    | 5 => (∑ b : Bool, P true false false b) - (∑ b : Bool, P true true false b)
    | 6 => (∑ a : Bool, P false false a false) - (∑ a : Bool, P true false a false)
    | 7 => (∑ a : Bool, P false true a false) - (∑ a : Bool, P true true a false)
  map_add' P Q := by
    ext i
    fin_cases i <;> simp [Finset.sum_add_distrib] <;> ring
  map_smul' c P := by
    ext i
    fin_cases i <;> simp [← Finset.mul_sum] <;> ring

private lemma nsConstraintMap_eq_const {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) :
    nsConstraintMap P = ![1, 1, 1, 1, 0, 0, 0, 0] := by
  ext i
  fin_cases i
  · exact ns_sum hP false false
  · exact ns_sum hP false true
  · exact ns_sum hP true false
  · exact ns_sum hP true true
  · exact sub_eq_zero.mpr (ns_left hP false false true false)
  · exact sub_eq_zero.mpr (ns_left hP true false true false)
  · exact sub_eq_zero.mpr (ns_right hP false true false false)
  · exact sub_eq_zero.mpr (ns_right hP false true true false)

private lemma nsConstraintMap_surjective : Function.Surjective nsConstraintMap := by
  intro v
  refine ⟨fun x y a b ↦ match x, y, a, b with
    | false, false, false, true => v 4
    | false, false, true, false => v 6
    | false, false, true, true => v 0 - v 4 - v 6
    | false, true, true, false => v 7
    | false, true, true, true => v 1 - v 7
    | true, false, false, true => v 5
    | true, false, true, true => v 2 - v 5
    | true, true, true, true => v 3
    | _, _, _, _ => 0, ?_⟩
  ext i
  fin_cases i <;>
    (dsimp only [nsConstraintMap, LinearMap.coe_mk, AddHom.coe_mk];
     simp_rw [Fintype.sum_bool];
     simp)

private def affineBasisBoxes : Fin 9 → BinaryBox
  | 0 => localExtremeBox false false false false
  | 1 => localExtremeBox false false false true
  | 2 => localExtremeBox false true false false
  | 3 => localExtremeBox false true false true
  | 4 => localExtremeBox true false false false
  | 5 => localExtremeBox true false false true
  | 6 => localExtremeBox false false true false
  | 7 => localExtremeBox false true true false
  | 8 => localExtremeBox true false true false

private lemma affineIndependent_affineBasisBoxes : AffineIndependent ℝ affineBasisBoxes := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ affineBasisBoxes 0,
    Fintype.linearIndependent_iff]
  intro g hg
  let heqv : Fin 8 ≃ {j : Fin 9 // j ≠ 0} :=
    { toFun := fun k ↦ ⟨k.succ, Fin.succ_ne_zero k⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun k ↦ Fin.pred_succ k
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  let c : Fin 8 → ℝ := fun k ↦ g (heqv k)
  have eval_at (x y a b : Bool) :
      (∑ k : Fin 8,
        c k * (affineBasisBoxes (heqv k).1 x y a b - affineBasisBoxes 0 x y a b)) = 0 := by
    have h := congr_fun (congr_fun (congr_fun (congr_fun hg x) y) a) b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub] at h
    rwa [← Equiv.sum_comp heqv] at h
  have h0011 := eval_at false false true true
  have h1011 := eval_at true false true true
  have h0001 := eval_at false false false true
  have h0101 := eval_at false true false true
  have h0111 := eval_at false true true true
  have h0010 := eval_at false false true false
  have h1111 := eval_at true true true true
  have h1010 := eval_at true false true false
  simp only [Fin.sum_univ_eight, heqv, Equiv.coe_fn_mk, affineBasisBoxes,
    localExtremeBox_apply] at h0011 h1011 h0001 h0101 h0111 h0010 h1111 h1010
  norm_num at h0011 h1011 h0001 h0101 h0111 h0010 h1111 h1010
  have hc (k : Fin 8) : c k = 0 := by
    fin_cases k
    · exact show c 0 = 0 by linarith
    · exact show c 1 = 0 by linarith
    · exact show c 2 = 0 by linarith
    · exact show c 3 = 0 by linarith
    · exact show c 4 = 0 by linarith
    · exact show c 5 = 0 by linarith
    · exact show c 6 = 0 by linarith
    · exact show c 7 = 0 by linarith
  intro i
  obtain ⟨k, rfl⟩ := heqv.surjective i
  exact hc k

private lemma finrank_vectorSpan_noSignaling_le :
    Module.finrank ℝ (vectorSpan ℝ (NoSignalingSet Bool Bool Bool Bool)) ≤ 8 := by
  have hle :
      vectorSpan ℝ (NoSignalingSet Bool Bool Bool Bool) ≤ LinearMap.ker nsConstraintMap := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨P, hP, Q, hQ, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub,
      nsConstraintMap_eq_const hP, nsConstraintMap_eq_const hQ, sub_self]
  have hker : Module.finrank ℝ (LinearMap.ker nsConstraintMap) = 8 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker nsConstraintMap
    have hrange : LinearMap.range nsConstraintMap = ⊤ :=
      LinearMap.range_eq_top.mpr nsConstraintMap_surjective
    have hfr : Module.finrank ℝ (LinearMap.range nsConstraintMap) = 8 := by
      rw [hrange, finrank_top]
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hfr, finrank_binaryBox] at hrank
    omega
  exact (Submodule.finrank_mono hle).trans hker.le

private lemma finrank_vectorSpan_local_ge :
    8 ≤ Module.finrank ℝ (vectorSpan ℝ (LocalCorrelations Bool Bool Bool Bool)) := by
  have hrange : Set.range affineBasisBoxes ⊆ LocalCorrelations Bool Bool Bool Bool := by
    rintro P ⟨i, rfl⟩
    fin_cases i <;> exact localExtremeBox_mem_localCorrelations _ _ _ _
  have hind : Module.finrank ℝ (vectorSpan ℝ (Set.range affineBasisBoxes)) = 8 :=
    affineIndependent_affineBasisBoxes.finrank_vectorSpan (Fintype.card_fin 9)
  rw [← hind]
  exact Submodule.finrank_mono (vectorSpan_mono ℝ hrange)

/-- The no-signaling polytope $\mathcal{NS}$ in `BinaryBox` has affine dimension $8$. -/
theorem finrank_vectorSpan_noSignalingSet :
    Module.finrank ℝ (vectorSpan ℝ (NoSignalingSet Bool Bool Bool Bool)) = 8 := by
  have hmono : Module.finrank ℝ (vectorSpan ℝ (LocalCorrelations Bool Bool Bool Bool)) ≤
      Module.finrank ℝ (vectorSpan ℝ (NoSignalingSet Bool Bool Bool Bool)) :=
    Submodule.finrank_mono (vectorSpan_mono ℝ (localCorrelations_subset_noSignalingSet _ _ _ _))
  exact le_antisymm finrank_vectorSpan_noSignaling_le (finrank_vectorSpan_local_ge.trans hmono)

/-- The local correlation polytope $\mathcal{L}$ in `BinaryBox` has affine dimension $8$. -/
theorem finrank_vectorSpan_localCorrelations :
    Module.finrank ℝ (vectorSpan ℝ (LocalCorrelations Bool Bool Bool Bool)) = 8 := by
  have hmono : Module.finrank ℝ (vectorSpan ℝ (LocalCorrelations Bool Bool Bool Bool)) ≤
      Module.finrank ℝ (vectorSpan ℝ (NoSignalingSet Bool Bool Bool Bool)) :=
    Submodule.finrank_mono (vectorSpan_mono ℝ (localCorrelations_subset_noSignalingSet _ _ _ _))
  rw [finrank_vectorSpan_noSignalingSet] at hmono
  exact le_antisymm hmono finrank_vectorSpan_local_ge

end Dimensions

end PaperLib.CommunicationComplexity

end
