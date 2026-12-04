/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.InvertibleMap.AffineCoupling
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split Affine Coupling Generation of Orientation-Preserving Linear Automorphisms

Develops block-split affine coupling layers on `Fin (d₁ + d₂) → ℝ` (`1 ≤ d₁`, `1 ≤ d₂`) built from
`PaperLib.Analysis.affineCouplingHomeomorph` and coordinate block-swap permutations, and proves
that the generated group contains all translations, positive diagonal scalings, elementary
transvections, and every orientation-preserving linear automorphism (`0 < det A`):

1. **Block-swap & suffix affine coupling layers** (`PaperLib.Analysis.blockSwapEquiv`,
   `PaperLib.Analysis.blockSwapHomeomorph`, `PaperLib.Analysis.suffixAffineCouplingHomeomorph`):
   conjugating `affineCouplingHomeomorph d₂` by the block swap `Fin (d₁ + d₂) ≃ Fin (d₂ + d₁)`
   fixes the trailing `d₂` coordinates and applies a continuous affine coupling transformation to
   the leading `d₁` coordinates.
2. **Generated group closure** (`PaperLib.Analysis.SplitAffineCouplingGen`): closure under
   `Homeomorph.refl` and `Homeomorph.trans` of prefix-fixing (`affineCouplingHomeomorph d₁`) and
   suffix-fixing (`suffixAffineCouplingHomeomorph d₁ d₂`) affine coupling layers, proved closed
   under inversion (`PaperLib.Analysis.SplitAffineCouplingGen.symm`).
3. **Linear and affine generation** (`PaperLib.Analysis.splitAffineCouplingGen_translation`,
   `PaperLib.Analysis.splitAffineCouplingGen_posDiagonal`,
   `PaperLib.Analysis.splitAffineCouplingGen_transvection`,
   `PaperLib.Analysis.splitAffineCouplingGen_of_det_pos`,
   `PaperLib.Analysis.splitAffineCouplingGen_linearEquiv`):
   explicit realization of translations, positive diagonal maps, every elementary transvection
   (directly across blocks, or via a 4-layer commutator using a pivot in the opposite block),
   pairwise sign flips (6 transvections), and arbitrary orientation-preserving linear automorphisms
   via `Matrix.diagonal_transvection_induction`.

## Main declarations

* `PaperLib.Analysis.blockSwapEquiv`, `PaperLib.Analysis.blockSwapHomeomorph`
* `PaperLib.Analysis.suffixAffineCouplingHomeomorph`
* `PaperLib.Analysis.SplitAffineCouplingGen`, `PaperLib.Analysis.SplitAffineCouplingGen.symm`
* `PaperLib.Analysis.splitAffineCouplingGen_translation`,
  `PaperLib.Analysis.splitAffineCouplingGen_posDiagonal`,
  `PaperLib.Analysis.splitAffineCouplingGen_transvection`,
  `PaperLib.Analysis.splitAffineCouplingGen_of_det_pos`,
  `PaperLib.Analysis.splitAffineCouplingGen_linearEquiv`
-/

public section

open Set
open scoped BigOperators Matrix

namespace PaperLib.Analysis

/-! ### 1. Block-Swap Equivalences and Suffix Affine Coupling Layers -/

/-- Index equivalence swapping the leading `d₁` block and trailing `d₂` block of `Fin (d₁ + d₂)`.
Maps `Fin.castAdd d₂ i ↦ Fin.natAdd d₂ i` and `Fin.natAdd d₁ j ↦ Fin.castAdd d₁ j`. -/
def blockSwapEquiv (d₁ d₂ : ℕ) : Fin (d₁ + d₂) ≃ Fin (d₂ + d₁) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin d₁) (Fin d₂)).trans finSumFinEquiv)

@[simp]
theorem blockSwapEquiv_castAdd (d₁ d₂ : ℕ) (i : Fin d₁) :
    blockSwapEquiv d₁ d₂ (Fin.castAdd d₂ i) = Fin.natAdd d₂ i := by
  simp [blockSwapEquiv]

@[simp]
theorem blockSwapEquiv_natAdd (d₁ d₂ : ℕ) (j : Fin d₂) :
    blockSwapEquiv d₁ d₂ (Fin.natAdd d₁ j) = Fin.castAdd d₁ j := by
  simp [blockSwapEquiv]

@[simp]
theorem blockSwapEquiv_symm_castAdd (d₁ d₂ : ℕ) (j : Fin d₂) :
    (blockSwapEquiv d₁ d₂).symm (Fin.castAdd d₁ j) = Fin.natAdd d₁ j := by
  simp [blockSwapEquiv]

@[simp]
theorem blockSwapEquiv_symm_natAdd (d₁ d₂ : ℕ) (i : Fin d₁) :
    (blockSwapEquiv d₁ d₂).symm (Fin.natAdd d₂ i) = Fin.castAdd d₂ i := by
  simp [blockSwapEquiv]

/-- Coordinate block-swap homeomorphism `(Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₂ + d₁) → ℝ)` pulling back
along `(blockSwapEquiv d₁ d₂).symm`, so leading `d₁` coordinates move to trailing indices and
trailing `d₂` coordinates move to leading indices. -/
def blockSwapHomeomorph (d₁ d₂ : ℕ) :
    (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₂ + d₁) → ℝ) where
  toFun x j := x ((blockSwapEquiv d₁ d₂).symm j)
  invFun y i := y (blockSwapEquiv d₁ d₂ i)
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun j ↦ by simp
  continuous_toFun := continuous_pi fun j ↦ continuous_apply _
  continuous_invFun := continuous_pi fun i ↦ continuous_apply _

@[simp]
theorem blockSwapHomeomorph_apply (d₁ d₂ : ℕ) (x : Fin (d₁ + d₂) → ℝ) (j : Fin (d₂ + d₁)) :
    blockSwapHomeomorph d₁ d₂ x j = x ((blockSwapEquiv d₁ d₂).symm j) := by
  rfl

@[simp]
theorem blockSwapHomeomorph_symm_apply (d₁ d₂ : ℕ) (y : Fin (d₂ + d₁) → ℝ)
    (i : Fin (d₁ + d₂)) :
    (blockSwapHomeomorph d₁ d₂).symm y i = y (blockSwapEquiv d₁ d₂ i) := by
  rfl

/-- Suffix-fixing affine coupling layer on `Fin (d₁ + d₂) → ℝ`, holding the trailing `d₂`
coordinates fixed and applying an affine coupling transformation to the leading `d₁` coordinates
by conjugating `affineCouplingHomeomorph d₂` with `blockSwapHomeomorph d₁ d₂`. -/
noncomputable def suffixAffineCouplingHomeomorph (d₁ d₂ : ℕ)
    (s t : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ)
    (hs : DependsOnlyOnPrefix d₂ s) (ht : DependsOnlyOnPrefix d₂ t)
    (hcs : Continuous s) (hct : Continuous t) :
    (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ) :=
  (blockSwapHomeomorph d₁ d₂).trans
    ((affineCouplingHomeomorph d₂ s t hs ht hcs hct).trans (blockSwapHomeomorph d₁ d₂).symm)

theorem suffixAffineCouplingHomeomorph_apply_castAdd (d₁ d₂ : ℕ)
    (s t : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ)
    (hs : DependsOnlyOnPrefix d₂ s) (ht : DependsOnlyOnPrefix d₂ t)
    (hcs : Continuous s) (hct : Continuous t) (x : Fin (d₁ + d₂) → ℝ) (i : Fin d₁) :
    suffixAffineCouplingHomeomorph d₁ d₂ s t hs ht hcs hct x (Fin.castAdd d₂ i) =
      x (Fin.castAdd d₂ i) * Real.exp (s (blockSwapHomeomorph d₁ d₂ x) (Fin.natAdd d₂ i)) +
        t (blockSwapHomeomorph d₁ d₂ x) (Fin.natAdd d₂ i) := by
  simp only [suffixAffineCouplingHomeomorph, Homeomorph.trans_apply, blockSwapHomeomorph_symm_apply,
    blockSwapEquiv_castAdd, affineCouplingHomeomorph_apply]
  rw [affineCouplingForward_of_le (by simp : d₂ ≤ (Fin.natAdd d₂ i).val)]
  simp

theorem suffixAffineCouplingHomeomorph_apply_natAdd (d₁ d₂ : ℕ)
    (s t : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ)
    (hs : DependsOnlyOnPrefix d₂ s) (ht : DependsOnlyOnPrefix d₂ t)
    (hcs : Continuous s) (hct : Continuous t) (x : Fin (d₁ + d₂) → ℝ) (j : Fin d₂) :
    suffixAffineCouplingHomeomorph d₁ d₂ s t hs ht hcs hct x (Fin.natAdd d₁ j) =
      x (Fin.natAdd d₁ j) := by
  simp only [suffixAffineCouplingHomeomorph, Homeomorph.trans_apply, blockSwapHomeomorph_symm_apply,
    blockSwapEquiv_natAdd, affineCouplingHomeomorph_apply]
  rw [affineCouplingForward_of_lt (by simp : (Fin.castAdd d₁ j).val < d₂)]
  simp

/-! ### 2. Split Affine Coupling Group Generation -/

/-- Homeomorphisms on `Fin (d₁ + d₂) → ℝ` generated under composition by prefix-fixing affine
coupling layers (`affineCouplingHomeomorph d₁`) and suffix-fixing affine coupling layers
(`suffixAffineCouplingHomeomorph d₁ d₂`). -/
inductive SplitAffineCouplingGen (d₁ d₂ : ℕ) :
    ((Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ)) → Prop where
  | refl : SplitAffineCouplingGen d₁ d₂ (Homeomorph.refl (Fin (d₁ + d₂) → ℝ))
  | left (s t : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ)
      (hs : DependsOnlyOnPrefix d₁ s) (ht : DependsOnlyOnPrefix d₁ t)
      (hcs : Continuous s) (hct : Continuous t) :
      SplitAffineCouplingGen d₁ d₂ (affineCouplingHomeomorph d₁ s t hs ht hcs hct)
  | right (s t : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ)
      (hs : DependsOnlyOnPrefix d₂ s) (ht : DependsOnlyOnPrefix d₂ t)
      (hcs : Continuous s) (hct : Continuous t) :
      SplitAffineCouplingGen d₁ d₂ (suffixAffineCouplingHomeomorph d₁ d₂ s t hs ht hcs hct)
  | trans {H₁ H₂ : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ)} :
      SplitAffineCouplingGen d₁ d₂ H₁ → SplitAffineCouplingGen d₁ d₂ H₂ →
      SplitAffineCouplingGen d₁ d₂ (H₁.trans H₂)

private lemma symm_affineCouplingHomeomorph_eq {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hcs : Continuous s) (hct : Continuous t) :
    let s' : (Fin n → ℝ) → Fin n → ℝ := fun y i ↦ -s y i
    let t' : (Fin n → ℝ) → Fin n → ℝ := fun y i ↦ -(Real.exp (-(s y i)) * t y i)
    ∃ (hs' : DependsOnlyOnPrefix d s') (ht' : DependsOnlyOnPrefix d t')
      (hcs' : Continuous s') (hct' : Continuous t'),
      (affineCouplingHomeomorph d s t hs ht hcs hct).symm =
        affineCouplingHomeomorph d s' t' hs' ht' hcs' hct' := by
  intro s' t'
  have hs' : DependsOnlyOnPrefix d s' := fun x y hxy ↦ funext fun i ↦ by
    simp only [s', congrFun (hs x y hxy) i]
  have ht' : DependsOnlyOnPrefix d t' := fun x y hxy ↦ funext fun i ↦ by
    simp only [t', congrFun (hs x y hxy) i, congrFun (ht x y hxy) i]
  have hcs' : Continuous s' := continuous_pi fun i ↦ ((continuous_apply i).comp hcs).neg
  have hct' : Continuous t' := continuous_pi fun i ↦
    ((Real.continuous_exp.comp ((continuous_apply i).comp hcs).neg).mul
      ((continuous_apply i).comp hct)).neg
  refine ⟨hs', ht', hcs', hct', ?_⟩
  ext y i
  simp only [affineCouplingHomeomorph_symm_apply, affineCouplingHomeomorph_apply]
  by_cases hi : i.val < d
  · rw [affineCouplingInverse_of_lt hi, affineCouplingForward_of_lt hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    rw [affineCouplingInverse_of_le hle, affineCouplingForward_of_le hle]
    simp only [s', t']
    ring

/-- The family `SplitAffineCouplingGen d₁ d₂` is closed under taking inverses. -/
theorem SplitAffineCouplingGen.symm {d₁ d₂ : ℕ}
    {H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ)}
    (hH : SplitAffineCouplingGen d₁ d₂ H) :
    SplitAffineCouplingGen d₁ d₂ H.symm := by
  induction hH with
  | refl =>
    simpa using SplitAffineCouplingGen.refl
  | left s t hs ht hcs hct =>
    obtain ⟨hs', ht', hcs', hct', heq⟩ := symm_affineCouplingHomeomorph_eq d₁ s t hs ht hcs hct
    rw [heq]
    exact SplitAffineCouplingGen.left _ _ hs' ht' hcs' hct'
  | right s t hs ht hcs hct =>
    obtain ⟨hs', ht', hcs', hct', heq⟩ := symm_affineCouplingHomeomorph_eq d₂ s t hs ht hcs hct
    have hsymm : (suffixAffineCouplingHomeomorph d₁ d₂ s t hs ht hcs hct).symm =
        suffixAffineCouplingHomeomorph d₁ d₂ _ _ hs' ht' hcs' hct' := by
      ext y i
      simp only [suffixAffineCouplingHomeomorph, Homeomorph.symm_trans_apply,
        Homeomorph.symm_symm, Homeomorph.trans_apply, ← heq]
    rw [hsymm]
    exact SplitAffineCouplingGen.right _ _ hs' ht' hcs' hct'
  | trans _ _ ih₁ ih₂ =>
    have hsymm : ∀ (A B : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ)),
        (A.trans B).symm = B.symm.trans A.symm := fun A B ↦ rfl
    rw [hsymm]
    exact SplitAffineCouplingGen.trans ih₂ ih₁

/-- Helper lemma replacing a homeomorphism up to extensional equality preserves
`SplitAffineCouplingGen`. -/
theorem SplitAffineCouplingGen.congr {d₁ d₂ : ℕ}
    {H₁ H₂ : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ)}
    (hH₁ : SplitAffineCouplingGen d₁ d₂ H₁) (h : ∀ x, H₁ x = H₂ x) :
    SplitAffineCouplingGen d₁ d₂ H₂ := by
  have heq : H₁ = H₂ := Homeomorph.ext h
  rwa [← heq]

/-! ### 3. Translations, Positive Diagonal Maps, Transvections, and `GL⁺` -/

private lemma dependsOnlyOnPrefix_of_const {n : ℕ} {α β : Type*} (d : ℕ) (b : β) :
    DependsOnlyOnPrefix d (fun _ : Fin n → α ↦ b) :=
  dependsOnlyOnPrefix_const d b

/-- Every translation `x ↦ x + b` on `Fin (d₁ + d₂) → ℝ` lies in `SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_translation (d₁ d₂ : ℕ) (b : Fin (d₁ + d₂) → ℝ) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = x + b := by
  let sL : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ := 0
  let tL : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ := fun _ ↦ b
  let HL := affineCouplingHomeomorph d₁ sL tL
    (dependsOnlyOnPrefix_const d₁ 0) (dependsOnlyOnPrefix_const d₁ b)
    continuous_const continuous_const
  let bSwap : Fin (d₂ + d₁) → ℝ := fun j ↦ b ((blockSwapEquiv d₁ d₂).symm j)
  let sR : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ := 0
  let tR : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ := fun _ ↦ bSwap
  let HR := suffixAffineCouplingHomeomorph d₁ d₂ sR tR
    (dependsOnlyOnPrefix_const d₂ 0) (dependsOnlyOnPrefix_const d₂ bSwap)
    continuous_const continuous_const
  refine ⟨HL.trans HR, SplitAffineCouplingGen.trans
    (SplitAffineCouplingGen.left _ _ _ _ _ _) (SplitAffineCouplingGen.right _ _ _ _ _ _),
    fun x ↦ funext fun i ↦ ?_⟩
  rcases finSumFinEquiv.surjective i with ⟨i₁ | j₂, rfl⟩
  · have hi₁ : finSumFinEquiv (Sum.inl i₁) = Fin.castAdd d₂ i₁ := rfl
    rw [hi₁, Homeomorph.trans_apply, suffixAffineCouplingHomeomorph_apply_castAdd]
    simp only [HL, affineCouplingHomeomorph_apply, sL, tL, sR, tR, Pi.zero_apply, Real.exp_zero,
      mul_one, bSwap]
    rw [affineCouplingForward_of_lt (by simp : (Fin.castAdd d₂ i₁).val < d₁)]
    simp only [Pi.add_apply, blockSwapEquiv_symm_natAdd]
  · have hj₂ : finSumFinEquiv (Sum.inr j₂) = Fin.natAdd d₁ j₂ := rfl
    rw [hj₂, Homeomorph.trans_apply, suffixAffineCouplingHomeomorph_apply_natAdd]
    simp only [HL, affineCouplingHomeomorph_apply, sL, tL]
    rw [affineCouplingForward_of_le (by simp : d₁ ≤ (Fin.natAdd d₁ j₂).val)]
    simp

/-- Every positive diagonal scaling `x i ↦ d i * x i` (`∀ i, 0 < d i`) lies in
`SplitAffineCouplingGen d₁ d₂`. -/
theorem splitAffineCouplingGen_posDiagonal (d₁ d₂ : ℕ) {d : Fin (d₁ + d₂) → ℝ}
    (hd : ∀ i, 0 < d i) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x i, H x i = d i * x i := by
  let sL : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ := fun _ i ↦ Real.log (d i)
  let tL : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ := 0
  let HL := affineCouplingHomeomorph d₁ sL tL
    (dependsOnlyOnPrefix_const d₁ _) (dependsOnlyOnPrefix_const d₁ 0)
    continuous_const continuous_const
  let sR : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ :=
    fun _ j ↦ Real.log (d ((blockSwapEquiv d₁ d₂).symm j))
  let tR : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ := 0
  let HR := suffixAffineCouplingHomeomorph d₁ d₂ sR tR
    (dependsOnlyOnPrefix_const d₂ _) (dependsOnlyOnPrefix_const d₂ 0)
    continuous_const continuous_const
  refine ⟨HL.trans HR, SplitAffineCouplingGen.trans
    (SplitAffineCouplingGen.left _ _ _ _ _ _) (SplitAffineCouplingGen.right _ _ _ _ _ _),
    fun x i ↦ ?_⟩
  rcases finSumFinEquiv.surjective i with ⟨i₁ | j₂, rfl⟩
  · have hi₁ : finSumFinEquiv (Sum.inl i₁) = Fin.castAdd d₂ i₁ := rfl
    rw [hi₁, Homeomorph.trans_apply, suffixAffineCouplingHomeomorph_apply_castAdd]
    simp only [HL, affineCouplingHomeomorph_apply, sL, tL, sR, tR, Pi.zero_apply, add_zero]
    rw [affineCouplingForward_of_lt (by simp : (Fin.castAdd d₂ i₁).val < d₁),
      blockSwapEquiv_symm_natAdd, Real.exp_log (hd _), mul_comm]
  · have hj₂ : finSumFinEquiv (Sum.inr j₂) = Fin.natAdd d₁ j₂ := rfl
    rw [hj₂, Homeomorph.trans_apply, suffixAffineCouplingHomeomorph_apply_natAdd]
    simp only [HL, affineCouplingHomeomorph_apply, sL, tL]
    rw [affineCouplingForward_of_le (by simp : d₁ ≤ (Fin.natAdd d₁ j₂).val), Real.exp_log (hd _)]
    simp only [Pi.zero_apply, add_zero, mul_comm]

private lemma transvection_mulVec_apply {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n) (r : ℝ) (v : n → ℝ) (k : n) :
    (Matrix.transvection a b r *ᵥ v) k = v k + if k = a then r * v b else 0 := by
  simp only [Matrix.transvection, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply, dotProduct]
  have hsum :
      (∑ i, ((if k = i then (1 : ℝ) else 0) + if a = k ∧ b = i then r else 0) * v i) =
        (∑ i, if k = i then v i else 0) + ∑ i, if a = k ∧ b = i then r * v i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  have h1 : (∑ i, if k = i then v i else 0) = v k := by
    simp [Finset.mem_univ]
  rw [h1]
  congr 1
  by_cases hka : k = a
  · subst hka
    simp [Finset.mem_univ]
  · have hne : ∀ i, ¬(a = k ∧ b = i) := fun i h ↦ hka h.1.symm
    simp [hne, hka]

private lemma transvection_left_block {d₁ d₂ : ℕ} {i j : Fin (d₁ + d₂)}
    (hi : d₁ ≤ i.val) (hj : j.val < d₁) (c : ℝ) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        ∀ x, H x = Matrix.transvection i j c *ᵥ x := by
  let s : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ := 0
  let t : (Fin (d₁ + d₂) → ℝ) → Fin (d₁ + d₂) → ℝ := fun x k ↦ if k = i then c * x j else 0
  have ht : DependsOnlyOnPrefix d₁ t := fun x y hxy ↦ funext fun k ↦ by
    simp only [t, hxy j hj]
  have hct : Continuous t := continuous_pi fun k ↦ by
    by_cases hk : k = i
    · rw [show (fun x ↦ t x k) = fun x ↦ c * x j from funext fun x ↦ by simp [t, hk]]
      exact continuous_const.mul (continuous_apply j)
    · rw [show (fun x ↦ t x k) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by simp [t, hk]]
      exact continuous_const
  refine ⟨affineCouplingHomeomorph d₁ s t (dependsOnlyOnPrefix_const d₁ 0) ht
    continuous_const hct, SplitAffineCouplingGen.left _ _ _ _ _ _, fun x ↦ funext fun k ↦ ?_⟩
  rw [affineCouplingHomeomorph_apply, transvection_mulVec_apply]
  by_cases hk : k.val < d₁
  · have hki : k ≠ i := by
      intro h
      subst h
      omega
    rw [affineCouplingForward_of_lt hk]
    simp [hki]
  · rw [affineCouplingForward_of_le (Nat.le_of_not_lt hk)]
    simp [s, t]

private lemma transvection_right_block {d₁ d₂ : ℕ} {i j : Fin (d₁ + d₂)}
    (hi : i.val < d₁) (hj : d₁ ≤ j.val) (c : ℝ) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        ∀ x, H x = Matrix.transvection i j c *ᵥ x := by
  let i₁ : Fin d₁ := ⟨i.val, hi⟩
  let jSwap : Fin (d₂ + d₁) := blockSwapEquiv d₁ d₂ j
  have hjSwap : jSwap.val < d₂ := by
    have hj' : j = Fin.natAdd d₁ ⟨j.val - d₁, by omega⟩ := by
      ext
      simp [hj]
    dsimp only [jSwap]
    rw [hj', blockSwapEquiv_natAdd]
    simp
    omega
  let s : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ := 0
  let t : (Fin (d₂ + d₁) → ℝ) → Fin (d₂ + d₁) → ℝ :=
    fun y r ↦ if r = Fin.natAdd d₂ i₁ then c * y jSwap else 0
  have ht : DependsOnlyOnPrefix d₂ t := fun y₁ y₂ hy ↦ funext fun r ↦ by
    simp only [t, hy jSwap hjSwap]
  have hct : Continuous t := continuous_pi fun r ↦ by
    by_cases hr : r = Fin.natAdd d₂ i₁
    · rw [show (fun y ↦ t y r) = fun y ↦ c * y jSwap from funext fun y ↦ by simp [t, hr]]
      exact continuous_const.mul (continuous_apply jSwap)
    · rw [show (fun y ↦ t y r) = fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp [t, hr]]
      exact continuous_const
  refine ⟨suffixAffineCouplingHomeomorph d₁ d₂ s t (dependsOnlyOnPrefix_const d₂ 0) ht
    continuous_const hct, SplitAffineCouplingGen.right _ _ _ _ _ _, fun x ↦ funext fun k ↦ ?_⟩
  rw [transvection_mulVec_apply]
  by_cases hk : k.val < d₁
  · let k₁ : Fin d₁ := ⟨k.val, hk⟩
    have hk_eq : k = Fin.castAdd d₂ k₁ := by ext; rfl
    rw [hk_eq, suffixAffineCouplingHomeomorph_apply_castAdd]
    simp only [s, t, Pi.zero_apply, Real.exp_zero, mul_one, blockSwapHomeomorph_apply, jSwap]
    simp only [Equiv.symm_apply_apply]
    have h1 : (Fin.natAdd d₂ k₁ = Fin.natAdd d₂ i₁) ↔ k.val = i.val := by
      simp [Fin.ext_iff, k₁, i₁]
    have h2 : (Fin.castAdd d₂ k₁ = i) ↔ k.val = i.val := by
      simp [Fin.ext_iff, k₁]
    by_cases hki : k.val = i.val <;> simp [h1, h2, hki]
  · let k₂ : Fin d₂ := ⟨k.val - d₁, by omega⟩
    have hk_eq : k = Fin.natAdd d₁ k₂ := by
      ext
      simp [k₂]
      omega
    have hki : k ≠ i := by
      intro h
      subst h
      omega
    rw [hk_eq, suffixAffineCouplingHomeomorph_apply_natAdd, ← hk_eq]
    simp [hki]

private lemma transvection_commutator_eq {n : Type*} [Fintype n] [DecidableEq n]
    {i j p : n} (hij : i ≠ j) (hip : i ≠ p) (hpj : p ≠ j) (c : ℝ) (x : n → ℝ) :
    Matrix.transvection i p c *ᵥ
      (Matrix.transvection p j 1 *ᵥ
        (Matrix.transvection i p (-c) *ᵥ
          (Matrix.transvection p j (-1) *ᵥ x))) =
      Matrix.transvection i j c *ᵥ x := by
  funext k
  simp only [transvection_mulVec_apply]
  by_cases hki : k = i
  · subst hki
    simp [hip, hip.symm, hij.symm, hpj.symm]
    ring
  · by_cases hkp : k = p
    · subst hkp
      simp [hip.symm, hij.symm, hpj.symm]
    · simp [hki, hkp]

/-- Every elementary transvection `x ↦ t.toMatrix *ᵥ x` on `Fin (d₁ + d₂) → ℝ` lies in
`SplitAffineCouplingGen d₁ d₂` whenever `1 ≤ d₁` and `1 ≤ d₂`. -/
theorem splitAffineCouplingGen_transvection {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (t : Matrix.TransvectionStruct (Fin (d₁ + d₂)) ℝ) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = t.toMatrix *ᵥ x := by
  have hto : t.toMatrix = Matrix.transvection t.i t.j t.c :=
    Matrix.TransvectionStruct.toMatrix_mk t.i t.j t.hij t.c
  rw [hto]
  by_cases hi : t.i.val < d₁ <;> by_cases hj : t.j.val < d₁
  · let p : Fin (d₁ + d₂) := Fin.natAdd d₁ ⟨0, by omega⟩
    have hp : d₁ ≤ p.val := by simp [p]
    have hip : t.i ≠ p := fun h ↦ by omega
    have hpj : p ≠ t.j := fun h ↦ by omega
    obtain ⟨H₁, hH₁, heq₁⟩ := transvection_left_block hp hj (-1)
    obtain ⟨H₂, hH₂, heq₂⟩ := transvection_right_block hi hp (-t.c)
    obtain ⟨H₃, hH₃, heq₃⟩ := transvection_left_block hp hj 1
    obtain ⟨H₄, hH₄, heq₄⟩ := transvection_right_block hi hp t.c
    refine ⟨H₁.trans (H₂.trans (H₃.trans H₄)),
      SplitAffineCouplingGen.trans hH₁
        (SplitAffineCouplingGen.trans hH₂ (SplitAffineCouplingGen.trans hH₃ hH₄)), fun x ↦ ?_⟩
    simp only [Homeomorph.trans_apply, heq₁, heq₂, heq₃, heq₄]
    exact transvection_commutator_eq t.hij hip hpj t.c x
  · exact transvection_right_block hi (Nat.le_of_not_lt hj) t.c
  · exact transvection_left_block (Nat.le_of_not_lt hi) hj t.c
  · let p : Fin (d₁ + d₂) := Fin.castAdd d₂ ⟨0, by omega⟩
    have hp : p.val < d₁ := by simp [p]; omega
    have hip : t.i ≠ p := fun h ↦ by omega
    have hpj : p ≠ t.j := fun h ↦ by omega
    obtain ⟨H₁, hH₁, heq₁⟩ := transvection_right_block hp (Nat.le_of_not_lt hj) (-1)
    obtain ⟨H₂, hH₂, heq₂⟩ := transvection_left_block (Nat.le_of_not_lt hi) hp (-t.c)
    obtain ⟨H₃, hH₃, heq₃⟩ := transvection_right_block hp (Nat.le_of_not_lt hj) 1
    obtain ⟨H₄, hH₄, heq₄⟩ := transvection_left_block (Nat.le_of_not_lt hi) hp t.c
    refine ⟨H₁.trans (H₂.trans (H₃.trans H₄)),
      SplitAffineCouplingGen.trans hH₁
        (SplitAffineCouplingGen.trans hH₂ (SplitAffineCouplingGen.trans hH₃ hH₄)), fun x ↦ ?_⟩
    simp only [Homeomorph.trans_apply, heq₁, heq₂, heq₃, heq₄]
    exact transvection_commutator_eq t.hij hip hpj t.c x

private lemma flipPair_in_gen {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {a b : Fin (d₁ + d₂)} (hab : a ≠ b) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧
        ∀ x, H x = Matrix.diagonal (fun k ↦ if k = a ∨ k = b then (-1 : ℝ) else 1) *ᵥ x := by
  obtain ⟨H₁, hH₁, heq₁⟩ := splitAffineCouplingGen_transvection hd₁ hd₂ ⟨a, b, hab, -1⟩
  obtain ⟨H₂, hH₂, heq₂⟩ := splitAffineCouplingGen_transvection hd₁ hd₂ ⟨b, a, hab.symm, 1⟩
  obtain ⟨H₃, hH₃, heq₃⟩ := splitAffineCouplingGen_transvection hd₁ hd₂ ⟨a, b, hab, -1⟩
  let S := H₁.trans (H₂.trans H₃)
  have hS : SplitAffineCouplingGen d₁ d₂ S :=
    SplitAffineCouplingGen.trans hH₁ (SplitAffineCouplingGen.trans hH₂ hH₃)
  have hS_apply : ∀ x k, S x k =
      if k = a then -x b else if k = b then x a else x k := by
    intro x k
    simp only [S, Homeomorph.trans_apply, heq₁, heq₂, heq₃,
      Matrix.TransvectionStruct.toMatrix_mk, transvection_mulVec_apply]
    by_cases hka : k = a
    · subst hka
      simp [hab, hab.symm]
    · by_cases hkb : k = b
      · subst hkb
        simp [hab.symm]
      · simp [hka, hkb]
  refine ⟨S.trans S, SplitAffineCouplingGen.trans hS hS, fun x ↦ funext fun k ↦ ?_⟩
  rw [Homeomorph.trans_apply, hS_apply, Matrix.mulVec_diagonal]
  by_cases hka : k = a
  · subst hka
    simp [hS_apply, hab.symm]
  · by_cases hkb : k = b
    · subst hkb
      simp [hS_apply, hka]
    · simp [hka, hkb, hS_apply]

private lemma splitAffineCouplingGen_diagonal_of_det_pos {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (D : Fin (d₁ + d₂) → ℝ)
    (hdet : 0 < Matrix.det (Matrix.diagonal D)) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = Matrix.diagonal D *ᵥ x := by
  rw [Matrix.det_diagonal] at hdet
  have hD_ne : ∀ i, D i ≠ 0 := by
    intro i hi
    have h0 : ∏ j, D j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    linarith
  have hneg_prod : ∀ (S : Finset (Fin (d₁ + d₂))) (f : Fin (d₁ + d₂) → ℝ),
      (∀ i, f i = 1 ∨ f i = -1) → 0 < ∏ i, f i →
      S = Finset.univ.filter (fun i ↦ f i = -1) →
      Even S.card →
      ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
        SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = Matrix.diagonal f *ᵥ x := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind m ih =>
      intro f hf _ hS hEven
      by_cases hm : m = 0
      · subst hm
        have hS_empty : S = ∅ := Finset.card_eq_zero.mp hcard
        have hf1 : ∀ i, f i = 1 := by
          intro i
          rcases hf i with hi | hi
          · exact hi
          · exfalso
            have hiS : i ∈ S := by rw [hS]; simp [hi]
            rw [hS_empty] at hiS
            exact Finset.notMem_empty i hiS
        refine ⟨Homeomorph.refl _, SplitAffineCouplingGen.refl, fun x ↦ funext fun i ↦ ?_⟩
        simp [Matrix.mulVec_diagonal, hf1 i]
      · have hpos : 0 < m := Nat.pos_of_ne_zero hm
        have h2 : 2 ≤ m := by
          rcases hEven with ⟨r, hr⟩
          omega
        have hS2 : 1 < S.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS2
        let f' : Fin (d₁ + d₂) → ℝ := fun k ↦ if k = a ∨ k = b then 1 else f k
        have hf' : ∀ i, f' i = 1 ∨ f' i = -1 := by
          intro i
          dsimp only [f']
          split_ifs
          · exact Or.inl rfl
          · exact hf i
        let S' := Finset.univ.filter (fun i ↦ f' i = -1)
        have hS'_eq : S' = (S.erase a).erase b := by
          ext i
          simp only [S', f', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, hS]
          split_ifs with h
          · norm_num
            rcases h with rfl | rfl <;> simp
          · push Not at h
            tauto
        have hcard' : S'.card = m - 2 := by
          rw [hS'_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
            Finset.card_erase_of_mem ha, hcard]
          omega
        have hEven' : Even S'.card := by
          rw [hcard']
          rcases hEven with ⟨r, hr⟩
          refine ⟨r - 1, ?_⟩
          omega
        have hprod' : 0 < ∏ i, f' i := by
          have hneg : ∏ i, f' i = (-1) ^ S'.card := by
            have hpart := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ f' i = -1) f'
            have h1 : ∏ i ∈ Finset.univ with f' i = -1, f' i = (-1) ^ S'.card := by
              rw [← Finset.prod_const (-1)]
              exact Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
            have h2' : ∏ i ∈ Finset.univ with ¬f' i = -1, f' i = 1 := by
              refine Finset.prod_eq_one fun i hi ↦ ?_
              have hne := (Finset.mem_filter.mp hi).2
              rcases hf' i with h1' | h1'
              · exact h1'
              · exact absurd h1' hne
            rw [← hpart, h1, h2', mul_one]
          rw [hneg]
          rcases hEven' with ⟨r, hr⟩
          rw [hr]
          norm_num [← two_mul, pow_mul]
        obtain ⟨H', hH', heq'⟩ := ih S'.card (by omega) S' rfl f' hf' hprod' rfl hEven'
        obtain ⟨Hf, hHf, heqf⟩ := flipPair_in_gen hd₁ hd₂ hab
        refine ⟨H'.trans Hf, SplitAffineCouplingGen.trans hH' hHf, fun x ↦ funext fun k ↦ ?_⟩
        simp only [Homeomorph.trans_apply, heq', heqf, Matrix.mulVec_diagonal]
        have hfa : f a = -1 := by rw [hS] at ha; exact (Finset.mem_filter.mp ha).2
        have hfb : f b = -1 := by rw [hS] at hb; exact (Finset.mem_filter.mp hb).2
        by_cases hka : k = a
        · subst hka; simp [f', hfa]
        · by_cases hkb : k = b
          · subst hkb; simp [f', hfb]
          · simp [f', hka, hkb]
  let sgn : Fin (d₁ + d₂) → ℝ := fun i ↦ if D i < 0 then -1 else 1
  have hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i ↦ by
    dsimp only [sgn]; split_ifs <;> simp
  let S := Finset.univ.filter (fun i ↦ sgn i = -1)
  have hD_fac : ∀ i, D i = |D i| * sgn i := fun i ↦ by
    dsimp only [sgn]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hprod_sgn : 0 < ∏ i, sgn i := by
    have hprod_eq : ∏ i, D i = (∏ i, |D i|) * (∏ i, sgn i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hD_fac i
    have hpos_abs : 0 < ∏ i, |D i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hD_ne i)
    rw [hprod_eq] at hdet
    exact pos_of_mul_pos_right hdet hpos_abs.le
  have hEven : Even S.card := by
    have hpow : ∏ i, sgn i = (-1 : ℝ) ^ S.card := by
      have hpart := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ sgn i = -1) sgn
      have h1 : ∏ i ∈ Finset.univ with sgn i = -1, sgn i = (-1) ^ S.card := by
        rw [← Finset.prod_const (-1)]
        exact Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      have h2' : ∏ i ∈ Finset.univ with ¬sgn i = -1, sgn i = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne := (Finset.mem_filter.mp hi).2
        rcases hsgn i with h1' | h1'
        · exact h1'
        · exact absurd h1' hne
      rw [← hpart, h1, h2', mul_one]
    rw [hpow] at hprod_sgn
    by_contra hOdd
    rw [Nat.not_even_iff_odd] at hOdd
    rw [hOdd.neg_one_pow] at hprod_sgn
    linarith
  obtain ⟨Hsgn, hHsgn, heqsgn⟩ := hneg_prod S sgn hsgn hprod_sgn rfl hEven
  obtain ⟨Habs, hHabs, heqabs⟩ :=
    splitAffineCouplingGen_posDiagonal d₁ d₂ (fun i ↦ abs_pos.mpr (hD_ne i))
  refine ⟨Hsgn.trans Habs, SplitAffineCouplingGen.trans hHsgn hHabs, fun x ↦ funext fun i ↦ ?_⟩
  simp only [Homeomorph.trans_apply, heqsgn, heqabs, Matrix.mulVec_diagonal]
  calc |D i| * (sgn i * x i) = (|D i| * sgn i) * x i := by ring
    _ = D i * x i := by rw [← hD_fac i]

/-- Every matrix `M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ` with `0 < M.det` is realized as
a homeomorphism in `SplitAffineCouplingGen d₁ d₂` whenever `1 ≤ d₁` and `1 ≤ d₂`. -/
theorem splitAffineCouplingGen_of_det_pos {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ} (hdet : 0 < M.det) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = M *ᵥ x := by
  refine Matrix.diagonal_transvection_induction
    (fun N ↦ ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = N *ᵥ x) M ?_ ?_ ?_
  · intro D hD
    exact splitAffineCouplingGen_diagonal_of_det_pos hd₁ hd₂ D (hD ▸ hdet)
  · intro t
    exact splitAffineCouplingGen_transvection hd₁ hd₂ t
  · rintro A B ⟨HA, hHA, heqA⟩ ⟨HB, hHB, heqB⟩
    refine ⟨HB.trans HA, SplitAffineCouplingGen.trans hHB hHA, fun x ↦ ?_⟩
    rw [Homeomorph.trans_apply, heqB, heqA, Matrix.mulVec_mulVec]

/-- Every orientation-preserving continuous linear automorphism
`A : (Fin (d₁ + d₂) → ℝ) ≃L[ℝ] (Fin (d₁ + d₂) → ℝ)` with `0 < (A : ... →L[ℝ] ...).det` lies in
`SplitAffineCouplingGen d₁ d₂` whenever `1 ≤ d₁` and `1 ≤ d₂`. -/
theorem splitAffineCouplingGen_linearEquiv {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (A : (Fin (d₁ + d₂) → ℝ) ≃L[ℝ] (Fin (d₁ + d₂) → ℝ))
    (hdet : 0 < (A : (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin (d₁ + d₂) → ℝ)).det) :
    ∃ H : (Fin (d₁ + d₂) → ℝ) ≃ₜ (Fin (d₁ + d₂) → ℝ),
      SplitAffineCouplingGen d₁ d₂ H ∧ ∀ x, H x = A x := by
  let b := Pi.basisFun ℝ (Fin (d₁ + d₂))
  let M : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ :=
    LinearMap.toMatrix b b (A : (Fin (d₁ + d₂) → ℝ) →ₗ[ℝ] (Fin (d₁ + d₂) → ℝ))
  have hMdet : 0 < M.det := by
    rw [LinearMap.det_toMatrix b]
    exact hdet
  obtain ⟨H, hH, heq⟩ := splitAffineCouplingGen_of_det_pos hd₁ hd₂ hMdet
  refine ⟨H, hH, fun x ↦ ?_⟩
  rw [heq x]
  have hM_mul : M *ᵥ x = A x := by
    have h := LinearMap.toMatrix_mulVec_repr b b
      (A : (Fin (d₁ + d₂) → ℝ) →ₗ[ℝ] (Fin (d₁ + d₂) → ℝ)) x
    have hrepr : ∀ y : Fin (d₁ + d₂) → ℝ, ⇑(b.repr y) = y := fun y ↦
      funext (Pi.basisFun_repr ℝ (Fin (d₁ + d₂)) y)
    rw [hrepr x, hrepr _] at h
    exact h
  exact hM_mul

end PaperLib.Analysis
