/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Young.SkewRibbonTableau
public import PaperLib.RepresentationTheory.SymmetricGroup.MurnaghanNakayama
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Symmetric.Branching
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.HookLength.Erase
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Combinatorial Weight Recursion on Border-Strip Expansions and Cycle Stripping

This module develops Roichman's combinatorial weight recursion on skew border-strip (rim-hook)
expansions for symmetric-group characters, the exact hook-length degree ratio formula under
arbitrary cell-indexed rim-hook removal, inductive stripping of nontrivial cycles of permutations
and inductive stripping of nontrivial cycles of permutations in $\mathfrak{S}_n$. All results are
proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.rimHookDegreeRatio`,
  `PaperLib.RepresentationTheory.SymmetricGroup.rimHookRatioSum`,
  `PaperLib.RepresentationTheory.SymmetricGroup.rimHookSignedRatioSum`: single-step rim-hook
  degree ratios and unsigned/signed single-step ratio sums on `YoungDiagram`.
* `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight`,
  `PaperLib.RepresentationTheory.SymmetricGroup.signedBorderStripWeight`: multi-step unsigned and
  signed border-strip character-ratio weights.

## Main results

* `PaperLib.RepresentationTheory.SymmetricGroup.rimHookRatioSum_le_one`,
  `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight_le_one`,
  `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight_transpose`,
  `PaperLib.RepresentationTheory.SymmetricGroup.abs_signedBorderStripWeight_transpose`:
  single- and multi-step upper bounds and transpose symmetries.
* `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight_zero`,
  `PaperLib.RepresentationTheory.SymmetricGroup.signedBorderStripWeight_zero`,
  `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight_one`,
  `PaperLib.RepresentationTheory.SymmetricGroup.signedBorderStripWeight_one`,
  `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight_succ`,
  `PaperLib.RepresentationTheory.SymmetricGroup.signedBorderStripWeight_succ`,
  `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight_split`,
  `PaperLib.RepresentationTheory.SymmetricGroup.signedBorderStripWeight_split`:
  Roichman's combinatorial weight recursion along outer rim-hook peeling and prefix–suffix
  splitting.
* `PaperLib.RepresentationTheory.SymmetricGroup.spechtChar_div_one_eq_signedBorderStripWeight`,
  `PaperLib.RepresentationTheory.SymmetricGroup.abs_spechtChar_div_one_le_borderStripWeight`,
  `PaperLib.RepresentationTheory.SymmetricGroup.rimHookSignedRatioSum_eq_spechtChar_div_one`:
  character-ratio representation via border-strip weights.
* `PaperLib.RepresentationTheory.SymmetricGroup.exists_perm_cycleType_cons`,
  `PaperLib.RepresentationTheory.SymmetricGroup.spechtChar_div_one_strip_cycle`,
  `PaperLib.RepresentationTheory.SymmetricGroup.abs_spechtChar_div_one_le_strip_cycle`:
  inductive cycle stripping in $\mathfrak{S}_n$ and single-cycle character recursion.

## References

* Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485. DOI: `10.1007/s002220050083`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer, New York, 2001.
  DOI: `10.1007/978-1-4757-6804-6`.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
-/

public section

open scoped BigOperators
open PaperLib.YoungDiagram (SkewRibbonTableau)
open TauCeti (StandardYoungTableau SkewStandardYoungTableau spechtChar spechtCharValue
  standardCount)
open TauCeti.Nat.Partition (ones singletonSecondRow)
open YoungDiagram (ofPartition)

namespace PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Rim-Hook Degree Ratios and Multi-Step Border-Strip Weights -/

/-- The **rim-hook degree ratio** `f^ν / f^D` in `ℝ` for two Young diagrams `D` and `ν`. -/
noncomputable def rimHookDegreeRatio (D ν : YoungDiagram) : ℝ :=
  (standardCount ν : ℝ) / (standardCount D : ℝ)

/-- Defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.rimHookDegreeRatio`. -/
theorem rimHookDegreeRatio_def (D ν : YoungDiagram) :
    rimHookDegreeRatio D ν = (standardCount ν : ℝ) / (standardCount D : ℝ) := (rfl)

/-- Every rim-hook degree ratio is nonnegative. -/
theorem rimHookDegreeRatio_nonneg (D ν : YoungDiagram) : 0 ≤ rimHookDegreeRatio D ν := by
  rw [rimHookDegreeRatio_def]; positivity

/-- Transposition invariance of `PaperLib.RepresentationTheory.SymmetricGroup.rimHookDegreeRatio`.
-/
@[simp, grind =]
theorem rimHookDegreeRatio_transpose (D ν : YoungDiagram) :
    rimHookDegreeRatio D.transpose ν.transpose = rimHookDegreeRatio D ν := by
  simp [rimHookDegreeRatio_def, TauCeti.standardCount_transpose]

/-- Over `ℝ`, `rimHookDegreeRatio` on `YoungDiagram.ofPartition` equals the Specht character degree
ratio. -/
theorem rimHookDegreeRatio_ofPartition {k n : ℕ} (μ : k.Partition) (lam : n.Partition) :
    rimHookDegreeRatio (ofPartition lam) (ofPartition μ) =
      (spechtChar μ 1 : ℝ) / (spechtChar lam 1 : ℝ) := by
  rw [rimHookDegreeRatio_def, spechtChar_one_eq_standardCount, spechtChar_one_eq_standardCount]
  push_cast; rfl

/-- The **unsigned single-step rim-hook ratio sum** `S_r(D)` over all rim-hook subdiagrams `ν` of
`D` satisfying `ν.card + r = D.card`. -/
noncomputable def rimHookRatioSum (D : YoungDiagram) (r : ℕ) : ℝ :=
  ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card, rimHookDegreeRatio D ν

/-- Defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.rimHookRatioSum`. -/
theorem rimHookRatioSum_def (D : YoungDiagram) (r : ℕ) :
    rimHookRatioSum D r =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card, rimHookDegreeRatio D ν := (rfl)

/-- The **signed single-step rim-hook ratio sum** `S_r^{±}(D)` over all rim-hook subdiagrams `ν`
of `D` satisfying `ν.card + r = D.card`. -/
noncomputable def rimHookSignedRatioSum (D : YoungDiagram) (r : ℕ) : ℝ :=
  ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card,
    (-1 : ℝ) ^ (D.rimHookHeight ν) * rimHookDegreeRatio D ν

/-- Defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.rimHookSignedRatioSum`. -/
theorem rimHookSignedRatioSum_def (D : YoungDiagram) (r : ℕ) :
    rimHookSignedRatioSum D r =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card,
        (-1 : ℝ) ^ (D.rimHookHeight ν) * rimHookDegreeRatio D ν := (rfl)

/-- `rimHookRatioSum D r` is nonnegative. -/
theorem rimHookRatioSum_nonneg (D : YoungDiagram) (r : ℕ) : 0 ≤ rimHookRatioSum D r :=
  Finset.sum_nonneg fun _ _ ↦ rimHookDegreeRatio_nonneg D _

/-- The absolute value of `rimHookSignedRatioSum D r` is bounded by `rimHookRatioSum D r`. -/
theorem abs_rimHookSignedRatioSum_le_rimHookRatioSum (D : YoungDiagram) (r : ℕ) :
    |rimHookSignedRatioSum D r| ≤ rimHookRatioSum D r := by
  rw [rimHookSignedRatioSum_def, rimHookRatioSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (rimHookDegreeRatio_nonneg D ν)]

/-- The **unsigned border-strip weight** `W(D, α)` summing
`|{T ∈ BST(D / μ, t) | len(T) = α}| · (f^μ / f^D)` over `μ ⊢ D.card - ∑ α`. -/
noncomputable def borderStripWeight (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) : ℝ :=
  ∑ μ : (D.card - ∑ i : Fin t, α i).Partition,
    (Fintype.card {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α} : ℝ) *
      rimHookDegreeRatio D (ofPartition μ)

/-- Defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight`. -/
theorem borderStripWeight_def (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) :
    borderStripWeight D α =
      ∑ μ : (D.card - ∑ i : Fin t, α i).Partition,
        (Fintype.card {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α} : ℝ) *
          rimHookDegreeRatio D (ofPartition μ) := (rfl)

/-- The **signed border-strip weight** `W^{±}(D, α)` summing
`(∑_{T ∈ BST(D / μ, t), len(T) = α} sgn(T)) · (f^μ / f^D)` over `μ ⊢ D.card - ∑ α`. -/
noncomputable def signedBorderStripWeight (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) : ℝ :=
  ∑ μ : (D.card - ∑ i : Fin t, α i).Partition,
    (∑ T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α}, (T.1.sign : ℝ)) *
      rimHookDegreeRatio D (ofPartition μ)

/-- Defining formula for `PaperLib.RepresentationTheory.SymmetricGroup.signedBorderStripWeight`. -/
theorem signedBorderStripWeight_def (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) :
    signedBorderStripWeight D α =
      ∑ μ : (D.card - ∑ i : Fin t, α i).Partition,
        (∑ T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α}, (T.1.sign : ℝ)) *
          rimHookDegreeRatio D (ofPartition μ) := (rfl)

/-- `borderStripWeight D α` is nonnegative. -/
theorem borderStripWeight_nonneg (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) :
    0 ≤ borderStripWeight D α :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (rimHookDegreeRatio_nonneg D _)

/-- The absolute value of `signedBorderStripWeight D α` is bounded by `borderStripWeight D α`. -/
theorem abs_signedBorderStripWeight_le_borderStripWeight (D : YoungDiagram) {t : ℕ}
    (α : Fin t → ℕ) :
    |signedBorderStripWeight D α| ≤ borderStripWeight D α := by
  rw [signedBorderStripWeight_def, borderStripWeight_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (rimHookDegreeRatio_nonneg D _)]
  refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
    (rimHookDegreeRatio_nonneg D _)
  calc ∑ T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α}, |(T.1.sign : ℝ)|
      = ∑ _T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α}, (1 : ℝ) :=
          Finset.sum_congr rfl fun T _ ↦ by
            rw [SkewRibbonTableau.sign_def]; norm_cast; simp
    _ = (Fintype.card {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α} : ℝ) := by simp

/-! ### Private Helpers for Skew Tableaux, Transpose Equivalences, and Step Peeling -/

private lemma standardCount_pos_real (D : YoungDiagram) : (0 : ℝ) < (standardCount D : ℝ) :=
  Nat.cast_pos.mpr (TauCeti.standardCount_pos D)

private def rowMajorSkewStandard {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    SkewStandardYoungTableau inner outer :=
  let S : Finset (Lex (ℕ × ℕ)) := (outer.cells \ inner.cells).image toLex
  have hS : S.card = outer.card - inner.card := by
    rw [Finset.card_image_of_injective _ toLex.injective,
      Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]
  let e : ↥(outer.cells \ inner.cells) ≃ S :=
    { toFun := fun x ↦ ⟨toLex x.1, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun x ↦ ⟨ofLex x.1, by
        obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp x.2; simpa [← hcx] using hc⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  let lab := e.trans (S.orderIsoOfFin hS).symm.toEquiv
  have hm : ∀ {a b : ↥(outer.cells \ inner.cells)}, toLex a.1 < toLex b.1 → lab a < lab b :=
    fun hab ↦ (S.orderIsoOfFin hS).symm.strictMono (Subtype.mk_lt_mk.mpr hab)
  { le := hle, labeling := lab
    row_strict' := fun _ _ hi hj ↦ hm (Prod.Lex.lt_iff.mpr (Or.inr ⟨hi, hj⟩))
    col_strict' := fun _ _ hj hi ↦ hm (Prod.Lex.lt_iff.mpr (Or.inl hi)) }

private lemma one_le_card_skewStandard_of_le {inner outer : YoungDiagram} (hle : inner ≤ outer) :
    1 ≤ Fintype.card (SkewStandardYoungTableau inner outer) :=
  Fintype.card_pos_iff.mpr ⟨rowMajorSkewStandard hle⟩

private def partitionConjugateEquiv (k : ℕ) : k.Partition ≃ k.Partition where
  toFun := Nat.Partition.conjugate; invFun := Nat.Partition.conjugate
  left_inv := Nat.Partition.conjugate_conjugate; right_inv := Nat.Partition.conjugate_conjugate

private def skewRibbonTableauStepLenZeroEquiv (inner outer : YoungDiagram) (α : Fin 0 → ℕ) :
    {T : SkewRibbonTableau inner outer 0 // T.stepLen = α} ≃ PLift (inner = outer) :=
  (Equiv.subtypeUnivEquiv (α := SkewRibbonTableau inner outer 0)
    fun _ ↦ funext fun i ↦ Fin.elim0 i).trans
    (PaperLib.YoungDiagram.skewRibbonTableauZeroEquiv inner outer)

private def skewRibbonTableauTransposeEquivLeft (inner outer : YoungDiagram) (t : ℕ) :
    SkewRibbonTableau inner outer.transpose t ≃ SkewRibbonTableau inner.transpose outer t where
  toFun T :=
    { chain := fun k ↦ (T.chain k).transpose
      chain_zero := congrArg YoungDiagram.transpose T.chain_zero
      chain_last := by rw [T.chain_last, YoungDiagram.transpose_transpose]
      isRimHook_step := fun i ↦ PaperLib.YoungDiagram.isRimHook_transpose (T.isRimHook_step i) }
  invFun S :=
    { chain := fun k ↦ (S.chain k).transpose
      chain_zero := by rw [S.chain_zero, YoungDiagram.transpose_transpose]
      chain_last := congrArg YoungDiagram.transpose S.chain_last
      isRimHook_step := fun i ↦ PaperLib.YoungDiagram.isRimHook_transpose (S.isRimHook_step i) }
  left_inv T := SkewRibbonTableau.ext <| funext fun k ↦ YoungDiagram.transpose_transpose _
  right_inv S := SkewRibbonTableau.ext <| funext fun k ↦ YoungDiagram.transpose_transpose _

private theorem stepLen_skewRibbonTableauTransposeEquivLeft (inner outer : YoungDiagram) (t : ℕ)
    (T : SkewRibbonTableau inner outer.transpose t) (i : Fin t) :
    (skewRibbonTableauTransposeEquivLeft inner outer t T).stepLen i = T.stepLen i := by
  rw [SkewRibbonTableau.stepLen_def, SkewRibbonTableau.stepLen_def]
  change (T.chain i.succ).transpose.card - (T.chain i.castSucc).transpose.card =
    (T.chain i.succ).card - (T.chain i.castSucc).card
  rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose]

private theorem sign_skewRibbonTableauTransposeEquivLeft (inner outer : YoungDiagram) (t : ℕ)
    (T : SkewRibbonTableau inner outer.transpose t) :
    (skewRibbonTableauTransposeEquivLeft inner outer t T).sign =
      (-1 : ℤ) ^ (outer.card - inner.card - t) * T.sign := by
  have hcast : skewRibbonTableauTransposeEquivLeft inner outer t T =
      (PaperLib.YoungDiagram.skewRibbonTableauTransposeEquiv inner outer.transpose t T).castShape
        rfl (YoungDiagram.transpose_transpose outer) :=
    SkewRibbonTableau.ext <| funext fun k ↦ by simp [skewRibbonTableauTransposeEquivLeft]
  have hsign : ((PaperLib.YoungDiagram.skewRibbonTableauTransposeEquiv inner outer.transpose t T
      ).castShape rfl (YoungDiagram.transpose_transpose outer)).sign =
      (PaperLib.YoungDiagram.skewRibbonTableauTransposeEquiv inner outer.transpose t T).sign := by
    simp [SkewRibbonTableau.sign_def, SkewRibbonTableau.height_def,
      SkewRibbonTableau.stepHeight_def]
  rw [hcast, hsign, PaperLib.YoungDiagram.sign_skewRibbonTableauTransposeEquiv,
    YoungDiagram.card_transpose]

private def skewRibbonTableauStepLenOneEquiv (inner outer : YoungDiagram) (r : ℕ) :
    {T : SkewRibbonTableau inner outer 1 // T.stepLen = fun _ ↦ r} ≃
      PLift (outer.IsRimHook inner ∧ inner.card + r = outer.card) where
  toFun T := ⟨⟨by
    have h0 := T.1.isRimHook_step 0
    rw [Fin.castSucc_zero, T.1.chain_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      T.1.chain_last] at h0; exact h0, by
    have hc := T.1.card_chain_succ 0; have hl : T.1.stepLen 0 = r := congrFun T.2 0
    rw [Fin.castSucc_zero, T.1.chain_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      T.1.chain_last, hl] at hc; exact hc.symm⟩⟩
  invFun h :=
    ⟨{ chain := ![inner, outer], chain_zero := rfl, chain_last := rfl
       isRimHook_step := fun i ↦ (Fin.eq_zero i) ▸ h.down.1 },
     funext fun i ↦ by
       obtain rfl := Fin.eq_zero i; rw [SkewRibbonTableau.stepLen_def]
       have := h.down.2; change outer.card - inner.card = r; omega⟩
  left_inv T := Subtype.ext <| SkewRibbonTableau.ext <| funext fun k ↦ by
    fin_cases k; · exact T.1.chain_zero.symm
    · exact T.1.chain_last.symm
  right_inv h := by cases h; rfl

private def skewRibbonTableauStepLenSuccEquiv (inner outer : YoungDiagram) (t : ℕ)
    (α : Fin (t + 1) → ℕ) :
    {T : SkewRibbonTableau inner outer (t + 1) // T.stepLen = α} ≃
      Σ κ : {κ : outer.rimHookSubdiagrams //
          inner ≤ κ.1 ∧ κ.1.card + α (Fin.last t) = outer.card},
        {T' : SkewRibbonTableau inner κ.1.1 t // T'.stepLen = fun j ↦ α j.castSucc} where
  toFun T :=
    let e := PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t T.1
    have hcard : e.1.1.1.card + α (Fin.last t) = outer.card := by
      have hcc := T.1.card_chain_succ (Fin.last t)
      rw [Fin.succ_last, T.1.chain_last, congrFun T.2 (Fin.last t),
        ← PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv_fst_coe inner outer t T.1] at hcc
      exact hcc.symm
    ⟨⟨e.1.1, e.1.2, hcard⟩, ⟨e.2, funext fun j ↦ by
      rw [PaperLib.YoungDiagram.stepLen_skewRibbonTableauSuccEquiv_snd]
      exact congrFun T.2 j.castSucc⟩⟩
  invFun p :=
    ⟨(PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm
      ⟨⟨p.1.1, p.1.2.1⟩, p.2.1⟩,
     funext fun i ↦ Fin.lastCases (by
       rw [PaperLib.YoungDiagram.stepLen_skewRibbonTableauSuccEquiv_symm_last]
       have := p.1.2.2; change outer.card - p.1.1.1.card = α (Fin.last t); omega)
       (fun j ↦ (PaperLib.YoungDiagram.stepLen_skewRibbonTableauSuccEquiv_symm_castSucc
         inner outer t _ j).trans (congrFun p.2.2 j)) i⟩
  left_inv T := Subtype.ext <|
    (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm_apply_apply T.1
  right_inv p := by
    rcases p with ⟨⟨κ, hle, _⟩, ⟨T', hlen'⟩⟩; dsimp only
    have h := (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).apply_symm_apply
      ⟨⟨κ, hle⟩, T'⟩
    have h1 : (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t
        ((PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm
          ⟨⟨κ, hle⟩, T'⟩)).1.1 = κ := by rw [h]
    have hsnd : HEq (PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t
        ((PaperLib.YoungDiagram.skewRibbonTableauSuccEquiv inner outer t).symm
          ⟨⟨κ, hle⟩, T'⟩)).2 T' := by rw [h]
    refine Sigma.ext (Subtype.ext h1) ?_
    have h2 : ∀ {κ' : outer.rimHookSubdiagrams} (hκ : κ' = κ) (S : SkewRibbonTableau inner κ'.1 t)
        (hS : S.stepLen = fun j ↦ α j.castSucc), HEq S T' →
          HEq (⟨S, hS⟩ : {S : SkewRibbonTableau inner κ'.1 t // S.stepLen = fun j ↦ α j.castSucc})
            (⟨T', hlen'⟩ : {T' : _ // T'.stepLen = _}) := by
      intro κ' hκ S hS hST; subst hκ; cases eq_of_heq hST; exact HEq.rfl
    exact h2 h1 _ _ hsnd

private theorem stepHeight_skewRibbonTableauStepLenSuccEquiv_symm_castSucc
    (inner outer : YoungDiagram) (t : ℕ) (α : Fin (t + 1) → ℕ)
    (p : Σ κ : {κ : outer.rimHookSubdiagrams //
          inner ≤ κ.1 ∧ κ.1.card + α (Fin.last t) = outer.card},
      {T' : SkewRibbonTableau inner κ.1.1 t // T'.stepLen = fun j ↦ α j.castSucc}) (j : Fin t) :
    ((skewRibbonTableauStepLenSuccEquiv inner outer t α).symm p).1.stepHeight j.castSucc =
      p.2.1.stepHeight j :=
  PaperLib.YoungDiagram.stepHeight_skewRibbonTableauSuccEquiv_symm_castSucc
    inner outer t ⟨⟨p.1.1, p.1.2.1⟩, p.2.1⟩ j

private theorem stepHeight_skewRibbonTableauStepLenSuccEquiv_symm_last
    (inner outer : YoungDiagram) (t : ℕ) (α : Fin (t + 1) → ℕ)
    (p : Σ κ : {κ : outer.rimHookSubdiagrams //
          inner ≤ κ.1 ∧ κ.1.card + α (Fin.last t) = outer.card},
      {T' : SkewRibbonTableau inner κ.1.1 t // T'.stepLen = fun j ↦ α j.castSucc}) :
    ((skewRibbonTableauStepLenSuccEquiv inner outer t α).symm p).1.stepHeight (Fin.last t) =
      outer.rimHookHeight p.1.1.1 :=
  PaperLib.YoungDiagram.stepHeight_skewRibbonTableauSuccEquiv_symm_last
    inner outer t ⟨⟨p.1.1, p.1.2.1⟩, p.2.1⟩

private theorem rimHookDegreeRatio_mul_rimHookDegreeRatio (D ν μ : YoungDiagram) :
    rimHookDegreeRatio D ν * rimHookDegreeRatio ν μ = rimHookDegreeRatio D μ := by
  rw [rimHookDegreeRatio_def, rimHookDegreeRatio_def, rimHookDegreeRatio_def]
  field_simp [(standardCount_pos_real ν).ne']

private lemma borderStripWeight_eq_sum_of_card_eq (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ)
    {k : ℕ} (hk : k = D.card - ∑ i : Fin t, α i) :
    borderStripWeight D α =
      ∑ μ : k.Partition,
        (Fintype.card {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α} : ℝ) *
          rimHookDegreeRatio D (ofPartition μ) := by subst hk; rfl

private lemma signedBorderStripWeight_eq_sum_of_card_eq (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ)
    {k : ℕ} (hk : k = D.card - ∑ i : Fin t, α i) :
    signedBorderStripWeight D α = ∑ μ : k.Partition,
      (∑ T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α}, (T.1.sign : ℝ)) *
        rimHookDegreeRatio D (ofPartition μ) := by subst hk; rfl

/-! ### Single-Step and Multi-Step Upper Bounds and Transpose Symmetries -/

/-- **Single-step rim-hook ratio sum bound**: for every Young diagram `D` and every `r ≥ 1`,
`rimHookRatioSum D r ≤ 1`. -/
theorem rimHookRatioSum_le_one (D : YoungDiagram) {r : ℕ} (_hr : 1 ≤ r) :
    rimHookRatioSum D r ≤ 1 := by
  rw [rimHookRatioSum_def]
  by_cases hrD : r ≤ D.card
  · let p : ℕ := D.card - r; have hp : p + r = D.card := Nat.sub_add_cancel hrD
    let lam : (p + r).Partition := D.toPartition hp.symm
    have hlam : ofPartition lam = D := YoungDiagram.ofPartition_toPartition hp.symm
    have hbranchR : (standardCount D : ℝ) = ∑ μ : p.Partition,
        (Fintype.card (SkewStandardYoungTableau (ofPartition μ) D) : ℝ) *
          (standardCount (ofPartition μ) : ℝ) := by
      have h0 := congrArg (Int.cast (R := ℝ)) (spechtChar_one_eq_sum_skewStandardCount_mul lam)
      push_cast at h0; simpa [hlam, spechtChar_one_eq_standardCount] using h0
    let S := D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card
    let f : YoungDiagram → p.Partition := fun ν ↦
      if h : ν.card = p then ν.toPartition h else ones p
    have hf_inj : Set.InjOn f S := fun ν₁ hν₁ ν₂ hν₂ heq ↦ by
      have hc1 : ν₁.card = p := by have := (Finset.mem_filter.mp hν₁).2; omega
      have hc2 : ν₂.card = p := by have := (Finset.mem_filter.mp hν₂).2; omega
      dsimp only [f] at heq; simp only [hc1, hc2, ↓reduceDIte] at heq
      simpa [YoungDiagram.ofPartition_toPartition] using congrArg ofPartition heq
    have hsum_nat : ∑ ν ∈ S, (standardCount ν : ℝ) ≤ (standardCount D : ℝ) := by
      rw [hbranchR]
      calc ∑ ν ∈ S, (standardCount ν : ℝ)
        _ = ∑ ν ∈ S, (standardCount (ofPartition (f ν)) : ℝ) :=
            Finset.sum_congr rfl fun ν hν ↦ by
              have hc : ν.card = p := by have := (Finset.mem_filter.mp hν).2; omega
              simp [f, hc, YoungDiagram.ofPartition_toPartition]
        _ ≤ ∑ μ ∈ S.image f, (Fintype.card (SkewStandardYoungTableau (ofPartition μ) D) : ℝ) *
              (standardCount (ofPartition μ) : ℝ) := by
            rw [Finset.sum_image hf_inj]; refine Finset.sum_le_sum fun ν hν ↦ ?_
            have hc : ν.card = p := by have := (Finset.mem_filter.mp hν).2; omega
            have hle : ofPartition (f ν) ≤ D := by
              simpa [f, hc, YoungDiagram.ofPartition_toPartition] using
                (YoungDiagram.mem_rimHookSubdiagrams.mp (Finset.mem_filter.mp hν).1).le
            simpa [f, hc, YoungDiagram.ofPartition_toPartition] using mul_le_mul_of_nonneg_right
              ((Nat.one_le_cast (α := ℝ)).mpr (one_le_card_skewStandard_of_le hle))
              (Nat.cast_nonneg _)
        _ ≤ ∑ μ : p.Partition, _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    change ∑ ν ∈ S, rimHookDegreeRatio D ν ≤ 1
    simp_rw [rimHookDegreeRatio_def, ← Finset.sum_div]
    exact (div_le_one (standardCount_pos_real D)).mpr hsum_nat
  · have hS : (D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ν _ hcard ↦ by omega
    rw [hS, Finset.sum_empty]; norm_num

private lemma mem_filter_rimHook_transpose_symm {D ν : YoungDiagram} {r : ℕ}
    (hν : ν ∈ D.rimHookSubdiagrams.filter fun κ ↦ κ.card + r = D.card) :
    ν.transpose ∈ D.transpose.rimHookSubdiagrams.filter fun κ ↦ κ.card + r = D.transpose.card := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hν
  exact Finset.mem_filter.mpr ⟨YoungDiagram.mem_rimHookSubdiagrams.mpr
    (PaperLib.YoungDiagram.isRimHook_transpose (YoungDiagram.mem_rimHookSubdiagrams.mp h1)),
    by simpa [YoungDiagram.card_transpose] using h2⟩

/-- Transposition invariance of `PaperLib.RepresentationTheory.SymmetricGroup.rimHookRatioSum`. -/
@[simp, grind =]
theorem rimHookRatioSum_transpose (D : YoungDiagram) (r : ℕ) :
    rimHookRatioSum D.transpose r = rimHookRatioSum D r := by
  rw [rimHookRatioSum_def, rimHookRatioSum_def]
  refine Finset.sum_bij (fun ν _ ↦ ν.transpose)
    (fun _ hν ↦ by simpa using mem_filter_rimHook_transpose_symm hν)
    (fun _ _ _ _ h ↦ by simpa using congrArg YoungDiagram.transpose h)
    (fun ν hν ↦
      ⟨ν.transpose, mem_filter_rimHook_transpose_symm hν, YoungDiagram.transpose_transpose _⟩)
    fun ν _ ↦ ?_
  rw [← rimHookDegreeRatio_transpose D.transpose ν, YoungDiagram.transpose_transpose]

/-- Transpose sign-twist for `PaperLib.RepresentationTheory.SymmetricGroup.rimHookSignedRatioSum`
when `1 ≤ r`. -/
theorem rimHookSignedRatioSum_transpose (D : YoungDiagram) {r : ℕ} (hr : 1 ≤ r) :
    rimHookSignedRatioSum D.transpose r = (-1 : ℝ) ^ (r - 1) * rimHookSignedRatioSum D r := by
  rw [rimHookSignedRatioSum_def, rimHookSignedRatioSum_def, Finset.mul_sum]
  refine Finset.sum_bij (fun ν _ ↦ ν.transpose)
    (fun _ hν ↦ by simpa using mem_filter_rimHook_transpose_symm hν)
    (fun _ _ _ _ h ↦ by simpa using congrArg YoungDiagram.transpose h)
    (fun ν hν ↦
      ⟨ν.transpose, mem_filter_rimHook_transpose_symm hν, YoungDiagram.transpose_transpose _⟩)
    fun ν hν ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hν
  have hrim : D.IsRimHook ν.transpose := by
    simpa using
      PaperLib.YoungDiagram.isRimHook_transpose (YoungDiagram.mem_rimHookSubdiagrams.mp h1)
  have hsign := PaperLib.YoungDiagram.neg_one_pow_rimHookHeight_transpose hrim
  rw [YoungDiagram.transpose_transpose] at hsign
  have hcD := YoungDiagram.card_transpose D; have hcν := YoungDiagram.card_transpose ν
  have hsub : D.card - ν.transpose.card - 1 = r - 1 := by omega
  rw [hsub] at hsign
  have hsignR : (-1 : ℝ) ^ (D.transpose.rimHookHeight ν) =
      (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (D.rimHookHeight ν.transpose) := by exact_mod_cast hsign
  rw [hsignR, ← rimHookDegreeRatio_transpose D ν.transpose, YoungDiagram.transpose_transpose,
    mul_assoc]

/-- Transposition invariance of `PaperLib.RepresentationTheory.SymmetricGroup.borderStripWeight`.
-/
@[simp, grind =]
theorem borderStripWeight_transpose (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) :
    borderStripWeight D.transpose α = borderStripWeight D α := by
  have hc : D.card - ∑ i : Fin t, α i = D.transpose.card - ∑ i : Fin t, α i := by
    simp [YoungDiagram.card_transpose]
  rw [borderStripWeight_eq_sum_of_card_eq D.transpose α hc, borderStripWeight_def]
  refine Fintype.sum_equiv (partitionConjugateEquiv _) _ _ fun μ ↦ ?_
  let e : {T : SkewRibbonTableau (ofPartition μ) D.transpose t // T.stepLen = α} ≃
      {T : SkewRibbonTableau (ofPartition (partitionConjugateEquiv _ μ)) D t // T.stepLen = α} := by
    change _ ≃ {T : SkewRibbonTableau (ofPartition μ.conjugate) D t // T.stepLen = α}
    rw [YoungDiagram.ofPartition_conjugate]
    exact Equiv.subtypeEquiv (skewRibbonTableauTransposeEquivLeft (ofPartition μ) D t)
      fun T ↦ by simp only [funext_iff, stepLen_skewRibbonTableauTransposeEquivLeft]
  rw [Fintype.card_congr e]; congr 1
  change rimHookDegreeRatio D.transpose (ofPartition μ) =
    rimHookDegreeRatio D (ofPartition μ.conjugate)
  rw [YoungDiagram.ofPartition_conjugate,
    ← rimHookDegreeRatio_transpose D.transpose (ofPartition μ), YoungDiagram.transpose_transpose]

/-- Transpose sign-twist for `signedBorderStripWeight` when `∑ i, α i ≤ D.card`. -/
theorem signedBorderStripWeight_transpose (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ)
    (hsum : ∑ i : Fin t, α i ≤ D.card) :
    signedBorderStripWeight D.transpose α =
      (-1 : ℝ) ^ (∑ i : Fin t, α i - t) * signedBorderStripWeight D α := by
  have hc : D.card - ∑ i : Fin t, α i = D.transpose.card - ∑ i : Fin t, α i := by
    simp [YoungDiagram.card_transpose]
  rw [signedBorderStripWeight_eq_sum_of_card_eq D.transpose α hc,
    signedBorderStripWeight_def, Finset.mul_sum]
  refine Fintype.sum_equiv (partitionConjugateEquiv _) _ _ fun μ ↦ ?_
  change (∑ T : {T : SkewRibbonTableau (ofPartition μ) D.transpose t // T.stepLen = α},
      (T.1.sign : ℝ)) * rimHookDegreeRatio D.transpose (ofPartition μ) =
    (-1 : ℝ) ^ (∑ i : Fin t, α i - t) *
      ((∑ T : {T : SkewRibbonTableau (ofPartition μ.conjugate) D t // T.stepLen = α},
        (T.1.sign : ℝ)) * rimHookDegreeRatio D (ofPartition μ.conjugate))
  rw [YoungDiagram.ofPartition_conjugate,
    ← rimHookDegreeRatio_transpose D.transpose (ofPartition μ), YoungDiagram.transpose_transpose]
  have hsub : D.card - (ofPartition μ).card - t = ∑ i : Fin t, α i - t := by
    rw [YoungDiagram.card_ofPartition]; omega
  let e : {T : SkewRibbonTableau (ofPartition μ) D.transpose t // T.stepLen = α} ≃
      {T : SkewRibbonTableau (ofPartition μ).transpose D t // T.stepLen = α} :=
    Equiv.subtypeEquiv (skewRibbonTableauTransposeEquivLeft (ofPartition μ) D t)
      fun T ↦ by simp only [funext_iff, stepLen_skewRibbonTableauTransposeEquivLeft]
  rw [Fintype.sum_equiv e _ (fun S ↦ (-1 : ℝ) ^ (∑ i : Fin t, α i - t) * (S.1.sign : ℝ))
    fun T ↦ ?_, ← Finset.mul_sum]
  · ring
  · have hsg : ((skewRibbonTableauTransposeEquivLeft (ofPartition μ) D t T.1).sign : ℝ) =
        (-1 : ℝ) ^ (∑ i : Fin t, α i - t) * (T.1.sign : ℝ) := by
      exact_mod_cast hsub ▸ sign_skewRibbonTableauTransposeEquivLeft (ofPartition μ) D t T.1
    dsimp only [e]; simp only [Equiv.subtypeEquiv_apply, hsg]
    rw [← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]

/-- Transpose invariance of `|signedBorderStripWeight D α|` when `∑ i, α i ≤ D.card`. -/
theorem abs_signedBorderStripWeight_transpose (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ)
    (hsum : ∑ i : Fin t, α i ≤ D.card) :
    |signedBorderStripWeight D.transpose α| = |signedBorderStripWeight D α| := by
  rw [signedBorderStripWeight_transpose D α hsum, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

/-! ### Roichman's Combinatorial Weight Recursion -/

private noncomputable def skewWeight (g : ℕ → ℝ) (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) : ℝ :=
  ∑ μ : (D.card - ∑ i : Fin t, α i).Partition,
    (∑ T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α},
      ∏ i : Fin t, g (T.1.stepHeight i)) * rimHookDegreeRatio D (ofPartition μ)

private lemma skewWeight_eq_sum_of_card_eq (g : ℕ → ℝ) (D : YoungDiagram) {t : ℕ}
    (α : Fin t → ℕ) {k : ℕ} (hk : k = D.card - ∑ i : Fin t, α i) :
    skewWeight g D α = ∑ μ : k.Partition,
      (∑ T : {T : SkewRibbonTableau (ofPartition μ) D t // T.stepLen = α},
        ∏ i : Fin t, g (T.1.stepHeight i)) * rimHookDegreeRatio D (ofPartition μ) := by
  subst hk; rfl

private lemma borderStripWeight_eq_skewWeight (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) :
    borderStripWeight D α = skewWeight (fun _ ↦ 1) D α := by
  rw [borderStripWeight_def, skewWeight]; exact Finset.sum_congr rfl fun μ _ ↦ by simp

private lemma signedBorderStripWeight_eq_skewWeight (D : YoungDiagram) {t : ℕ} (α : Fin t → ℕ) :
    signedBorderStripWeight D α = skewWeight (fun h ↦ (-1 : ℝ) ^ h) D α := by
  rw [signedBorderStripWeight_def, skewWeight]
  refine Finset.sum_congr rfl fun μ _ ↦ congrArg (· * _) ?_
  exact Finset.sum_congr rfl fun T _ ↦ by rw [SkewRibbonTableau.sign_eq_prod]; push_cast; rfl

private lemma skewWeight_zero_eq (g : ℕ → ℝ) (D : YoungDiagram) {k : ℕ} (hk : k = D.card)
    (α : Fin 0 → ℕ) (h : YoungDiagram → ℝ) :
    (∑ μ : k.Partition,
      (∑ T : {T : SkewRibbonTableau (ofPartition μ) D 0 // T.stepLen = α},
        ∏ i : Fin 0, g (T.1.stepHeight i)) *
        rimHookDegreeRatio D (ofPartition μ) * h (ofPartition μ)) = h D := by
  subst hk
  have hterm : ∀ μ : D.card.Partition,
      (∑ _T : {T : SkewRibbonTableau (ofPartition μ) D 0 // T.stepLen = α},
          ∏ i : Fin 0, g (_T.1.stepHeight i)) *
        rimHookDegreeRatio D (ofPartition μ) * h (ofPartition μ) =
        if μ = D.toPartition rfl then h D else 0 := fun μ ↦ by
    by_cases hμ : μ = D.toPartition rfl
    · subst hμ
      have hdiag : ofPartition (D.toPartition rfl) = D := YoungDiagram.ofPartition_toPartition rfl
      have hcard1 : Fintype.card {T : SkewRibbonTableau (ofPartition (D.toPartition rfl)) D 0 //
          T.stepLen = α} = 1 := by
        rw [Fintype.card_congr (skewRibbonTableauStepLenZeroEquiv _ D α)]
        have : Subsingleton (PLift (ofPartition (D.toPartition rfl) = D)) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
        exact Fintype.card_eq_one_iff.mpr ⟨⟨hdiag⟩, fun a ↦ Subsingleton.elim a _⟩
      simp only [↓reduceIte, Fin.prod_univ_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hcard1, Nat.cast_one, one_mul, hdiag, rimHookDegreeRatio_def,
        div_self (standardCount_pos_real D).ne']
    · simp only [hμ, ↓reduceIte]
      have hne : ofPartition μ ≠ D := fun hd ↦
        hμ (YoungDiagram.ofPartition_injective
          (hd.trans (YoungDiagram.ofPartition_toPartition rfl).symm))
      have : IsEmpty {T : SkewRibbonTableau (ofPartition μ) D 0 // T.stepLen = α} :=
        ⟨fun T ↦ hne ((skewRibbonTableauStepLenZeroEquiv _ _ α T).down)⟩
      simp
  simp_rw [hterm]; simp

private lemma skewWeight_zero (g : ℕ → ℝ) (D : YoungDiagram) (α : Fin 0 → ℕ) :
    skewWeight g D α = 1 := by
  have hcard : D.card = D.card - ∑ i : Fin 0, α i := by simp
  rw [skewWeight_eq_sum_of_card_eq g D α hcard]
  simpa using skewWeight_zero_eq g D rfl α (fun _ ↦ 1)

/-- Base case (`t = 0`) of `borderStripWeight`: `W(D, ()) = 1`. -/
@[simp]
theorem borderStripWeight_zero (D : YoungDiagram) (α : Fin 0 → ℕ) :
    borderStripWeight D α = 1 := by rw [borderStripWeight_eq_skewWeight, skewWeight_zero]

/-- Base case (`t = 0`) of `signedBorderStripWeight`: `W^{±}(D, ()) = 1`. -/
@[simp]
theorem signedBorderStripWeight_zero (D : YoungDiagram) (α : Fin 0 → ℕ) :
    signedBorderStripWeight D α = 1 := by
  rw [signedBorderStripWeight_eq_skewWeight, skewWeight_zero]

private lemma skewWeight_one (g : ℕ → ℝ) (D : YoungDiagram) {r : ℕ} (hrD : r ≤ D.card) :
    skewWeight g D (fun _ : Fin 1 ↦ r) =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card,
        g (D.rimHookHeight ν) * rimHookDegreeRatio D ν := by
  have hsum : D.card - r = D.card - ∑ i : Fin 1, (fun _ : Fin 1 ↦ r) i := by simp
  rw [skewWeight_eq_sum_of_card_eq g D (fun _ : Fin 1 ↦ r) hsum]
  let S := D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card
  let toP : S → (D.card - r).Partition := fun ν ↦
    ν.1.toPartition (by have := (Finset.mem_filter.mp ν.2).2; omega)
  have htoP_inj : Function.Injective toP := fun ν₁ ν₂ h ↦ Subtype.ext <| by
    simpa [toP, YoungDiagram.ofPartition_toPartition] using congrArg ofPartition h
  have hzero : ∀ μ : (D.card - r).Partition, μ ∉ Set.range toP →
      (∑ T : {T : SkewRibbonTableau (ofPartition μ) D 1 // T.stepLen = fun _ ↦ r},
        ∏ i : Fin 1, g (T.1.stepHeight i)) * rimHookDegreeRatio D (ofPartition μ) = 0 :=
    fun μ hμ ↦ by
      have : IsEmpty {T : SkewRibbonTableau (ofPartition μ) D 1 // T.stepLen = fun _ ↦ r} :=
        ⟨fun T ↦ by
          have h1 := (skewRibbonTableauStepLenOneEquiv (ofPartition μ) D r T).down
          exact hμ ⟨⟨ofPartition μ, Finset.mem_filter.mpr ⟨YoungDiagram.mem_rimHookSubdiagrams.mpr
            h1.1, by simpa [YoungDiagram.card_ofPartition] using h1.2⟩⟩,
            YoungDiagram.ofPartition_injective (YoungDiagram.ofPartition_toPartition _)⟩⟩
      simp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ Set.range toP)))
    (fun μ _ hμ ↦ hzero μ (by simpa using hμ)),
    show Finset.univ.filter (fun μ : (D.card - r).Partition ↦ μ ∈ Set.range toP) =
      Finset.univ.image toP from by ext μ; simp [eq_comm],
    Finset.sum_image fun _ _ _ _ h ↦ htoP_inj h]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun ν hν ↦ ⟨⟨ν, hν⟩, Finset.mem_univ _, rfl⟩) (fun x _ ↦ ?_)
  have hdiag : ofPartition (toP x) = x.1 := YoungDiagram.ofPartition_toPartition _
  have hx := Finset.mem_filter.mp x.2
  have : Subsingleton {T : SkewRibbonTableau (ofPartition (toP x)) D 1 // T.stepLen = fun _ ↦ r} :=
    (skewRibbonTableauStepLenOneEquiv _ D r).subsingleton
  let T0 := (skewRibbonTableauStepLenOneEquiv (ofPartition (toP x)) D r).symm
    ⟨hdiag ▸ ⟨YoungDiagram.mem_rimHookSubdiagrams.mp hx.1, hx.2⟩⟩
  rw [Finset.sum_eq_single T0 (fun T _ hT ↦ absurd (Subsingleton.elim T T0) hT)
    (fun h ↦ absurd (Finset.mem_univ _) h), Fin.prod_univ_one]
  simp [T0, skewRibbonTableauStepLenOneEquiv, SkewRibbonTableau.stepHeight_def, hdiag]

/-- Length-`1` specialization of `borderStripWeight`: for `1 ≤ r ≤ D.card`,
`W(D, (r)) = S_r(D)`. -/
theorem borderStripWeight_one (D : YoungDiagram) {r : ℕ} (_hr1 : 1 ≤ r) (hrD : r ≤ D.card) :
    borderStripWeight D (fun _ : Fin 1 ↦ r) = rimHookRatioSum D r := by
  rw [borderStripWeight_eq_skewWeight, skewWeight_one _ D hrD, rimHookRatioSum_def]; simp

/-- Length-`1` specialization of `signedBorderStripWeight`: for `1 ≤ r ≤ D.card`,
`W^{±}(D, (r)) = S_r^{±}(D)`. -/
theorem signedBorderStripWeight_one (D : YoungDiagram) {r : ℕ} (_hr1 : 1 ≤ r) (hrD : r ≤ D.card) :
    signedBorderStripWeight D (fun _ : Fin 1 ↦ r) = rimHookSignedRatioSum D r := by
  rw [signedBorderStripWeight_eq_skewWeight, skewWeight_one _ D hrD, rimHookSignedRatioSum_def]

private lemma sum_sigma_rimHook_comm {D : YoungDiagram} {r k : ℕ}
    (F : ∀ μ : k.Partition,
      {ν : D.rimHookSubdiagrams // ofPartition μ ≤ ν.1 ∧ ν.1.card + r = D.card} → ℝ)
    (G : YoungDiagram → k.Partition → ℝ) (hFG : ∀ μ ν, F μ ν = G ν.1.1 μ)
    (hzero : ∀ μ (ν : YoungDiagram), ν ∈ D.rimHookSubdiagrams → ν.card + r = D.card →
      ¬ ofPartition μ ≤ ν → G ν μ = 0) :
    (∑ μ : k.Partition,
      ∑ ν : {ν : D.rimHookSubdiagrams // ofPartition μ ≤ ν.1 ∧ ν.1.card + r = D.card}, F μ ν) =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + r = D.card, ∑ μ : k.Partition, G ν μ := by
  let S := D.rimHookSubdiagrams.filter fun ν ↦ ν.card + r = D.card
  have hinner : ∀ μ : k.Partition,
      (∑ ν : {ν : D.rimHookSubdiagrams // ofPartition μ ≤ ν.1 ∧ ν.1.card + r = D.card}, F μ ν) =
        ∑ ν ∈ S, if ofPartition μ ≤ ν then G ν μ else 0 := fun μ ↦ by
    rw [← Finset.sum_filter (p := fun ν ↦ ofPartition μ ≤ ν)]
    refine Finset.sum_bij (fun ν _ ↦ ν.1.1)
      (fun ν _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ν.1.2, ν.2.2⟩, ν.2.1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun ν hν ↦ by
        obtain ⟨hνS, hle⟩ := Finset.mem_filter.mp hν
        obtain ⟨hνR, hνc⟩ := Finset.mem_filter.mp hνS
        exact ⟨⟨⟨ν, hνR⟩, hle, hνc⟩, Finset.mem_univ _, rfl⟩) (fun ν _ ↦ hFG μ ν)
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases hle : ofPartition μ ≤ ν
  · simp [hle]
  · simp [hle, hzero μ ν (Finset.mem_filter.mp hν).1 (Finset.mem_filter.mp hν).2 hle]

private lemma skewWeight_succ (g : ℕ → ℝ) (D : YoungDiagram) {t : ℕ} (α : Fin (t + 1) → ℕ)
    (hsum : ∑ i : Fin (t + 1), α i ≤ D.card) :
    skewWeight g D α =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + α (Fin.last t) = D.card,
        g (D.rimHookHeight ν) * rimHookDegreeRatio D ν *
          skewWeight g ν (fun j : Fin t ↦ α j.castSucc) := by
  rw [skewWeight]
  let α' : Fin t → ℕ := fun j ↦ α j.castSucc; let r : ℕ := α (Fin.last t)
  have hsplit_sum : ∑ i : Fin (t + 1), α i = (∑ j : Fin t, α' j) + r := Fin.sum_univ_castSucc α
  have hcard_eq (ν : YoungDiagram) (hν : ν.card + r = D.card) :
      D.card - ∑ i : Fin (t + 1), α i = ν.card - ∑ j : Fin t, α' j := by rw [hsplit_sum]; omega
  have hstep1 :
      ∑ μ : (D.card - ∑ i : Fin (t + 1), α i).Partition,
        (∑ T : {T : SkewRibbonTableau (ofPartition μ) D (t + 1) // T.stepLen = α},
          ∏ i : Fin (t + 1), g (T.1.stepHeight i)) * rimHookDegreeRatio D (ofPartition μ) =
      ∑ μ : (D.card - ∑ i : Fin (t + 1), α i).Partition,
        ∑ ν : {ν : D.rimHookSubdiagrams // ofPartition μ ≤ ν.1 ∧ ν.1.card + r = D.card},
          g (D.rimHookHeight ν.1.1) *
            (∑ T' : {T' : SkewRibbonTableau (ofPartition μ) ν.1.1 t // T'.stepLen = α'},
              ∏ j : Fin t, g (T'.1.stepHeight j)) * rimHookDegreeRatio D (ofPartition μ) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hreidx := Fintype.sum_equiv (skewRibbonTableauStepLenSuccEquiv (ofPartition μ) D t α).symm
      (fun p ↦ g (D.rimHookHeight p.1.1.1) * ∏ j : Fin t, g (p.2.1.stepHeight j))
      (fun T ↦ ∏ i : Fin (t + 1), g (T.1.stepHeight i)) (fun p ↦ by
        rw [Fin.prod_univ_castSucc, mul_comm]
        simp_rw [stepHeight_skewRibbonTableauStepLenSuccEquiv_symm_castSucc,
          stepHeight_skewRibbonTableauStepLenSuccEquiv_symm_last])
    rw [← hreidx, Fintype.sum_sigma, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν _ ↦ by dsimp only; rw [← Finset.mul_sum]
  rw [hstep1]
  rw [sum_sigma_rimHook_comm _ (fun ν μ ↦ g (D.rimHookHeight ν) *
      (∑ T' : {T' : SkewRibbonTableau (ofPartition μ) ν t // T'.stepLen = α'},
        ∏ j : Fin t, g (T'.1.stepHeight j)) * rimHookDegreeRatio D (ofPartition μ))
    (fun _ _ ↦ rfl) fun μ ν _ _ hle ↦ by
      have hempty := SkewRibbonTableau.isEmpty_of_not_le (outer := ν) (t := t) hle
      have : IsEmpty {T' : SkewRibbonTableau (ofPartition μ) ν t // T'.stepLen = α'} :=
        ⟨fun T' ↦ hempty.false T'.1⟩; simp]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [skewWeight_eq_sum_of_card_eq g ν α' (hcard_eq ν (Finset.mem_filter.mp hν).2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [← rimHookDegreeRatio_mul_rimHookDegreeRatio D ν (ofPartition μ)]; ring

/-- **Roichman's combinatorial weight recursion (unsigned single-step outer peeling)**:
for `α : Fin (t + 1) → ℕ` with `∑ i, α i ≤ D.card`, peeling the outer step `r = α (Fin.last t)`
recurses `borderStripWeight D α` over `ν ∈ D.rimHookSubdiagrams` with `ν.card + r = D.card`. -/
theorem borderStripWeight_succ (D : YoungDiagram) {t : ℕ} (α : Fin (t + 1) → ℕ)
    (hsum : ∑ i : Fin (t + 1), α i ≤ D.card) :
    borderStripWeight D α =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + α (Fin.last t) = D.card,
        rimHookDegreeRatio D ν * borderStripWeight ν (fun j : Fin t ↦ α j.castSucc) := by
  simp only [borderStripWeight_eq_skewWeight]; rw [skewWeight_succ _ D α hsum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [one_mul]

/-- **Roichman's combinatorial weight recursion (signed single-step outer peeling)**:
for `α : Fin (t + 1) → ℕ` with `∑ i, α i ≤ D.card`, peeling the outer step `r = α (Fin.last t)`
recurses `signedBorderStripWeight D α` with alternating height signs `(-1)^{ht(D / ν)}`. -/
theorem signedBorderStripWeight_succ (D : YoungDiagram) {t : ℕ} (α : Fin (t + 1) → ℕ)
    (hsum : ∑ i : Fin (t + 1), α i ≤ D.card) :
    signedBorderStripWeight D α =
      ∑ ν ∈ D.rimHookSubdiagrams with ν.card + α (Fin.last t) = D.card,
        (-1 : ℝ) ^ (D.rimHookHeight ν) * rimHookDegreeRatio D ν *
          signedBorderStripWeight ν (fun j : Fin t ↦ α j.castSucc) := by
  simp only [signedBorderStripWeight_eq_skewWeight]; exact skewWeight_succ _ D α hsum

/-- **Multi-step upper bound**: for any Young diagram `D` and `α : Fin t → ℕ` with `∀ i, 1 ≤ α i`
and `∑ i, α i ≤ D.card`, `borderStripWeight D α ≤ 1`. -/
theorem borderStripWeight_le_one (D : YoungDiagram) :
    ∀ {t : ℕ} (α : Fin t → ℕ), (∀ i, 1 ≤ α i) → ∑ i : Fin t, α i ≤ D.card →
      borderStripWeight D α ≤ 1
  | 0, α, _, _ => by rw [borderStripWeight_zero]
  | t + 1, α, hpos, hsum => by
    rw [borderStripWeight_succ D α hsum]
    have hsplit_sum : ∑ i : Fin (t + 1), α i =
        (∑ j : Fin t, α j.castSucc) + α (Fin.last t) := Fin.sum_univ_castSucc α
    refine (Finset.sum_le_sum fun ν hν ↦ ?_).trans
      ((rimHookRatioSum_def D _).symm ▸ rimHookRatioSum_le_one D (hpos (Fin.last t)))
    have hνc : ν.card + α (Fin.last t) = D.card := (Finset.mem_filter.mp hν).2
    exact mul_le_of_le_one_right (rimHookDegreeRatio_nonneg D ν)
      (borderStripWeight_le_one ν _ (fun j ↦ hpos j.castSucc) (by omega))

private lemma ofPartition_cast {a b : ℕ} (h : a = b) (ν : a.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition h) ν) = ofPartition ν := by subst h; rfl

private lemma skewWeight_split (g : ℕ → ℝ) (t₁ : ℕ) :
    ∀ (t₂ : ℕ) (D : YoungDiagram) (α : Fin (t₁ + t₂) → ℕ),
      ∑ i : Fin (t₁ + t₂), α i ≤ D.card →
      let α₁ : Fin t₁ → ℕ := fun j ↦ α ⟨j.val, by omega⟩
      let α₂ : Fin t₂ → ℕ := fun k ↦ α ⟨t₁ + k.val, by omega⟩
      skewWeight g D α =
        ∑ ν : (D.card - ∑ k : Fin t₂, α₂ k).Partition,
          (∑ T₂ : {T : SkewRibbonTableau (ofPartition ν) D t₂ // T.stepLen = α₂},
            ∏ k : Fin t₂, g (T₂.1.stepHeight k)) *
            rimHookDegreeRatio D (ofPartition ν) * skewWeight g (ofPartition ν) α₁
  | 0, D, α, _ => by
    intro α₁ α₂
    have hα : α₁ = α := funext fun j ↦ congrArg α (Fin.ext rfl)
    rw [hα, skewWeight_zero_eq g D (by simp) α₂ (fun κ ↦ skewWeight g κ α)]
  | t₂ + 1, D, α, hsum => by
    intro α₁ α₂
    let r : ℕ := α₂ (Fin.last t₂); let α' : Fin (t₁ + t₂) → ℕ := fun i ↦ α i.castSucc
    let α₂' : Fin t₂ → ℕ := fun k ↦ α' ⟨t₁ + k.val, by omega⟩
    have hα₁ : (fun j : Fin t₁ ↦ α' ⟨j.val, by omega⟩) = α₁ := rfl
    have hr_eq : α (Fin.last (t₁ + t₂)) = r := congrArg α (Fin.ext (by simp))
    have hs₂ : ∑ k : Fin (t₂ + 1), α₂ k = (∑ k : Fin t₂, α₂' k) + r := Fin.sum_univ_castSucc α₂
    have hsplit : ∑ i : Fin (t₁ + (t₂ + 1)), α i = (∑ i : Fin (t₁ + t₂), α' i) + r := by
      change ∑ i : Fin ((t₁ + t₂) + 1), α i = _; rw [Fin.sum_univ_castSucc (n := t₁ + t₂) α, hr_eq]
    rw [skewWeight_succ g D (α : Fin ((t₁ + t₂) + 1) → ℕ) hsum]
    have hlast_eq : α (Fin.last (t₁.add t₂)) = r := hr_eq; simp_rw [hlast_eq]
    have hih : ∀ κ ∈ D.rimHookSubdiagrams.filter (fun κ ↦ κ.card + r = D.card),
        g (D.rimHookHeight κ) * rimHookDegreeRatio D κ *
            skewWeight g κ (fun j : Fin (t₁.add t₂) ↦ α j.castSucc) =
        ∑ ν : (D.card - ∑ k : Fin (t₂ + 1), α₂ k).Partition, if ofPartition ν ≤ κ then
          g (D.rimHookHeight κ) * (∑ T₂' : {T : SkewRibbonTableau (ofPartition ν) κ t₂ //
              T.stepLen = α₂'}, ∏ k : Fin t₂, g (T₂'.1.stepHeight k)) *
            rimHookDegreeRatio D (ofPartition ν) * skewWeight g (ofPartition ν) α₁ else 0 :=
      fun κ hκ ↦ by
        have hκc : κ.card + r = D.card := (Finset.mem_filter.mp hκ).2
        have hsum' : ∑ i : Fin (t₁ + t₂), α' i ≤ κ.card := by omega
        have hc : κ.card - ∑ k : Fin t₂, α₂' k = D.card - ∑ k : Fin (t₂ + 1), α₂ k := by
          rw [hs₂]; omega
        change g (D.rimHookHeight κ) * rimHookDegreeRatio D κ * skewWeight g κ α' = _
        rw [skewWeight_split g t₁ t₂ κ α' hsum', hα₁]; dsimp only [α₂']
        rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition hc)).symm _ _
          fun _ ↦ rfl]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        let ν' := (Equiv.cast (congrArg Nat.Partition hc)).symm ν
        have hν_eq : ofPartition ν' = ofPartition ν := ofPartition_cast hc.symm ν
        by_cases hle : ofPartition ν ≤ κ
        · simp only [hle, ↓reduceIte]
          change (g (D.rimHookHeight κ) * rimHookDegreeRatio D κ) *
              ((∑ T₂' : {T : SkewRibbonTableau (ofPartition ν') κ t₂ // T.stepLen = α₂'},
                  ∏ k : Fin t₂, g (T₂'.1.stepHeight k)) *
                rimHookDegreeRatio κ (ofPartition ν') * skewWeight g (ofPartition ν') α₁) = _
          rw [hν_eq, ← rimHookDegreeRatio_mul_rimHookDegreeRatio D κ (ofPartition ν)]; ring
        · have hle' : ¬ ofPartition ν' ≤ κ := hν_eq ▸ hle
          have : IsEmpty {T : SkewRibbonTableau (ofPartition ν') κ t₂ // T.stepLen = α₂'} :=
            ⟨fun T ↦ hle' T.1.inner_le_outer⟩
          simp [hle]
    rw [Finset.sum_congr rfl hih, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hsum_step :
        (∑ T₂ : {T : SkewRibbonTableau (ofPartition ν) D (t₂ + 1) // T.stepLen = α₂},
          ∏ k : Fin (t₂ + 1), g (T₂.1.stepHeight k)) =
        ∑ κ ∈ D.rimHookSubdiagrams with κ.card + r = D.card, if ofPartition ν ≤ κ then
          g (D.rimHookHeight κ) * (∑ T₂' : {T : SkewRibbonTableau (ofPartition ν) κ t₂ //
              T.stepLen = α₂'}, ∏ k : Fin t₂, g (T₂'.1.stepHeight k)) else 0 := by
      have hreidx := Fintype.sum_equiv
        (skewRibbonTableauStepLenSuccEquiv (ofPartition ν) D t₂ α₂).symm
        (fun p ↦ g (D.rimHookHeight p.1.1.1) * ∏ j : Fin t₂, g (p.2.1.stepHeight j))
        (fun T₂ ↦ ∏ k : Fin (t₂ + 1), g (T₂.1.stepHeight k)) (fun p ↦ by
          rw [Fin.prod_univ_castSucc, mul_comm]
          simp_rw [stepHeight_skewRibbonTableauStepLenSuccEquiv_symm_castSucc,
            stepHeight_skewRibbonTableauStepLenSuccEquiv_symm_last])
      rw [← hreidx, Fintype.sum_sigma]; simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_filter (p := fun κ ↦ ofPartition ν ≤ κ)]
      refine Finset.sum_bij (fun κ _ ↦ κ.1.1)
        (fun κ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨κ.1.2, κ.2.2⟩, κ.2.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun κ hκ ↦ by
          obtain ⟨hκS, hle⟩ := Finset.mem_filter.mp hκ
          obtain ⟨hκR, hκc⟩ := Finset.mem_filter.mp hκS
          exact ⟨⟨⟨κ, hκR⟩, hle, hκc⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsum_step, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_; split_ifs <;> ring

/-- **Prefix–suffix splitting recursion (unsigned)**: splitting `α : Fin (t₁ + t₂) → ℕ` factors
`borderStripWeight D α` over intermediate partitions `ν ⊢ D.card - s₂`. -/
theorem borderStripWeight_split (D : YoungDiagram) (t₁ t₂ : ℕ) (α : Fin (t₁ + t₂) → ℕ)
    (hsum : ∑ i : Fin (t₁ + t₂), α i ≤ D.card) :
    let α₁ : Fin t₁ → ℕ := fun j ↦ α ⟨j.val, by omega⟩
    let α₂ : Fin t₂ → ℕ := fun k ↦ α ⟨t₁ + k.val, by omega⟩
    borderStripWeight D α =
      ∑ ν : (D.card - ∑ k : Fin t₂, α₂ k).Partition,
        (Fintype.card {T : SkewRibbonTableau (ofPartition ν) D t₂ // T.stepLen = α₂} : ℝ) *
          rimHookDegreeRatio D (ofPartition ν) * borderStripWeight (ofPartition ν) α₁ := by
  intro α₁ α₂; simp only [borderStripWeight_eq_skewWeight]
  rw [skewWeight_split _ t₁ t₂ D α hsum]; exact Finset.sum_congr rfl fun ν _ ↦ by simp [α₁, α₂]

/-- **Prefix–suffix splitting recursion (signed)**: splitting `α : Fin (t₁ + t₂) → ℕ` factors
`signedBorderStripWeight D α` over intermediate partitions `ν ⊢ D.card - s₂`. -/
theorem signedBorderStripWeight_split (D : YoungDiagram) (t₁ t₂ : ℕ) (α : Fin (t₁ + t₂) → ℕ)
    (hsum : ∑ i : Fin (t₁ + t₂), α i ≤ D.card) :
    let α₁ : Fin t₁ → ℕ := fun j ↦ α ⟨j.val, by omega⟩
    let α₂ : Fin t₂ → ℕ := fun k ↦ α ⟨t₁ + k.val, by omega⟩
    signedBorderStripWeight D α =
      ∑ ν : (D.card - ∑ k : Fin t₂, α₂ k).Partition,
        (∑ T₂ : {T : SkewRibbonTableau (ofPartition ν) D t₂ // T.stepLen = α₂}, (T₂.1.sign : ℝ)) *
          rimHookDegreeRatio D (ofPartition ν) * signedBorderStripWeight (ofPartition ν) α₁ := by
  intro α₁ α₂; simp only [signedBorderStripWeight_eq_skewWeight]
  rw [skewWeight_split _ t₁ t₂ D α hsum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_; dsimp only [α₁, α₂]; congr 2
  exact Finset.sum_congr rfl fun T₂ _ ↦ by rw [SkewRibbonTableau.sign_eq_prod]; push_cast; rfl

/-! ### Border-Strip Weight Representation of Character Ratios -/

/-- Exact representation of `χ^λ(σ) / χ^λ(1)` as `signedBorderStripWeight (ofPartition lam) α`
for any ordering `α` of `σ.cycleType`. -/
theorem spechtChar_div_one_eq_signedBorderStripWeight {n t : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ) (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    (spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ) =
      signedBorderStripWeight (ofPartition lam) α := by
  have hsum : ∑ i : Fin t, α i = σ.support.card := by
    have hs := congrArg Multiset.sum hα
    rw [Multiset.sum_coe, List.sum_ofFn, Equiv.Perm.sum_cycleType] at hs; exact hs
  have hcard : n - σ.support.card = (ofPartition lam).card - ∑ i : Fin t, α i := by
    rw [YoungDiagram.card_ofPartition, hsum]
  rw [spechtChar_div_one_eq_sum_skewRibbonTableau lam σ α hα,
    signedBorderStripWeight_eq_sum_of_card_eq (ofPartition lam) α hcard]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [rimHookDegreeRatio_ofPartition]

/-- Upper bound `|χ^λ(σ) / χ^λ(1)| ≤ borderStripWeight (ofPartition lam) α`. -/
theorem abs_spechtChar_div_one_le_borderStripWeight {n t : ℕ} (lam : n.Partition)
    (σ : Equiv.Perm (Fin n)) (α : Fin t → ℕ) (hα : Multiset.ofList (List.ofFn α) = σ.cycleType) :
    |(spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ)| ≤ borderStripWeight (ofPartition lam) α := by
  rw [spechtChar_div_one_eq_signedBorderStripWeight lam σ α hα]
  exact abs_signedBorderStripWeight_le_borderStripWeight _ α

/-- For any single `r`-cycle permutation (`σ.cycleType = {r}`), `rimHookSignedRatioSum` equals the
normalized character ratio `χ^λ(σ) / χ^λ(1)`. -/
theorem rimHookSignedRatioSum_eq_spechtChar_div_one {n r : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hσ : σ.cycleType = {r}) :
    rimHookSignedRatioSum (ofPartition lam) r =
      (spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ) := by
  have hr2 : 2 ≤ r := Equiv.Perm.two_le_of_mem_cycleType (by rw [hσ]; simp)
  have hsupp : σ.support.card = r := by
    rw [← Equiv.Perm.sum_cycleType σ, hσ, Multiset.sum_singleton]
  have hrn : r ≤ (ofPartition lam).card := by
    rw [YoungDiagram.card_ofPartition, ← hsupp]
    simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
  rw [← signedBorderStripWeight_one (ofPartition lam) (by omega) hrn]
  symm; refine spechtChar_div_one_eq_signedBorderStripWeight lam σ (fun _ : Fin 1 ↦ r) ?_
  simp [hσ]


/-! ### Inductive Stripping of Nontrivial Cycles -/

/-- **Cycle-stripping existence in `S_n`**: for any `σ : Equiv.Perm (Fin n)` and any nontrivial
cycle length `r ∈ σ.cycleType`, there exists `σ' : Equiv.Perm (Fin (n - r))` with
`σ.cycleType = r ::ₘ σ'.cycleType` and `σ'.support.card + r = σ.support.card`. -/
theorem exists_perm_cycleType_cons {n r : ℕ} (σ : Equiv.Perm (Fin n)) (hr : r ∈ σ.cycleType) :
    ∃ σ' : Equiv.Perm (Fin (n - r)),
      σ.cycleType = r ::ₘ σ'.cycleType ∧ σ'.support.card + r = σ.support.card := by
  have hr_le : r ≤ σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType σ]; exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) r hr
  have hsupp_le : σ.support.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
  let τ : Multiset ℕ := σ.cycleType.erase r
  have hcons : σ.cycleType = r ::ₘ τ := (Multiset.cons_erase hr).symm
  have hτ_sum : τ.sum + r = σ.support.card := by
    have := congrArg Multiset.sum hcons; rw [Equiv.Perm.sum_cycleType, Multiset.sum_cons] at this
    omega
  let ρ : (n - r).Partition :=
    { parts := τ + Multiset.replicate (n - σ.support.card) 1
      parts_pos := fun hx ↦ by
        rcases Multiset.mem_add.mp hx with hx1 | hx2
        · exact lt_of_lt_of_le (by omega)
            (Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_of_mem_erase hx1))
        · rw [Multiset.eq_of_mem_replicate hx2]; omega
      parts_sum := by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega }
  obtain ⟨σ', hσ'⟩ := TauCeti.exists_perm_partition_eq (α := Fin (n - r))
    (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin (n - r)).symm) ρ)
  have hparts : σ'.partition.parts = ρ.parts := by
    rw [hσ', TauCeti.parts_equivCast (Fintype.card_fin (n - r)).symm]
  have hcyc : σ'.cycleType = τ := by
    have hp1 : σ'.partition.parts =
        σ'.cycleType + Multiset.replicate (n - r - σ'.support.card) 1 := by
      simpa [Fintype.card_fin] using Equiv.Perm.parts_partition (σ := σ')
    have hc1 : Multiset.filter (· ≠ 1) σ'.cycleType = σ'.cycleType := Multiset.filter_eq_self.mpr
      fun a ha ↦ (lt_of_lt_of_le (by decide) (Equiv.Perm.two_le_of_mem_cycleType ha)).ne'
    have hc2 : Multiset.filter (· ≠ 1) τ = τ := Multiset.filter_eq_self.mpr fun a ha ↦
      (lt_of_lt_of_le (by decide)
        (Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_of_mem_erase ha))).ne'
    have hrep : ∀ k, Multiset.filter (· ≠ 1) (Multiset.replicate k 1) = 0 := fun k ↦
      Multiset.filter_eq_nil.mpr fun a ha ↦ by simp [Multiset.eq_of_mem_replicate ha]
    have hfilt := congrArg (Multiset.filter (· ≠ 1)) hp1
    have hfilt2 := congrArg (Multiset.filter (· ≠ 1)) hparts
    rw [Multiset.filter_add, hc1, hrep, add_zero] at hfilt
    rw [Multiset.filter_add, hc2, hrep, add_zero] at hfilt2; exact hfilt.symm.trans hfilt2
  refine ⟨σ', hcons.trans (congrArg (r ::ₘ ·) hcyc.symm), ?_⟩
  rw [← Equiv.Perm.sum_cycleType σ', hcyc, hτ_sum]

private theorem spechtChar_div_one_strip_cycle_aux {n r t : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (_hr : r ∈ σ.cycleType) {σ' : Equiv.Perm (Fin (n - r))}
    (hcyc : σ.cycleType = r ::ₘ σ'.cycleType) (α' : Fin t → ℕ)
    (hα' : Multiset.ofList (List.ofFn α') = σ'.cycleType) :
    (spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ) =
      ∑ ν ∈ (ofPartition lam).rimHookSubdiagrams with ν.card + r = n,
        if hν : ν.card = n - r then
          (-1 : ℝ) ^ ((ofPartition lam).rimHookHeight ν) *
            rimHookDegreeRatio (ofPartition lam) ν *
            ((spechtChar (ν.toPartition hν) σ' : ℝ) / (spechtChar (ν.toPartition hν) 1 : ℝ))
        else 0 := by
  let α : Fin (t + 1) → ℕ := Fin.snoc α' r
  have halast : α (Fin.last t) = r := Fin.snoc_last _ _
  have hpref : (fun j : Fin t ↦ α j.castSucc) = α' := funext fun j ↦ by simp [α]
  have hα : Multiset.ofList (List.ofFn α) = σ.cycleType := by
    rw [List.ofFn_succ_last, halast, hpref, ← Multiset.coe_add, add_comm]
    simp only [Multiset.coe_singleton, Multiset.singleton_add, hα', hcyc]
  have hsum : ∑ i : Fin (t + 1), α i ≤ (ofPartition lam).card := by
    have hs := congrArg Multiset.sum hα
    rw [Multiset.sum_coe, List.sum_ofFn, Equiv.Perm.sum_cycleType] at hs
    rw [YoungDiagram.card_ofPartition, hs]
    simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
  rw [spechtChar_div_one_eq_signedBorderStripWeight lam σ α hα,
    signedBorderStripWeight_succ (ofPartition lam) α hsum]
  simp only [YoungDiagram.card_ofPartition, halast, hpref]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hνc : ν.card + r = n := (Finset.mem_filter.mp hν).2
  have hν_eq : ν.card = n - r := by omega
  simp only [hν_eq, ↓reduceDIte]; congr 1
  rw [spechtChar_div_one_eq_signedBorderStripWeight (ν.toPartition hν_eq) σ' α' hα',
    YoungDiagram.ofPartition_toPartition]

/-- **Single-cycle character recursion**: stripping any `r ∈ σ.cycleType` via `σ' ∈ S_{n-r}`
with `σ.cycleType = r ::ₘ σ'.cycleType` expresses `χ^λ(σ) / χ^λ(1)` as a signed rim-hook
degree-ratio sum over `ν ∈ RimSub_r(D(λ))`. -/
theorem spechtChar_div_one_strip_cycle {n r : ℕ} (lam : n.Partition) {σ : Equiv.Perm (Fin n)}
    (hr : r ∈ σ.cycleType) {σ' : Equiv.Perm (Fin (n - r))}
    (hcyc : σ.cycleType = r ::ₘ σ'.cycleType) :
    (spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ) =
      ∑ ν ∈ (ofPartition lam).rimHookSubdiagrams with ν.card + r = n,
        if hν : ν.card = n - r then
          (-1 : ℝ) ^ ((ofPartition lam).rimHookHeight ν) *
            rimHookDegreeRatio (ofPartition lam) ν *
            ((spechtChar (ν.toPartition hν) σ' : ℝ) / (spechtChar (ν.toPartition hν) 1 : ℝ))
        else 0 :=
  spechtChar_div_one_strip_cycle_aux lam hr hcyc (fun j ↦ σ'.cycleType.toList.get j)
    (by rw [List.ofFn_get, Multiset.coe_toList])

/-- **Single-cycle character-ratio triangle bound**: for any `r ∈ σ.cycleType` and `σ' ∈ S_{n-r}`
with `σ.cycleType = r ::ₘ σ'.cycleType`,
`|χ^λ(σ) / χ^λ(1)| ≤ ∑_{ν ∈ RimSub_r(D(λ))} (f^ν / χ^λ(1)) · |χ^{ν^♯}(σ') / χ^{ν^♯}(1)|`. -/
theorem abs_spechtChar_div_one_le_strip_cycle {n r : ℕ} (lam : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hr : r ∈ σ.cycleType) {σ' : Equiv.Perm (Fin (n - r))}
    (hcyc : σ.cycleType = r ::ₘ σ'.cycleType) :
    |(spechtChar lam σ : ℝ) / (spechtChar lam 1 : ℝ)| ≤
      ∑ ν ∈ (ofPartition lam).rimHookSubdiagrams with ν.card + r = n,
        if hν : ν.card = n - r then
          rimHookDegreeRatio (ofPartition lam) ν *
            |(spechtChar (ν.toPartition hν) σ' : ℝ) / (spechtChar (ν.toPartition hν) 1 : ℝ)|
        else 0 := by
  rw [spechtChar_div_one_strip_cycle lam hr hcyc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  split_ifs
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (rimHookDegreeRatio_nonneg _ _)]
  · simp

/-! ### Non-degenerate Concrete Witnesses on `S_3` -/

/-- Positive concrete witness: for `λ = (2, 1) ⊢ 3`, `0 < borderStripWeight D (3)` and
`rimHookRatioSum D 3 ≤ 1`. -/
example :
    0 < borderStripWeight (ofPartition (singletonSecondRow 1)) (fun _ : Fin 1 ↦ 3) ∧
      rimHookRatioSum (ofPartition (singletonSecondRow 1)) 3 ≤ 1 := by
  let D := ofPartition (singletonSecondRow 1)
  refine ⟨?_, rimHookRatioSum_le_one _ (by decide)⟩
  have hDc : D.card = 3 := YoungDiagram.card_ofPartition _
  rw [borderStripWeight_one _ (by decide) (by rw [hDc]), rimHookRatioSum_def]
  have hmem : (⊥ : YoungDiagram) ∈ D.rimHookSubdiagrams.filter fun κ ↦ κ.card + 3 = D.card := by
    rw [Finset.mem_filter, YoungDiagram.mem_rimHookSubdiagrams]
    exact ⟨YoungDiagram.isRimHook_singletonSecondRow_one_bot, by simp [hDc]⟩
  have hpos : 0 < rimHookDegreeRatio D ⊥ := by
    rw [rimHookDegreeRatio_def]; exact div_pos (standardCount_pos_real _) (standardCount_pos_real _)
  exact hpos.trans_le (Finset.single_le_sum (fun κ _ ↦ rimHookDegreeRatio_nonneg _ κ) hmem)


end PaperLib.RepresentationTheory.SymmetricGroup


