/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PaperLib.Optimization.FirstOrder.FrankWolfeVanishing
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.FirstOrder.MixtureFrankWolfe.Convergence
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Optimization.Minimax.DanskinEnvelope
import TauCeti.Analysis.Convex.Strong

/-!
# Mixture Frank–Wolfe Minimax Duality and Noncompact Danskin Smoothness

Minimax optimization infrastructure pairing noncompact inner minimization over `X` with
mixture Frank–Wolfe ascent over convex-mixture sets `(amb, mix)`:

1. **`ε`-saddle points and `EReal` minimax values**: `PaperLib.Optimization.minimaxValEReal`,
   `PaperLib.Optimization.maximinValEReal`, and `PaperLib.Optimization.IsEpsSaddleOn`, with weak
   minimax duality, `ε = 0` equivalence to `IsSaddlePointOn`, slice-wise iff characterization,
   `2ε`-suboptimality with automatic finiteness, general `ε`-saddle duality theorem
   `PaperLib.Optimization.maximinValEReal_eq_minimaxValEReal_of_forall_eps`, and guarded bridges to
   `GameTheory.minimaxValue` / `GameTheory.maximinValue`.
2. **Noncompact Danskin derivative and `G`-smoothness**:
   `PaperLib.Optimization.danskinSmoothConst`, `PaperLib.Optimization.minimaxArgmin`,
   `PaperLib.Optimization.minimaxInfEnvelope`, first-order strong-convexity bridges
   (`PaperLib.Optimization.strongConvexOn_of_firstOrder`), quadratic growth, mixture-concavity,
   segment Lipschitz stability, noncompact Danskin directional differentiability, and
   `HasGSmoothOn` of `minimaxInfEnvelope`.
3. **Strong minimax duality and `O(1 / ε)` saddle-point computation**: two-regime mixture
   Frank–Wolfe computation of `IsEpsSaddleOn` iterates via `twoRegimeHorizon`, oracle-sequence
   existence, and unconditional strong minimax duality in `EReal` and `GameTheory`.
4. **Non-vacuity and sharpness witnesses**: strict `0 < ε` saddle-point separation
   (`PaperLib.Optimization.exists_isEpsSaddleOn_and_not_isSaddlePointOn`).

## Main definitions

* `PaperLib.Optimization.minimaxValEReal`, `PaperLib.Optimization.maximinValEReal`,
  `PaperLib.Optimization.IsEpsSaddleOn`.
* `PaperLib.Optimization.danskinSmoothConst`, `PaperLib.Optimization.minimaxArgmin`,
  `PaperLib.Optimization.minimaxInfEnvelope`.

## Main results

* `PaperLib.Optimization.maximinValEReal_le_minimaxValEReal`,
  `PaperLib.Optimization.coe_maximinValue_eq_maximinValEReal`,
  `PaperLib.Optimization.coe_minimaxValue_eq_minimaxValEReal`,
  `PaperLib.Optimization.coe_maximin_minimaxValue_eq_ereal`.
* `PaperLib.Optimization.isEpsSaddleOn_iff_forall`,
  `PaperLib.Optimization.isEpsSaddleOn_zero_iff`,
  `PaperLib.Optimization.IsEpsSaddleOn.isSaddlePointOn_zero`,
  `PaperLib.Optimization.isEpsSaddleOn_suboptimality`,
  `PaperLib.Optimization.maximinValEReal_eq_minimaxValEReal_of_forall_eps`.
* `PaperLib.Optimization.strongConvexOn_of_firstOrder`,
  `PaperLib.Optimization.strongConvexOn_iff_firstOrder_of_hasFDerivWithinAt`,
  `PaperLib.Optimization.bddBelow_image_of_strongConvexOn`,
  `PaperLib.Optimization.half_mul_norm_sub_sq_le_sub_of_isMinOn_strongConvexOn`,
  `PaperLib.Optimization.isConcaveOnMix_minimaxInfEnvelope`,
  `PaperLib.Optimization.norm_minimaxArgmin_mix_sub_le`,
  `PaperLib.Optimization.hasMixtureDerivAt_minimaxInfEnvelope`,
  `PaperLib.Optimization.mixtureDeriv_minimaxInfEnvelope`,
  `PaperLib.Optimization.hasGSmoothOn_minimaxInfEnvelope`.
* `PaperLib.Optimization.isInexactMixtureFWSeqOn_minimaxInfEnvelope_of_partial_oracle`,
  `PaperLib.Optimization.exists_inexactMixtureFWSeqOn_minimaxInfEnvelope`,
  `PaperLib.Optimization.isEpsSaddleOn_of_twoRegimeHorizon_gap_le`,
  `PaperLib.Optimization.exists_epsSaddleOn_of_twoRegimeHorizon`,
  `PaperLib.Optimization.exists_epsSaddleOn_of_danskin`,
  `PaperLib.Optimization.maximinValEReal_eq_minimaxValEReal_of_danskin`,
  `PaperLib.Optimization.maximinValue_eq_minimaxValue_of_danskin`.
* `PaperLib.Optimization.exists_isEpsSaddleOn_and_not_isSaddlePointOn`.

## References

- Maurice Sion, *On general minimax theorems*, Pacific Journal of Mathematics (1958),
  DOI `10.2140/pjm.1958.8.171`.
- John M. Danskin, *The Theory of Max-Min, with Applications*, SIAM Journal on Applied
  Mathematics (1966), DOI `10.1137/0114053`.
- Marguerite Frank and Philip Wolfe, *An algorithm for quadratic programming*, Naval Research
  Logistics Quarterly (1956), DOI `10.1002/nav.3800030109`.
- J. Frédéric Bonnans and Alexander Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer-Verlag, New York (2000), DOI `10.1007/978-1-4612-1394-9`.
- Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, North-Holland,
  Amsterdam (1976), DOI `10.1016/c2009-0-19672-1`.
-/

public section

noncomputable section

open Filter Set BigOperators
open scoped Topology

open Optimization

namespace PaperLib.Optimization

/-! ### `EReal` minimax values and `ε`-saddle points -/

section EpsSaddle

variable {E M : Type*}

/-- Extended-real minimax (primal) value `⨅ x ∈ X, ⨆ P ∈ amb, (F x P : EReal)`. -/
@[expose]
def minimaxValEReal (X : Set E) (amb : Set M) (F : E → M → ℝ) : EReal :=
  ⨅ x ∈ X, ⨆ P ∈ amb, (F x P : EReal)

/-- Definitional unfolding of `minimaxValEReal`. -/
theorem minimaxValEReal_def (X : Set E) (amb : Set M) (F : E → M → ℝ) :
    minimaxValEReal X amb F = ⨅ x ∈ X, ⨆ P ∈ amb, (F x P : EReal) := rfl

/-- Singleton evaluation of `minimaxValEReal`. -/
@[simp, grind =]
theorem minimaxValEReal_singleton (x : E) (P : M) (F : E → M → ℝ) :
    minimaxValEReal {x} {P} F = (F x P : EReal) := by
  simp [minimaxValEReal_def]

/-- Extended-real maximin (dual) value `⨆ P ∈ amb, ⨅ x ∈ X, (F x P : EReal)`. -/
@[expose]
def maximinValEReal (X : Set E) (amb : Set M) (F : E → M → ℝ) : EReal :=
  ⨆ P ∈ amb, ⨅ x ∈ X, (F x P : EReal)

/-- Definitional unfolding of `maximinValEReal`. -/
theorem maximinValEReal_def (X : Set E) (amb : Set M) (F : E → M → ℝ) :
    maximinValEReal X amb F = ⨆ P ∈ amb, ⨅ x ∈ X, (F x P : EReal) := rfl

/-- Singleton evaluation of `maximinValEReal`. -/
@[simp, grind =]
theorem maximinValEReal_singleton (x : E) (P : M) (F : E → M → ℝ) :
    maximinValEReal {x} {P} F = (F x P : EReal) := by
  simp [maximinValEReal_def]

/-- **Weak minimax duality** in `EReal`: `maximinValEReal X amb F ≤ minimaxValEReal X amb F`. -/
theorem maximinValEReal_le_minimaxValEReal (X : Set E) (amb : Set M) (F : E → M → ℝ) :
    maximinValEReal X amb F ≤ minimaxValEReal X amb F :=
  iSup₂_le fun P hP ↦ le_iInf₂ fun x hx ↦
    (iInf₂_le x hx).trans (le_iSup₂_of_le P hP le_rfl)

private lemma ereal_coe_sInf_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩))
    ?_
  have hs' := hs; rcases hs' with ⟨x₀, hx₀⟩
  obtain ⟨b, hb⟩ := hbdd
  have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
  have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ := by
    have hge : (b : EReal) ≤ ⨅ x ∈ s, (g x : EReal) :=
      le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩)
    exact (lt_of_lt_of_le (EReal.bot_lt_coe b) hge).ne'
  have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
    EReal.coe_toReal htop hbot
  rw [← hm]
  refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g hs) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma ereal_coe_sSup_image {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩))
  have hs' := hs; rcases hs' with ⟨x₀, hx₀⟩
  obtain ⟨B, hB⟩ := hbdd
  have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
  have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ := by
    have hle : (⨆ x ∈ s, (g x : EReal)) ≤ (B : EReal) :=
      iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
    exact (lt_of_le_of_lt hle (EReal.coe_lt_top B)).ne
  have hm : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
    EReal.coe_toReal htop hbot
  rw [← hm]
  refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g hs) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hm.symm)

/-- Guarded bridge identifying `GameTheory.maximinValue` (coerced to `EReal`) with
`maximinValEReal`. -/
theorem coe_maximinValue_eq_maximinValEReal {X : Set E} {amb : Set M} {F : E → M → ℝ}
    (hX : X.Nonempty) (hamb : amb.Nonempty)
    (hbdd_below : ∀ P ∈ amb, BddBelow ((fun x ↦ F x P) '' X))
    (hbdd_outer : BddAbove ((fun P ↦ sInf ((fun x ↦ F x P) '' X)) '' amb)) :
    ((GameTheory.maximinValue X amb F : ℝ) : EReal) = maximinValEReal X amb F := by
  rw [GameTheory.maximinValue_def, maximinValEReal_def, ereal_coe_sSup_image hamb hbdd_outer]
  exact iSup_congr fun P ↦ iSup_congr fun hP ↦ ereal_coe_sInf_image hX (hbdd_below P hP)

/-- Guarded bridge identifying `GameTheory.minimaxValue` (coerced to `EReal`) with
`minimaxValEReal`. -/
theorem coe_minimaxValue_eq_minimaxValEReal {X : Set E} {amb : Set M} {F : E → M → ℝ}
    (hX : X.Nonempty) (hamb : amb.Nonempty)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun P ↦ F x P) '' amb))
    (hbdd_outer : BddBelow ((fun x ↦ sSup ((fun P ↦ F x P) '' amb)) '' X)) :
    ((GameTheory.minimaxValue X amb F : ℝ) : EReal) = minimaxValEReal X amb F := by
  rw [GameTheory.minimaxValue_def, minimaxValEReal_def, ereal_coe_sInf_image hX hbdd_outer]
  exact iInf_congr fun x ↦ iInf_congr fun hx ↦ ereal_coe_sSup_image hamb (hbdd_above x hx)

/-- Slice-wise guarded bridge identifying both `GameTheory.maximinValue` and
`GameTheory.minimaxValue` (coerced to `EReal`) with `maximinValEReal` and `minimaxValEReal`. -/
theorem coe_maximin_minimaxValue_eq_ereal {X : Set E} {amb : Set M} {F : E → M → ℝ}
    (hX : X.Nonempty) (hamb : amb.Nonempty)
    (hbdd_below : ∀ P ∈ amb, BddBelow ((fun x ↦ F x P) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun P ↦ F x P) '' amb)) :
    ((GameTheory.maximinValue X amb F : ℝ) : EReal) = maximinValEReal X amb F ∧
      ((GameTheory.minimaxValue X amb F : ℝ) : EReal) = minimaxValEReal X amb F := by
  have hX' := hX; rcases hX' with ⟨x₀, hx₀⟩
  have hamb' := hamb; rcases hamb' with ⟨P₀, hP₀⟩
  have houter_above : BddAbove ((fun P ↦ sInf ((fun x ↦ F x P) '' X)) '' amb) := by
    refine ⟨sSup ((fun P ↦ F x₀ P) '' amb), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (csInf_le (hbdd_below P hP) ⟨x₀, hx₀, rfl⟩).trans
      (le_csSup (hbdd_above x₀ hx₀) ⟨P, hP, rfl⟩)
  have houter_below : BddBelow ((fun x ↦ sSup ((fun P ↦ F x P) '' amb)) '' X) := by
    refine ⟨sInf ((fun x ↦ F x P₀) '' X), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (hbdd_below P₀ hP₀) ⟨x, hx, rfl⟩).trans
      (le_csSup (hbdd_above x hx) ⟨P₀, hP₀, rfl⟩)
  exact ⟨coe_maximinValue_eq_maximinValEReal hX hamb hbdd_below houter_above,
    coe_minimaxValue_eq_minimaxValEReal hX hamb hbdd_above houter_below⟩

/-- Predicate asserting that `(xε, Pε)` is an `ε`-saddle point of `F` on `X × amb`:
`0 ≤ ε`, `xε ∈ X`, `Pε ∈ amb`,
`(⨆ P ∈ amb, (F xε P : EReal)) - (ε : EReal) ≤ (F xε Pε : EReal)`, and
`(F xε Pε : EReal) ≤ (⨅ x ∈ X, (F x Pε : EReal)) + (ε : EReal)`. -/
@[expose]
def IsEpsSaddleOn (X : Set E) (amb : Set M) (F : E → M → ℝ) (ε : ℝ)
    (xε : E) (Pε : M) : Prop :=
  0 ≤ ε ∧ xε ∈ X ∧ Pε ∈ amb ∧
    (⨆ P ∈ amb, (F xε P : EReal)) - (ε : EReal) ≤ (F xε Pε : EReal) ∧
    (F xε Pε : EReal) ≤ (⨅ x ∈ X, (F x Pε : EReal)) + (ε : EReal)

/-- Definitional unfolding of `IsEpsSaddleOn`. -/
theorem isEpsSaddleOn_def (X : Set E) (amb : Set M) (F : E → M → ℝ) (ε : ℝ)
    (xε : E) (Pε : M) :
    IsEpsSaddleOn X amb F ε xε Pε =
      (0 ≤ ε ∧ xε ∈ X ∧ Pε ∈ amb ∧
        (⨆ P ∈ amb, (F xε P : EReal)) - (ε : EReal) ≤ (F xε Pε : EReal) ∧
        (F xε Pε : EReal) ≤ (⨅ x ∈ X, (F x Pε : EReal)) + (ε : EReal)) := rfl

/-- Equivalence characterization of `IsEpsSaddleOn`. -/
@[grind =]
theorem isEpsSaddleOn_iff {X : Set E} {amb : Set M} {F : E → M → ℝ} {ε : ℝ}
    {xε : E} {Pε : M} :
    IsEpsSaddleOn X amb F ε xε Pε ↔
      0 ≤ ε ∧ xε ∈ X ∧ Pε ∈ amb ∧
        (⨆ P ∈ amb, (F xε P : EReal)) - (ε : EReal) ≤ (F xε Pε : EReal) ∧
        (F xε Pε : EReal) ≤ (⨅ x ∈ X, (F x Pε : EReal)) + (ε : EReal) := Iff.rfl

namespace IsEpsSaddleOn

variable {X : Set E} {amb : Set M} {F : E → M → ℝ} {ε : ℝ} {xε : E} {Pε : M}

/-- Tolerance nonnegativity extracted from `IsEpsSaddleOn`. -/
theorem nonneg (h : IsEpsSaddleOn X amb F ε xε Pε) : 0 ≤ ε := h.1

/-- First-coordinate feasibility `xε ∈ X` extracted from `IsEpsSaddleOn`. -/
theorem mem_fst (h : IsEpsSaddleOn X amb F ε xε Pε) : xε ∈ X := h.2.1

/-- Second-coordinate feasibility `Pε ∈ amb` extracted from `IsEpsSaddleOn`. -/
theorem mem_snd (h : IsEpsSaddleOn X amb F ε xε Pε) : Pε ∈ amb := h.2.2.1

/-- Monotonicity of `IsEpsSaddleOn` in the tolerance `ε ≤ ε'`. -/
theorem mono (h : IsEpsSaddleOn X amb F ε xε Pε) {ε' : ℝ} (hε : ε ≤ ε') :
    IsEpsSaddleOn X amb F ε' xε Pε := by
  have hcoe : (ε : EReal) ≤ (ε' : EReal) := EReal.coe_le_coe_iff.mpr hε
  exact ⟨h.1.trans hε, h.2.1, h.2.2.1, (EReal.sub_le_sub le_rfl hcoe).trans h.2.2.2.1,
    h.2.2.2.2.trans (add_le_add le_rfl hcoe)⟩

end IsEpsSaddleOn

private lemma ereal_sub_coe_le_coe_iff {a : EReal} {b c : ℝ} :
    a - (b : EReal) ≤ (c : EReal) ↔ a ≤ ((c + b : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add
  | top => simp

private lemma ereal_coe_le_add_coe_iff {i : EReal} {b c : ℝ} :
    (c : EReal) ≤ i + (b : EReal) ↔ ((c - b : ℝ) : EReal) ≤ i := by
  induction i using EReal.rec with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact sub_le_iff_le_add.symm
  | top => simp

/-- Slice-wise characterization of `IsEpsSaddleOn`: `(xε, Pε)` is an `ε`-saddle point of `F` on
`X × amb` if and only if `0 ≤ ε`, `xε ∈ X`, `Pε ∈ amb`, `F xε P ≤ F xε Pε + ε` for all
`P ∈ amb`, and `F xε Pε - ε ≤ F x Pε` for all `x ∈ X`. -/
theorem isEpsSaddleOn_iff_forall {X : Set E} {amb : Set M} {F : E → M → ℝ} {ε : ℝ}
    {xε : E} {Pε : M} :
    IsEpsSaddleOn X amb F ε xε Pε ↔
      0 ≤ ε ∧ xε ∈ X ∧ Pε ∈ amb ∧
        (∀ P ∈ amb, F xε P ≤ F xε Pε + ε) ∧ (∀ x ∈ X, F xε Pε - ε ≤ F x Pε) := by
  rw [isEpsSaddleOn_iff, ereal_sub_coe_le_coe_iff, ereal_coe_le_add_coe_iff,
    iSup₂_le_iff, le_iInf₂_iff]
  simp only [EReal.coe_le_coe_iff]

/-- Exact-saddle (`ε = 0`) equivalence between `IsEpsSaddleOn` and Mathlib's `IsSaddlePointOn`. -/
theorem isEpsSaddleOn_zero_iff {X : Set E} {amb : Set M} {F : E → M → ℝ} {x₀ : E} {P₀ : M} :
    IsEpsSaddleOn X amb F 0 x₀ P₀ ↔
      x₀ ∈ X ∧ P₀ ∈ amb ∧ IsSaddlePointOn X amb F x₀ P₀ := by
  rw [isEpsSaddleOn_iff_forall]
  constructor
  · rintro ⟨_, hx₀, hP₀, hP, hx⟩
    refine ⟨hx₀, hP₀, fun x hx' P hP' ↦ ?_⟩
    have h1 : F x₀ P ≤ F x₀ P₀ := by simpa only [add_zero] using hP P hP'
    have h2 : F x₀ P₀ ≤ F x P₀ := by simpa only [sub_zero] using hx x hx'
    exact h1.trans h2
  · rintro ⟨hx₀, hP₀, hs⟩
    refine ⟨le_rfl, hx₀, hP₀, fun P hP ↦ ?_, fun x hx ↦ ?_⟩
    · simpa only [add_zero] using hs x₀ hx₀ P hP
    · simpa only [sub_zero] using hs x hx P₀ hP₀

/-- Dot-notation projection from `IsEpsSaddleOn X amb F 0 x₀ P₀` to
`IsSaddlePointOn X amb F x₀ P₀`. -/
theorem IsEpsSaddleOn.isSaddlePointOn_zero {X : Set E} {amb : Set M} {F : E → M → ℝ}
    {x₀ : E} {P₀ : M} (h : IsEpsSaddleOn X amb F 0 x₀ P₀) :
    IsSaddlePointOn X amb F x₀ P₀ :=
  (isEpsSaddleOn_zero_iff.mp h).2.2

/-- **`2ε`-suboptimality and automatic finiteness** of `ε`-saddle points: if
`IsEpsSaddleOn X amb F ε xε Pε`, then `maximinValEReal X amb F` and `minimaxValEReal X amb F`
are finite in `ℝ`, `xε` and `Pε` are `2ε`-suboptimal, and both gaps are at most `2 * ε`. -/
theorem isEpsSaddleOn_suboptimality {X : Set E} {amb : Set M} {F : E → M → ℝ} {ε : ℝ}
    {xε : E} {Pε : M} (h : IsEpsSaddleOn X amb F ε xε Pε) :
    (⨆ Q ∈ amb, (F xε Q : EReal)) ≤ minimaxValEReal X amb F + 2 * (ε : EReal) ∧
      maximinValEReal X amb F - 2 * (ε : EReal) ≤ ⨅ y ∈ X, (F y Pε : EReal) ∧
      (⨆ Q ∈ amb, (F xε Q : EReal)) ≠ ⊥ ∧ (⨆ Q ∈ amb, (F xε Q : EReal)) ≠ ⊤ ∧
      (⨅ y ∈ X, (F y Pε : EReal)) ≠ ⊥ ∧ (⨅ y ∈ X, (F y Pε : EReal)) ≠ ⊤ ∧
      (0 : EReal) ≤ (⨆ Q ∈ amb, (F xε Q : EReal)) - ⨅ y ∈ X, (F y Pε : EReal) ∧
      (⨆ Q ∈ amb, (F xε Q : EReal)) - ⨅ y ∈ X, (F y Pε : EReal) ≤ 2 * (ε : EReal) ∧
      maximinValEReal X amb F ≠ ⊥ ∧ maximinValEReal X amb F ≠ ⊤ ∧
      minimaxValEReal X amb F ≠ ⊥ ∧ minimaxValEReal X amb F ≠ ⊤ ∧
      (0 : EReal) ≤ minimaxValEReal X amb F - maximinValEReal X amb F ∧
      minimaxValEReal X amb F - maximinValEReal X amb F ≤ 2 * (ε : EReal) := by
  rcases isEpsSaddleOn_iff_forall.mp h with ⟨_, hxε, hPε, hP_le, hx_ge⟩
  set S : EReal := ⨆ Q ∈ amb, (F xε Q : EReal)
  set I : EReal := ⨅ y ∈ X, (F y Pε : EReal)
  have h2coe : 2 * (ε : EReal) = ((2 * ε : ℝ) : EReal) := by norm_cast
  have hS_ge : (F xε Pε : EReal) ≤ S := le_iSup₂_of_le Pε hPε le_rfl
  have hI_le : I ≤ (F xε Pε : EReal) := iInf₂_le xε hxε
  have hS_le : S ≤ ((F xε Pε + ε : ℝ) : EReal) :=
    iSup₂_le fun Q hQ ↦ EReal.coe_le_coe_iff.mpr (hP_le Q hQ)
  have hI_ge : ((F xε Pε - ε : ℝ) : EReal) ≤ I :=
    le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr (hx_ge y hy)
  have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_ge).ne'
  have hS_top : S ≠ ⊤ := (lt_of_le_of_lt hS_le (EReal.coe_lt_top _)).ne
  have hI_bot : I ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) hI_ge).ne'
  have hI_top : I ≠ ⊤ := (lt_of_le_of_lt hI_le (EReal.coe_lt_top _)).ne
  have hI_mm : I ≤ minimaxValEReal X amb F :=
    le_iInf₂ fun y hy ↦ (iInf₂_le y hy).trans (le_iSup₂_of_le Pε hPε le_rfl)
  have hmM_S : maximinValEReal X amb F ≤ S :=
    iSup₂_le fun Q hQ ↦ (iInf₂_le xε hxε).trans (le_iSup₂_of_le Q hQ le_rfl)
  have hmM_mm := maximinValEReal_le_minimaxValEReal X amb F
  have hmM_ge : I ≤ maximinValEReal X amb F := le_iSup₂_of_le Pε hPε le_rfl
  have hmm_le : minimaxValEReal X amb F ≤ S := iInf₂_le xε hxε
  have hmM_bot : maximinValEReal X amb F ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (hI_ge.trans hmM_ge)).ne'
  have hmM_top : maximinValEReal X amb F ≠ ⊤ :=
    (lt_of_le_of_lt (hmM_S.trans hS_le) (EReal.coe_lt_top _)).ne
  have hmm_bot : minimaxValEReal X amb F ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) (hI_ge.trans hI_mm)).ne'
  have hmm_top : minimaxValEReal X amb F ≠ ⊤ :=
    (lt_of_le_of_lt (hmm_le.trans hS_le) (EReal.coe_lt_top _)).ne
  have hS_I2 : S ≤ I + 2 * (ε : EReal) := by
    rw [h2coe]
    calc S ≤ ((F xε Pε + ε : ℝ) : EReal) := hS_le
      _ = ((F xε Pε - ε : ℝ) : EReal) + ((2 * ε : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
      _ ≤ I + ((2 * ε : ℝ) : EReal) := add_le_add hI_ge le_rfl
  have hleR : S.toReal ≤ I.toReal + 2 * ε := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hS_top hS_bot,
      EReal.coe_toReal hI_top hI_bot, ← h2coe]
    exact hS_I2
  have hS_sub : S - ((2 * ε : ℝ) : EReal) ≤ I := by
    rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hI_top hI_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have hgap_le : S - I ≤ 2 * (ε : EReal) := by
    rw [← EReal.coe_toReal hS_top hS_bot, ← EReal.coe_toReal hI_top hI_bot,
      ← EReal.coe_sub, h2coe, EReal.coe_le_coe_iff]
    linarith
  exact ⟨hS_I2.trans (add_le_add hI_mm le_rfl),
    by rw [h2coe]; exact (EReal.sub_le_sub hmM_S le_rfl).trans hS_sub,
    hS_bot, hS_top, hI_bot, hI_top,
    (EReal.sub_nonneg (.inl hS_top) (.inl hS_bot)).mpr (hI_le.trans hS_ge), hgap_le,
    hmM_bot, hmM_top, hmm_bot, hmm_top,
    (EReal.sub_nonneg (.inl hmm_top) (.inl hmm_bot)).mpr hmM_mm,
    (EReal.sub_le_sub hmm_le hmM_ge).trans hgap_le⟩

/-- **General `ε`-saddle minimax duality criterion** in `EReal`: `maximinValEReal X amb F =
minimaxValEReal X amb F` whenever either `ε`-saddle points exist for every `ε > 0` or the dual
objective `P ↦ ⨅ x ∈ X, (F x P : EReal)` is unbounded above on `amb`. -/
theorem maximinValEReal_eq_minimaxValEReal_of_forall_eps {X : Set E} {amb : Set M}
    {F : E → M → ℝ}
    (h : (∀ ε : ℝ, 0 < ε → ∃ xε ∈ X, ∃ Pε ∈ amb, IsEpsSaddleOn X amb F ε xε Pε) ∨
      ∀ r : ℝ, ∃ P ∈ amb, (r : EReal) < ⨅ x ∈ X, (F x P : EReal)) :
    maximinValEReal X amb F = minimaxValEReal X amb F := by
  rcases h with hε_all | hunb
  · have hε_bd : ∀ ε : ℝ, 0 < ε →
        maximinValEReal X amb F ≠ ⊥ ∧ maximinValEReal X amb F ≠ ⊤ ∧
        minimaxValEReal X amb F ≠ ⊥ ∧ minimaxValEReal X amb F ≠ ⊤ ∧
        (minimaxValEReal X amb F).toReal - (maximinValEReal X amb F).toReal ≤ 2 * ε := by
      intro ε hε
      obtain ⟨xε, _, Pε, _, hsad⟩ := hε_all ε hε
      obtain ⟨_, _, _, _, _, _, _, _, hmM_bot, hmM_top, hmm_bot, hmm_top, _, hgap⟩ :=
        isEpsSaddleOn_suboptimality hsad
      refine ⟨hmM_bot, hmM_top, hmm_bot, hmm_top, ?_⟩
      have h2coe : 2 * (ε : EReal) = ((2 * ε : ℝ) : EReal) := by norm_cast
      rw [← EReal.coe_toReal hmm_top hmm_bot, ← EReal.coe_toReal hmM_top hmM_bot,
        ← EReal.coe_sub, h2coe, EReal.coe_le_coe_iff] at hgap
      exact hgap
    obtain ⟨hmM_bot, hmM_top, hmm_bot, hmm_top, _⟩ := hε_bd 1 zero_lt_one
    have hle_real : (minimaxValEReal X amb F).toReal ≤ (maximinValEReal X amb F).toReal := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      linarith [(hε_bd (δ / 2) (half_pos hδ)).2.2.2.2]
    have hge_real : (maximinValEReal X amb F).toReal ≤ (minimaxValEReal X amb F).toReal :=
      EReal.toReal_le_toReal (maximinValEReal_le_minimaxValEReal X amb F) hmM_bot hmm_top
    rw [← EReal.coe_toReal hmM_top hmM_bot, ← EReal.coe_toReal hmm_top hmm_bot,
      EReal.coe_eq_coe_iff]
    exact le_antisymm hge_real hle_real
  · have hmM_top : maximinValEReal X amb F = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]
      intro r
      obtain ⟨P, hP, hr⟩ := hunb r
      exact hr.trans_le (le_iSup₂_of_le P hP le_rfl)
    have hmm_top : minimaxValEReal X amb F = ⊤ :=
      top_le_iff.mp (hmM_top ▸ maximinValEReal_le_minimaxValEReal X amb F)
    rw [hmM_top, hmm_top]

end EpsSaddle

/-! ### Noncompact Danskin smoothness of minimax envelopes -/

section DanskinSmooth

/-- Smoothness constant `C₂ + C₁ / (2 * α) * (C₁ + √(C₁ ^ 2 + 4 * α * C₂))` of the minimax
envelope `minimaxInfEnvelope X F`. -/
@[expose]
def danskinSmoothConst (α C₁ C₂ : ℝ) : ℝ :=
  C₂ + C₁ / (2 * α) * (C₁ + Real.sqrt (C₁ ^ 2 + 4 * α * C₂))

/-- Definitional unfolding of `danskinSmoothConst`. -/
theorem danskinSmoothConst_def (α C₁ C₂ : ℝ) :
    danskinSmoothConst α C₁ C₂ =
      C₂ + C₁ / (2 * α) * (C₁ + Real.sqrt (C₁ ^ 2 + 4 * α * C₂)) := rfl

/-- When `C₁ = 0`, `danskinSmoothConst α 0 C₂ = C₂`. -/
@[simp, grind =]
theorem danskinSmoothConst_zero_left (α C₂ : ℝ) : danskinSmoothConst α 0 C₂ = C₂ := by
  simp [danskinSmoothConst_def]

/-- When `C₂ = 0`, `0 < α`, and `0 ≤ C₁`, `danskinSmoothConst α C₁ 0 = C₁ ^ 2 / α`. -/
theorem danskinSmoothConst_zero_right {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 0 ≤ C₁) :
    danskinSmoothConst α C₁ 0 = C₁ ^ 2 / α := by
  rw [danskinSmoothConst_def, mul_zero, add_zero, Real.sqrt_sq hC₁, zero_add]
  field_simp; ring

/-- Nonnegativity of `danskinSmoothConst α C₁ C₂` for `0 ≤ α`, `0 ≤ C₁`, `0 ≤ C₂`. -/
theorem danskinSmoothConst_nonneg {α C₁ C₂ : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 ≤ danskinSmoothConst α C₁ C₂ := by
  rw [danskinSmoothConst_def]
  positivity

/-- Canonical minimizer selection for `x ↦ F x P` over `X`, returning `Classical.epsilon`
satisfying `x ∈ X ∧ IsMinOn (fun z ↦ F z P) X x`. Guarded by
`existsUnique_isMinOn_of_strongConvexOn` or `IsMinOn` hypotheses when used. -/
@[expose]
def minimaxArgmin {E M : Type*} [Nonempty E] (X : Set E) (F : E → M → ℝ) (P : M) : E :=
  Classical.epsilon fun x ↦ x ∈ X ∧ IsMinOn (fun z ↦ F z P) X x

/-- Definitional unfolding of `minimaxArgmin`. -/
theorem minimaxArgmin_def {E M : Type*} [Nonempty E] (X : Set E) (F : E → M → ℝ) (P : M) :
    minimaxArgmin X F P = Classical.epsilon fun x ↦ x ∈ X ∧ IsMinOn (fun z ↦ F z P) X x := rfl

/-- Singleton evaluation of `minimaxArgmin`. -/
@[simp, grind =]
theorem minimaxArgmin_singleton {E M : Type*} [Nonempty E] (x : E) (F : E → M → ℝ) (P : M) :
    minimaxArgmin {x} F P = x := by
  have hex : ∃ z, z ∈ ({x} : Set E) ∧ IsMinOn (fun w ↦ F w P) {x} z :=
    ⟨x, mem_singleton x, fun w hw ↦ by rcases hw with rfl; exact le_rfl⟩
  exact (Classical.epsilon_spec hex).1

/-- Minimax envelope `P ↦ sInf ((fun x ↦ F x P) '' X)`. Guarded by `BddBelow` or `IsMinOn`
hypotheses when evaluated. -/
@[expose]
def minimaxInfEnvelope {E M : Type*} (X : Set E) (F : E → M → ℝ) (P : M) : ℝ :=
  sInf ((fun x ↦ F x P) '' X)

/-- Definitional unfolding of `minimaxInfEnvelope`. -/
theorem minimaxInfEnvelope_def {E M : Type*} (X : Set E) (F : E → M → ℝ) (P : M) :
    minimaxInfEnvelope X F P = sInf ((fun x ↦ F x P) '' X) := rfl

/-- Singleton evaluation of `minimaxInfEnvelope`. -/
@[simp, grind =]
theorem minimaxInfEnvelope_singleton {E M : Type*} (x : E) (F : E → M → ℝ) (P : M) :
    minimaxInfEnvelope {x} F P = F x P := by
  simp [minimaxInfEnvelope_def]

/-- Pointwise upper bound `minimaxInfEnvelope X F P ≤ F x P` for `x ∈ X` under `BddBelow`. -/
theorem minimaxInfEnvelope_le_of_mem {E M : Type*} {X : Set E} {F : E → M → ℝ} {P : M}
    (hbdd : BddBelow ((fun x ↦ F x P) '' X)) {x : E} (hx : x ∈ X) :
    minimaxInfEnvelope X F P ≤ F x P :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- At any minimizer `x ∈ X` of `fun z ↦ F z P` on `X`, `minimaxInfEnvelope X F P = F x P`. -/
theorem minimaxInfEnvelope_eq_eval {E M : Type*} {X : Set E} {F : E → M → ℝ} {P : M}
    {x : E} (hx : x ∈ X) (hmin : IsMinOn (fun z ↦ F z P) X x) :
    minimaxInfEnvelope X F P = F x P := by
  refine le_antisymm (csInf_le ⟨F x P, ?_⟩ ⟨x, hx, rfl⟩) (le_csInf ⟨F x P, x, hx, rfl⟩ ?_)
  · rintro _ ⟨y, hy, rfl⟩; exact hmin hy
  · rintro _ ⟨y, hy, rfl⟩; exact hmin hy

/-- Under `X.Nonempty` and `BddBelow ((fun x ↦ F x P) '' X)`, coercing `minimaxInfEnvelope X F P` to
`EReal` equals `⨅ x ∈ X, (F x P : EReal)`. -/
theorem coe_minimaxInfEnvelope_eq_iInf {E M : Type*} {X : Set E} {F : E → M → ℝ} {P : M}
    (hX : X.Nonempty) (hbdd : BddBelow ((fun x ↦ F x P) '' X)) :
    (minimaxInfEnvelope X F P : EReal) = ⨅ x ∈ X, (F x P : EReal) :=
  ereal_coe_sInf_image hX hbdd

/-- When `∃ x ∈ X, IsMinOn (fun z ↦ F z P) X x`, `minimaxArgmin X F P ∈ X`. -/
theorem minimaxArgmin_mem_of_exists {E M : Type*} [Nonempty E] {X : Set E} {F : E → M → ℝ}
    {P : M} (h : ∃ x, x ∈ X ∧ IsMinOn (fun z ↦ F z P) X x) :
    minimaxArgmin X F P ∈ X :=
  (Classical.epsilon_spec h).1

/-- When `∃ x ∈ X, IsMinOn (fun z ↦ F z P) X x`, `minimaxArgmin X F P` minimizes
`fun z ↦ F z P` on `X`. -/
theorem isMinOn_minimaxArgmin_of_exists {E M : Type*} [Nonempty E] {X : Set E} {F : E → M → ℝ}
    {P : M} (h : ∃ x, x ∈ X ∧ IsMinOn (fun z ↦ F z P) X x) :
    IsMinOn (fun z ↦ F z P) X (minimaxArgmin X F P) :=
  (Classical.epsilon_spec h).2

/-- Uniqueness equation: if a unique minimizer exists and `x ∈ X` minimizes `fun z ↦ F z P` on `X`,
then `minimaxArgmin X F P = x`. -/
theorem minimaxArgmin_eq_of_isMinOn {E M : Type*} [Nonempty E] {X : Set E} {F : E → M → ℝ}
    {P : M} (h : ∃! u, u ∈ X ∧ IsMinOn (fun z ↦ F z P) X u) {x : E}
    (hx : x ∈ X) (hmin : IsMinOn (fun z ↦ F z P) X x) :
    minimaxArgmin X F P = x :=
  h.unique ⟨minimaxArgmin_mem_of_exists h.exists, isMinOn_minimaxArgmin_of_exists h.exists⟩
    ⟨hx, hmin⟩

/-- Evaluation identity relating `minimaxInfEnvelope` and `minimaxArgmin`. -/
theorem minimaxInfEnvelope_eq_eval_minimaxArgmin {E M : Type*} [Nonempty E] {X : Set E}
    {F : E → M → ℝ} {P : M} (h : ∃ x, x ∈ X ∧ IsMinOn (fun z ↦ F z P) X x) :
    minimaxInfEnvelope X F P = F (minimaxArgmin X F P) P :=
  minimaxInfEnvelope_eq_eval (minimaxArgmin_mem_of_exists h) (isMinOn_minimaxArgmin_of_exists h)

section StrongConvexBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order strong-convexity inequality `(α / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - df x (y - x)`
for a family of linear functionals `df x` on a convex set `X` implies `StrongConvexOn X α f`. -/
theorem strongConvexOn_of_firstOrder {X : Set E} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {α : ℝ}
    (hX : Convex ℝ X)
    (hfo : ∀ x ∈ X, ∀ y ∈ X, (α / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - df x (y - x)) :
    StrongConvexOn X α f := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz : z ∈ X := hX hx hy ha hb hab
  have h1 := hfo z hz x hx
  have h2 := hfo z hz y hy
  have hxz : x - z = b • (x - y) := by
    have : x = (a + b) • x := by rw [hab, one_smul]
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [← this]
      _ = b • (x - y) := by module
  have hyz : y - z = (-a) • (x - y) := by
    have : y = (a + b) • y := by rw [hab, one_smul]
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [← this]
      _ = (-a) • (x - y) := by module
  have hlin : a * df z (x - z) + b * df z (y - z) = 0 := by
    have hsum : a • (x - z) + b • (y - z) = 0 := by rw [hxz, hyz]; module
    calc a * df z (x - z) + b * df z (y - z)
        = df z (a • (x - z) + b • (y - z)) := by simp [map_add, map_smul, smul_eq_mul]
      _ = df z 0 := by rw [hsum]
      _ = 0 := map_zero _
  have hnorm1 : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  have hnorm2 : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_smul, norm_neg, Real.norm_of_nonneg ha, mul_pow]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlhs : a * ((α / 2) * ‖x - z‖ ^ 2) + b * ((α / 2) * ‖y - z‖ ^ 2) =
      a * b * (α / 2 * ‖x - y‖ ^ 2) := by
    rw [hnorm1, hnorm2]
    calc a * ((α / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) + b * ((α / 2) * (a ^ 2 * ‖x - y‖ ^ 2))
        = (a + b) * (a * b * (α / 2 * ‖x - y‖ ^ 2)) := by ring
      _ = a * b * (α / 2 * ‖x - y‖ ^ 2) := by rw [hab, one_mul]
  have hrhs : a * (f x - f z - df z (x - z)) + b * (f y - f z - df z (y - z)) =
      a * f x + b * f y - f z := by
    calc a * (f x - f z - df z (x - z)) + b * (f y - f z - df z (y - z))
        = a * f x + b * f y - (a + b) * f z - (a * df z (x - z) + b * df z (y - z)) := by ring
      _ = a * f x + b * f y - 1 * f z - 0 := by rw [hab, hlin]
      _ = a * f x + b * f y - f z := by ring
  rw [hlhs, hrhs] at hcomb
  simp only [smul_eq_mul]
  linarith

/-- Equivalence between `StrongConvexOn X α f` and the first-order tangent-paraboloid bound
when `f` has Fréchet derivative `df x` within `X` at every `x ∈ X`. -/
theorem strongConvexOn_iff_firstOrder_of_hasFDerivWithinAt {X : Set E} {f : E → ℝ}
    {df : E → E →L[ℝ] ℝ} {α : ℝ} (hX : Convex ℝ X)
    (hdf : ∀ x ∈ X, HasFDerivWithinAt f (df x) X x) :
    StrongConvexOn X α f ↔
      ∀ x ∈ X, ∀ y ∈ X, (α / 2) * ‖y - x‖ ^ 2 ≤ f y - f x - df x (y - x) := by
  refine ⟨fun h x hx y hy ↦ ?_,
    fun hfo ↦ strongConvexOn_of_firstOrder hX (df := fun x ↦ (df x).toLinearMap) hfo⟩
  linarith [h.add_add_le_of_hasFDerivWithinAt hx hy (hdf x hx)]

/-- Lower boundedness of a continuous `α`-strongly convex function (`0 < α`) on a convex set `X`. -/
theorem bddBelow_image_of_strongConvexOn {X : Set E} {α : ℝ} {f : E → ℝ}
    (hcont : ContinuousOn f X) (hf : StrongConvexOn X α f) (hα : 0 < α) :
    BddBelow (f '' X) := by
  obtain ⟨B, hB⟩ := bddAbove_image_of_strongConcaveOn hcont.neg (UniformConvexOn.neg hf) hα
  refine ⟨-B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hB ⟨x, hx, rfl⟩
  simp only [Pi.neg_apply] at this
  linarith

/-- Derivative-free quadratic growth `(α / 2) * ‖y - u‖ ^ 2 ≤ f y - f u` at any minimizer `u ∈ X`
of an `α`-strongly convex function `f`. -/
theorem half_mul_norm_sub_sq_le_sub_of_isMinOn_strongConvexOn {X : Set E} {α : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn X α f) {u y : E} (hmin : IsMinOn f X u) (hu : u ∈ X) (hy : y ∈ X) :
    (α / 2) * ‖y - u‖ ^ 2 ≤ f y - f u := by
  have h := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn (UniformConvexOn.neg hf)
    (fun w hw ↦ neg_le_neg_iff.mpr (hmin hw)) hu hy
  simp only [Pi.neg_apply] at h
  linarith

end StrongConvexBridge

section EnvelopeCalculus

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mix : M → M → ℝ → M} {X : Set E} {amb : Set M} {F : E → M → ℝ} {α C₁ C₂ : ℝ}

/-- Uniqueness, membership, optimality, and quadratic growth for `minimaxArgmin X F P`. -/
theorem minimaxArgmin_spec {P : M} (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ContinuousOn (fun x ↦ F x P) X) (hstrong : StrongConvexOn X α (fun x ↦ F x P))
    (hα : 0 < α) :
    minimaxArgmin X F P ∈ X ∧ IsMinOn (fun x ↦ F x P) X (minimaxArgmin X F P) ∧
      minimaxInfEnvelope X F P = F (minimaxArgmin X F P) P ∧
      ∀ y ∈ X, (α / 2) * ‖y - minimaxArgmin X F P‖ ^ 2 ≤
        F y P - F (minimaxArgmin X F P) P := by
  have huniq := existsUnique_isMinOn_of_strongConvexOn hXne hXclosed hcont hstrong hα
  have hmem := minimaxArgmin_mem_of_exists huniq.exists
  have hmin := isMinOn_minimaxArgmin_of_exists huniq.exists
  exact ⟨hmem, hmin, minimaxInfEnvelope_eq_eval hmem hmin, fun y hy ↦
    half_mul_norm_sub_sq_le_sub_of_isMinOn_strongConvexOn hstrong hmin hmem hy⟩

/-- Mixture-concavity of `minimaxInfEnvelope X F` over `(amb, mix)`. -/
theorem isConcaveOnMix_minimaxInfEnvelope (hmix : IsConvexMixOn mix amb)
    (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P)) :
    IsConcaveOnMix mix amb (minimaxInfEnvelope X F) := by
  intro P hP Q hQ t ht
  have hPt := hmix.mix_mem hP hQ ht
  obtain ⟨hmem_t, _, hval_t, _⟩ :=
    minimaxArgmin_spec hXne hXclosed (hcont _ hPt) (hstrong _ hPt) hα
  set xt := minimaxArgmin X F (mix P Q t)
  have hleP := minimaxInfEnvelope_le_of_mem
    (bddBelow_image_of_strongConvexOn (hcont P hP) (hstrong P hP) hα) hmem_t
  have hleQ := minimaxInfEnvelope_le_of_mem
    (bddBelow_image_of_strongConvexOn (hcont Q hQ) (hstrong Q hQ) hα) hmem_t
  calc (1 - t) * minimaxInfEnvelope X F P + t * minimaxInfEnvelope X F Q
      ≤ (1 - t) * F xt P + t * F xt Q :=
        add_le_add (mul_le_mul_of_nonneg_left hleP (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hleQ ht.1)
    _ ≤ F xt (mix P Q t) := hconc xt hmem_t P hP Q hQ t ht
    _ = minimaxInfEnvelope X F (mix P Q t) := hval_t.symm

/-- Segment Lipschitz stability of `minimaxArgmin X F`:
`‖minimaxArgmin X F (mix P Q γ) - minimaxArgmin X F P‖ ≤
γ / (2 * α) * (C₁ + √(C₁ ^ 2 + 4 * α * C₂))`. -/
theorem norm_minimaxArgmin_mix_sub_le (hmix : IsConvexMixOn mix amb)
    (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P))
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    ‖minimaxArgmin X F (mix P Q γ) - minimaxArgmin X F P‖ ≤
      γ / (2 * α) * (C₁ + Real.sqrt (C₁ ^ 2 + 4 * α * C₂)) := by
  have hPγ : mix P Q γ ∈ amb := hmix.mix_mem hP hQ hγ
  obtain ⟨hx₀, _, _, hgrow₀⟩ := minimaxArgmin_spec hXne hXclosed (hcont P hP) (hstrong P hP) hα
  obtain ⟨hxγ, _, _, hgrowγ⟩ :=
    minimaxArgmin_spec hXne hXclosed (hcont _ hPγ) (hstrong _ hPγ) hα
  set x₀ := minimaxArgmin X F P
  set xγ := minimaxArgmin X F (mix P Q γ)
  have hC₂ : 0 ≤ C₂ := (hG x₀ hx₀).nonneg
  have h1 := hgrow₀ xγ hxγ
  have h2 := hgrowγ x₀ hx₀
  rw [norm_sub_rev x₀ xγ] at h2
  have hd_γP := sub_le_mixtureDeriv_of_isConcaveOnMix (hconc xγ hxγ) hPγ hP
    ⟨_, (hG xγ hxγ).hasMixtureDerivAt hPγ hP⟩
  have hd_Pγ := sub_le_mixtureDeriv_of_isConcaveOnMix (hconc x₀ hx₀) hP hPγ
    ⟨_, (hG x₀ hx₀).hasMixtureDerivAt hP hPγ⟩
  have hspec := (hG xγ hxγ).spec hP hQ hγ
  have hhom₀ := mixtureDeriv_mix_right hmix hP hQ hγ ⟨_, (hG x₀ hx₀).hasMixtureDerivAt hP hQ⟩
  have hhomγ := mixtureDeriv_mix_right hmix hP hQ hγ ⟨_, (hG xγ hxγ).hasMixtureDerivAt hP hQ⟩
  have hlip_xy := hLip x₀ hx₀ xγ hxγ P hP Q hQ
  rw [norm_sub_rev x₀ xγ] at hlip_xy
  have hquad : α * ‖xγ - x₀‖ ^ 2 ≤ γ ^ 2 * C₂ + γ * C₁ * ‖xγ - x₀‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlip_xy hγ.1
    linarith
  set u : ℝ := ‖xγ - x₀‖
  set s : ℝ := Real.sqrt (C₁ ^ 2 + 4 * α * C₂)
  have hs_sq : s ^ 2 = C₁ ^ 2 + 4 * α * C₂ := Real.sq_sqrt (by positivity)
  have hsq_le : (2 * α * u - γ * C₁) ^ 2 ≤ (γ * s) ^ 2 := by
    have heq : (2 * α * u - γ * C₁) ^ 2 =
        4 * α * (α * u ^ 2 - γ * C₁ * u) + γ ^ 2 * C₁ ^ 2 := by ring
    have h4α : 4 * α * (α * u ^ 2 - γ * C₁ * u) ≤ 4 * α * (γ ^ 2 * C₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [heq, mul_pow, hs_sq]; linarith
  have habs := (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hγ.1 (Real.sqrt_nonneg _))).2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

private lemma envelope_curv_aux (hmix : IsConvexMixOn mix amb)
    (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    let x₀ := minimaxArgmin X F P
    let xγ := minimaxArgmin X F (mix P Q γ)
    mixtureDeriv mix (fun R' ↦ F xγ R') (mix P Q γ) P +
        mixtureDeriv mix (fun R' ↦ F x₀ R') P (mix P Q γ) ≤
      γ ^ 2 * danskinSmoothConst α C₁ C₂ ∧
      γ * mixtureDeriv mix (fun R' ↦ F x₀ R') P Q +
          mixtureDeriv mix (fun R' ↦ F xγ R') (mix P Q γ) P ≤
        γ ^ 2 * danskinSmoothConst α C₁ C₂ := by
  have hPγ : mix P Q γ ∈ amb := hmix.mix_mem hP hQ hγ
  obtain ⟨hx₀, _, _, _⟩ := minimaxArgmin_spec hXne hXclosed (hcont P hP) (hstrong P hP) hα
  obtain ⟨hxγ, _, _, _⟩ := minimaxArgmin_spec hXne hXclosed (hcont _ hPγ) (hstrong _ hPγ) hα
  set x₀ := minimaxArgmin X F P
  set xγ := minimaxArgmin X F (mix P Q γ)
  have hspec := (hG xγ hxγ).spec hP hQ hγ
  have hhom₀ := mixtureDeriv_mix_right hmix hP hQ hγ ⟨_, (hG x₀ hx₀).hasMixtureDerivAt hP hQ⟩
  have hhomγ := mixtureDeriv_mix_right hmix hP hQ hγ ⟨_, (hG xγ hxγ).hasMixtureDerivAt hP hQ⟩
  have hlip_xy := hLip x₀ hx₀ xγ hxγ P hP Q hQ
  have hstab := norm_minimaxArgmin_mix_sub_le hmix hXne hXclosed hcont hstrong hα hconc hG hLip
    hP hQ hγ
  rw [norm_sub_rev x₀ xγ] at hlip_xy
  have hC₁_stab : C₁ * ‖xγ - x₀‖ ≤
      γ * (C₁ / (2 * α) * (C₁ + Real.sqrt (C₁ ^ 2 + 4 * α * C₂))) := by
    have hm := mul_le_mul_of_nonneg_left hstab hC₁
    refine hm.trans_eq ?_; ring
  have hγ_lip : γ * mixtureDeriv mix (fun R' ↦ F x₀ R') P Q -
      γ * mixtureDeriv mix (fun R' ↦ F xγ R') P Q ≤ γ * (C₁ * ‖xγ - x₀‖) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hlip_xy hγ.1
  have hγ_C₁ : γ * (C₁ * ‖xγ - x₀‖) ≤
      γ ^ 2 * (C₁ / (2 * α) * (C₁ + Real.sqrt (C₁ ^ 2 + 4 * α * C₂))) := by
    have := mul_le_mul_of_nonneg_left hC₁_stab hγ.1
    refine this.trans_eq ?_; ring
  have hCR : γ ^ 2 * danskinSmoothConst α C₁ C₂ =
      γ ^ 2 * C₂ + γ ^ 2 * (C₁ / (2 * α) * (C₁ + Real.sqrt (C₁ ^ 2 + 4 * α * C₂))) := by
    rw [danskinSmoothConst_def]; ring
  exact ⟨by linarith, by linarith⟩

/-- Noncompact Danskin mixture directional derivative:
`HasMixtureDerivAt mix (minimaxInfEnvelope X F) P Q` equals
`mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F P) R') P Q`. -/
theorem hasMixtureDerivAt_minimaxInfEnvelope (hmix : IsConvexMixOn mix amb)
    (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) :
    HasMixtureDerivAt mix (minimaxInfEnvelope X F) P Q
      (mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F P) R') P Q) := by
  obtain ⟨hx₀, _, hval₀, _⟩ := minimaxArgmin_spec hXne hXclosed (hcont P hP) (hstrong P hP) hα
  set x₀ := minimaxArgmin X F P
  set d := mixtureDeriv mix (fun R' ↦ F x₀ R') P Q
  set C_R := danskinSmoothConst α C₁ C₂
  have hd_tend : Tendsto (fun γ : ℝ ↦ (F x₀ (mix P Q γ) - F x₀ P) / γ) (𝓝[>] 0) (𝓝 d) :=
    (hG x₀ hx₀).hasMixtureDerivAt hP hQ
  have hl_tend : Tendsto (fun γ : ℝ ↦ d - γ * C_R) (𝓝[>] 0) (𝓝 d) := by
    have h0 : Tendsto (fun γ : ℝ ↦ d - γ * C_R) (𝓝 (0 : ℝ)) (𝓝 (d - 0 * C_R)) :=
      tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)
    simpa only [zero_mul, sub_zero] using h0.mono_left nhdsWithin_le_nhds
  have hle_top : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      (minimaxInfEnvelope X F (mix P Q γ) - minimaxInfEnvelope X F P) / γ ≤
        (F x₀ (mix P Q γ) - F x₀ P) / γ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hPγ : mix P Q γ ∈ amb := hmix.mix_mem hP hQ ⟨hγ.1.le, hγ.2.le⟩
    have hle := minimaxInfEnvelope_le_of_mem
      (bddBelow_image_of_strongConvexOn (hcont _ hPγ) (hstrong _ hPγ) hα) hx₀
    exact div_le_div_of_nonneg_right (by linarith) hγ.1.le
  have hle_bot : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      d - γ * C_R ≤ (minimaxInfEnvelope X F (mix P Q γ) - minimaxInfEnvelope X F P) / γ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with γ hγ
    have hPγ : mix P Q γ ∈ amb := hmix.mix_mem hP hQ ⟨hγ.1.le, hγ.2.le⟩
    obtain ⟨hxγ, _, hvalγ, _⟩ :=
      minimaxArgmin_spec hXne hXclosed (hcont _ hPγ) (hstrong _ hPγ) hα
    set xγ := minimaxArgmin X F (mix P Q γ)
    have hle_P := minimaxInfEnvelope_le_of_mem
      (bddBelow_image_of_strongConvexOn (hcont P hP) (hstrong P hP) hα) hxγ
    have hd_γP := sub_le_mixtureDeriv_of_isConcaveOnMix (hconc xγ hxγ) hPγ hP
      ⟨_, (hG xγ hxγ).hasMixtureDerivAt hPγ hP⟩
    have haux := (envelope_curv_aux hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip
      hP hQ ⟨hγ.1.le, hγ.2.le⟩).2
    dsimp only [d, C_R, x₀, xγ] at *
    rw [le_div_iff₀ hγ.1]
    linarith [show (mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F P) R') P Q -
      γ * danskinSmoothConst α C₁ C₂) * γ =
      γ * mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F P) R') P Q -
        γ ^ 2 * danskinSmoothConst α C₁ C₂ by ring]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl_tend hd_tend hle_bot hle_top

/-- Canonical `mixtureDeriv` evaluation of `minimaxInfEnvelope X F`. -/
theorem mixtureDeriv_minimaxInfEnvelope (hmix : IsConvexMixOn mix amb)
    (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {P Q : M} (hP : P ∈ amb) (hQ : Q ∈ amb) :
    mixtureDeriv mix (minimaxInfEnvelope X F) P Q =
      mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F P) R') P Q :=
  (hasMixtureDerivAt_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip hP hQ
    ).mixtureDeriv_eq

/-- Norm-free `G`-smoothness of `minimaxInfEnvelope X F` with constant
`danskinSmoothConst α C₁ C₂`. -/
theorem hasGSmoothOn_minimaxInfEnvelope (hmix : IsConvexMixOn mix amb)
    (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖) :
    HasGSmoothOn mix amb (danskinSmoothConst α C₁ C₂) (minimaxInfEnvelope X F) := by
  have hXne' := hXne; rcases hXne' with ⟨x_ref, hx_ref⟩
  refine ⟨danskinSmoothConst_nonneg hα.le hC₁ (hG x_ref hx_ref).nonneg, fun P hP Q hQ ↦
    ⟨_, hasMixtureDerivAt_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG
      hC₁ hLip hP hQ⟩, fun P hP Q hQ γ hγ ↦ ?_⟩
  have hPγ : mix P Q γ ∈ amb := hmix.mix_mem hP hQ hγ
  rw [mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip hPγ hP,
    mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip hP hPγ]
  exact (envelope_curv_aux hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip hP hQ hγ).1

end EnvelopeCalculus

end DanskinSmooth

/-! ### Strong minimax duality and `O(1 / ε)` saddle-point computation -/

section NDROConvergence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mix : M → M → ℝ → M} {X : Set E} {amb : Set M} {F : E → M → ℝ} {α C₁ C₂ : ℝ}

/-- Converting a partial-derivative `δ`-inexact oracle condition on
`fun R' ↦ F (minimaxArgmin X F (P k)) R'` into `IsInexactMixtureFWSeqOn` for
`minimaxInfEnvelope X F`. -/
theorem isInexactMixtureFWSeqOn_minimaxInfEnvelope_of_partial_oracle
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {C δ : ℝ} {step : ℕ → ℝ} {P Q : ℕ → M}
    (hδ : 0 ≤ δ) (hP : ∀ k, P k ∈ amb) (hQ : ∀ k, Q k ∈ amb)
    (hstep : ∀ k, P (k + 1) = mix (P k) (Q k) (step k))
    (horacle : ∀ k, ∀ Q' ∈ amb,
      mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F (P k)) R') (P k) Q' ≤
        step k * δ * C +
          mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F (P k)) R') (P k) (Q k)) :
    IsInexactMixtureFWSeqOn mix amb (minimaxInfEnvelope X F) C δ step P Q := by
  refine ⟨hδ, hP, hQ, hstep, fun k Q' hQ' ↦ ?_⟩
  rw [mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip
      (hP k) hQ',
    mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip
      (hP k) (hQ k)]
  exact horacle k Q' hQ'

/-- **Existence of an inexact mixture Frank–Wolfe sequence** for `minimaxInfEnvelope X F` whenever
`0 < δ`, `danskinSmoothConst α C₁ C₂ ≤ Ctilde`, `0 < Ctilde`,
`BddAbove (minimaxInfEnvelope X F '' amb)`, and `∀ k, step k ∈ Ioc (0 : ℝ) 1`. -/
theorem exists_inexactMixtureFWSeqOn_minimaxInfEnvelope
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {Ctilde δ : ℝ} (hC_le : danskinSmoothConst α C₁ C₂ ≤ Ctilde) (hC_pos : 0 < Ctilde)
    (hδ : 0 < δ) (hbdd : BddAbove (minimaxInfEnvelope X F '' amb))
    {P₀ : M} (hP₀ : P₀ ∈ amb) {step : ℕ → ℝ} (hstep_mem : ∀ k, step k ∈ Ioc (0 : ℝ) 1) :
    ∃ P Q : ℕ → M, P 0 = P₀ ∧
      IsInexactMixtureFWSeqOn mix amb (minimaxInfEnvelope X F) Ctilde δ step P Q := by
  have hR_conc := isConcaveOnMix_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc
  have hR_G := (hasGSmoothOn_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG
    hC₁ hLip).mono hC_le
  have hex_step : ∀ k (P' : M), P' ∈ amb → ∃ Q' ∈ amb, ∀ Q'' ∈ amb,
      mixtureDeriv mix (minimaxInfEnvelope X F) P' Q'' ≤
        step k * δ * Ctilde + mixtureDeriv mix (minimaxInfEnvelope X F) P' Q' := by
    intro k P' hP'
    have hbdd_d := bddAbove_mixtureDeriv_of_hasGSmoothOn hmix hR_conc hR_G hbdd hP'
    set S := sSup ((fun Q'' ↦ mixtureDeriv mix (minimaxInfEnvelope X F) P' Q'') '' amb)
    have hslack : 0 < step k * δ * Ctilde := mul_pos (mul_pos (hstep_mem k).1 hδ) hC_pos
    obtain ⟨_, ⟨Q', hQ', rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨P', hP'⟩) (sub_lt_self S hslack)
    refine ⟨Q', hQ', fun Q'' hQ'' ↦ ?_⟩
    linarith [le_csSup hbdd_d (mem_image_of_mem _ hQ'')]
  let chooseQ : ℕ → M → M := fun k P' ↦
    @dite M (P' ∈ amb) (Classical.propDecidable _)
      (fun hP' ↦ Classical.choose (hex_step k P' hP')) (fun _ ↦ P₀)
  let P : ℕ → M := Nat.rec P₀ (fun k Pk ↦ mix Pk (chooseQ k Pk) (step k))
  let Q : ℕ → M := fun k ↦ chooseQ k (P k)
  have hP_mem : ∀ k, P k ∈ amb := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      have hQk : Q k ∈ amb := by
        dsimp [Q, chooseQ]; rw [dite_eq_left ih]
        exact (Classical.choose_spec (hex_step k (P k) ih)).1
      exact hmix.mix_mem ih hQk ⟨(hstep_mem k).1.le, (hstep_mem k).2⟩
  refine ⟨P, Q, rfl, hδ.le, hP_mem, fun k ↦ ?_, fun _ ↦ rfl, fun k Q' hQ' ↦ ?_⟩
  · dsimp [Q, chooseQ]; rw [dite_eq_left (hP_mem k)]
    exact (Classical.choose_spec (hex_step k (P k) (hP_mem k))).1
  · dsimp [Q, chooseQ]; rw [dite_eq_left (hP_mem k)]
    exact (Classical.choose_spec (hex_step k (P k) (hP_mem k))).2 Q' hQ'

/-- **Observable `ε`-saddle certificate** for any iterate `k ≥ twoRegimeHorizon Ctilde δ ε` of
a `δ`-inexact mixture Frank–Wolfe sequence on `minimaxInfEnvelope X F` passing the observable check
`mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F (P k)) R') (P k) (Q k) ≤
ε * (2 + 2 * δ) / (2 + 3 * δ)`. -/
theorem isEpsSaddleOn_of_twoRegimeHorizon_gap_le
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {Ctilde δ ε : ℝ} (hC_le : danskinSmoothConst α C₁ C₂ ≤ Ctilde) (hε : 0 < ε) {P Q : ℕ → M}
    (hseq : IsInexactMixtureFWSeqOn mix amb (minimaxInfEnvelope X F) Ctilde δ
      (twoRegimeStepSize (twoRegimeHorizon Ctilde δ ε)) P Q)
    (hbdd : BddAbove (minimaxInfEnvelope X F '' amb)) {k : ℕ} (hk : twoRegimeHorizon Ctilde δ ε ≤ k)
    (hgap : mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F (P k)) R') (P k) (Q k) ≤
      ε * (2 + 2 * δ) / (2 + 3 * δ)) :
    IsEpsSaddleOn X amb F ε (minimaxArgmin X F (P k)) (P k) := by
  have hR_conc := isConcaveOnMix_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc
  have hR_G := (hasGSmoothOn_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG
    hC₁ hLip).mono hC_le
  have hgap_R : mixtureDeriv mix (minimaxInfEnvelope X F) (P k) (Q k) ≤
      ε * (2 + 2 * δ) / (2 + 3 * δ) := by
    rw [mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip
      (hseq.mem_P k) (hseq.mem_Q k)]
    exact hgap
  have hsub := sub_le_eps_of_twoRegimeHorizon_gap_le hR_conc hR_G hε hseq hbdd hk hgap_R
  obtain ⟨hxk, hmink, _, _⟩ :=
    minimaxArgmin_spec hXne hXclosed (hcont (P k) (hseq.mem_P k)) (hstrong (P k) (hseq.mem_P k)) hα
  refine isEpsSaddleOn_iff_forall.mpr ⟨hε.le, hxk, hseq.mem_P k, fun Q' hQ' ↦ ?_, fun x hx ↦ ?_⟩
  · have hderiv_le : mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F (P k)) R') (P k) Q' ≤ ε := by
      rw [← mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip
        (hseq.mem_P k) hQ']
      exact (hseq.le_sSup_mixtureDeriv k hQ').trans hsub.2
    have hconc_Q := sub_le_mixtureDeriv_of_isConcaveOnMix (hconc _ hxk) (hseq.mem_P k) hQ'
      ⟨_, (hG _ hxk).hasMixtureDerivAt (hseq.mem_P k) hQ'⟩
    linarith
  · have hle : F (minimaxArgmin X F (P k)) (P k) ≤ F x (P k) := hmink hx
    linarith [hε.le]

/-- **A posteriori `O(1 / ε)` saddle-point computation**: any `δ`-inexact two-regime sequence
for `minimaxInfEnvelope X F` with horizon `K := twoRegimeHorizon Ctilde δ ε`
(`danskinSmoothConst ≤ Ctilde`, `0 < ε`) hits an iterate `k ∈ Finset.Icc K (2 * K + 1)`
passing the observable check and yielding
`IsEpsSaddleOn X amb F ε (minimaxArgmin X F (P k)) (P k)`. -/
theorem exists_epsSaddleOn_of_twoRegimeHorizon
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    {Ctilde δ ε : ℝ} (hC_le : danskinSmoothConst α C₁ C₂ ≤ Ctilde) (hε : 0 < ε) {P Q : ℕ → M}
    (hseq : IsInexactMixtureFWSeqOn mix amb (minimaxInfEnvelope X F) Ctilde δ
      (twoRegimeStepSize (twoRegimeHorizon Ctilde δ ε)) P Q)
    (hbdd : BddAbove (minimaxInfEnvelope X F '' amb)) :
    ∃ k ∈ Finset.Icc (twoRegimeHorizon Ctilde δ ε) (2 * twoRegimeHorizon Ctilde δ ε + 1),
      mixtureDeriv mix (fun R' ↦ F (minimaxArgmin X F (P k)) R') (P k) (Q k) ≤
          ε * (2 + 2 * δ) / (2 + 3 * δ) ∧
        IsEpsSaddleOn X amb F ε (minimaxArgmin X F (P k)) (P k) := by
  have hR_conc := isConcaveOnMix_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc
  have hR_G := (hasGSmoothOn_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG
    hC₁ hLip).mono hC_le
  obtain ⟨k, hk_mem, _, hk_obs⟩ :=
    exists_eps_gap_of_twoRegimeHorizon hmix hR_conc hR_G hε hseq
  rw [mixtureDeriv_minimaxInfEnvelope hmix hXne hXclosed hcont hstrong hα hconc hG hC₁ hLip
    (hseq.mem_P k) (hseq.mem_Q k)] at hk_obs
  exact ⟨k, hk_mem, hk_obs, isEpsSaddleOn_of_twoRegimeHorizon_gap_le hmix hXne hXclosed hcont
    hstrong hα hconc hG hC₁ hLip hC_le hε hseq hbdd (Finset.mem_Icc.1 hk_mem).1 hk_obs⟩

/-- Existence of an `ε`-saddle point under the noncompact Danskin hypotheses whenever
`amb.Nonempty` and `BddAbove (minimaxInfEnvelope X F '' amb)`. -/
theorem exists_epsSaddleOn_of_danskin
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hamb_ne : amb.Nonempty) (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    (hbdd : BddAbove (minimaxInfEnvelope X F '' amb)) {ε : ℝ} (hε : 0 < ε) :
    ∃ xε ∈ X, ∃ Pε ∈ amb, IsEpsSaddleOn X amb F ε xε Pε := by
  obtain ⟨P₀, hP₀⟩ := hamb_ne
  set Ctilde := max (danskinSmoothConst α C₁ C₂) 1
  obtain ⟨P, Q, _, hseq⟩ := exists_inexactMixtureFWSeqOn_minimaxInfEnvelope hmix hXne hXclosed hcont
    hstrong hα hconc hG hC₁ hLip (le_max_left _ _)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) zero_lt_one hbdd hP₀
    fun k ↦ twoRegimeStepSize_mem_Ioc (twoRegimeHorizon Ctilde 1 ε) k
  obtain ⟨k, _, _, hsad⟩ := exists_epsSaddleOn_of_twoRegimeHorizon hmix hXne hXclosed hcont
    hstrong hα hconc hG hC₁ hLip (le_max_left _ _) hε hseq hbdd
  exact ⟨minimaxArgmin X F (P k), hsad.mem_fst, P k, hsad.mem_snd, hsad⟩

omit [CompleteSpace E] in
/-- Sufficient condition for `BddAbove (minimaxInfEnvelope X F '' amb)`: some `x₀ ∈ X` has
`BddAbove ((fun P ↦ F x₀ P) '' amb)`. -/
theorem bddAbove_minimaxInfEnvelope_of_exists_bddAbove
    (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    {x₀ : E} (hx₀ : x₀ ∈ X) (hbdd : BddAbove ((fun P ↦ F x₀ P) '' amb)) :
    BddAbove (minimaxInfEnvelope X F '' amb) := by
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hbddP := bddBelow_image_of_strongConvexOn (hcont P hP) (hstrong P hP) hα
  exact (minimaxInfEnvelope_le_of_mem hbddP hx₀).trans (hB ⟨P, hP, rfl⟩)

/-- **Unconditional strong minimax duality in `EReal`** under the noncompact Danskin hypotheses
(including the `+∞ = +∞` case when `minimaxInfEnvelope X F` is unbounded above on `amb`). -/
theorem maximinValEReal_eq_minimaxValEReal_of_danskin
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hamb_ne : amb.Nonempty) (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖) :
    maximinValEReal X amb F = minimaxValEReal X amb F := by
  refine maximinValEReal_eq_minimaxValEReal_of_forall_eps ?_
  by_cases hbdd : BddAbove (minimaxInfEnvelope X F '' amb)
  · exact Or.inl fun ε hε ↦ exists_epsSaddleOn_of_danskin hmix hXne hXclosed hamb_ne hcont hstrong
      hα hconc hG hC₁ hLip hbdd hε
  · refine Or.inr fun r ↦ ?_
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨_, ⟨P, hP, rfl⟩, hr⟩ := hbdd r
    have hbddP := bddBelow_image_of_strongConvexOn (hcont P hP) (hstrong P hP) hα
    exact ⟨P, hP, (EReal.coe_lt_coe_iff.mpr hr).trans_eq
      (coe_minimaxInfEnvelope_eq_iInf hXne hbddP)⟩

/-- Guarded real-valued `GameTheory` strong minimax equality under the noncompact Danskin
hypotheses when every row slice `P ↦ F x P` is bounded above on `amb`. -/
theorem maximinValue_eq_minimaxValue_of_danskin
    (hmix : IsConvexMixOn mix amb) (hXne : X.Nonempty) (hXclosed : IsClosed X)
    (hamb_ne : amb.Nonempty) (hcont : ∀ P ∈ amb, ContinuousOn (fun x ↦ F x P) X)
    (hstrong : ∀ P ∈ amb, StrongConvexOn X α (fun x ↦ F x P)) (hα : 0 < α)
    (hconc : ∀ x ∈ X, IsConcaveOnMix mix amb (fun P ↦ F x P))
    (hG : ∀ x ∈ X, HasGSmoothOn mix amb C₂ (fun P ↦ F x P)) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x ∈ X, ∀ y ∈ X, ∀ P ∈ amb, ∀ Q ∈ amb,
      mixtureDeriv mix (fun R' ↦ F x R') P Q -
        mixtureDeriv mix (fun R' ↦ F y R') P Q ≤ C₁ * ‖x - y‖)
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun P ↦ F x P) '' amb)) :
    GameTheory.maximinValue X amb F = GameTheory.minimaxValue X amb F := by
  have hbdd_below : ∀ P ∈ amb, BddBelow ((fun x ↦ F x P) '' X) :=
    fun P hP ↦ bddBelow_image_of_strongConvexOn (hcont P hP) (hstrong P hP) hα
  obtain ⟨hmM, hmm⟩ := coe_maximin_minimaxValue_eq_ereal hXne hamb_ne hbdd_below hbdd_above
  exact EReal.coe_eq_coe_iff.mp (hmM.trans
    ((maximinValEReal_eq_minimaxValEReal_of_danskin hmix hXne hXclosed hamb_ne hcont hstrong
      hα hconc hG hC₁ hLip).trans hmm.symm))

end NDROConvergence

/-! ### `IsEpsSaddleOn` separation and negative witnesses -/

section Witnesses

/-- Strict `ε`-saddle separation witness: for `F x P = x ^ 2 / 2 - x * P` on
`Set.univ × Set.Icc (0 : ℝ) 1`, `(0, 0)` is a `0`-saddle point, whereas `(1, 0)` is a
`(1 / 2)`-saddle point (`IsEpsSaddleOn`) that strictly fails `IsSaddlePointOn` (and
`IsEpsSaddleOn ... 0`). -/
theorem exists_isEpsSaddleOn_and_not_isSaddlePointOn :
    let X : Set ℝ := Set.univ
    let amb : Set ℝ := Set.Icc (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ := fun x P ↦ x ^ 2 / 2 - x * P
    IsSaddlePointOn X amb F 0 0 ∧
      IsEpsSaddleOn X amb F (1 / 2) 1 0 ∧
      ¬ IsSaddlePointOn X amb F 1 0 ∧
      ¬ IsEpsSaddleOn X amb F 0 1 0 := by
  intro X amb F
  have hsad0 : IsEpsSaddleOn X amb F 0 0 0 := by
    rw [isEpsSaddleOn_iff_forall]
    refine ⟨le_rfl, mem_univ _, ⟨le_rfl, zero_le_one⟩, fun P _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp [F]
    · simp only [F, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        mul_zero]
      positivity
  have hsad_half : IsEpsSaddleOn X amb F (1 / 2) 1 0 := by
    rw [isEpsSaddleOn_iff_forall]
    refine ⟨by norm_num, mem_univ _, ⟨le_rfl, zero_le_one⟩, fun P hP ↦ ?_, fun x _ ↦ ?_⟩
    · simp only [F]
      linarith [hP.1]
    · simp only [F, one_pow, mul_zero, sub_zero]
      linarith [sq_nonneg x]
  have hnot0 : ¬ IsSaddlePointOn X amb F 1 0 := by
    intro h
    have := h (0 : ℝ) (mem_univ _) (0 : ℝ) ⟨le_rfl, zero_le_one⟩
    norm_num [F] at this
  exact ⟨hsad0.isSaddlePointOn_zero, hsad_half, hnot0, fun h ↦ hnot0 h.isSaddlePointOn_zero⟩

/-- Negative `IsEpsSaddleOn` witness: for `F x P = x ^ 2 / 2 - x * P` on
`Set.univ × Set.Icc (0 : ℝ) 1`, `(1, 1)` fails `IsEpsSaddleOn ... (1 / 4)` because
`F 1 0 = 1 / 2 > -1 / 2 + 1 / 4 = F 1 1 + 1 / 4`. -/
private theorem not_isEpsSaddleOn_witness :
    ¬ IsEpsSaddleOn (Set.univ : Set ℝ) (Set.Icc (0 : ℝ) 1)
      (fun x P ↦ x ^ 2 / 2 - x * P) (1 / 4) 1 1 := by
  rw [isEpsSaddleOn_iff_forall]
  rintro ⟨_, _, _, hP, _⟩
  have h0 := hP 0 ⟨le_rfl, zero_le_one⟩
  norm_num at h0

end Witnesses

end PaperLib.Optimization

end
