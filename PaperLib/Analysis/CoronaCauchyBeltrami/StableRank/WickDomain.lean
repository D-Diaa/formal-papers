/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickPacking

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Carleson Domain Construction (Lemma G)

This module proves Lemma G (`exists_carlesonDomain`): given a holomorphic function `f` on
`ball 0 R` (`1 < R`) bounded by `1` on `closedBall 0 1` and nonvanishing on `sphere 0 1`, we
construct a finite-depth refined polar grid `CarlesonDomain δ f (domainCarlesonConst δ)
(coarseCarlesonConst δ)` separating `{‖f‖ < epsLo δ}` from `{‖f‖ ≥ alphaHi δ}` with universal
`δ`-only Carleson packing constants:

1. **Alternating Stopping-Time Generations** (`bGen`, `wGen`, `B_W_all_carleson_packing`):
   combines Littlewood–Paley sharp-tile packing
   (`PaperLib.Complex.WickTiles.sharp_carleson_packing`) with vertical escape decay
   (`WickEscape.vertical_escape_measure_bound`) to pack all black and white stopping-time tiles
   across generations.
2. **Coarse Sawtooth Boundary Packing** (`coarseBdy_carleson_packing`): decomposes the coarse
   boundary layer `C_∂` into five Carleson-packed families using the packing algebra in
   `WickPacking`.
3. **Refined Domain Construction** (`exists_carlesonDomain`): refines sharp tiles and the inner
   annulus at cell resolution `1 / refN δ` and packs the refined boundary layer `B_∂` and
   extruded level-`K₀` boundary.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MeasureTheory Real Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace Complex.WickDomain

open Complex.WickDbar Complex.WickCarleson Complex.WickDyadic
open PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickEscape
open PaperLib.Complex.WickTiles Complex.WickPacking

/-! ### Section 1: Alternating Stopping-Time Generations `(bGen k, wGen k)` -/

/-- A coarse tile is *small* if `‖f‖` dips below `(5/4) * epsLo δ` somewhere on it. -/
def isSmall (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  ∃ z ∈ T.toSet, ‖f z‖ < (5 / 4) * epsLo δ

/-- A coarse tile is *large* if `‖f‖` reaches `(3/4) * alphaHi δ` somewhere on it. -/
def isLarge (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  ∃ z ∈ T.toSet, (3 / 4) * alphaHi δ ≤ ‖f z‖

lemma isSharp_of_isSmall_and_isLarge {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hs : isSmall δ f T) (hl : isLarge δ f T) :
    isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T := by
  refine ⟨hs, ?_⟩
  rcases hl with ⟨w, hw, hfw⟩
  have hmid := alphaMid_le_half_alphaHi hδ0 hδ1
  exact ⟨w, hw, le_trans (by linarith [alphaHi_pos hδ0]) hfw⟩

/-- Alternating stopping-time generation predicates `(bGen k, wGen k)`. -/
def genPair (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) :
    ℕ → (CoarseTile → Prop) × (CoarseTile → Prop)
  | 0 =>
    let B₀ : CoarseTile → Prop := fun T ↦
      T.valid K₀ ∧ isSmall δ f T ∧
        ∀ T', T'.valid K₀ → strictSubTile T T' → ¬ isSmall δ f T'
    let W₀ : CoarseTile → Prop := fun T ↦
      T.valid K₀ ∧ isLarge δ f T ∧
        ∃ T₀, B₀ T₀ ∧ strictSubTile T T₀ ∧
          ∀ T', T'.valid K₀ → strictSubTile T T' → strictSubTile T' T₀ → ¬ isLarge δ f T'
    (B₀, W₀)
  | k + 1 =>
    let prevW := (genPair K₀ δ f k).2
    let Bk : CoarseTile → Prop := fun T ↦
      T.valid K₀ ∧ isSmall δ f T ∧
        ∃ T₁, prevW T₁ ∧ strictSubTile T T₁ ∧
          ∀ T', T'.valid K₀ → strictSubTile T T' → strictSubTile T' T₁ → ¬ isSmall δ f T'
    let Wk : CoarseTile → Prop := fun T ↦
      T.valid K₀ ∧ isLarge δ f T ∧
        ∃ T₀, Bk T₀ ∧ strictSubTile T T₀ ∧
          ∀ T', T'.valid K₀ → strictSubTile T T' → strictSubTile T' T₀ → ¬ isLarge δ f T'
    (Bk, Wk)

/-- Generation-`k` black (small) stopping-time tiles. -/
def bGen (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (k : ℕ) (T : CoarseTile) : Prop :=
  (genPair K₀ δ f k).1 T

/-- Generation-`k` white (large) stopping-time tiles. -/
def wGen (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (k : ℕ) (T : CoarseTile) : Prop :=
  (genPair K₀ δ f k).2 T

lemma B_gen_valid {K₀ k : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (h : bGen K₀ δ f k T) : T.valid K₀ := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1

lemma B_gen_isSmall {K₀ k : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (h : bGen K₀ δ f k T) : isSmall δ f T := by
  cases k with
  | zero => exact h.2.1
  | succ k => exact h.2.1

lemma W_gen_valid {K₀ k : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (h : wGen K₀ δ f k T) : T.valid K₀ := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1

lemma W_gen_isLarge {K₀ k : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (h : wGen K₀ δ f k T) : isLarge δ f T := by
  cases k with
  | zero => exact h.2.1
  | succ k => exact h.2.1

lemma W_gen_spec {K₀ k : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (h : wGen K₀ δ f k T) :
    ∃ T₀, bGen K₀ δ f k T₀ ∧ strictSubTile T T₀ ∧
      ∀ T', T'.valid K₀ → strictSubTile T T' → strictSubTile T' T₀ → ¬ isLarge δ f T' := by
  cases k with
  | zero => exact h.2.2
  | succ k => exact h.2.2

lemma B_gen_succ_spec {K₀ k : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (h : bGen K₀ δ f (k + 1) T) :
    ∃ T₁, wGen K₀ δ f k T₁ ∧ strictSubTile T T₁ ∧
      ∀ T', T'.valid K₀ → strictSubTile T T' → strictSubTile T' T₁ → ¬ isSmall δ f T' :=
  h.2.2

lemma gen_disjoint_within (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (k : ℕ) :
    (∀ T T', bGen K₀ δ f k T → bGen K₀ δ f k T' → T ≠ T' →
      Disjoint T.angInt.toSet T'.angInt.toSet) ∧
    (∀ T T', wGen K₀ δ f k T → wGen K₀ δ f k T' → T ≠ T' →
      Disjoint T.angInt.toSet T'.angInt.toSet) := by
  induction k with
  | zero =>
    have hB : ∀ T T', bGen K₀ δ f 0 T → bGen K₀ δ f 0 T' → T ≠ T' →
        Disjoint T.angInt.toSet T'.angInt.toSet := by
      intro T T' hT hT' hne
      rcases coarse_trichotomy T T' with hsub | hsub | hdisj
      · exfalso; exact hT.2.2 T' hT'.1 (strictSubTile_of_ne hsub hne) hT'.2.1
      · exfalso; exact hT'.2.2 T hT.1 (strictSubTile_of_ne hsub hne.symm) hT.2.1
      · exact hdisj
    refine ⟨hB, fun T T' hT hT' hne ↦ ?_⟩
    rcases W_gen_spec hT with ⟨T₀, hT₀, hsub₀, hmin⟩
    rcases W_gen_spec hT' with ⟨T₀', hT₀', hsub₀', hmin'⟩
    rcases coarse_trichotomy T T' with hsub | hsub | hdisj
    · exfalso
      have hT₀eq : T₀ = T₀' := by
        by_contra hne0
        obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
        exact Set.disjoint_left.mp (hB T₀ T₀' hT₀ hT₀' hne0)
          (hsub₀.2 hx) (hsub₀'.2 (hsub.2 hx))
      subst hT₀eq
      exact hmin T' hT'.1 (strictSubTile_of_ne hsub hne) hsub₀' hT'.2.1
    · exfalso
      have hT₀eq : T₀ = T₀' := by
        by_contra hne0
        obtain ⟨x, hx⟩ := coarse_angInt_nonempty T'
        exact Set.disjoint_left.mp (hB T₀ T₀' hT₀ hT₀' hne0)
          (hsub₀.2 (hsub.2 hx)) (hsub₀'.2 hx)
      subst hT₀eq
      exact hmin' T hT.1 (strictSubTile_of_ne hsub hne.symm) hsub₀ hT.2.1
    · exact hdisj
  | succ k ih =>
    have hB : ∀ T T', bGen K₀ δ f (k + 1) T → bGen K₀ δ f (k + 1) T' → T ≠ T' →
        Disjoint T.angInt.toSet T'.angInt.toSet := by
      intro T T' hT hT' hne
      rcases B_gen_succ_spec hT with ⟨T₁, hT₁, hsub₁, hmin⟩
      rcases B_gen_succ_spec hT' with ⟨T₁', hT₁', hsub₁', hmin'⟩
      rcases coarse_trichotomy T T' with hsub | hsub | hdisj
      · exfalso
        have hT₁eq : T₁ = T₁' := by
          by_contra hne1
          obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
          exact Set.disjoint_left.mp (ih.2 T₁ T₁' hT₁ hT₁' hne1)
            (hsub₁.2 hx) (hsub₁'.2 (hsub.2 hx))
        subst hT₁eq
        exact hmin T' hT'.1 (strictSubTile_of_ne hsub hne) hsub₁' hT'.2.1
      · exfalso
        have hT₁eq : T₁ = T₁' := by
          by_contra hne1
          obtain ⟨x, hx⟩ := coarse_angInt_nonempty T'
          exact Set.disjoint_left.mp (ih.2 T₁ T₁' hT₁ hT₁' hne1)
            (hsub₁.2 (hsub.2 hx)) (hsub₁'.2 hx)
        subst hT₁eq
        exact hmin' T hT.1 (strictSubTile_of_ne hsub hne.symm) hsub₁ hT.2.1
      · exact hdisj
    refine ⟨hB, fun T T' hT hT' hne ↦ ?_⟩
    rcases W_gen_spec hT with ⟨T₀, hT₀, hsub₀, hmin⟩
    rcases W_gen_spec hT' with ⟨T₀', hT₀', hsub₀', hmin'⟩
    rcases coarse_trichotomy T T' with hsub | hsub | hdisj
    · exfalso
      have hT₀eq : T₀ = T₀' := by
        by_contra hne0
        obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
        exact Set.disjoint_left.mp (hB T₀ T₀' hT₀ hT₀' hne0)
          (hsub₀.2 hx) (hsub₀'.2 (hsub.2 hx))
      subst hT₀eq
      exact hmin T' hT'.1 (strictSubTile_of_ne hsub hne) hsub₀' hT'.2.1
    · exfalso
      have hT₀eq : T₀ = T₀' := by
        by_contra hne0
        obtain ⟨x, hx⟩ := coarse_angInt_nonempty T'
        exact Set.disjoint_left.mp (hB T₀ T₀' hT₀ hT₀' hne0)
          (hsub₀.2 (hsub.2 hx)) (hsub₀'.2 hx)
      subst hT₀eq
      exact hmin' T hT.1 (strictSubTile_of_ne hsub hne.symm) hsub₀ hT.2.1
    · exact hdisj

lemma gen_level_ge (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (k : ℕ) :
    (∀ T, bGen K₀ δ f k T → 2 * k + 1 ≤ T.level) ∧
    (∀ T, wGen K₀ δ f k T → 2 * k + 2 ≤ T.level) := by
  induction k with
  | zero =>
    refine ⟨fun T hT ↦ hT.1.1, fun T hT ↦ ?_⟩
    rcases W_gen_spec hT with ⟨T₀, hT₀, hsub, _⟩
    have := hT₀.1.1; have := hsub.1; omega
  | succ k ih =>
    have hB : ∀ T, bGen K₀ δ f (k + 1) T → 2 * (k + 1) + 1 ≤ T.level := by
      intro T hT
      rcases B_gen_succ_spec hT with ⟨T₁, hT₁, hsub, _⟩
      have := ih.2 T₁ hT₁; have := hsub.1; omega
    refine ⟨hB, fun T hT ↦ ?_⟩
    rcases W_gen_spec hT with ⟨T₀, hT₀, hsub, _⟩
    have := hB T₀ hT₀; have := hsub.1; omega

lemma gen_ancestor_W {K₀ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    ∀ T, bGen K₀ δ f k₂ T → ∃ T₁, wGen K₀ δ f k₁ T₁ ∧ strictSubTile T T₁ := by
  induction k₂ with
  | zero => omega
  | succ k ih =>
    intro T hT
    rcases B_gen_succ_spec hT with ⟨T₁, hT₁, hsub₁, _⟩
    by_cases heq : k₁ = k
    · subst heq; exact ⟨T₁, hT₁, hsub₁⟩
    · rcases W_gen_spec hT₁ with ⟨T₀, hT₀, hsub₀, _⟩
      obtain ⟨T₁', hT₁', hsub'⟩ := ih (by omega) T₀ hT₀
      exact ⟨T₁', hT₁',
        strictSubTile_trans_sub hsub₁ (strictSubTile_trans_sub hsub₀ hsub'.subTile).subTile⟩

lemma gen_ancestor_B {K₀ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    ∀ T, wGen K₀ δ f k₂ T → ∃ T₀, bGen K₀ δ f k₁ T₀ ∧ strictSubTile T T₀ := by
  intro T hT
  rcases W_gen_spec hT with ⟨T₀, hT₀, hsub₀, _⟩
  by_cases heq : k₁ = k₂
  · subst heq; exact ⟨T₀, hT₀, hsub₀⟩
  · obtain ⟨T₁, hT₁, hsub₁⟩ := gen_ancestor_W (by omega : k₁ < k₂) T₀ hT₀
    rcases W_gen_spec hT₁ with ⟨T₀', hT₀', hsub₀', _⟩
    exact ⟨T₀', hT₀',
      strictSubTile_trans_sub hsub₀ (strictSubTile_trans_sub hsub₁ hsub₀'.subTile).subTile⟩

lemma B_gen_disjoint_across {K₀ k₁ k₂ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (hne : k₁ ≠ k₂) (h1 : bGen K₀ δ f k₁ T) (h2 : bGen K₀ δ f k₂ T) : False := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hne.symm h2 h1 (by omega)
  obtain ⟨T₁, hT₁, hsub₁⟩ := gen_ancestor_W hlt T h2
  rcases W_gen_spec hT₁ with ⟨T₀, hT₀, hsub₀, _⟩
  have hstrict : strictSubTile T T₀ := strictSubTile_trans_sub hsub₁ hsub₀.subTile
  have hne0 : T ≠ T₀ := fun heq ↦ by have := hstrict.1; rw [heq] at this; omega
  obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
  exact Set.disjoint_left.mp
    ((gen_disjoint_within K₀ δ f k₁).1 T T₀ h1 hT₀ hne0) hx (hstrict.2 hx)

lemma W_gen_disjoint_across {K₀ k₁ k₂ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (hne : k₁ ≠ k₂) (h1 : wGen K₀ δ f k₁ T) (h2 : wGen K₀ δ f k₂ T) : False := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hne.symm h2 h1 (by omega)
  rcases W_gen_spec h2 with ⟨T₀, hT₀, hsub₀, _⟩
  obtain ⟨T₁, hT₁, hsub₁⟩ := gen_ancestor_W hlt T₀ hT₀
  have hstrict : strictSubTile T T₁ := strictSubTile_trans_sub hsub₀ hsub₁.subTile
  have hne1 : T ≠ T₁ := fun heq ↦ by have := hstrict.1; rw [heq] at this; omega
  obtain ⟨x, hx⟩ := coarse_angInt_nonempty T
  exact Set.disjoint_left.mp
    ((gen_disjoint_within K₀ δ f k₁).2 T T₁ h1 hT₁ hne1) hx (hstrict.2 hx)

/-- Vertical escape decay from a white tile `T₁ ∈ wGen k` to non-sharp black children in
`bGen (k + 1)`: total angular length shrinks by at least `1/4`. -/
private lemma escape_decay_W_gen {R δ : ℝ} {f : ℂ → ℂ} {K₀ k : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {T₁ : CoarseTile} (hT₁ : wGen K₀ δ f k T₁) (F : Finset CoarseTile)
    (hF : ∀ T ∈ F, bGen K₀ δ f (k + 1) T ∧ strictSubTile T T₁ ∧
      ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T) :
    ∑ T ∈ F, T.angInt.len ≤ (1 / 4) * T₁.angInt.len := by
  rcases W_gen_isLarge hT₁ with ⟨z₀, ⟨r₀, hr₀, θ₀, hθ₀, rfl⟩, hf₀⟩
  set a := T₁.angInt.left
  set b := T₁.angInt.right
  have hab : a < b := T₁.angInt.left_lt_right
  have hba : b - a = T₁.angInt.len := T₁.angInt.right_sub_left
  have hr₀0 : 0 ≤ r₀ := T₁.rBot_nonneg.trans hr₀.1
  have hr₀1 : r₀ < 1 := hr₀.2.trans_lt T₁.rTop_lt_one
  have h1r_lo : 1 / (2 : ℝ) ^ (T₁.level + 1) ≤ 1 - r₀ := by
    have := hr₀.2; change r₀ ≤ 1 - 1 / (2 : ℝ) ^ (T₁.level + 1) at this; linarith
  have h1r_hi : 1 - r₀ ≤ 1 / (2 : ℝ) ^ T₁.level := by
    have := hr₀.1; change 1 - 1 / (2 : ℝ) ^ T₁.level ≤ r₀ at this; linarith
  have hba_lo : (1 / 2 : ℝ) * (1 - r₀) ≤ b - a := by
    rw [hba, T₁.angInt_len]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ T₁.level := by positivity
    have h1 : (1 / 2 : ℝ) / (2 : ℝ) ^ T₁.level ≤ (π / 4) / (2 : ℝ) ^ T₁.level :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hpow.le
    have h2 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ T₁.level) = (1 / 2 : ℝ) / (2 : ℝ) ^ T₁.level := by ring
    nlinarith
  have hba_hi : b - a ≤ 2 * (1 - r₀) := by
    rw [hba, T₁.angInt_len]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ T₁.level := by positivity
    have h1 : (π / 4) / (2 : ℝ) ^ T₁.level ≤ 1 / (2 : ℝ) ^ T₁.level :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hpow.le
    have h2 : 1 / (2 : ℝ) ^ T₁.level = 2 * (1 / (2 : ℝ) ^ (T₁.level + 1)) := by
      rw [pow_succ]; ring
    linarith
  have hesc := vertical_escape_measure_bound hR hf hbd hne
    (show 0 < (3 / 4) * alphaHi δ by linarith [alphaHi_pos hδ0])
    (show (3 / 4) * alphaHi δ ≤ 1 by linarith [alphaHi_le_one hδ1])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)
    hr₀0 hr₀1 hf₀ hab hθ₀ hba_lo hba_hi
  rw [hba] at hesc
  have hsub_bad : ⋃ T ∈ F, T.angInt.toSet ⊆
      {θ ∈ Icc a b | ∃ r ∈ Icc r₀ 1, ‖f (polar r θ)‖ < alphaMid δ} := by
    refine Set.iUnion₂_subset fun T hT θ hθ ↦ ?_
    have hTB := (hF T hT).1
    have hTsub := (hF T hT).2.1
    have hnotS := (hF T hT).2.2
    have hθ_ab : θ ∈ Icc a b :=
      let hmem := hTsub.2 hθ; ⟨hmem.1, hmem.2.le⟩
    have hrBot_ge : r₀ ≤ T.rBot := by
      have hlev : T₁.level + 1 ≤ T.level := hTsub.1
      have hpow : (2 : ℝ) ^ (T₁.level + 1) ≤ (2 : ℝ) ^ T.level :=
        pow_le_pow_right₀ (by norm_num) hlev
      have hd : 1 / (2 : ℝ) ^ T.level ≤ 1 / (2 : ℝ) ^ (T₁.level + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hpow
      have hr2 := hr₀.2; change r₀ ≤ 1 - 1 / (2 : ℝ) ^ (T₁.level + 1) at hr2
      change r₀ ≤ 1 - 1 / (2 : ℝ) ^ T.level; linarith
    have hrBot_le1 : T.rBot ≤ 1 := T.rBot_lt_rTop.le.trans T.rTop_lt_one.le
    have hw_mem : polar T.rBot θ ∈ T.toSet :=
      ⟨T.rBot, ⟨le_rfl, T.rBot_lt_rTop.le⟩, θ, ⟨hθ.1, hθ.2.le⟩, rfl⟩
    have hlt : ‖f (polar T.rBot θ)‖ < alphaMid δ := by
      by_contra hge; push Not at hge
      exact hnotS ⟨B_gen_isSmall hTB, ⟨polar T.rBot θ, hw_mem, hge⟩⟩
    exact ⟨hθ_ab, T.rBot, ⟨hrBot_ge, hrBot_le1⟩, hlt⟩
  have hdisj : (F : Set CoarseTile).PairwiseDisjoint (fun T ↦ T.angInt.toSet) :=
    fun T₁' h₁ T₂' h₂ hne' ↦
      (gen_disjoint_within K₀ δ f (k + 1)).1 T₁' T₂' (hF T₁' h₁).1 (hF T₂' h₂).1 hne'
  have hvol :
      ENNReal.ofReal (∑ T ∈ F, T.angInt.len) ≤ ENNReal.ofReal ((1 / 4) * T₁.angInt.len) := by
    calc ENNReal.ofReal (∑ T ∈ F, T.angInt.len)
        = ∑ T ∈ F, ENNReal.ofReal T.angInt.len :=
            ENNReal.ofReal_sum_of_nonneg fun T _ ↦ T.angInt.len_pos.le
      _ = ∑ T ∈ F, volume T.angInt.toSet :=
            Finset.sum_congr rfl fun T _ ↦ (DyadicInt.volume_toSet T.angInt).symm
      _ = volume (⋃ T ∈ F, T.angInt.toSet) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ico).symm
      _ ≤ volume {θ ∈ Icc a b | ∃ r ∈ Icc r₀ 1, ‖f (polar r θ)‖ < alphaMid δ} :=
            measure_mono hsub_bad
      _ ≤ ENNReal.ofReal ((1 / 4) * T₁.angInt.len) := hesc
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity [T₁.angInt.len_pos])).mp hvol

/-- Union of all black stopping-time tiles across generations `0 ≤ k < K₀`. -/
def bAll (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  ∃ k < K₀, bGen K₀ δ f k T

/-- Union of all white stopping-time tiles across generations `0 ≤ k < K₀`. -/
def wAll (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  ∃ k < K₀, wGen K₀ δ f k T

private lemma sharp_carleson_packing_epsLo {R δ : ℝ} {f : ℂ → ℂ} {K₀ : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (L : DyadicInt) (F : Finset CoarseTile)
    (hF : ∀ T ∈ F, T.valid K₀ ∧ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T ∧
      T.angInt.toSet ⊆ L.toSet) :
    ∑ T ∈ F, T.angInt.len ≤ sharpConst (epsLo δ) * L.len :=
  have hmid : alphaMid δ = 3 * epsLo δ := by change alphaMid δ = 3 * (alphaMid δ / 3); ring
  (sharp_carleson_packing (lo := (5 / 4) * epsLo δ) (hi := alphaMid δ) hR hf hbd
    (by linarith [epsLo_pos δ]) L F hF).trans
    (mul_le_mul_of_nonneg_right
      (sharpConst_anti (epsLo_pos δ) (by linarith [epsLo_pos δ])) L.len_pos.le)

/-- **Telescoping Carleson Packing of `bAll` and `wAll`**: both stopping-time families are
Carleson-packed with explicit `δ`-only constants. -/
theorem B_W_all_carleson_packing {R δ : ℝ} {f : ℂ → ℂ} {K₀ : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IsCoarsePacked K₀ (bAll K₀ δ f) (3 + (4 / 3) * sharpConst (epsLo δ)) ∧
    IsCoarsePacked K₀ (wAll K₀ δ f) (4 + (4 / 3) * sharpConst (epsLo δ)) := by
  classical
  have hmain : ∀ L : DyadicInt,
      let allB := fun k ↦ (CoarseTile.allTiles K₀).filter
        (fun T ↦ bGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet)
      let allW := fun k ↦ (CoarseTile.allTiles K₀).filter
        (fun T ↦ wGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet)
      (∑ k ∈ Finset.range K₀, ∑ T ∈ allB k, T.angInt.len) ≤
        (3 + (4 / 3) * sharpConst (epsLo δ)) * L.len ∧
      (∑ k ∈ Finset.range K₀, ∑ T ∈ allW k, T.angInt.len) ≤
        (4 + (4 / 3) * sharpConst (epsLo δ)) * L.len := by
    intro L
    let allB : ℕ → Finset CoarseTile := fun k ↦ (CoarseTile.allTiles K₀).filter
      (fun T ↦ bGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet)
    let allW : ℕ → Finset CoarseTile := fun k ↦ (CoarseTile.allTiles K₀).filter
      (fun T ↦ wGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet)
    let a : ℕ → ℝ := fun k ↦ ∑ T ∈ allB k, T.angInt.len
    let b : ℕ → ℝ := fun k ↦ ∑ T ∈ allW k, T.angInt.len
    let s : ℕ → ℝ := fun k ↦
      ∑ T ∈ (allB k).filter (isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f), T.angInt.len
    have ha_le_L : ∀ k, a k ≤ L.len := fun k ↦
      sum_len_le_of_pairwiseDisjoint (allB k) CoarseTile.angInt L
        (fun T hT ↦ (Finset.mem_filter.mp hT).2.2)
        (fun T₁ h₁ T₂ h₂ hne' ↦ (gen_disjoint_within K₀ δ f k).1 T₁ T₂
          (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1 hne')
    have hb_le_L : ∀ k, b k ≤ L.len := fun k ↦
      sum_len_le_of_pairwiseDisjoint (allW k) CoarseTile.angInt L
        (fun T hT ↦ (Finset.mem_filter.mp hT).2.2)
        (fun T₁ h₁ T₂ h₂ hne' ↦ (gen_disjoint_within K₀ δ f k).2 T₁ T₂
          (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1 hne')
    have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ Finset.sum_nonneg fun T _ ↦ T.angInt.len_pos.le
    have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ Finset.sum_nonneg fun T _ ↦ T.angInt.len_pos.le
    let badW : ℕ → Prop := fun k ↦
      ∃ T₁ ∈ allW k, ∃ T₀, bGen K₀ δ f k T₀ ∧ strictSubTile T₁ T₀ ∧
        ¬ T₀.angInt.toSet ⊆ L.toSet
    have hbadW_uniq : ∀ k₁ k₂, badW k₁ → badW k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1 h2
      by_contra hne'
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ k₁ h2 h1 (Ne.symm hne') (by omega)
      rcases h1 with ⟨T₁, hT₁, _, _, _, _⟩
      rcases h2 with ⟨T₂, hT₂, T₀', hT₀', hsub₂, hnotL⟩
      have hT₁W := (Finset.mem_filter.mp hT₁).2.1
      have hT₁L := (Finset.mem_filter.mp hT₁).2.2
      obtain ⟨T₁', hT₁', hsub'⟩ := gen_ancestor_W hlt T₀' hT₀'
      have hLsub : L.toSet ⊆ T₀'.angInt.toSet := by
        by_cases hlev : L.level ≤ T₀'.angInt.level
        · rcases DyadicInt.dyadic_subset_or_disjoint hlev with hsub | hdisj
          · exfalso; exact hnotL hsub
          · exfalso; obtain ⟨x, hx⟩ := coarse_angInt_nonempty T₂
            exact Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp hT₂).2.2 hx) (hsub₂.2 hx)
        · rcases DyadicInt.dyadic_subset_or_disjoint
            (show T₀'.angInt.level ≤ L.level by omega) with hsub | hdisj
          · exact hsub
          · exfalso; obtain ⟨x, hx⟩ := coarse_angInt_nonempty T₂
            exact Set.disjoint_left.mp hdisj (hsub₂.2 hx) ((Finset.mem_filter.mp hT₂).2.2 hx)
      have hT₁eq : T₁ = T₁' := by
        by_contra hne1
        obtain ⟨x, hx⟩ := coarse_angInt_nonempty T₁
        exact Set.disjoint_left.mp ((gen_disjoint_within K₀ δ f k₁).2 T₁ T₁' hT₁W hT₁' hne1)
          hx (hsub'.2 (hLsub (hT₁L hx)))
      subst hT₁eq
      exact hnotL (hsub'.2.trans hT₁L)
    have hb_of_not_bad : ∀ k, ¬ badW k → b k ≤ a k := by
      intro k hnot
      have hex : ∀ T₁ ∈ allW k, ∃ T₀ ∈ allB k, strictSubTile T₁ T₀ := fun T₁ hT₁ ↦ by
        rcases W_gen_spec (Finset.mem_filter.mp hT₁).2.1 with ⟨T₀, hT₀, hsub₀, _⟩
        have hT₀L : T₀.angInt.toSet ⊆ L.toSet := by
          by_contra hno; exact hnot ⟨T₁, hT₁, T₀, hT₀, hsub₀, hno⟩
        exact ⟨T₀, Finset.mem_filter.mpr
          ⟨CoarseTile.mem_allTiles_iff.mpr (B_gen_valid hT₀), hT₀, hT₀L⟩, hsub₀⟩
      let pOf : CoarseTile → CoarseTile := fun T₁ ↦
        if h : T₁ ∈ allW k then Classical.choose (hex T₁ h) else T₁
      have hpOf : ∀ T₁ ∈ allW k, pOf T₁ ∈ allB k ∧ strictSubTile T₁ (pOf T₁) := fun T₁ hT₁ ↦ by
        simpa only [pOf, hT₁, ↓reduceDIte] using Classical.choose_spec (hex T₁ hT₁)
      have hfib :
          b k = ∑ T₀ ∈ allB k, ∑ T₁ ∈ (allW k).filter (fun T₁ ↦ pOf T₁ = T₀), T₁.angInt.len :=
        (Finset.sum_fiberwise_of_maps_to (fun T₁ hT₁ ↦ (hpOf T₁ hT₁).1) _).symm
      rw [hfib]
      refine Finset.sum_le_sum fun T₀ _ ↦ ?_
      refine sum_len_le_of_pairwiseDisjoint _ CoarseTile.angInt T₀.angInt ?_ ?_
      · intro T₁ hT₁
        have h1 := (hpOf T₁ (Finset.mem_filter.mp hT₁).1).2.2
        rwa [(Finset.mem_filter.mp hT₁).2] at h1
      · intro T₁ h₁ T₂ h₂ hne'
        exact (gen_disjoint_within K₀ δ f k).2 T₁ T₂
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1 hne'
    have hsum_b : ∑ k ∈ Finset.range K₀, b k ≤ L.len + ∑ k ∈ Finset.range K₀, a k := by
      by_cases hex : ∃ k ∈ Finset.range K₀, badW k
      · obtain ⟨k₀, hk₀, hbk₀⟩ := hex
        have hother : ∀ k ∈ (Finset.range K₀).erase k₀, b k ≤ a k := fun k hk ↦
          hb_of_not_bad k fun hb ↦ (Finset.mem_erase.mp hk).1 (hbadW_uniq k k₀ hb hbk₀)
        rw [← Finset.add_sum_erase _ _ hk₀, ← Finset.add_sum_erase _ a hk₀]
        have h1 := hb_le_L k₀
        have h2 := Finset.sum_le_sum hother
        have h3 := ha_nn k₀
        linarith
      · push Not at hex
        have h1 := Finset.sum_le_sum fun k hk ↦ hb_of_not_bad k (hex k hk)
        linarith [L.len_pos]
    let badB : ℕ → Prop := fun k ↦
      ∃ T₀ ∈ allB (k + 1), ∃ T₁, wGen K₀ δ f k T₁ ∧ strictSubTile T₀ T₁ ∧
        ¬ T₁.angInt.toSet ⊆ L.toSet
    have hbadB_uniq : ∀ k₁ k₂, badB k₁ → badB k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1 h2
      by_contra hne'
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ k₁ h2 h1 (Ne.symm hne') (by omega)
      rcases h1 with ⟨T₀, hT₀, _, _, _, _⟩
      rcases h2 with ⟨T₂, hT₂, T₁', hT₁', hsub₂, hnotL⟩
      have hT₀B := (Finset.mem_filter.mp hT₀).2.1
      have hT₀L := (Finset.mem_filter.mp hT₀).2.2
      obtain ⟨T₀', hT₀', hsub'⟩ := gen_ancestor_B (by omega : k₁ + 1 ≤ k₂) T₁' hT₁'
      have hLsub : L.toSet ⊆ T₁'.angInt.toSet := by
        by_cases hlev : L.level ≤ T₁'.angInt.level
        · rcases DyadicInt.dyadic_subset_or_disjoint hlev with hsub | hdisj
          · exfalso; exact hnotL hsub
          · exfalso; obtain ⟨x, hx⟩ := coarse_angInt_nonempty T₂
            exact Set.disjoint_left.mp hdisj ((Finset.mem_filter.mp hT₂).2.2 hx) (hsub₂.2 hx)
        · rcases DyadicInt.dyadic_subset_or_disjoint
            (show T₁'.angInt.level ≤ L.level by omega) with hsub | hdisj
          · exact hsub
          · exfalso; obtain ⟨x, hx⟩ := coarse_angInt_nonempty T₂
            exact Set.disjoint_left.mp hdisj (hsub₂.2 hx) ((Finset.mem_filter.mp hT₂).2.2 hx)
      have hT₀eq : T₀ = T₀' := by
        by_contra hne0
        obtain ⟨x, hx⟩ := coarse_angInt_nonempty T₀
        exact Set.disjoint_left.mp ((gen_disjoint_within K₀ δ f (k₁ + 1)).1 T₀ T₀' hT₀B hT₀' hne0)
          hx (hsub'.2 (hLsub (hT₀L hx)))
      subst hT₀eq
      exact hnotL (hsub'.2.trans hT₀L)
    have ha_succ_of_not_bad : ∀ k, ¬ badB k → a (k + 1) ≤ (1 / 4) * b k + s (k + 1) := by
      intro k hnot
      set S_ns := (allB (k + 1)).filter (fun T ↦ ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T)
      set S_sh := (allB (k + 1)).filter (isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f)
      have hsplit : a (k + 1) = ∑ T ∈ S_sh, T.angInt.len + ∑ T ∈ S_ns, T.angInt.len :=
        (Finset.sum_filter_add_sum_filter_not (allB (k + 1))
          (isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f) (fun T ↦ T.angInt.len)).symm
      rw [hsplit]
      have hex : ∀ T₀ ∈ S_ns, ∃ T₁ ∈ allW k, strictSubTile T₀ T₁ := fun T₀ hT₀ ↦ by
        have hT₀B := (Finset.mem_filter.mp hT₀).1
        rcases B_gen_succ_spec (Finset.mem_filter.mp hT₀B).2.1 with ⟨T₁, hT₁, hsub₁, _⟩
        have hT₁L : T₁.angInt.toSet ⊆ L.toSet := by
          by_contra hno; exact hnot ⟨T₀, hT₀B, T₁, hT₁, hsub₁, hno⟩
        exact ⟨T₁, Finset.mem_filter.mpr
          ⟨CoarseTile.mem_allTiles_iff.mpr (W_gen_valid hT₁), hT₁, hT₁L⟩, hsub₁⟩
      let qOf : CoarseTile → CoarseTile := fun T₀ ↦
        if h : T₀ ∈ S_ns then Classical.choose (hex T₀ h) else T₀
      have hqOf : ∀ T₀ ∈ S_ns, qOf T₀ ∈ allW k ∧ strictSubTile T₀ (qOf T₀) := fun T₀ hT₀ ↦ by
        simpa only [qOf, hT₀, ↓reduceDIte] using Classical.choose_spec (hex T₀ hT₀)
      have hns_le : ∑ T ∈ S_ns, T.angInt.len ≤ (1 / 4) * b k := by
        have hfib : ∑ T ∈ S_ns, T.angInt.len =
            ∑ T₁ ∈ allW k, ∑ T ∈ S_ns.filter (fun T ↦ qOf T = T₁), T.angInt.len :=
          (Finset.sum_fiberwise_of_maps_to (fun T hT ↦ (hqOf T hT).1) _).symm
        rw [hfib, show (1 / 4 : ℝ) * b k = ∑ T₁ ∈ allW k, (1 / 4) * T₁.angInt.len by
          exact Finset.mul_sum _ _ _]
        refine Finset.sum_le_sum fun T₁ hT₁ ↦ ?_
        refine escape_decay_W_gen hR hf hbd hne hδ0 hδ1 (Finset.mem_filter.mp hT₁).2.1 _ ?_
        intro T hT
        have hTns := (Finset.mem_filter.mp hT).1
        have hTsub := (hqOf T hTns).2
        rw [(Finset.mem_filter.mp hT).2] at hTsub
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hTns).1).2.1, hTsub,
          (Finset.mem_filter.mp hTns).2⟩
      linarith
    have hsum_s : ∑ k ∈ Finset.range K₀, s k ≤ sharpConst (epsLo δ) * L.len := by
      have hdisj : (Finset.range K₀ : Set ℕ).PairwiseDisjoint
          (fun k ↦ (allB k).filter (isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f)) := by
        intro k₁ _ k₂ _ hne'
        refine Finset.disjoint_left.mpr fun T h₁ h₂ ↦
          B_gen_disjoint_across hne'
            (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.1
      rw [← Finset.sum_biUnion hdisj]
      refine sharp_carleson_packing_epsLo (K₀ := K₀) hR hf hbd L _ fun T hT ↦ ?_
      rcases Finset.mem_biUnion.mp hT with ⟨k, _, hTk⟩
      have hTB := (Finset.mem_filter.mp hTk).1
      exact ⟨CoarseTile.mem_allTiles_iff.mp (Finset.mem_filter.mp hTB).1,
        (Finset.mem_filter.mp hTk).2, (Finset.mem_filter.mp hTB).2.2⟩
    have hsum_a : ∑ k ∈ Finset.range K₀, a k ≤
        2 * L.len + (1 / 4) * ∑ k ∈ Finset.range K₀, b k + ∑ k ∈ Finset.range K₀, s k := by
      cases K₀ with
      | zero => simp; linarith [L.len_pos]
      | succ K =>
        rw [Finset.sum_range_succ' a K]
        have htail : ∑ k ∈ Finset.range K, a (k + 1) ≤
            L.len + (1 / 4) * ∑ k ∈ Finset.range K, b k + ∑ k ∈ Finset.range K, s (k + 1) := by
          by_cases hex : ∃ k ∈ Finset.range K, badB k
          · obtain ⟨k₀, hk₀, hbk₀⟩ := hex
            have hother : ∀ k ∈ (Finset.range K).erase k₀,
                a (k + 1) ≤ (1 / 4) * b k + s (k + 1) := fun k hk ↦
              ha_succ_of_not_bad k fun hb ↦ (Finset.mem_erase.mp hk).1 (hbadB_uniq k k₀ hb hbk₀)
            rw [← Finset.add_sum_erase _ (fun k ↦ a (k + 1)) hk₀,
              ← Finset.add_sum_erase _ b hk₀,
              ← Finset.add_sum_erase _ (fun k ↦ s (k + 1)) hk₀]
            have h1 := ha_le_L (k₀ + 1)
            have h2 : ∑ k ∈ (Finset.range K).erase k₀, a (k + 1) ≤
                (1 / 4) * ∑ k ∈ (Finset.range K).erase k₀, b k +
                ∑ k ∈ (Finset.range K).erase k₀, s (k + 1) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum hother
            have h3 : 0 ≤ b k₀ := hb_nn k₀
            have h4 : 0 ≤ s (k₀ + 1) := Finset.sum_nonneg fun T _ ↦ T.angInt.len_pos.le
            linarith
          · push Not at hex
            have h1 : ∑ k ∈ Finset.range K, a (k + 1) ≤
                (1 / 4) * ∑ k ∈ Finset.range K, b k + ∑ k ∈ Finset.range K, s (k + 1) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun k hk ↦ ha_succ_of_not_bad k (hex k hk)
            linarith [L.len_pos]
        have ha0 := ha_le_L 0
        have hbK : ∑ k ∈ Finset.range K, b k ≤ ∑ k ∈ Finset.range (K + 1), b k := by
          rw [Finset.sum_range_succ]; linarith [hb_nn K]
        have hs_eq : ∑ k ∈ Finset.range (K + 1), s k =
            (∑ k ∈ Finset.range K, s (k + 1)) + s 0 := Finset.sum_range_succ' s K
        have hs0 : 0 ≤ s 0 := Finset.sum_nonneg fun T _ ↦ T.angInt.len_pos.le
        linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun L F hF ↦ ?_, fun L F hF ↦ ?_⟩
  · have hsub : F ⊆ (Finset.range K₀).biUnion fun k ↦
        (CoarseTile.allTiles K₀).filter (fun T ↦ bGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet) := by
      intro T hT
      rcases (hF T hT).2.1 with ⟨k, hk, hBk⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
        Finset.mem_filter.mpr ⟨CoarseTile.mem_allTiles_iff.mpr (hF T hT).1, hBk, (hF T hT).2.2⟩⟩
    have hdisj : (Finset.range K₀ : Set ℕ).PairwiseDisjoint fun k ↦
        (CoarseTile.allTiles K₀).filter (fun T ↦ bGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet) := by
      intro k₁ _ k₂ _ hne'
      exact Finset.disjoint_left.mpr fun T h₁ h₂ ↦
        B_gen_disjoint_across hne' (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1
    calc ∑ T ∈ F, T.angInt.len
        ≤ ∑ T ∈ (Finset.range K₀).biUnion fun k ↦
            (CoarseTile.allTiles K₀).filter
              (fun T ↦ bGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet),
            T.angInt.len :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦ T.angInt.len_pos.le
      _ = ∑ k ∈ Finset.range K₀, ∑ T ∈ (CoarseTile.allTiles K₀).filter
            (fun T ↦ bGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet), T.angInt.len :=
            Finset.sum_biUnion hdisj
      _ ≤ (3 + (4 / 3) * sharpConst (epsLo δ)) * L.len := (hmain L).1
  · have hsub : F ⊆ (Finset.range K₀).biUnion fun k ↦
        (CoarseTile.allTiles K₀).filter (fun T ↦ wGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet) := by
      intro T hT
      rcases (hF T hT).2.1 with ⟨k, hk, hWk⟩
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
        Finset.mem_filter.mpr ⟨CoarseTile.mem_allTiles_iff.mpr (hF T hT).1, hWk, (hF T hT).2.2⟩⟩
    have hdisj : (Finset.range K₀ : Set ℕ).PairwiseDisjoint fun k ↦
        (CoarseTile.allTiles K₀).filter (fun T ↦ wGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet) := by
      intro k₁ _ k₂ _ hne'
      exact Finset.disjoint_left.mpr fun T h₁ h₂ ↦
        W_gen_disjoint_across hne' (Finset.mem_filter.mp h₁).2.1 (Finset.mem_filter.mp h₂).2.1
    calc ∑ T ∈ F, T.angInt.len
        ≤ ∑ T ∈ (Finset.range K₀).biUnion fun k ↦
            (CoarseTile.allTiles K₀).filter
              (fun T ↦ wGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet),
            T.angInt.len :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ ↦ T.angInt.len_pos.le
      _ = ∑ k ∈ Finset.range K₀, ∑ T ∈ (CoarseTile.allTiles K₀).filter
            (fun T ↦ wGen K₀ δ f k T ∧ T.angInt.toSet ⊆ L.toSet), T.angInt.len :=
            Finset.sum_biUnion hdisj
      _ ≤ (4 + (4 / 3) * sharpConst (epsLo δ)) * L.len := (hmain L).2

/-! ### Section 2: Sawtooth Domain and 5-Family Packing of Coarse Boundary `C_∂` -/

/-- Sawtooth region generated by a single black stopping-time tile `T₀ ∈ bGen k`. -/
def inSaw (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (k : ℕ) (T₀ T : CoarseTile) : Prop :=
  T.valid K₀ ∧ subTile T T₀ ∧ ∀ T₁, wGen K₀ δ f k T₁ → ¬ subTile T T₁

/-- Union of all sawtooth regions across generations `0 ≤ k < K₀`. -/
def inUnionSaw (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  ∃ k < K₀, ∃ T₀, bGen K₀ δ f k T₀ ∧ inSaw K₀ δ f k T₀ T

/-- Non-sharp coarse sawtooth domain `Ω_coarse`. -/
def inCoarseDom (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  inUnionSaw K₀ δ f T ∧ ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T

@[simp] lemma inCoarseDom_iff {K₀ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile} :
    inCoarseDom K₀ δ f T ↔
      inUnionSaw K₀ δ f T ∧ ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T := Iff.rfl

/-- Coarse boundary layer `C_∂`: tiles in `inCoarseDom` touching a valid tile outside
`inCoarseDom`. -/
def isCoarseBdy (K₀ : ℕ) (δ : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  inCoarseDom K₀ δ f T ∧
    ∃ T', T'.valid K₀ ∧ (T.toSet ∩ T'.toSet).Nonempty ∧ ¬ inCoarseDom K₀ δ f T'

/-- Amplitude upper bound on every non-sharp tile inside `inUnionSaw`. -/
lemma norm_lt_of_inUnionSaw_not_sharp {K₀ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hin : inUnionSaw K₀ δ f T)
    (hns : ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T) :
    ∀ z ∈ T.toSet, ‖f z‖ < (3 / 4) * alphaHi δ := by
  classical
  intro z hz
  by_contra hge; push Not at hge
  have hlarge : isLarge δ f T := ⟨z, hz, hge⟩
  rcases hin with ⟨k, _, T₀, hT₀, hV, hsub, hnoW⟩
  by_cases heq : T = T₀
  · subst heq
    exact hns (isSharp_of_isSmall_and_isLarge hδ0 hδ1 (B_gen_isSmall hT₀) hlarge)
  · have hstrict : strictSubTile T T₀ := strictSubTile_of_ne hsub heq
    set S := (CoarseTile.allTiles K₀).filter
      (fun A ↦ subTile T A ∧ strictSubTile A T₀ ∧ isLarge δ f A)
    have hSne : S.Nonempty := ⟨T, Finset.mem_filter.mpr
      ⟨CoarseTile.mem_allTiles_iff.mpr hV, subTile_refl T, hstrict, hlarge⟩⟩
    obtain ⟨T₁, hT₁S, hmin⟩ := Finset.exists_min_image S (fun A ↦ A.level) hSne
    have hT₁m := Finset.mem_filter.mp hT₁S
    have hT₁V : T₁.valid K₀ := CoarseTile.mem_allTiles_iff.mp hT₁m.1
    have hT₁W : wGen K₀ δ f k T₁ := by
      have hspec : T₁.valid K₀ ∧ isLarge δ f T₁ ∧
          ∃ T₀', bGen K₀ δ f k T₀' ∧ strictSubTile T₁ T₀' ∧
            ∀ A, A.valid K₀ → strictSubTile T₁ A → strictSubTile A T₀' → ¬ isLarge δ f A := by
        refine ⟨hT₁V, hT₁m.2.2.2, T₀, hT₀, hT₁m.2.2.1, fun A hAV h1A hA0 hAl ↦ ?_⟩
        have hAS : A ∈ S := Finset.mem_filter.mpr
          ⟨CoarseTile.mem_allTiles_iff.mpr hAV, subTile_trans hT₁m.2.1 h1A.subTile, hA0, hAl⟩
        have := hmin A hAS; have := h1A.1; omega
      cases k with
      | zero => exact hspec
      | succ k => exact hspec
    exact hnoW T₁ hT₁W hT₁m.2.1

/-- Amplitude lower bound on every valid non-sharp tile outside `inUnionSaw`. -/
lemma norm_ge_of_not_inUnionSaw_not_sharp {K₀ : ℕ} {δ : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hV : T.valid K₀) (hns : ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T)
    (hout : ¬ inUnionSaw K₀ δ f T) :
    ∀ z ∈ T.toSet, (5 / 4) * epsLo δ ≤ ‖f z‖ := by
  classical
  intro z hz
  by_contra hlt; push Not at hlt
  have hsmall : isSmall δ f T := ⟨z, hz, hlt⟩
  set Ks := (Finset.range K₀).filter (fun k ↦ ∃ T₀, bGen K₀ δ f k T₀ ∧ subTile T T₀)
  have h0_mem : 0 ∈ Ks := by
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le Nat.zero_lt_one (hV.1.trans hV.2.1)
    set S₀ := (CoarseTile.allTiles K₀).filter (fun A ↦ subTile T A ∧ isSmall δ f A)
    have hS₀ne : S₀.Nonempty := ⟨T, Finset.mem_filter.mpr
      ⟨CoarseTile.mem_allTiles_iff.mpr hV, subTile_refl T, hsmall⟩⟩
    obtain ⟨T₀, hT₀S, hmin⟩ := Finset.exists_min_image S₀ (fun A ↦ A.level) hS₀ne
    have hT₀m := Finset.mem_filter.mp hT₀S
    have hT₀B : bGen K₀ δ f 0 T₀ := by
      refine ⟨CoarseTile.mem_allTiles_iff.mp hT₀m.1, hT₀m.2.2, fun A hAV h1A hAs ↦ ?_⟩
      have hAS : A ∈ S₀ := Finset.mem_filter.mpr
        ⟨CoarseTile.mem_allTiles_iff.mpr hAV, subTile_trans hT₀m.2.1 h1A.subTile, hAs⟩
      have := hmin A hAS; have := h1A.1; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK₀_pos, T₀, hT₀B, hT₀m.2.1⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image Ks id ⟨0, h0_mem⟩
  have hk_lt : k < K₀ := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  obtain ⟨T₀, hT₀, hsub₀⟩ := (Finset.mem_filter.mp hk_mem).2
  apply hout
  refine ⟨k, hk_lt, T₀, hT₀, hV, hsub₀, fun T₁ hT₁ hsub₁ ↦ ?_⟩
  have hne₁ : T ≠ T₁ := by
    intro heq; subst heq
    exact hns (isSharp_of_isSmall_and_isLarge hδ0 hδ1 hsmall (W_gen_isLarge hT₁))
  have hstrict₁ : strictSubTile T T₁ := strictSubTile_of_ne hsub₁ hne₁
  set S₁ := (CoarseTile.allTiles K₀).filter
    (fun A ↦ subTile T A ∧ strictSubTile A T₁ ∧ isSmall δ f A)
  have hS₁ne : S₁.Nonempty := ⟨T, Finset.mem_filter.mpr
    ⟨CoarseTile.mem_allTiles_iff.mpr hV, subTile_refl T, hstrict₁, hsmall⟩⟩
  obtain ⟨T₀', hT₀'S, hmin'⟩ := Finset.exists_min_image S₁ (fun A ↦ A.level) hS₁ne
  have hT₀'m := Finset.mem_filter.mp hT₀'S
  have hT₀'B : bGen K₀ δ f (k + 1) T₀' := by
    refine ⟨CoarseTile.mem_allTiles_iff.mp hT₀'m.1, hT₀'m.2.2.2, T₁, hT₁, hT₀'m.2.2.1,
      fun A hAV h1A hA1 hAs ↦ ?_⟩
    have hAS : A ∈ S₁ := Finset.mem_filter.mpr
      ⟨CoarseTile.mem_allTiles_iff.mpr hAV, subTile_trans hT₀'m.2.1 h1A.subTile, hA1, hAs⟩
    have := hmin' A hAS; have := h1A.1; omega
  have hk1_lt : k + 1 < K₀ := by
    have hlev := (gen_level_ge K₀ δ f (k + 1)).1 T₀' hT₀'B
    have hleK := (B_gen_valid hT₀'B).2.1
    omega
  have hk1_mem : k + 1 ∈ Ks :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, T₀', hT₀'B, hT₀'m.2.1⟩
  have := hk_max (k + 1) hk1_mem
  dsimp only [id] at this; omega

/-- Explicit `δ`-only Carleson packing constant for the coarse boundary `C_∂`. -/
def coarseCarlesonConst (δ : ℝ) : ℝ :=
  let C_S := sharpConst (epsLo δ)
  let C_B := 3 + (4 / 3) * C_S
  let C_W := 4 + (4 / 3) * C_S
  let C_wall := (4 + 4 * C_B) + 6 * (4 + 4 * C_W)
  (1 + 28 * C_S) + C_B + (14 * C_W) + C_wall + (1 + C_wall)

lemma coarseCarlesonConst_nonneg (δ : ℝ) : 0 ≤ coarseCarlesonConst δ := by
  unfold coarseCarlesonConst
  have := sharpConst_pos (epsLo_pos δ)
  linarith

/-- **5-Family Carleson Packing of the Coarse Boundary `C_∂`**. -/
theorem coarseBdy_carleson_packing {R δ : ℝ} {f : ℂ → ℂ} {K₀ : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    IsCoarsePacked K₀ (isCoarseBdy K₀ δ f) (coarseCarlesonConst δ) := by
  set C_S := sharpConst (epsLo δ)
  set C_B := 3 + (4 / 3) * C_S
  set C_W := 4 + (4 / 3) * C_S
  set C_wall := (4 + 4 * C_B) + 6 * (4 + 4 * C_W)
  have hS : IsCoarsePacked K₀ (isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f) C_S :=
    fun L F hF ↦ sharp_carleson_packing_epsLo hR hf hbd L F hF
  obtain ⟨hB, hW⟩ := B_W_all_carleson_packing (K₀ := K₀) hR hf hbd hne hδ0 hδ1
  -- Family 1: tiles touching a valid sharp tile (`1 + 28 * C_S`).
  let F1 : CoarseTile → Prop := fun T ↦
    ∃ S, S.valid K₀ ∧ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f S ∧
      (T.toSet ∩ S.toSet).Nonempty
  have hF1 : IsCoarsePacked K₀ F1 (1 + 28 * C_S) := by
    let Sh3 : CoarseTile → Prop := fun T ↦
      isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T ∨
      isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f (leftNb T) ∨
      isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f (rightNb T)
    have hSh3 : IsCoarsePacked K₀ Sh3 (7 * C_S) := by
      have h1 := isCoarsePacked_or hS
        (isCoarsePacked_or (isCoarsePacked_leftNb hS) (isCoarsePacked_rightNb hS))
      exact isCoarsePacked_mono (fun _ _ h ↦ h) (by ring_nf; linarith) h1
    have hCh : IsCoarsePacked K₀ (fun T ↦ 2 ≤ T.level ∧ Sh3 (parentOf T)) (1 + 7 * C_S) :=
      isCoarsePacked_children hSh3
    let ParS : CoarseTile → Prop := fun T ↦
      ∃ S, S.valid K₀ ∧ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f S ∧
        2 ≤ S.level ∧ parentOf S = T
    have hParS : IsCoarsePacked K₀ ParS (2 * C_S) := isCoarsePacked_parents hS
    have hPar3 : IsCoarsePacked K₀
        (fun T ↦ ParS T ∨ ParS (leftNb T) ∨ ParS (rightNb T)) (14 * C_S) := by
      have h1 := isCoarsePacked_or hParS
        (isCoarsePacked_or (isCoarsePacked_leftNb hParS) (isCoarsePacked_rightNb hParS))
      exact isCoarsePacked_mono (fun _ _ h ↦ h) (by ring_nf; linarith) h1
    have hcomb := isCoarsePacked_or hSh3 (isCoarsePacked_or hCh hPar3)
    refine isCoarsePacked_mono (fun T hV h ↦ ?_) (by ring_nf; linarith) hcomb
    rcases h with ⟨S, hSV, hSS, ht⟩
    rcases coarse_touching_cases hV hSV ht with
      ⟨_, h0 | h1 | h2⟩ | ⟨hlev, h0 | h1 | h2⟩ | ⟨hlev, h0 | h1 | h2⟩
    · exact Or.inl (Or.inl (h0 ▸ hSS))
    · exact Or.inl (Or.inr (Or.inl (h1 ▸ hSS)))
    · exact Or.inl (Or.inr (Or.inr (h2 ▸ hSS)))
    · have hge2 : 2 ≤ T.level := by have := hSV.1; omega
      exact Or.inr (Or.inl ⟨hge2, Or.inl (h0 ▸ hSS)⟩)
    · have hge2 : 2 ≤ T.level := by have := hSV.1; omega
      exact Or.inr (Or.inl ⟨hge2, Or.inr (Or.inl (h1 ▸ hSS))⟩)
    · have hge2 : 2 ≤ T.level := by have := hSV.1; omega
      exact Or.inr (Or.inl ⟨hge2, Or.inr (Or.inr (h2 ▸ hSS))⟩)
    · have hge2 : 2 ≤ S.level := by have := hV.1; omega
      exact Or.inr (Or.inr (Or.inl ⟨S, hSV, hSS, hge2, h0⟩))
    · have hge2 : 2 ≤ S.level := by have := hV.1; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S, hSV, hSS, hge2, h1⟩)))
    · have hge2 : 2 ≤ S.level := by have := hV.1; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨S, hSV, hSS, hge2, h2⟩)))
  -- Family 2: `bAll` (`C_B`), already proved as `hB`.
  -- Family 3: parents of `wAll` and their same-level neighbors (`14 * C_W`).
  let ParW : CoarseTile → Prop := fun T ↦
    ∃ S, S.valid K₀ ∧ wAll K₀ δ f S ∧ 2 ≤ S.level ∧ parentOf S = T
  let F3 : CoarseTile → Prop := fun T ↦ ParW T ∨ ParW (leftNb T) ∨ ParW (rightNb T)
  have hF3 : IsCoarsePacked K₀ F3 (14 * C_W) := by
    have hP := isCoarsePacked_parents hW
    have h1 := isCoarsePacked_or hP
      (isCoarsePacked_or (isCoarsePacked_leftNb hP) (isCoarsePacked_rightNb hP))
    exact isCoarsePacked_mono (fun _ _ h ↦ h) (by dsimp only [C_W, C_S]; ring_nf; linarith) h1
  -- Family 4: boundary-wall tiles of `bAll` and neighbors of boundary-wall tiles of `wAll`.
  let WallB : CoarseTile → Prop := fun T ↦
    ∃ T₀, T₀.valid K₀ ∧ bAll K₀ δ f T₀ ∧ subTile T T₀ ∧
      (T.angInt.left = T₀.angInt.left ∨ T.angInt.right = T₀.angInt.right)
  let WallW : CoarseTile → Prop := fun T ↦
    ∃ T₁, T₁.valid K₀ ∧ wAll K₀ δ f T₁ ∧ subTile T T₁ ∧
      (T.angInt.left = T₁.angInt.left ∨ T.angInt.right = T₁.angInt.right)
  let F4 : CoarseTile → Prop := fun T ↦ WallB T ∨ WallW (leftNb T) ∨ WallW (rightNb T)
  have hF4 : IsCoarsePacked K₀ F4 C_wall := by
    have hWB : IsCoarsePacked K₀ WallB (4 + 4 * C_B) := isCoarsePacked_bdyWall hB
    have hWW : IsCoarsePacked K₀ WallW (4 + 4 * C_W) := isCoarsePacked_bdyWall hW
    have h1 := isCoarsePacked_or hWB
      (isCoarsePacked_or (isCoarsePacked_leftNb hWW) (isCoarsePacked_rightNb hWW))
    exact isCoarsePacked_mono (fun _ _ h ↦ h) (by simp only [C_wall]; linarith) h1
  -- Family 5: children of Family 4 (`1 + C_wall`).
  let F5 : CoarseTile → Prop := fun T ↦ 2 ≤ T.level ∧ F4 (parentOf T)
  have hF5 : IsCoarsePacked K₀ F5 (1 + C_wall) := isCoarsePacked_children hF4
  -- Helper: same-level sawtooth escape gives `F4`.
  have hwall_same : ∀ {A A' : CoarseTile} {k : ℕ} {T₀ : CoarseTile},
      k < K₀ → bGen K₀ δ f k T₀ → A.valid K₀ → A'.valid K₀ →
      inSaw K₀ δ f k T₀ A → ¬ inSaw K₀ δ f k T₀ A' →
      (A' = leftNb A ∨ A' = rightNb A) → F4 A := by
    intro A A' k T₀ hk hT₀ hAV hA'V hAin hA'out hnb
    by_cases hsub' : subTile A' T₀
    · have hexW : ∃ T₁, wGen K₀ δ f k T₁ ∧ subTile A' T₁ := by
        by_contra hno; push Not at hno
        exact hA'out ⟨hA'V, hsub', hno⟩
      rcases hexW with ⟨T₁, hT₁, hsub1⟩
      have hnbA : A = leftNb A' ∨ A = rightNb A' := by
        rcases hnb with rfl | rfl
        · exact Or.inr (rightNb_leftNb hAV).symm
        · exact Or.inl (leftNb_rightNb hAV).symm
      have hend := wall_endpoint_of_nb_not_sub hA'V (W_gen_valid hT₁) hnbA hsub1
        (hAin.2.2 T₁ hT₁)
      have hW' : WallW A' := ⟨T₁, W_gen_valid hT₁, ⟨k, hk, hT₁⟩, hsub1, hend⟩
      rcases hnb with rfl | rfl
      · exact Or.inr (Or.inl hW')
      · exact Or.inr (Or.inr hW')
    · have hend := wall_endpoint_of_nb_not_sub hAV (B_gen_valid hT₀) hnb hAin.2.1 hsub'
      exact Or.inl ⟨T₀, B_gen_valid hT₀, ⟨k, hk, hT₀⟩, hAin.2.1, hend⟩
  -- Combine all 5 families.
  have hall := isCoarsePacked_or hF1
    (isCoarsePacked_or hB (isCoarsePacked_or hF3 (isCoarsePacked_or hF4 hF5)))
  refine isCoarsePacked_mono (fun T hV hbdy ↦ ?_)
    (by unfold coarseCarlesonConst; simp only [C_S, C_B, C_W, C_wall]; linarith) hall
  rcases hbdy with ⟨⟨⟨k, hk, T₀, hT₀, hTsaw⟩, _⟩, T', hV', ht, hnotDom'⟩
  by_cases hS' : isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f T'
  · exact Or.inl ⟨T', hV', hS', ht⟩
  · have hnotU' : ¬ inUnionSaw K₀ δ f T' := fun hU' ↦ hnotDom' ⟨hU', hS'⟩
    have hnotSaw' : ¬ inSaw K₀ δ f k T₀ T' := fun hS'' ↦ hnotU' ⟨k, hk, T₀, hT₀, hS''⟩
    rcases coarse_touching_cases hV hV' ht with
      ⟨_, h0 | h1 | h2⟩ | ⟨hlev, hnbP⟩ | ⟨hlev, hnbC⟩
    · exfalso; subst h0; exact hnotSaw' hTsaw
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (hwall_same hk hT₀ hV hV' hTsaw hnotSaw' (Or.inl h1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (hwall_same hk hT₀ hV hV' hTsaw hnotSaw' (Or.inr h2)))))
    · -- Case B: `T.level = T'.level + 1`.
      by_cases heq0 : T = T₀
      · subst heq0; exact Or.inr (Or.inl ⟨k, hk, hT₀⟩)
      · have h2 : 2 ≤ T.level := by have := hV'.1; omega
        set P := parentOf T
        have hPV : P.valid K₀ := parentOf_valid hV h2
        have hPsub : subTile P T₀ :=
          (strictSubTile_iff_subTile_parentOf h2).mp (strictSubTile_of_ne hTsaw.2.1 heq0)
        have hPnoW : ∀ T₁, wGen K₀ δ f k T₁ → ¬ subTile P T₁ := fun T₁ hT₁ hsubP ↦
          hTsaw.2.2 T₁ hT₁ (subTile_trans (strictSubTile_parentOf h2).subTile hsubP)
        have hPsaw : inSaw K₀ δ f k T₀ P := ⟨hPV, hPsub, hPnoW⟩
        rcases hnbP with hP0 | hP1 | hP2
        · exfalso; subst hP0; exact hnotSaw' hPsaw
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2,
            hwall_same hk hT₀ hPV hV' hPsaw hnotSaw' (Or.inl hP1)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2,
            hwall_same hk hT₀ hPV hV' hPsaw hnotSaw' (Or.inr hP2)⟩)))
    · -- Case C: `T'.level = T.level + 1`.
      have h2' : 2 ≤ T'.level := by have := hV.1; omega
      set P' := parentOf T'
      have hP'V : P'.valid K₀ := parentOf_valid hV' h2'
      by_cases hsub' : subTile T' T₀
      · have hexW : ∃ T₁, wGen K₀ δ f k T₁ ∧ subTile T' T₁ := by
          by_contra hno; push Not at hno
          exact hnotSaw' ⟨hV', hsub', hno⟩
        rcases hexW with ⟨T₁, hT₁, hsub1⟩
        by_cases heq1 : T' = T₁
        · subst heq1
          have hParW : ParW P' := ⟨T', hV', ⟨k, hk, hT₁⟩, h2', rfl⟩
          rcases hnbC with h0 | h1 | h2
          · exact Or.inr (Or.inr (Or.inl (Or.inl (h0 ▸ hParW))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (h1 ▸ hParW)))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (h2 ▸ hParW)))))
        · have hP'sub1 : subTile P' T₁ :=
            (strictSubTile_iff_subTile_parentOf h2').mp (strictSubTile_of_ne hsub1 heq1)
          have hnotP'T : P' ≠ T := fun heq ↦ hTsaw.2.2 T₁ hT₁ (heq ▸ hP'sub1)
          have hnbP' : P' = leftNb T ∨ P' = rightNb T := by
            rcases hnbC with h0 | h1 | h2
            · exact absurd h0 hnotP'T
            · exact Or.inl h1
            · exact Or.inr h2
          have hnbT : T = leftNb P' ∨ T = rightNb P' := by
            rcases hnbP' with h1 | h2
            · rw [h1]; exact Or.inr (rightNb_leftNb hV).symm
            · rw [h2]; exact Or.inl (leftNb_rightNb hV).symm
          have hend := wall_endpoint_of_nb_not_sub hP'V (W_gen_valid hT₁) hnbT hP'sub1
            (hTsaw.2.2 T₁ hT₁)
          have hW' : WallW P' := ⟨T₁, W_gen_valid hT₁, ⟨k, hk, hT₁⟩, hP'sub1, hend⟩
          rcases hnbP' with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (h1 ▸ hW'))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (h2 ▸ hW'))))))
      · have hnotP'0 : ¬ subTile P' T₀ := fun hP'0 ↦
          hsub' (subTile_trans (strictSubTile_parentOf h2').subTile hP'0)
        have hnbP' : P' = leftNb T ∨ P' = rightNb T := by
          rcases hnbC with h0 | h1 | h2
          · exfalso; exact hnotP'0 (h0.symm ▸ hTsaw.2.1)
          · exact Or.inl h1
          · exact Or.inr h2
        have hend := wall_endpoint_of_nb_not_sub hV (B_gen_valid hT₀) hnbP' hTsaw.2.1 hnotP'0
        exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨T₀, B_gen_valid hT₀, ⟨k, hk, hT₀⟩,
          hTsaw.2.1, hend⟩))))

/-! ### Section 3: Refined Domain Construction (Lemma G) -/

private lemma parentCoarse_valid {δ : ℝ} {K₀ : ℕ} {S : RefCell}
    (hV : ValidCell δ K₀ S) (hb : 1 ≤ S.band) : (parentCoarse δ S).valid K₀ := by
  have hb0 : S.band ≠ 0 := by omega
  refine ⟨hb, hV.1, ?_⟩
  have hcol := hV.2.1
  change S.col < (if S.band = 0 then 16 * refN δ else 2 ^ (S.band + 3) * refN δ) at hcol
  simp only [hb0, ↓reduceIte] at hcol
  exact (Nat.div_lt_iff_lt_mul (refN_pos δ)).mpr hcol

private lemma toSet_inter_rightNb_nonempty {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) :
    (T.toSet ∩ (rightNb T).toSet).Nonempty := by
  set M := 2 ^ (T.level + 3)
  have hMlen : (M : ℝ) * T.angInt.len = 2 * π := by
    rw [CoarseTile.angInt_len]; simp only [M]; push_cast; rw [pow_add]
    have hne : (2 : ℝ) ^ T.level ≠ 0 := by positivity
    field_simp [hne]; ring
  have hr_mem : T.rBot ∈ Icc T.rBot T.rTop := ⟨le_rfl, T.rBot_lt_rTop.le⟩
  have hr_mem' : T.rBot ∈ Icc (rightNb T).rBot (rightNb T).rTop := hr_mem
  by_cases htop : T.idx + 1 = M
  · refine ⟨polar T.rBot 0, ⟨T.rBot, hr_mem, 2 * π, ?_, ?_⟩,
      ⟨T.rBot, hr_mem', 0, ?_, rfl⟩⟩
    · have hri : T.angInt.right = 2 * π := by
        change (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len = 2 * π
        have hcast : (((T.idx : ℤ) + 1 : ℤ) : ℝ) = (M : ℝ) := by exact_mod_cast htop
        rw [hcast, hMlen]
      rw [← hri]; exact ⟨T.angInt.left_lt_right.le, le_rfl⟩
    · change ((T.rBot : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * I) =
        ((T.rBot : ℝ) : ℂ) * Complex.exp (((2 * π : ℝ) : ℂ) * I)
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I]
    · have hidx : (rightNb T).idx = 0 := by
        change (T.idx + 1) % M = 0; rw [htop, Nat.mod_self]
      have hl : (rightNb T).angInt.left = 0 := by
        change ((rightNb T).idx : ℝ) * (rightNb T).angInt.len = 0; rw [hidx]; simp
      rw [← hl]; exact ⟨le_rfl, (rightNb T).angInt.left_lt_right.le⟩
  · have hidx : (rightNb T).idx = T.idx + 1 := by
      change (T.idx + 1) % M = T.idx + 1; exact Nat.mod_eq_of_lt (by have := hV.2.2; omega)
    have hri : T.angInt.right = (rightNb T).angInt.left := by
      change (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len =
        ((rightNb T).idx : ℝ) * (rightNb T).angInt.len
      rw [rightNb_angInt_len, hidx]; push_cast; rfl
    refine ⟨polar T.rBot T.angInt.right,
      ⟨T.rBot, hr_mem, T.angInt.right, ⟨T.angInt.left_lt_right.le, le_rfl⟩, rfl⟩,
      ⟨T.rBot, hr_mem', T.angInt.right, ?_, rfl⟩⟩
    rw [hri]; exact ⟨le_rfl, (rightNb T).angInt.left_lt_right.le⟩

private lemma toSet_inter_leftNb_nonempty {K₀ : ℕ} {T : CoarseTile} (hV : T.valid K₀) :
    (T.toSet ∩ (leftNb T).toSet).Nonempty := by
  have h := toSet_inter_rightNb_nonempty (leftNb_valid hV)
  rw [rightNb_leftNb hV, Set.inter_comm] at h
  exact h

private lemma norm_sub_zero_le_quarter_epsLo {R δ : ℝ} {f : ℂ → ℂ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (3 / (4 * (refN δ : ℝ)))) :
    ‖f z - f 0‖ ≤ epsLo δ / 4 := by
  have hN16 : (16 : ℝ) ≤ refN δ := by exact_mod_cast sixteen_le_refN δ
  have hNpos : (0 : ℝ) < refN δ := by linarith
  have hr_le : 3 / (4 * (refN δ : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hseg : segment ℝ (0 : ℂ) z ⊆ closedBall (0 : ℂ) (1 / 2) :=
    (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset
      (mem_closedBall_zero_iff.mpr (by norm_num))
      (closedBall_subset_closedBall hr_le hz)
  have hderiv : ∀ ζ ∈ segment ℝ (0 : ℂ) z, ‖deriv f ζ‖ ≤ 2 := fun ζ hζ ↦ by
    have hc := norm_deriv_le_inv_one_sub_norm hR hf hbd
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (hseg hζ))
    have hinv2 : (1 - ‖ζ‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [mem_closedBall_zero_iff.mp (hseg hζ)])
    rw [one_div] at hc; linarith
  have hmv := (convex_segment (0 : ℂ) z).norm_image_sub_le_of_norm_deriv_le
    (fun ζ hζ ↦ hf.differentiableAt (isOpen_ball.mem_nhds
      ((closedBall_subset_ball (by linarith : (1 / 2 : ℝ) < R)) (hseg hζ))))
    hderiv (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_zero] at hmv
  have hzn : ‖z‖ ≤ 3 / (4 * (refN δ : ℝ)) := mem_closedBall_zero_iff.mp hz
  have hinv := inv_refN_le_epsLo δ
  have heq : 2 * (3 / (4 * (refN δ : ℝ))) = (3 / 2) * (1 / (refN δ : ℝ)) := by ring
  linarith [epsLo_pos δ]

private lemma dyadic_disjoint_of_level_eq_ne_idx {I J : DyadicInt}
    (hlev : I.level = J.level) (hne : I.idx ≠ J.idx) : Disjoint I.toSet J.toSet := by
  rcases DyadicInt.dyadic_subset_or_disjoint hlev.le with hsub | hdisj
  · exfalso
    have hbd := (dyadic_subset_iff_div hlev.le).mp hsub
    rw [hlev, Nat.sub_self, pow_zero, mul_one, mul_one] at hbd
    omega
  · exact hdisj

/-- Explicit `δ`-only Carleson packing constant for the refined boundary layer `B_∂`. -/
def domainCarlesonConst (δ : ℝ) : ℝ :=
  (refExp δ : ℝ) * (refN δ : ℝ) +
    (refN δ : ℝ) * (1 + sharpConst (epsLo δ) + coarseCarlesonConst δ)

lemma domainCarlesonConst_nonneg (δ : ℝ) : 0 ≤ domainCarlesonConst δ := by
  unfold domainCarlesonConst
  positivity [sharpConst_pos (epsLo_pos δ), coarseCarlesonConst_nonneg δ]

private lemma osc_le_on_validCell_epsLo {R δ : ℝ} {f : ℂ → ℂ} {K₀ : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {S : RefCell} (hV : ValidCell δ K₀ S)
    {z w : ℂ} (hz : z ∈ cellSet δ S) (hw : w ∈ cellSet δ S) :
    ‖f z - f w‖ ≤ epsLo δ / 16 :=
  (osc_le_on_validCell (m := refExp δ) hR hf hbd hV hz hw).trans (by
    have hinv := inv_refN_le_epsLo δ
    rw [show (3 : ℝ) / ((2 ^ refExp δ : ℕ) : ℝ) = 3 * (1 / (refN δ : ℝ)) by
      change (3 : ℝ) / (refN δ : ℝ) = _; ring]
    linarith [epsLo_pos δ])

/-- **Lemma G (`exists_carlesonDomain`)**: produces a finite-depth refined polar grid
`D : CarlesonDomain δ f (domainCarlesonConst δ) (coarseCarlesonConst δ)` with `D.sigma ≤ σ_max / 2`
separating `{‖f‖ < epsLo δ}` from `{‖f‖ ≥ alphaHi δ}` and Carleson-packed refined and top-level
boundaries. -/
theorem exists_carlesonDomain {R δ σ_max : ℝ} {f : ℂ → ℂ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hσ_pos : 0 < σ_max) (hR_σ : 1 + σ_max < R) :
    ∃ D : CarlesonDomain δ f (domainCarlesonConst δ) (coarseCarlesonConst δ),
      D.sigma ≤ σ_max / 2 := by
  classical
  obtain ⟨K₀, hK₀1, hσ0, hσ_le, hosc_ext⟩ :=
    exists_fine_maxLevel (η := epsLo δ / 16) hf (by linarith [epsLo_pos δ]) hσ_pos hR_σ
  set σ : ℝ := min (σ_max / 2) (1 / (2 : ℝ) ^ (K₀ + 2))
  let coreIn : Prop := ‖f 0‖ < (3 / 2) * epsLo δ
  let inDom : RefCell → Prop := fun S ↦
    if S.band = 0 then
      if S.row = 2 then coreIn
      else ∃ z ∈ cellSet δ S, ‖f z‖ < (3 / 2) * epsLo δ
    else if isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f (parentCoarse δ S) then
      ∃ z ∈ cellSet δ S, ‖f z‖ < (3 / 2) * epsLo δ
    else inCoarseDom K₀ δ f (parentCoarse δ S)
  have hε_pos := epsLo_pos δ
  have hε_hi := epsLo_le_quarter_alphaHi hδ0 hδ1
  have hα_pos := alphaHi_pos hδ0
  -- Level-`K₀` coarse tiles lie in `extrudedCoarseSet K₀ σ j` and are never sharp.
  have htop_sub : ∀ j < 2 ^ (K₀ + 3),
      (CoarseTile.mk K₀ j).toSet ⊆ extrudedCoarseSet K₀ σ j := by
    rintro j _ z ⟨r, hr, θ, hθ, rfl⟩
    refine ⟨r, ⟨hr.1, ?_⟩, θ, hθ, rfl⟩
    have hlt := (CoarseTile.mk K₀ j).rTop_lt_one
    linarith [hr.2]
  have htop_not_sharp : ∀ j < 2 ^ (K₀ + 3),
      ¬ isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f ⟨K₀, j⟩ := by
    intro j hj ⟨⟨z, hz, hfz⟩, ⟨w, hw, hfw⟩⟩
    have hosc := hosc_ext j hj w (htop_sub j hj hw) z (htop_sub j hj hz)
    have hdiff : ‖f w‖ - ‖f z‖ ≤ ‖f w - f z‖ := norm_sub_norm_le _ _
    have hmid : alphaMid δ = 3 * epsLo δ := by
      change alphaMid δ = 3 * (alphaMid δ / 3); ring
    linarith
  have hcore_close : ∀ z ∈ closedBall (0 : ℂ) (3 / (4 * (refN δ : ℝ))),
      (coreIn → ‖f z‖ < alphaHi δ) ∧ (¬ coreIn → epsLo δ ≤ ‖f z‖) := by
    intro z hz
    have hcl := norm_sub_zero_le_quarter_epsLo hR hf hbd hz
    constructor
    · intro hci
      have h1 : ‖f z‖ - ‖f 0‖ ≤ ‖f z - f 0‖ := norm_sub_norm_le _ _
      linarith
    · intro hnci
      have hge : (3 / 2) * epsLo δ ≤ ‖f 0‖ := le_of_not_gt hnci
      have h1 : ‖f 0‖ - ‖f z‖ ≤ ‖f z - f 0‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith
  have hcore_bd : ∀ z ∈ closedBall (0 : ℂ) (rMin δ),
      (coreIn → ‖f z‖ < alphaHi δ) ∧ (¬ coreIn → epsLo δ ≤ ‖f z‖) := by
    intro z hz
    have hNpos : (0 : ℝ) < refN δ := by exact_mod_cast refN_pos δ
    have hle : rMin δ ≤ 3 / (4 * (refN δ : ℝ)) := by
      change 1 / (2 * (refN δ : ℝ)) ≤ 3 / (4 * (refN δ : ℝ))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact hcore_close z (closedBall_subset_closedBall hle hz)
  have hcell_bd : ∀ S, ValidCell δ K₀ S → ∀ z ∈ cellSet δ S,
      (inDom S → ‖f z‖ < alphaHi δ) ∧ (¬ inDom S → epsLo δ ≤ ‖f z‖) := by
    intro S hV z hz
    by_cases hb0 : S.band = 0
    · by_cases hr2 : S.row = 2
      · have hz_cb : z ∈ closedBall (0 : ℂ) (3 / (4 * (refN δ : ℝ))) := by
          rcases hz with ⟨r, hr, θ, _, rfl⟩
          rw [mem_closedBall_zero_iff, norm_polar ((cellRBot_nonneg δ S).trans hr.1)]
          have htop : cellRTop δ S = 3 / (4 * (refN δ : ℝ)) := by
            change (if S.band = 0 then ((S.row + 1 : ℕ) : ℝ) / (4 * (refN δ : ℝ)) else _) = _
            simp only [hb0, hr2, ↓reduceIte]; norm_num
          linarith [hr.2]
        have hin_eq : inDom S ↔ coreIn := by simp only [inDom, hb0, hr2, ↓reduceIte]
        simpa only [hin_eq] using hcore_close z hz_cb
      · have hin_eq : inDom S ↔ ∃ w ∈ cellSet δ S, ‖f w‖ < (3 / 2) * epsLo δ := by
          simp only [inDom, hb0, hr2, ↓reduceIte]
        rw [hin_eq]
        constructor
        · rintro ⟨w, hw, hfw⟩
          have hosc := osc_le_on_validCell_epsLo hR hf hbd hV hz hw
          have hdiff : ‖f z‖ - ‖f w‖ ≤ ‖f z - f w‖ := norm_sub_norm_le _ _
          linarith
        · intro hnot
          have hge : (3 / 2) * epsLo δ ≤ ‖f z‖ := by
            by_contra hlt; push Not at hlt; exact hnot ⟨z, hz, hlt⟩
          linarith
    · have hb1 : 1 ≤ S.band := by omega
      by_cases hsh : isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f (parentCoarse δ S)
      · have hin_eq : inDom S ↔ ∃ w ∈ cellSet δ S, ‖f w‖ < (3 / 2) * epsLo δ := by
          simp only [inDom, hb0, hsh, ↓reduceIte]
        rw [hin_eq]
        constructor
        · rintro ⟨w, hw, hfw⟩
          have hosc := osc_le_on_validCell_epsLo hR hf hbd hV hz hw
          have hdiff : ‖f z‖ - ‖f w‖ ≤ ‖f z - f w‖ := norm_sub_norm_le _ _
          linarith
        · intro hnot
          have hge : (3 / 2) * epsLo δ ≤ ‖f z‖ := by
            by_contra hlt; push Not at hlt; exact hnot ⟨z, hz, hlt⟩
          linarith
      · have hin_eq : inDom S ↔ inCoarseDom K₀ δ f (parentCoarse δ S) := by
          simp only [inDom, hb0, hsh, ↓reduceIte]
        rw [hin_eq]
        have hzT : z ∈ (parentCoarse δ S).toSet := cellSet_subset_parentCoarse hV hb1 hz
        have hTV : (parentCoarse δ S).valid K₀ := parentCoarse_valid hV hb1
        constructor
        · intro hin
          have hlt := norm_lt_of_inUnionSaw_not_sharp hδ0 hδ1 hin.1 hsh z hzT
          linarith
        · intro hnot
          have hnotU : ¬ inUnionSaw K₀ δ f (parentCoarse δ S) := fun hU ↦ hnot ⟨hU, hsh⟩
          have hge := norm_ge_of_not_inUnionSaw_not_sharp hδ0 hδ1 hTV hsh hnotU z hzT
          linarith
  have htop_inDom_eq : ∀ j < 2 ^ (K₀ + 3), ∀ r < refN δ, ∀ b < refN δ,
      inDom ⟨K₀, r, j * refN δ + b⟩ ↔ inCoarseDom K₀ δ f ⟨K₀, j⟩ := by
    intro j hj r _ b hb
    have hK0 : K₀ ≠ 0 := by omega
    have hp : parentCoarse δ ⟨K₀, r, j * refN δ + b⟩ = ⟨K₀, j⟩ := by
      have hdiv : (j * refN δ + b) / refN δ = j := by
        rw [mul_comm, Nat.mul_add_div (refN_pos δ), Nat.div_eq_of_lt hb, add_zero]
      change CoarseTile.mk K₀ ((j * refN δ + b) / refN δ) = CoarseTile.mk K₀ j
      rw [hdiv]
    have hns := htop_not_sharp j hj
    simp only [inDom, hK0, ↓reduceIte, hp, hns]
  have htop_coarse : ∀ j < 2 ^ (K₀ + 3),
      (∀ r₁ < refN δ, ∀ b₁ < refN δ, ∀ r₂ < refN δ, ∀ b₂ < refN δ,
        inDom ⟨K₀, r₁, j * refN δ + b₁⟩ ↔ inDom ⟨K₀, r₂, j * refN δ + b₂⟩) ∧
      (∀ z ∈ extrudedCoarseSet K₀ σ j, ∀ w ∈ extrudedCoarseSet K₀ σ j,
        ‖f z - f w‖ ≤ epsLo δ / 16) ∧
      (∀ z ∈ extrudedCoarseSet K₀ σ j,
        (inDom ⟨K₀, 0, j * refN δ⟩ → ‖f z‖ < alphaHi δ) ∧
        (¬ inDom ⟨K₀, 0, j * refN δ⟩ → epsLo δ ≤ ‖f z‖)) := by
    intro j hj
    have h0_eq : inDom ⟨K₀, 0, j * refN δ⟩ ↔ inCoarseDom K₀ δ f ⟨K₀, j⟩ := by
      simpa using htop_inDom_eq j hj 0 (refN_pos δ) 0 (refN_pos δ)
    refine ⟨fun r₁ hr₁ b₁ hb₁ r₂ hr₂ b₂ hb₂ ↦
        (htop_inDom_eq j hj r₁ hr₁ b₁ hb₁).trans (htop_inDom_eq j hj r₂ hr₂ b₂ hb₂).symm,
      hosc_ext j hj, fun z hz ↦ ?_⟩
    set T := CoarseTile.mk K₀ j
    have hTV : T.valid K₀ := ⟨hK₀1, le_rfl, hj⟩
    have hns := htop_not_sharp j hj
    let z₀ : ℂ := polar T.rBot T.midAng
    have hz₀T : z₀ ∈ T.toSet := ⟨T.rBot, ⟨le_rfl, T.rBot_lt_rTop.le⟩, T.midAng,
      T.midAng_mem_toIcc, rfl⟩
    have hosc := hosc_ext j hj z hz z₀ (htop_sub j hj hz₀T)
    rw [h0_eq]
    constructor
    · intro hin
      have hlt := norm_lt_of_inUnionSaw_not_sharp hδ0 hδ1 hin.1 hns z₀ hz₀T
      have hdiff : ‖f z‖ - ‖f z₀‖ ≤ ‖f z - f z₀‖ := norm_sub_norm_le _ _
      linarith
    · intro hnot
      have hnotU : ¬ inUnionSaw K₀ δ f T := fun hU ↦ hnot ⟨hU, hns⟩
      have hge := norm_ge_of_not_inUnionSaw_not_sharp hδ0 hδ1 hTV hns hnotU z₀ hz₀T
      have hdiff : ‖f z₀‖ - ‖f z‖ ≤ ‖f z - f z₀‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith
  have htop_bdy_carleson : ∀ L : DyadicInt, ∀ F : Finset ℕ,
      (∀ j ∈ F, j < 2 ^ (K₀ + 3) ∧
        inDom ⟨K₀, 0, j * refN δ⟩ ∧
        (¬ inDom ⟨K₀, 0, ((j + 2 ^ (K₀ + 3) - 1) % 2 ^ (K₀ + 3)) * refN δ⟩ ∨
         ¬ inDom ⟨K₀, 0, ((j + 1) % 2 ^ (K₀ + 3)) * refN δ⟩) ∧
        (CoarseTile.angInt ⟨K₀, j⟩).toSet ⊆ L.toSet) →
      ∑ j ∈ F, (CoarseTile.angInt ⟨K₀, j⟩).len ≤ coarseCarlesonConst δ * L.len := by
    intro L F hF
    have hinj : Set.InjOn (fun j ↦ CoarseTile.mk K₀ j) (F : Set ℕ) :=
      fun _ _ _ _ h ↦ (CoarseTile.mk.injEq ..).mp h |>.2
    rw [← Finset.sum_image (f := fun T : CoarseTile ↦ T.angInt.len) hinj]
    refine coarseBdy_carleson_packing (K₀ := K₀) hR hf hbd hne hδ0 hδ1 L
      (F.image (CoarseTile.mk K₀)) ?_
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨j, hjF, rfl⟩
    obtain ⟨hj, hin, hnb, hsubL⟩ := hF j hjF
    have hTV : (CoarseTile.mk K₀ j).valid K₀ := ⟨hK₀1, le_rfl, hj⟩
    have hinC : inCoarseDom K₀ δ f ⟨K₀, j⟩ :=
      (htop_inDom_eq j hj 0 (refN_pos δ) 0 (refN_pos δ)).mp (by simpa using hin)
    refine ⟨hTV, ⟨hinC, ?_⟩, hsubL⟩
    rcases hnb with hL | hR'
    · refine ⟨leftNb ⟨K₀, j⟩, leftNb_valid hTV, toSet_inter_leftNb_nonempty hTV, ?_⟩
      intro hinL
      have hjL : (leftNb ⟨K₀, j⟩).idx < 2 ^ (K₀ + 3) := (leftNb_valid hTV).2.2
      exact hL (by
        have h1 := (htop_inDom_eq (leftNb ⟨K₀, j⟩).idx hjL 0 (refN_pos δ) 0 (refN_pos δ)).mpr hinL
        rw [add_zero] at h1
        exact h1)
    · refine ⟨rightNb ⟨K₀, j⟩, rightNb_valid hTV, toSet_inter_rightNb_nonempty hTV, ?_⟩
      intro hinR
      have hjR : (rightNb ⟨K₀, j⟩).idx < 2 ^ (K₀ + 3) := (rightNb_valid hTV).2.2
      exact hR' (by
        have h1 := (htop_inDom_eq (rightNb ⟨K₀, j⟩).idx hjR 0 (refN_pos δ) 0 (refN_pos δ)).mpr hinR
        rw [add_zero] at h1
        exact h1)
  have hbdy_carleson : ∀ L : DyadicInt, ∀ F : Finset RefCell,
      (∀ S ∈ F, IsBdyCell δ K₀ inDom S ∧ 1 ≤ S.band ∧
        (cellAngInt δ S).toSet ⊆ L.toSet) →
      ∑ S ∈ F, (cellAngInt δ S).len ≤ domainCarlesonConst δ * L.len := by
    intro L F hF
    set F_small := F.filter (fun S ↦ L.level ≤ (parentCoarse δ S).angInt.level)
    set F_big := F.filter (fun S ↦ ¬ L.level ≤ (parentCoarse δ S).angInt.level)
    have hsplit : ∑ S ∈ F, (cellAngInt δ S).len =
        ∑ S ∈ F_small, (cellAngInt δ S).len + ∑ S ∈ F_big, (cellAngInt δ S).len :=
      (Finset.sum_filter_add_sum_filter_not F _ (fun S ↦ (cellAngInt δ S).len)).symm
    rw [hsplit]
    -- Part 1 (`F_big`): `parentCoarse` strictly coarser than `L`, at most `refExp δ` bands.
    have hbig : ∑ S ∈ F_big, (cellAngInt δ S).len ≤ (refExp δ : ℝ) * (refN δ : ℝ) * L.len := by
      set idxSet : Finset (ℕ × ℕ) := Finset.Icc 1 (refExp δ) ×ˢ Finset.range (refN δ)
      let key : RefCell → ℕ × ℕ := fun S ↦ (L.level - (S.band + 3), S.row)
      have hmaps : ∀ S ∈ F_big, key S ∈ idxSet := fun S hS ↦ by
        have hSF := (Finset.mem_filter.mp hS).1
        have hgt : (parentCoarse δ S).angInt.level < L.level :=
          Nat.lt_of_not_ge (Finset.mem_filter.mp hS).2
        have hV := (hF S hSF).1.1
        have hb1 := (hF S hSF).2.1
        have hb0 : S.band ≠ 0 := by omega
        have hle : L.level ≤ (cellAngInt δ S).level := dyadic_level_le_of_subset (hF S hSF).2.2
        change L.level ≤ (if S.band = 0 then refExp δ + 4 else S.band + 3 + refExp δ) at hle
        simp only [hb0, ↓reduceIte] at hle
        change S.band + 3 < L.level at hgt
        have hrow : S.row < refN δ := by
          have := hV.2.2; simp only [hb0, ↓reduceIte] at this; exact this
        dsimp only [key]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr hrow⟩
      have hfib : ∑ S ∈ F_big, (cellAngInt δ S).len =
          ∑ p ∈ idxSet, ∑ S ∈ F_big.filter (fun S ↦ key S = p), (cellAngInt δ S).len :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      rw [hfib]
      have hterm : ∀ p ∈ idxSet,
          ∑ S ∈ F_big.filter (fun S ↦ key S = p), (cellAngInt δ S).len ≤ L.len := fun p _ ↦ by
        refine sum_len_le_of_pairwiseDisjoint _ (cellAngInt δ) L
          (fun S hS ↦ (hF S (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2.2) ?_
        intro S₁ h₁ S₂ h₂ hne'
        have h1b := (Finset.mem_filter.mp h₁).1
        have h2b := (Finset.mem_filter.mp h₂).1
        have hk1 := (Finset.mem_filter.mp h₁).2
        have hk2 := (Finset.mem_filter.mp h₂).2
        have hgt1 : S₁.band + 3 < L.level := Nat.lt_of_not_ge (Finset.mem_filter.mp h1b).2
        have hgt2 : S₂.band + 3 < L.level := Nat.lt_of_not_ge (Finset.mem_filter.mp h2b).2
        have hkeq := hk1.trans hk2.symm
        have hband : S₁.band = S₂.band := by
          have := congrArg Prod.fst hkeq; dsimp only [key] at this; omega
        have hrow : S₁.row = S₂.row := congrArg Prod.snd hkeq
        have hcol : S₁.col ≠ S₂.col := by
          intro hc; apply hne'
          cases S₁; cases S₂; simp only at hband hrow hc; subst hband; subst hrow; subst hc; rfl
        refine dyadic_disjoint_of_level_eq_ne_idx ?_ ?_
        · change colExp δ S₁.band = colExp δ S₂.band; rw [hband]
        · change (S₁.col : ℤ) ≠ (S₂.col : ℤ); exact_mod_cast hcol
      calc ∑ p ∈ idxSet, ∑ S ∈ F_big.filter (fun S ↦ key S = p), (cellAngInt δ S).len
          ≤ ∑ _p ∈ idxSet, L.len := Finset.sum_le_sum hterm
        _ = (idxSet.card : ℝ) * L.len := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (refExp δ : ℝ) * (refN δ : ℝ) * L.len := by
            simp only [idxSet, Finset.card_product, Nat.card_Icc, Finset.card_range]
            rw [show refExp δ + 1 - 1 = refExp δ by omega]; push_cast; rfl
    -- Part 2 (`F_small`): `parentCoarse δ S` lies inside `L` and is level-1, sharp, or `C_∂`.
    have hsmall : ∑ S ∈ F_small, (cellAngInt δ S).len ≤
        (refN δ : ℝ) * (1 + sharpConst (epsLo δ) + coarseCarlesonConst δ) * L.len := by
      set Ts := F_small.image (parentCoarse δ)
      have hfib : ∑ S ∈ F_small, (cellAngInt δ S).len =
          ∑ T ∈ Ts, ∑ S ∈ F_small.filter (fun S ↦ parentCoarse δ S = T), (cellAngInt δ S).len :=
        (Finset.sum_fiberwise_of_maps_to
          (fun S hS ↦ Finset.mem_image_of_mem (parentCoarse δ) hS) _).symm
      rw [hfib]
      have hperT : ∀ T ∈ Ts,
          ∑ S ∈ F_small.filter (fun S ↦ parentCoarse δ S = T), (cellAngInt δ S).len ≤
            (refN δ : ℝ) * T.angInt.len := by
        intro T _
        set G := F_small.filter (fun S ↦ parentCoarse δ S = T)
        have hmaps : ∀ S ∈ G, S.row ∈ Finset.range (refN δ) := fun S hS ↦ by
          have hSF := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
          have hb0 : S.band ≠ 0 := by have := (hF S hSF).2.1; omega
          have hrow := (hF S hSF).1.1.2.2; simp only [hb0, ↓reduceIte] at hrow
          exact Finset.mem_range.mpr hrow
        have hrfib : ∑ S ∈ G, (cellAngInt δ S).len =
            ∑ r ∈ Finset.range (refN δ), ∑ S ∈ G.filter (fun S ↦ S.row = r),
              (cellAngInt δ S).len :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        rw [hrfib]
        have hrterm : ∀ r ∈ Finset.range (refN δ),
            ∑ S ∈ G.filter (fun S ↦ S.row = r), (cellAngInt δ S).len ≤ T.angInt.len := by
          intro r _
          refine sum_len_le_of_pairwiseDisjoint _ (cellAngInt δ) T.angInt ?_ ?_
          · intro S hS
            have hSG := (Finset.mem_filter.mp hS).1
            have hSF := (Finset.mem_filter.mp (Finset.mem_filter.mp hSG).1).1
            have hpT := (Finset.mem_filter.mp hSG).2
            rw [← hpT]; exact cellAngInt_subset_parentCoarse (hF S hSF).2.1
          · intro S₁ h₁ S₂ h₂ hne'
            have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
            have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
            have hband : S₁.band = S₂.band :=
              congrArg CoarseTile.level (hp1.trans hp2.symm)
            have hrow : S₁.row = S₂.row :=
              (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
            have hcol : S₁.col ≠ S₂.col := by
              intro hc; apply hne'
              cases S₁; cases S₂; simp only at hband hrow hc; subst hband; subst hrow; subst hc; rfl
            refine dyadic_disjoint_of_level_eq_ne_idx ?_ ?_
            · change colExp δ S₁.band = colExp δ S₂.band; rw [hband]
            · change (S₁.col : ℤ) ≠ (S₂.col : ℤ); exact_mod_cast hcol
        calc ∑ r ∈ Finset.range (refN δ),
              ∑ S ∈ G.filter (fun S ↦ S.row = r), (cellAngInt δ S).len
            ≤ ∑ _r ∈ Finset.range (refN δ), T.angInt.len := Finset.sum_le_sum hrterm
          _ = (refN δ : ℝ) * T.angInt.len := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hLev1 : IsCoarsePacked K₀ (fun T ↦ T.level = 1) 1 := by
        intro L' F' hF'
        rw [one_mul]
        refine sum_len_le_of_pairwiseDisjoint F' CoarseTile.angInt L'
          (fun T hT ↦ (hF' T hT).2.2) ?_
        intro T₁ h₁ T₂ h₂ hne'
        have hlev : T₁.level = T₂.level := (hF' T₁ h₁).2.1.trans (hF' T₂ h₂).2.1.symm
        have hidx : T₁.idx ≠ T₂.idx := by
          intro hi; apply hne'
          cases T₁; cases T₂; simp only at hlev hi; subst hlev; subst hi; rfl
        refine dyadic_disjoint_of_level_eq_ne_idx ?_ ?_
        · change T₁.level + 3 = T₂.level + 3; omega
        · change (T₁.idx : ℤ) ≠ (T₂.idx : ℤ); exact_mod_cast hidx
      have hSh : IsCoarsePacked K₀
          (isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f) (sharpConst (epsLo δ)) :=
        fun L' F' hF' ↦ sharp_carleson_packing_epsLo hR hf hbd L' F' hF'
      have hCb : IsCoarsePacked K₀ (isCoarseBdy K₀ δ f) (coarseCarlesonConst δ) :=
        coarseBdy_carleson_packing hR hf hbd hne hδ0 hδ1
      have hUnion := isCoarsePacked_or hLev1 (isCoarsePacked_or hSh hCb)
      have hTs_pack : ∑ T ∈ Ts, T.angInt.len ≤
          (1 + (sharpConst (epsLo δ) + coarseCarlesonConst δ)) * L.len := by
        refine hUnion L Ts fun T hT ↦ ?_
        rcases Finset.mem_image.mp hT with ⟨S, hSm, rfl⟩
        have hSF := (Finset.mem_filter.mp hSm).1
        have hLle := (Finset.mem_filter.mp hSm).2
        obtain ⟨⟨hV, hinS, S', hV', htouch, hnotS'⟩, hb1, hsubL⟩ := hF S hSF
        have hTV : (parentCoarse δ S).valid K₀ := parentCoarse_valid hV hb1
        have hTL : (parentCoarse δ S).angInt.toSet ⊆ L.toSet := by
          rcases DyadicInt.dyadic_subset_or_disjoint hLle with hsub | hdisj
          · exact hsub
          · exfalso
            have hneI : (cellAngInt δ S).toSet.Nonempty :=
              ⟨(cellAngInt δ S).left, le_rfl, (cellAngInt δ S).left_lt_right⟩
            obtain ⟨x, hx⟩ := hneI
            exact Set.disjoint_left.mp hdisj (hsubL hx) (cellAngInt_subset_parentCoarse hb1 hx)
        refine ⟨hTV, ?_, hTL⟩
        by_cases hsh : isSharp ((5 / 4) * epsLo δ) (alphaMid δ) f (parentCoarse δ S)
        · exact Or.inr (Or.inl hsh)
        · have hb0 : S.band ≠ 0 := by omega
          have hinC : inCoarseDom K₀ δ f (parentCoarse δ S) := by
            simpa only [inDom, hb0, hsh, ↓reduceIte] using hinS
          by_cases hb0' : S'.band = 0
          · left
            rcases htouch with ⟨z, ⟨r₁, hr₁, θ₁, _, rfl⟩, ⟨r₂, hr₂, θ₂, _, hzeq⟩⟩
            have hr1_nn : 0 ≤ r₁ := (cellRBot_nonneg δ S).trans hr₁.1
            have hr2_nn : 0 ≤ r₂ := (cellRBot_nonneg δ S').trans hr₂.1
            have hreq : r₁ = r₂ := by
              have := congrArg norm hzeq
              rwa [norm_polar hr1_nn, norm_polar hr2_nn] at this
            have hr_lo : 1 - 1 / (2 : ℝ) ^ S.band ≤ r₁ := by
              have hbot : 1 - 1 / (2 : ℝ) ^ S.band ≤ cellRBot δ S := by
                change _ ≤ (if S.band = 0 then _ else _)
                simp only [hb0, ↓reduceIte]
                have : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * (refN δ : ℝ)) := by positivity
                linarith
              exact hbot.trans hr₁.1
            have hr_hi : r₂ ≤ 1 / 2 := hr₂.2.trans (cellRTop_le_half_of_band_zero hV' hb0')
            have h2le : (2 : ℝ) ^ S.band ≤ 2 := by
              have hinv : (1 / 2 : ℝ) ≤ 1 / (2 : ℝ) ^ S.band := by linarith
              rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hinv; linarith
            have hble1 : S.band ≤ 1 := by
              by_contra hgt; push Not at hgt
              have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ S.band := by
                calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  _ ≤ (2 : ℝ) ^ S.band := pow_le_pow_right₀ (by norm_num) hgt
              linarith
            change S.band = 1; omega
          · right; right
            have hb1' : 1 ≤ S'.band := by omega
            refine ⟨hinC, parentCoarse δ S', parentCoarse_valid hV' hb1', ?_, ?_⟩
            · rcases htouch with ⟨z, hz1, hz2⟩
              exact ⟨z, cellSet_subset_parentCoarse hV hb1 hz1,
                cellSet_subset_parentCoarse hV' hb1' hz2⟩
            · intro hinC'
              apply hnotS'
              simp only [inDom, hb0', hinC'.2, ↓reduceIte]
              exact hinC'
      calc ∑ T ∈ Ts, ∑ S ∈ F_small.filter (fun S ↦ parentCoarse δ S = T), (cellAngInt δ S).len
          ≤ ∑ T ∈ Ts, (refN δ : ℝ) * T.angInt.len := Finset.sum_le_sum hperT
        _ = (refN δ : ℝ) * ∑ T ∈ Ts, T.angInt.len := (Finset.mul_sum _ _ _).symm
        _ ≤ (refN δ : ℝ) * ((1 + (sharpConst (epsLo δ) + coarseCarlesonConst δ)) * L.len) :=
            mul_le_mul_of_nonneg_left hTs_pack (Nat.cast_nonneg _)
        _ = (refN δ : ℝ) * (1 + sharpConst (epsLo δ) + coarseCarlesonConst δ) * L.len := by ring
    unfold domainCarlesonConst
    linarith
  have hfn_inDom : (fun S ↦ decide (inDom S) = true) = inDom :=
    funext fun S ↦ decide_eq_true_eq
  exact ⟨{
    maxLevel := K₀
    hmaxLevel := hK₀1
    sigma := σ
    hsigma_pos := hσ0
    isCoreIn := decide coreIn
    isInDom := fun S ↦ decide (inDom S)
    hinner_ring := fun _ _ ↦ by simp only [decide_eq_true_eq]; rfl
    hcore_bd := fun z hz ↦ by simpa only [decide_eq_true_eq] using hcore_bd z hz
    hcell_bd := fun S hV z hz ↦ by simpa only [decide_eq_true_eq] using hcell_bd S hV z hz
    hcell_osc := fun S hV z hz w hw ↦ osc_le_on_validCell_epsLo hR hf hbd hV hz hw
    htop_coarse := fun j hj ↦ by
      simp only [decide_eq_true_eq]
      simpa only [refN_eq_two_pow_refExp] using htop_coarse j hj
    hbdy_carleson := fun L F hF ↦ by rw [hfn_inDom] at hF; exact hbdy_carleson L F hF
    htop_bdy_carleson := fun L F hF ↦ by
      simp only [decide_eq_true_eq] at hF; exact htop_bdy_carleson L F hF
  }, hσ_le⟩

end Complex.WickDomain
