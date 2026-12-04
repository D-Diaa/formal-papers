/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiscreteConjugate

/-!
# Uniform Collar Oscillation Bounds for the Discrete Harmonic Conjugate

General discrete harmonic conjugate oscillation bounds on refined dyadic squares and across
edge-touching Whitney squares with Neumann obstacles `Ω : Finset (ℤ × ℤ)`, specialized to obtain
a uniform `δ`-only collar oscillation bound for the discrete harmonic conjugate on a
`CarlesonContour`. All results are proved under standard Lean axioms.

## Main declarations

- `sqMidCell`, `sqMidCell_def`, `sqMidCell_zero`: canonical level-`k` center cell of a dyadic
  square.
- `discreteConjOscBound`, `discreteConjOscBound_def`, `discreteConjOscBound_pos`: parameterized
  discrete harmonic conjugate oscillation bound.
- `conjCollarBound`, `conjCollarBound_def`, `conjCollarBound_pos`: `δ`-only collar bound.
- `abs_discGrad_F_of_free_box`: interior discrete gradient bound avoiding `Ω` where `discLap U = 0`.
- `abs_discConj_sub_vert_gridSquare`, `abs_discConj_sub_horiz_gridSquare`: line-integration bounds
  inside a refined dyadic square avoiding `Ω`.
- `abs_discConj_sqMid_sub_le_of_edgeTouch`: center-to-center edge oscillation bound avoiding `Ω`.
- `exists_mem_gridRefineSquare_abs_discConj_sub_le_of_edgeTouch_obstacle`: flat-edge Neumann
  reflection bridge into an obstacle square.
- `exists_discrete_conjugate_family`: uniform `δ`-only discrete potential and conjugate family.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real

namespace PaperLib.Analysis.CoronaCauchyBeltrami

/-! ### Section 1: Oscillation Constants and General Grid Estimates -/

/-- Canonical level-`k` center cell of a dyadic square `q`. -/
@[expose] public def sqMidCell (k : ℕ) (q : ℕ × ℤ × ℤ) : ℤ × ℤ :=
  (q.2.1 * (2 : ℤ) ^ (k - q.1) + (2 : ℤ) ^ (k - q.1) / 2,
   q.2.2 * (2 : ℤ) ^ (k - q.1) + (2 : ℤ) ^ (k - q.1) / 2)

/-- Unfolding identity for `sqMidCell`. -/
public lemma sqMidCell_def (k : ℕ) (q : ℕ × ℤ × ℤ) :
    sqMidCell k q =
      (q.2.1 * (2 : ℤ) ^ (k - q.1) + (2 : ℤ) ^ (k - q.1) / 2,
       q.2.2 * (2 : ℤ) ^ (k - q.1) + (2 : ℤ) ^ (k - q.1) / 2) := rfl

/-- The center cell of an origin-anchored dyadic square `(n, 0, 0)`. -/
@[simp] public lemma sqMidCell_zero (k n : ℕ) :
    sqMidCell k (n, 0, 0) = ((2 : ℤ) ^ (k - n) / 2, (2 : ℤ) ^ (k - n) / 2) := by
  simp [sqMidCell]

/-- Parameterized upper bound for discrete harmonic conjugate oscillation along a collar path. -/
@[expose] public def discreteConjOscBound (C_grad pathFactor M η_hol slack : ℝ) : ℝ :=
  C_grad * pathFactor * M + 4 * η_hol + slack

/-- Unfolding identity for `discreteConjOscBound`. -/
public lemma discreteConjOscBound_def (C_grad pathFactor M η_hol slack : ℝ) :
    discreteConjOscBound C_grad pathFactor M η_hol slack =
      C_grad * pathFactor * M + 4 * η_hol + slack := rfl

/-- Positivity of `discreteConjOscBound` for nonnegative coefficients and positive `η_hol`. -/
public lemma discreteConjOscBound_pos {C_grad pathFactor M η_hol slack : ℝ}
    (hC : 0 ≤ C_grad) (hp : 0 ≤ pathFactor) (hM : 0 ≤ M)
    (hη : 0 < η_hol) (hs : 0 ≤ slack) :
    0 < discreteConjOscBound C_grad pathFactor M η_hol slack := by
  unfold discreteConjOscBound
  have h1 : 0 ≤ C_grad * pathFactor * M := mul_nonneg (mul_nonneg hC hp) hM
  linarith

/-- Explicit `δ`-only upper bound for the collar conjugate error `|v - L.im - c j|` on `A2 j`. -/
@[expose] public def conjCollarBound (δ : ℝ) : ℝ :=
  discreteConjOscBound 30000 (2 * (1 + 2 ^ 12) + 48 + 25) (potentialBound δ) (1 / δ) 2

/-- Unfolding identity for `conjCollarBound`. -/
public lemma conjCollarBound_def (δ : ℝ) :
    conjCollarBound δ =
      discreteConjOscBound 30000 (2 * (1 + 2 ^ 12) + 48 + 25) (potentialBound δ) (1 / δ) 2 := rfl

/-- Positivity of `conjCollarBound δ` for `0 < δ ≤ 1`. -/
public lemma conjCollarBound_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < conjCollarBound δ := by
  rw [conjCollarBound_def]
  exact discreteConjOscBound_pos (by norm_num) (by norm_num)
    (potentialBound_pos hδ0 hδ1).le (by positivity) (by norm_num)

private lemma mem_discBox_of_coords {c s : ℤ × ℤ} {R : ℤ} (hx1 : c.1 - R ≤ s.1)
    (hx2 : s.1 ≤ c.1 + R) (hy1 : c.2 - R ≤ s.2) (hy2 : s.2 ≤ c.2 + R) : s ∈ discBox c R :=
  Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩

private lemma self_mem_discBox (r : ℤ × ℤ) {R : ℤ} (hR : 0 ≤ R) : r ∈ discBox r R :=
  mem_discBox_of_coords (by omega) (by omega) (by omega) (by omega)

private lemma east_mem_discBox (r : ℤ × ℤ) {R : ℤ} (hR : 1 ≤ R) : (r.1 + 1, r.2) ∈ discBox r R :=
  mem_discBox_of_coords (by omega) (by omega) (by omega) (by omega)

private lemma north_mem_discBox (r : ℤ × ℤ) {R : ℤ} (hR : 1 ≤ R) : (r.1, r.2 + 1) ∈ discBox r R :=
  mem_discBox_of_coords (by omega) (by omega) (by omega) (by omega)

private lemma mem_discBox_bounds {c s : ℤ × ℤ} {R : ℤ} (hs : s ∈ discBox c R) :
    c.1 - R ≤ s.1 ∧ s.1 ≤ c.1 + R ∧ c.2 - R ≤ s.2 ∧ s.2 ≤ c.2 + R := by
  rcases Finset.mem_product.mp hs with ⟨hx, hy⟩
  rcases Finset.mem_Icc.mp hx with ⟨_, _⟩; rcases Finset.mem_Icc.mp hy with ⟨_, _⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Interior harmonic gradient bound for `F` on a free box avoiding `Ω` where `discLap U = 0`. -/
public lemma abs_discGrad_F_of_free_box {Ω : Finset (ℤ × ℤ)} {k : ℕ} {U F : ℤ × ℤ → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {r : ℤ × ℤ} {R : ℤ} (hR : 2 ≤ R)
    (hbox : ∀ s ∈ discBox r R, s ∉ Ω ∧ s ∈ diskGrid k ∧ discLap U s = 0) :
    |discDx F r| ≤ 30000 * M / (R : ℝ) ∧ |discDy F r| ≤ 30000 * M / (R : ℝ) := by
  have hsub : discBox r (R - 1) ⊆ discBox r R := fun s hs ↦ by
    have := mem_discBox_bounds hs
    exact mem_discBox_of_coords (by omega) (by omega) (by omega) (by omega)
  have hF_abs : ∀ s ∈ discBox r (R - 1), |F s| ≤ M := fun s _ ↦ by
    rw [abs_of_nonneg (hF_bd s).1]; exact (hF_bd s).2
  have hF_harm : ∀ s ∈ discBox r (R - 1), discLap F s = 0 := fun s hs ↦ by
    have := mem_discBox_bounds hs; have hs_mem := hbox s (hsub hs)
    have hnbr_out : ∀ t ∈ nbrs4 s, t ∉ Ω := fun t ht ↦ (hbox t (by
      rcases mem_nbrs4_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [have := abs_le.mp h1.le; have := abs_le.mp h2.le] <;>
        exact mem_discBox_of_coords (by omega) (by omega) (by omega) (by omega))).1
    have hfilt : nbrsNeu Ω s = nbrs4 s := by
      simp only [nbrsNeu_def]; exact Finset.filter_true_of_mem hnbr_out
    rw [show discLap F s = discLapNeu Ω F s by simp only [discLap_def, discLapNeu_def, hfilt],
      hF_lap s (Finset.mem_sdiff.mpr ⟨hs_mem.2.1, hs_mem.1⟩), hs_mem.2.2, neg_zero]
  have hdx := abs_discDx_le_of_discLap_zero (by omega : 1 ≤ R - 1) hM hF_abs hF_harm
  have hdy := abs_discDy_le_of_discLap_zero (by omega : 1 ≤ R - 1) hM hF_abs hF_harm
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < R)
  have hR1_pos : (0 : ℝ) < ((R - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < R - 1)
  have h2 : (R : ℝ) ≤ 2 * ((R - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : R ≤ 2 * (R - 1))
  have hratio : 15000 * M / ((R - 1 : ℤ) : ℝ) ≤ 30000 * M / (R : ℝ) := by
    rw [div_le_div_iff₀ hR1_pos hR_pos]; nlinarith
  exact ⟨hdx.trans hratio, hdy.trans hratio⟩

/-- Vertical line-integration bound for `discConj (discFluxX Ω U F) (discFluxY Ω U F)` inside a
refined dyadic square `gridRefineSquare k q.1 q.2` avoiding `Ω` with margin `R ≥ 2`. -/
public lemma abs_discConj_sub_vert_gridSquare {Ω : Finset (ℤ × ℤ)} {k : ℕ}
    {U F : ℤ × ℤ → ℝ} {M B_U : ℝ} (hM : 0 ≤ M)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {q : ℕ × ℤ × ℤ}
    (hq_disj : ∀ s ∈ gridRefineSquare k q.1 q.2, s ∉ Ω)
    (hq_disk : ∀ s ∈ gridRefineSquare k q.1 q.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq_U : ∀ r ∈ gridRefineSquare k q.1 q.2,
      (r.1 + 1, r.2) ∈ gridRefineSquare k q.1 q.2 → |discDx U r| ≤ B_U)
    {R x y₁ y₂ : ℤ} (hR : 2 ≤ R)
    (hx1 : q.2.1 * (2 : ℤ) ^ (k - q.1) + R ≤ x)
    (hx2 : x + R < (q.2.1 + 1) * (2 : ℤ) ^ (k - q.1))
    (hy1 : q.2.2 * (2 : ℤ) ^ (k - q.1) + R ≤ min y₁ y₂)
    (hy2 : max y₁ y₂ + R < (q.2.2 + 1) * (2 : ℤ) ^ (k - q.1)) :
    |discConj (discFluxX Ω U F) (discFluxY Ω U F) (x, y₂) -
      discConj (discFluxX Ω U F) (discFluxY Ω U F) (x, y₁)| ≤
      (|y₂ - y₁| : ℝ) * (30000 * M / (R : ℝ) + B_U) := by
  refine abs_discConj_sub_vert fun y hy_lo hy_hi ↦ ?_
  have hbox : ∀ s ∈ discBox (x, y) R, s ∈ gridRefineSquare k q.1 q.2 := fun s hs ↦ by
    have := mem_discBox_bounds hs
    exact mem_gridRefineSquare_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hF := (abs_discGrad_F_of_free_box hM hF_lap hF_bd hR
    (fun s hs ↦ ⟨hq_disj s (hbox s hs), (hq_disk s (hbox s hs)).1,
      (hq_disk s (hbox s hs)).2⟩)).1
  have hr0 := hbox (x, y) (self_mem_discBox (x, y) (by omega))
  have hr1 := hbox (x + 1, y) (east_mem_discBox (x, y) (by omega))
  have hJx : discFluxX Ω U F (x, y) = discDx F (x, y) + discDx U (x, y) := by
    simp only [discFluxX_def, discDx_def, hq_disj _ hr0, hq_disj _ hr1, or_self, ↓reduceIte]
  rw [hJx]; exact (abs_add_le _ _).trans (add_le_add hF (hq_U (x, y) hr0 hr1))

/-- Horizontal line-integration bound for `discConj (discFluxX Ω U F) (discFluxY Ω U F)` inside
a refined dyadic square `gridRefineSquare k q.1 q.2` avoiding `Ω` with margin `R ≥ 2`. -/
public lemma abs_discConj_sub_horiz_gridSquare {Ω : Finset (ℤ × ℤ)} {k : ℕ}
    {U F : ℤ × ℤ → ℝ} {M B_U : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX Ω U F) (discFluxY Ω U F) p = 0)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {q : ℕ × ℤ × ℤ}
    (hq_disj : ∀ s ∈ gridRefineSquare k q.1 q.2, s ∉ Ω)
    (hq_disk : ∀ s ∈ gridRefineSquare k q.1 q.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq_U : ∀ r ∈ gridRefineSquare k q.1 q.2,
      (r.1, r.2 + 1) ∈ gridRefineSquare k q.1 q.2 → |discDy U r| ≤ B_U)
    {R x₁ x₂ y : ℤ} (hR : 2 ≤ R)
    (hx1 : q.2.1 * (2 : ℤ) ^ (k - q.1) + R ≤ min x₁ x₂)
    (hx2 : max x₁ x₂ + R < (q.2.1 + 1) * (2 : ℤ) ^ (k - q.1))
    (hy1 : q.2.2 * (2 : ℤ) ^ (k - q.1) + R ≤ y)
    (hy2 : y + R < (q.2.2 + 1) * (2 : ℤ) ^ (k - q.1)) :
    |discConj (discFluxX Ω U F) (discFluxY Ω U F) (x₂, y) -
      discConj (discFluxX Ω U F) (discFluxY Ω U F) (x₁, y)| ≤
      (|x₂ - x₁| : ℝ) * (30000 * M / (R : ℝ) + B_U) := by
  refine abs_discConj_sub_horiz hdiv fun i hi_lo hi_hi ↦ ?_
  have hbox : ∀ s ∈ discBox (i, y) R, s ∈ gridRefineSquare k q.1 q.2 := fun s hs ↦ by
    have := mem_discBox_bounds hs
    exact mem_gridRefineSquare_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hF := (abs_discGrad_F_of_free_box hM hF_lap hF_bd hR
    (fun s hs ↦ ⟨hq_disj s (hbox s hs), (hq_disk s (hbox s hs)).1,
      (hq_disk s (hbox s hs)).2⟩)).2
  have hr0 := hbox (i, y) (self_mem_discBox (i, y) (by omega))
  have hr2 := hbox (i, y + 1) (north_mem_discBox (i, y) (by omega))
  have hJy : discFluxY Ω U F (i, y) = discDy F (i, y) + discDy U (i, y) := by
    simp only [discFluxY_def, discDy_def, hq_disj _ hr0, hq_disj _ hr2, or_self, ↓reduceIte]
  refine ⟨(hq_disk (i, y) hr0).1, ?_⟩
  rw [hJy]; exact (abs_add_le _ _).trans (add_le_add hF (hq_U (i, y) hr0 hr2))

/-- Midpoint margin helper for overlapping integer intervals of length `≥ 8 * R`. -/
private lemma edge_mid_bounds {a₁ a₂ b₁ b₂ R : ℤ} (h : max a₁ b₁ + 8 * R ≤ min a₂ b₂) :
    let m : ℤ := max a₁ b₁ + 4 * R
    a₁ + 4 * R ≤ m ∧ m + 4 * R ≤ a₂ ∧ b₁ + 4 * R ≤ m ∧ m + 4 * R ≤ b₂ := by
  have := le_max_left a₁ b₁; have := le_max_right a₁ b₁
  have := min_le_left a₂ b₂; have := min_le_right a₂ b₂
  refine ⟨by omega, by omega, by omega, by omega⟩

private lemma abs_sub_tri {a b c : ℝ} : |a - c| ≤ |a - b| + |b - c| := by
  simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)

private lemma abs_sub_tri3 {a b c d : ℝ} : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  have t1 := abs_add_le (a - b) (b - c)
  have t2 := abs_add_le (a - c) (c - d)
  rw [sub_add_sub_cancel] at t1 t2; linarith

private lemma abs_sub_swap_tri {a b c d e : ℝ} :
    |a - b - e| ≤ |a - c| + |c - d - e| + |b - d| := by
  have h := abs_sub_tri3 (a := a - b) (b := c - b) (c := c - d) (d := e)
  rw [show a - b - (c - b) = a - c by ring, show c - b - (c - d) = -(b - d) by ring,
    abs_neg] at h
  linarith

/-- Level-`k` integer-coordinate characterization of `edgeTouch q₁ q₂` for adjacent-level Whitney
squares with `q₁.1 + 4 ≤ k` and `q₂.1 + 4 ≤ k`. -/
private lemma edgeTouch_grid_coords {m k : ℕ} {q₁ q₂ : ℕ × ℤ × ℤ}
    (hq₁ : IsWhitneySub m q₁.1 q₁.2) (hq₂ : IsWhitneySub m q₂.1 q₂.2)
    (hq₁k : q₁.1 + 4 ≤ k) (hq₂k : q₂.1 + 4 ≤ k) (he : edgeTouch q₁ q₂) :
    let L₁ : ℤ := (2 : ℤ) ^ (k - q₁.1)
    let L₂ : ℤ := (2 : ℤ) ^ (k - q₂.1)
    let Lmin : ℤ := min L₁ L₂
    16 ≤ Lmin ∧ L₁ ≤ 2 * Lmin ∧ L₂ ≤ 2 * Lmin ∧ (8 : ℤ) ∣ Lmin ∧
    ((((q₁.2.1 + 1) * L₁ = q₂.2.1 * L₂ ∨ (q₂.2.1 + 1) * L₂ = q₁.2.1 * L₁) ∧
      max (q₁.2.2 * L₁) (q₂.2.2 * L₂) + Lmin ≤ min ((q₁.2.2 + 1) * L₁) ((q₂.2.2 + 1) * L₂)) ∨
     (((q₁.2.2 + 1) * L₁ = q₂.2.2 * L₂ ∨ (q₂.2.2 + 1) * L₂ = q₁.2.2 * L₁) ∧
      max (q₁.2.1 * L₁) (q₂.2.1 * L₂) + Lmin ≤ min ((q₁.2.1 + 1) * L₁) ((q₂.2.1 + 1) * L₂))) := by
  intro L₁ L₂ Lmin
  have h16 : (16 : ℤ) = (2 : ℤ) ^ (4 : ℕ) := by norm_num
  have hL₁_ge : (16 : ℤ) ≤ L₁ := by
    rw [h16]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hL₂_ge : (16 : ℤ) ≤ L₂ := by
    rw [h16]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hlev := isWhitneySub_adj_level hq₁ hq₂ (sqTouch_of_edgeTouch he)
  have hL₁_le : L₁ ≤ 2 * L₂ := by
    by_cases h : k - q₁.1 ≤ k - q₂.1
    · have : L₁ ≤ L₂ := pow_le_pow_right₀ (by norm_num) h; omega
    · have heq : k - q₁.1 = (k - q₂.1) + 1 := by omega
      dsimp [L₁, L₂]; rw [heq, pow_succ]; omega
  have hL₂_le : L₂ ≤ 2 * L₁ := by
    by_cases h : k - q₂.1 ≤ k - q₁.1
    · have : L₂ ≤ L₁ := pow_le_pow_right₀ (by norm_num) h; omega
    · have heq : k - q₂.1 = (k - q₁.1) + 1 := by omega
      dsimp [L₁, L₂]; rw [heq, pow_succ]; omega
  have hdvd8 : (8 : ℤ) ∣ Lmin := by
    have h8 : (8 : ℤ) = (2 : ℤ) ^ (3 : ℕ) := by norm_num
    rcases min_choice L₁ L₂ with h | h <;> rw [show Lmin = _ from h, h8]
    · exact pow_dvd_pow 2 (by omega)
    · exact pow_dvd_pow 2 (by omega)
  have hdvd₁ : Lmin ∣ L₁ := by
    dsimp [Lmin, L₁, L₂]
    rcases le_total (k - q₁.1) (k - q₂.1) with h | h
    · rw [min_eq_left (pow_le_pow_right₀ (by norm_num) h)]
    · rw [min_eq_right (pow_le_pow_right₀ (by norm_num) h)]; exact pow_dvd_pow 2 h
  have hdvd₂ : Lmin ∣ L₂ := by
    dsimp [Lmin, L₁, L₂]
    rcases le_total (k - q₁.1) (k - q₂.1) with h | h
    · rw [min_eq_left (pow_le_pow_right₀ (by norm_num) h)]; exact pow_dvd_pow 2 h
    · rw [min_eq_right (pow_le_pow_right₀ (by norm_num) h)]
  have hgap : ∀ a b : ℤ, Lmin ∣ a → Lmin ∣ b → a < b → a + Lmin ≤ b := by
    intro a b ⟨ka, hka⟩ ⟨kb, hkb⟩ hab
    subst hka hkb; have hpos : 0 < Lmin := by omega
    have hlt : ka < kb := by nlinarith
    nlinarith
  have hsc₁ : dyadicSide q₁.1 = (L₁ : ℝ) * dyadicSide k := by
    dsimp [L₁]; push_cast; exact dyadicSide_eq_pow_mul (by omega)
  have hsc₂ : dyadicSide q₂.1 = (L₂ : ℝ) * dyadicSide k := by
    dsimp [L₂]; push_cast; exact dyadicSide_eq_pow_mul (by omega)
  have hη : 0 < dyadicSide k := dyadicSide_pos k
  have heq_iff : ∀ a b : ℤ, (a : ℝ) * dyadicSide q₁.1 = (b : ℝ) * dyadicSide q₂.1 ↔
      a * L₁ = b * L₂ := fun a b ↦ by
    rw [hsc₁, hsc₂]
    have h1 : (a : ℝ) * ((L₁ : ℝ) * dyadicSide k) = ((a * L₁ : ℤ) : ℝ) * dyadicSide k := by
      push_cast; ring
    have h2 : (b : ℝ) * ((L₂ : ℝ) * dyadicSide k) = ((b * L₂ : ℤ) : ℝ) * dyadicSide k := by
      push_cast; ring
    rw [h1, h2, mul_left_inj' hη.ne']; exact_mod_cast Iff.rfl
  have hlt_iff : ∀ a₁ a₂ b₁ b₂ : ℤ,
      max ((a₁ : ℝ) * dyadicSide q₁.1) ((b₁ : ℝ) * dyadicSide q₂.1) <
      min ((a₂ : ℝ) * dyadicSide q₁.1) ((b₂ : ℝ) * dyadicSide q₂.1) →
      max (a₁ * L₁) (b₁ * L₂) + Lmin ≤ min (a₂ * L₁) (b₂ * L₂) := by
    intro a₁ a₂ b₁ b₂ hlt
    have hlt_z : max (a₁ * L₁) (b₁ * L₂) < min (a₂ * L₁) (b₂ * L₂) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff] at hlt ⊢
      have hconv : ∀ (x y : ℤ) (s₁ s₂ : ℤ),
          (x : ℝ) * ((s₁ : ℝ) * dyadicSide k) < (y : ℝ) * ((s₂ : ℝ) * dyadicSide k) →
          x * s₁ < y * s₂ := fun x y s₁ s₂ h ↦ by
        have h' : ((x * s₁ : ℤ) : ℝ) * dyadicSide k < ((y * s₂ : ℤ) : ℝ) * dyadicSide k := by
          push_cast; linarith
        exact_mod_cast (mul_lt_mul_iff_left₀ hη).mp h'
      rw [hsc₁, hsc₂] at hlt
      exact ⟨⟨hconv _ _ _ _ hlt.1.1, hconv _ _ _ _ hlt.1.2⟩,
        ⟨hconv _ _ _ _ hlt.2.1, hconv _ _ _ _ hlt.2.2⟩⟩
    have hd_max : Lmin ∣ max (a₁ * L₁) (b₁ * L₂) := by
      rcases max_choice (a₁ * L₁) (b₁ * L₂) with h | h <;> rw [h]
      · exact dvd_mul_of_dvd_right hdvd₁ a₁
      · exact dvd_mul_of_dvd_right hdvd₂ b₁
    have hd_min : Lmin ∣ min (a₂ * L₁) (b₂ * L₂) := by
      rcases min_choice (a₂ * L₁) (b₂ * L₂) with h | h <;> rw [h]
      · exact dvd_mul_of_dvd_right hdvd₁ a₂
      · exact dvd_mul_of_dvd_right hdvd₂ b₂
    exact hgap _ _ hd_max hd_min hlt_z
  refine ⟨le_min hL₁_ge hL₂_ge, by omega, by omega, hdvd8, ?_⟩
  rcases he with ⟨heq, hov⟩ | ⟨heq, hov⟩
  · left; refine ⟨?_, hlt_iff q₁.2.2 (q₁.2.2 + 1) q₂.2.2 (q₂.2.2 + 1) (by push_cast; exact hov)⟩
    rcases heq with h | h
    · left; exact (heq_iff (q₁.2.1 + 1) q₂.2.1).mp (by push_cast; exact h)
    · right; exact ((heq_iff q₁.2.1 (q₂.2.1 + 1)).mp (by push_cast; exact h.symm)).symm
  · right; refine ⟨?_, hlt_iff q₁.2.1 (q₁.2.1 + 1) q₂.2.1 (q₂.2.1 + 1) (by push_cast; exact hov)⟩
    rcases heq with h | h
    · left; exact (heq_iff (q₁.2.2 + 1) q₂.2.2).mp (by push_cast; exact h)
    · right; exact ((heq_iff q₁.2.2 (q₂.2.2 + 1)).mp (by push_cast; exact h.symm)).symm

/-- Oriented vertical-edge bridge (`q₁` immediately left of `q₂`) between center cells. -/
private lemma abs_discConj_sqMid_sub_le_vert_left {Ω : Finset (ℤ × ℤ)} {k : ℕ}
    {U F : ℤ × ℤ → ℝ} {M B_U : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX Ω U F) (discFluxY Ω U F) p = 0)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {q₁ q₂ : ℕ × ℤ × ℤ}
    (hq₁_disj : ∀ s ∈ gridRefineSquare k q₁.1 q₁.2, s ∉ Ω)
    (hq₂_disj : ∀ s ∈ gridRefineSquare k q₂.1 q₂.2, s ∉ Ω)
    (hq₁_disk : ∀ s ∈ gridRefineSquare k q₁.1 q₁.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq₂_disk : ∀ s ∈ gridRefineSquare k q₂.1 q₂.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq₁_U : ∀ r ∈ gridRefineSquare k q₁.1 q₁.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q₁.1 q₁.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q₁.1 q₁.2 → |discDy U r| ≤ B_U))
    (hq₂_U : ∀ r ∈ gridRefineSquare k q₂.1 q₂.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q₂.1 q₂.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q₂.1 q₂.2 → |discDy U r| ≤ B_U))
    (hLmin_ge : 16 ≤ min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hL₁_le : (2 : ℤ) ^ (k - q₁.1) ≤ 2 * min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hL₂_le : (2 : ℤ) ^ (k - q₂.1) ≤ 2 * min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hdvd8 : (8 : ℤ) ∣ min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hedge : (q₁.2.1 + 1) * (2 : ℤ) ^ (k - q₁.1) = q₂.2.1 * (2 : ℤ) ^ (k - q₂.1))
    (hov : max (q₁.2.2 * (2 : ℤ) ^ (k - q₁.1)) (q₂.2.2 * (2 : ℤ) ^ (k - q₂.1)) +
        min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)) ≤
        min ((q₁.2.2 + 1) * (2 : ℤ) ^ (k - q₁.1)) ((q₂.2.2 + 1) * (2 : ℤ) ^ (k - q₂.1))) :
    let R : ℤ := min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)) / 8
    |discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q₂) -
      discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q₁)| ≤
      (48 * (R : ℝ)) * (30000 * M / (R : ℝ) + B_U) := by
  set Jy := discFluxY Ω U F; set v := discConj (discFluxX Ω U F) Jy
  set L₁ : ℤ := (2 : ℤ) ^ (k - q₁.1); set L₂ : ℤ := (2 : ℤ) ^ (k - q₂.1)
  set Lmin : ℤ := min L₁ L₂; set R : ℤ := Lmin / 8
  have h8R : 8 * R = Lmin := Int.mul_ediv_cancel' hdvd8
  have hR_ge : 2 ≤ R := by omega
  set ax₁ : ℤ := q₁.2.1 * L₁; set ax₂ : ℤ := (q₁.2.1 + 1) * L₁
  set ay₁ : ℤ := q₁.2.2 * L₁; set ay₂ : ℤ := (q₁.2.2 + 1) * L₁
  set bx₁ : ℤ := q₂.2.1 * L₂; set bx₂ : ℤ := (q₂.2.1 + 1) * L₂
  set by₁ : ℤ := q₂.2.2 * L₂; set by₂ : ℤ := (q₂.2.2 + 1) * L₂
  have hd : ax₂ = ax₁ + L₁ ∧ ay₂ = ay₁ + L₁ ∧ bx₂ = bx₁ + L₂ ∧ by₂ = by₁ + L₂ := by
    dsimp [ax₁, ax₂, ay₁, ay₂, bx₁, bx₂, by₁, by₂]; exact ⟨by ring, by ring, by ring, by ring⟩
  have hL₁_R : 8 * R ≤ L₁ ∧ L₁ ≤ 16 * R := by omega
  have hL₂_R : 8 * R ≤ L₂ ∧ L₂ ≤ 16 * R := by omega
  have hedge' : ax₂ = bx₁ := hedge
  have hq₁_mem : ∀ s : ℤ × ℤ, ax₁ ≤ s.1 → s.1 < ax₂ → ay₁ ≤ s.2 → s.2 < ay₂ →
      s ∈ gridRefineSquare k q₁.1 q₁.2 :=
        fun _ h1 h2 h3 h4 ↦ mem_gridRefineSquare_iff.mpr ⟨h1, h2, h3, h4⟩
  have hq₂_mem : ∀ s : ℤ × ℤ, bx₁ ≤ s.1 → s.1 < bx₂ → by₁ ≤ s.2 → s.2 < by₂ →
      s ∈ gridRefineSquare k q₂.1 q₂.2 :=
        fun _ h1 h2 h3 h4 ↦ mem_gridRefineSquare_iff.mpr ⟨h1, h2, h3, h4⟩
  set x₁ : ℤ := ax₁ + L₁ / 2; set x₂ : ℤ := bx₁ + L₂ / 2
  set y₁ : ℤ := ay₁ + L₁ / 2; set y₂ : ℤ := by₁ + L₂ / 2
  have hBU : 0 ≤ B_U := (abs_nonneg _).trans ((hq₁_U _ (hq₁_mem (x₁, y₁) (by omega) (by omega)
    (by omega) (by omega))).1 (hq₁_mem (x₁ + 1, y₁) (by omega) (by omega) (by omega) (by omega)))
  set y_mid : ℤ := max ay₁ by₁ + 4 * R
  have hym := edge_mid_bounds (show max ay₁ by₁ + 8 * R ≤ min ay₂ by₂ by
    simpa [ay₁, ay₂, by₁, by₂, h8R] using hov)
  set B_step : ℝ := 30000 * M / (R : ℝ) + B_U
  have hB_nn : 0 ≤ B_step := by dsimp [B_step]; positivity
  have hleg1 : |v (x₁, y_mid) - v (x₁, y₁)| ≤ (16 * (R : ℝ)) * B_step := by
    refine (abs_discConj_sub_vert_gridSquare hM hF_lap hF_bd hq₁_disj hq₁_disk
      (fun r hr hr1 ↦ (hq₁_U r hr).1 hr1) hR_ge (show ax₁ + R ≤ x₁ by omega)
      (show x₁ + R < ax₂ by omega) (show ay₁ + R ≤ min y₁ y_mid by omega)
      (show max y₁ y_mid + R < ay₂ by omega)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |y_mid - y₁| ≤ 16 * R)) hB_nn)
  have hleg3 : |v (x₂, y₂) - v (x₂, y_mid)| ≤ (16 * (R : ℝ)) * B_step := by
    refine (abs_discConj_sub_vert_gridSquare hM hF_lap hF_bd hq₂_disj hq₂_disk
      (fun r hr hr1 ↦ (hq₂_U r hr).1 hr1) hR_ge (show bx₁ + R ≤ x₂ by omega)
      (show x₂ + R < bx₂ by omega) (show by₁ + R ≤ min y_mid y₂ by omega)
      (show max y_mid y₂ + R < by₂ by omega)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |y₂ - y_mid| ≤ 16 * R)) hB_nn)
  have hleg2 : |v (x₂, y_mid) - v (x₁, y_mid)| ≤ (16 * (R : ℝ)) * B_step := by
    refine (abs_discConj_sub_horiz hdiv (B := B_step) fun i hi1 hi2 ↦ ?_).trans ?_
    · have hcell : ∀ s ∈ discBox (i, y_mid) R, s ∉ Ω ∧ s ∈ diskGrid k ∧ discLap U s = 0 := by
        intro s hs; have := mem_discBox_bounds hs
        by_cases hside : s.1 < ax₂
        · have h1 := hq₁_mem s (by omega) hside (by omega) (by omega)
          exact ⟨hq₁_disj s h1, (hq₁_disk s h1).1, (hq₁_disk s h1).2⟩
        · have h2 := hq₂_mem s (by omega) (by omega) (by omega) (by omega)
          exact ⟨hq₂_disj s h2, (hq₂_disk s h2).1, (hq₂_disk s h2).2⟩
      have hF := (abs_discGrad_F_of_free_box hM hF_lap hF_bd hR_ge hcell).2
      have hr0_b := self_mem_discBox (i, y_mid) (R := R) (by omega)
      have hr2_b := north_mem_discBox (i, y_mid) (R := R) (by omega)
      have hU : |discDy U (i, y_mid)| ≤ B_U := by
        by_cases hside : i < ax₂
        · exact (hq₁_U _ (hq₁_mem _ (by omega) hside (by omega) (by omega))).2
            (hq₁_mem _ (by omega) hside (by omega) (by omega))
        · exact (hq₂_U _ (hq₂_mem _ (by omega) (by omega) (by omega) (by omega))).2
            (hq₂_mem _ (by omega) (by omega) (by omega) (by omega))
      have hJy : Jy (i, y_mid) = discDy F (i, y_mid) + discDy U (i, y_mid) := by
        dsimp [Jy, discFluxY_def, discDy_def]
        simp only [(hcell _ hr0_b).1, (hcell _ hr2_b).1, or_self, ↓reduceIte]
      refine ⟨(hcell _ hr0_b).2.1, ?_⟩
      rw [hJy]; exact (abs_add_le _ _).trans (add_le_add hF hU)
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |x₂ - x₁| ≤ 16 * R)) hB_nn
  change |v (x₂, y₂) - v (x₁, y₁)| ≤ (48 * (R : ℝ)) * B_step
  linarith [abs_sub_tri3 (a := v (x₂, y₂)) (b := v (x₂, y_mid)) (c := v (x₁, y_mid))
    (d := v (x₁, y₁))]

/-- Oriented horizontal-edge bridge (`q₁` immediately below `q₂`) between center cells. -/
private lemma abs_discConj_sqMid_sub_le_horiz_bot {Ω : Finset (ℤ × ℤ)} {k : ℕ}
    {U F : ℤ × ℤ → ℝ} {M B_U : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX Ω U F) (discFluxY Ω U F) p = 0)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {q₁ q₂ : ℕ × ℤ × ℤ}
    (hq₁_disj : ∀ s ∈ gridRefineSquare k q₁.1 q₁.2, s ∉ Ω)
    (hq₂_disj : ∀ s ∈ gridRefineSquare k q₂.1 q₂.2, s ∉ Ω)
    (hq₁_disk : ∀ s ∈ gridRefineSquare k q₁.1 q₁.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq₂_disk : ∀ s ∈ gridRefineSquare k q₂.1 q₂.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq₁_U : ∀ r ∈ gridRefineSquare k q₁.1 q₁.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q₁.1 q₁.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q₁.1 q₁.2 → |discDy U r| ≤ B_U))
    (hq₂_U : ∀ r ∈ gridRefineSquare k q₂.1 q₂.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q₂.1 q₂.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q₂.1 q₂.2 → |discDy U r| ≤ B_U))
    (hLmin_ge : 16 ≤ min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hL₁_le : (2 : ℤ) ^ (k - q₁.1) ≤ 2 * min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hL₂_le : (2 : ℤ) ^ (k - q₂.1) ≤ 2 * min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hdvd8 : (8 : ℤ) ∣ min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)))
    (hedge : (q₁.2.2 + 1) * (2 : ℤ) ^ (k - q₁.1) = q₂.2.2 * (2 : ℤ) ^ (k - q₂.1))
    (hov : max (q₁.2.1 * (2 : ℤ) ^ (k - q₁.1)) (q₂.2.1 * (2 : ℤ) ^ (k - q₂.1)) +
        min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)) ≤
        min ((q₁.2.1 + 1) * (2 : ℤ) ^ (k - q₁.1)) ((q₂.2.1 + 1) * (2 : ℤ) ^ (k - q₂.1))) :
    let R : ℤ := min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)) / 8
    |discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q₂) -
      discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q₁)| ≤
      (48 * (R : ℝ)) * (30000 * M / (R : ℝ) + B_U) := by
  set Jx := discFluxX Ω U F; set v := discConj Jx (discFluxY Ω U F)
  set L₁ : ℤ := (2 : ℤ) ^ (k - q₁.1); set L₂ : ℤ := (2 : ℤ) ^ (k - q₂.1)
  set Lmin : ℤ := min L₁ L₂; set R : ℤ := Lmin / 8
  have h8R : 8 * R = Lmin := Int.mul_ediv_cancel' hdvd8
  have hR_ge : 2 ≤ R := by omega
  set ax₁ : ℤ := q₁.2.1 * L₁; set ax₂ : ℤ := (q₁.2.1 + 1) * L₁
  set ay₁ : ℤ := q₁.2.2 * L₁; set ay₂ : ℤ := (q₁.2.2 + 1) * L₁
  set bx₁ : ℤ := q₂.2.1 * L₂; set bx₂ : ℤ := (q₂.2.1 + 1) * L₂
  set by₁ : ℤ := q₂.2.2 * L₂; set by₂ : ℤ := (q₂.2.2 + 1) * L₂
  have hd : ax₂ = ax₁ + L₁ ∧ ay₂ = ay₁ + L₁ ∧ bx₂ = bx₁ + L₂ ∧ by₂ = by₁ + L₂ := by
    dsimp [ax₁, ax₂, ay₁, ay₂, bx₁, bx₂, by₁, by₂]; exact ⟨by ring, by ring, by ring, by ring⟩
  have hL₁_R : 8 * R ≤ L₁ ∧ L₁ ≤ 16 * R := by omega
  have hL₂_R : 8 * R ≤ L₂ ∧ L₂ ≤ 16 * R := by omega
  have hedge' : ay₂ = by₁ := hedge
  have hq₁_mem : ∀ s : ℤ × ℤ, ax₁ ≤ s.1 → s.1 < ax₂ → ay₁ ≤ s.2 → s.2 < ay₂ →
      s ∈ gridRefineSquare k q₁.1 q₁.2 :=
        fun _ h1 h2 h3 h4 ↦ mem_gridRefineSquare_iff.mpr ⟨h1, h2, h3, h4⟩
  have hq₂_mem : ∀ s : ℤ × ℤ, bx₁ ≤ s.1 → s.1 < bx₂ → by₁ ≤ s.2 → s.2 < by₂ →
      s ∈ gridRefineSquare k q₂.1 q₂.2 :=
        fun _ h1 h2 h3 h4 ↦ mem_gridRefineSquare_iff.mpr ⟨h1, h2, h3, h4⟩
  set x₁ : ℤ := ax₁ + L₁ / 2; set x₂ : ℤ := bx₁ + L₂ / 2
  set y₁ : ℤ := ay₁ + L₁ / 2; set y₂ : ℤ := by₁ + L₂ / 2
  have hBU : 0 ≤ B_U := (abs_nonneg _).trans ((hq₁_U _ (hq₁_mem (x₁, y₁) (by omega) (by omega)
    (by omega) (by omega))).1 (hq₁_mem (x₁ + 1, y₁) (by omega) (by omega) (by omega) (by omega)))
  set x_mid : ℤ := max ax₁ bx₁ + 4 * R
  have hxm := edge_mid_bounds (show max ax₁ bx₁ + 8 * R ≤ min ax₂ bx₂ by
    simpa [ax₁, ax₂, bx₁, bx₂, h8R] using hov)
  set B_step : ℝ := 30000 * M / (R : ℝ) + B_U
  have hB_nn : 0 ≤ B_step := by dsimp [B_step]; positivity
  have hleg1 : |v (x_mid, y₁) - v (x₁, y₁)| ≤ (16 * (R : ℝ)) * B_step := by
    refine (abs_discConj_sub_horiz_gridSquare hM hdiv hF_lap hF_bd hq₁_disj hq₁_disk
      (fun r hr hr2 ↦ (hq₁_U r hr).2 hr2) hR_ge (show ax₁ + R ≤ min x₁ x_mid by omega)
      (show max x₁ x_mid + R < ax₂ by omega) (show ay₁ + R ≤ y₁ by omega)
      (show y₁ + R < ay₂ by omega)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |x_mid - x₁| ≤ 16 * R)) hB_nn)
  have hleg3 : |v (x₂, y₂) - v (x_mid, y₂)| ≤ (16 * (R : ℝ)) * B_step := by
    refine (abs_discConj_sub_horiz_gridSquare hM hdiv hF_lap hF_bd hq₂_disj hq₂_disk
      (fun r hr hr2 ↦ (hq₂_U r hr).2 hr2) hR_ge (show bx₁ + R ≤ min x_mid x₂ by omega)
      (show max x_mid x₂ + R < bx₂ by omega) (show by₁ + R ≤ y₂ by omega)
      (show y₂ + R < by₂ by omega)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |x₂ - x_mid| ≤ 16 * R)) hB_nn)
  have hleg2 : |v (x_mid, y₂) - v (x_mid, y₁)| ≤ (16 * (R : ℝ)) * B_step := by
    refine (abs_discConj_sub_vert (B := B_step) fun y hy1 hy2 ↦ ?_).trans ?_
    · have hcell : ∀ s ∈ discBox (x_mid, y) R, s ∉ Ω ∧ s ∈ diskGrid k ∧ discLap U s = 0 := by
        intro s hs; have := mem_discBox_bounds hs
        by_cases hside : s.2 < ay₂
        · have h1 := hq₁_mem s (by omega) (by omega) (by omega) hside
          exact ⟨hq₁_disj s h1, (hq₁_disk s h1).1, (hq₁_disk s h1).2⟩
        · have h2 := hq₂_mem s (by omega) (by omega) (by omega) (by omega)
          exact ⟨hq₂_disj s h2, (hq₂_disk s h2).1, (hq₂_disk s h2).2⟩
      have hF := (abs_discGrad_F_of_free_box hM hF_lap hF_bd hR_ge hcell).1
      have hr0_b := self_mem_discBox (x_mid, y) (R := R) (by omega)
      have hr1_b := east_mem_discBox (x_mid, y) (R := R) (by omega)
      have hU : |discDx U (x_mid, y)| ≤ B_U := by
        by_cases hside : y < ay₂
        · exact (hq₁_U _ (hq₁_mem _ (by omega) (by omega) (by omega) hside)).1
            (hq₁_mem _ (by omega) (by omega) (by omega) hside)
        · exact (hq₂_U _ (hq₂_mem _ (by omega) (by omega) (by omega) (by omega))).1
            (hq₂_mem _ (by omega) (by omega) (by omega) (by omega))
      have hJx : Jx (x_mid, y) = discDx F (x_mid, y) + discDx U (x_mid, y) := by
        dsimp [Jx, discFluxX_def, discDx_def]
        simp only [(hcell _ hr0_b).1, (hcell _ hr1_b).1, or_self, ↓reduceIte]
      rw [hJx]; exact (abs_add_le _ _).trans (add_le_add hF hU)
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |y₂ - y₁| ≤ 16 * R)) hB_nn
  change |v (x₂, y₂) - v (x₁, y₁)| ≤ (48 * (R : ℝ)) * B_step
  linarith [abs_sub_tri3 (a := v (x₂, y₂)) (b := v (x_mid, y₂)) (c := v (x_mid, y₁))
    (d := v (x₁, y₁))]

/-- General center-to-center discrete harmonic conjugate oscillation bound across a shared edge
`edgeTouch q₁ q₂` between two Whitney sub-squares avoiding `Ω` with `q₁.1 + 4 ≤ k` and
`q₂.1 + 4 ≤ k`. -/
public theorem abs_discConj_sqMid_sub_le_of_edgeTouch {m k : ℕ} {Ω : Finset (ℤ × ℤ)}
    {U F : ℤ × ℤ → ℝ} {M B_U : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX Ω U F) (discFluxY Ω U F) p = 0)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {q₁ q₂ : ℕ × ℤ × ℤ}
    (hq₁W : IsWhitneySub m q₁.1 q₁.2) (hq₂W : IsWhitneySub m q₂.1 q₂.2)
    (hq₁k : q₁.1 + 4 ≤ k) (hq₂k : q₂.1 + 4 ≤ k) (he : edgeTouch q₁ q₂)
    (hq₁_disj : ∀ s ∈ gridRefineSquare k q₁.1 q₁.2, s ∉ Ω)
    (hq₂_disj : ∀ s ∈ gridRefineSquare k q₂.1 q₂.2, s ∉ Ω)
    (hq₁_disk : ∀ s ∈ gridRefineSquare k q₁.1 q₁.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq₂_disk : ∀ s ∈ gridRefineSquare k q₂.1 q₂.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hq₁_U : ∀ r ∈ gridRefineSquare k q₁.1 q₁.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q₁.1 q₁.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q₁.1 q₁.2 → |discDy U r| ≤ B_U))
    (hq₂_U : ∀ r ∈ gridRefineSquare k q₂.1 q₂.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q₂.1 q₂.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q₂.1 q₂.2 → |discDy U r| ≤ B_U)) :
    let R : ℤ := min ((2 : ℤ) ^ (k - q₁.1)) ((2 : ℤ) ^ (k - q₂.1)) / 8
    |discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q₂) -
      discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q₁)| ≤
      (48 * (R : ℝ)) * (30000 * M / (R : ℝ) + B_U) := by
  obtain ⟨hLmin_ge, hL₁_le, hL₂_le, hdvd8, hcases⟩ :=
    edgeTouch_grid_coords hq₁W hq₂W hq₁k hq₂k he
  rcases hcases with ⟨hv | hv, hov⟩ | ⟨hh | hh, hov⟩
  · exact abs_discConj_sqMid_sub_le_vert_left hM hdiv hF_lap hF_bd hq₁_disj hq₂_disj hq₁_disk
      hq₂_disk hq₁_U hq₂_U hLmin_ge hL₁_le hL₂_le hdvd8 hv hov
  · rw [abs_sub_comm]
    simpa only [min_comm ((2 : ℤ) ^ (k - q₂.1)) ((2 : ℤ) ^ (k - q₁.1))] using
      abs_discConj_sqMid_sub_le_vert_left hM hdiv hF_lap hF_bd hq₂_disj hq₁_disj hq₂_disk
        hq₁_disk hq₂_U hq₁_U (by rwa [min_comm]) (by rwa [min_comm]) (by rwa [min_comm])
        (by rwa [min_comm]) hv (by
          rw [max_comm, min_comm ((2 : ℤ) ^ (k - q₂.1)), min_comm ((q₂.2.2 + 1) * _)]; exact hov)
  · exact abs_discConj_sqMid_sub_le_horiz_bot hM hdiv hF_lap hF_bd hq₁_disj hq₂_disj hq₁_disk
      hq₂_disk hq₁_U hq₂_U hLmin_ge hL₁_le hL₂_le hdvd8 hh hov
  · rw [abs_sub_comm]
    simpa only [min_comm ((2 : ℤ) ^ (k - q₂.1)) ((2 : ℤ) ^ (k - q₁.1))] using
      abs_discConj_sqMid_sub_le_horiz_bot hM hdiv hF_lap hF_bd hq₂_disj hq₁_disj hq₂_disk
        hq₁_disk hq₂_U hq₁_U (by rwa [min_comm]) (by rwa [min_comm]) (by rwa [min_comm])
        (by rwa [min_comm]) hh (by
          rw [max_comm, min_comm ((2 : ℤ) ^ (k - q₂.1)), min_comm ((q₂.2.1 + 1) * _)]; exact hov)

/-- General flat-edge Neumann reflection bridge from `sqMidCell k q` (`q` avoiding `Ω`) across
`edgeTouch q q_T` to a boundary cell `p_Ω ∈ gridRefineSquare k q_T.1 q_T.2` (`q_T` inside `Ω`),
with `q.1 + 4 ≤ k` and `q_T.1 + 4 ≤ k`. -/
public theorem exists_mem_gridRefineSquare_abs_discConj_sub_le_of_edgeTouch_obstacle
    {m k : ℕ} {Ω : Finset (ℤ × ℤ)} {U F : ℤ × ℤ → ℝ} {M B_U : ℝ} (hM : 0 ≤ M)
    (hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX Ω U F) (discFluxY Ω U F) p = 0)
    (hF_lap : ∀ p ∈ diskGrid k \ Ω, discLapNeu Ω F p = -discLap U p)
    (hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    {q q_T : ℕ × ℤ × ℤ}
    (hqW : IsWhitneySub m q.1 q.2) (hqTW : IsWhitneySub m q_T.1 q_T.2)
    (hqk : q.1 + 4 ≤ k) (hqTk : q_T.1 + 4 ≤ k) (he : edgeTouch q q_T)
    (hq_disj : ∀ s ∈ gridRefineSquare k q.1 q.2, s ∉ Ω)
    (hqT_sub : ∀ s ∈ gridRefineSquare k q_T.1 q_T.2, s ∈ Ω)
    (hq_disk : ∀ s ∈ gridRefineSquare k q.1 q.2, s ∈ diskGrid k ∧ discLap U s = 0)
    (hqT_disk : ∀ s ∈ gridRefineSquare k q_T.1 q_T.2, s ∈ diskGrid k)
    (hq_U : ∀ r ∈ gridRefineSquare k q.1 q.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q.1 q.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q.1 q.2 → |discDy U r| ≤ B_U))
    (hqT_U : ∀ r ∈ gridRefineSquare k q_T.1 q_T.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q_T.1 q_T.2 → |discDx U r| ≤ B_U) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q_T.1 q_T.2 → |discDy U r| ≤ B_U)) :
    let R : ℤ := min ((2 : ℤ) ^ (k - q.1)) ((2 : ℤ) ^ (k - q_T.1)) / 8
    ∃ p_Ω ∈ gridRefineSquare k q_T.1 q_T.2,
      |discConj (discFluxX Ω U F) (discFluxY Ω U F) p_Ω -
        discConj (discFluxX Ω U F) (discFluxY Ω U F) (sqMidCell k q)| ≤
        (25 * (R : ℝ)) * (30000 * M / (R : ℝ) + B_U) := by
  set Jx := discFluxX Ω U F; set Jy := discFluxY Ω U F; set v := discConj Jx Jy
  obtain ⟨hLmin_ge, hLq_le, hLT_le, hdvd8, hcases⟩ :=
    edgeTouch_grid_coords hqW hqTW hqk hqTk he
  set Lq : ℤ := (2 : ℤ) ^ (k - q.1); set LT : ℤ := (2 : ℤ) ^ (k - q_T.1)
  set Lmin : ℤ := min Lq LT; set R : ℤ := Lmin / 8
  have h8R : 8 * R = Lmin := Int.mul_ediv_cancel' hdvd8
  have hR_ge : 2 ≤ R := by omega
  set ax₁ : ℤ := q.2.1 * Lq; set ax₂ : ℤ := (q.2.1 + 1) * Lq
  set ay₁ : ℤ := q.2.2 * Lq; set ay₂ : ℤ := (q.2.2 + 1) * Lq
  set bx₁ : ℤ := q_T.2.1 * LT; set bx₂ : ℤ := (q_T.2.1 + 1) * LT
  set by₁ : ℤ := q_T.2.2 * LT; set by₂ : ℤ := (q_T.2.2 + 1) * LT
  have hd : ax₂ = ax₁ + Lq ∧ ay₂ = ay₁ + Lq ∧ bx₂ = bx₁ + LT ∧ by₂ = by₁ + LT := by
    dsimp [ax₁, ax₂, ay₁, ay₂, bx₁, bx₂, by₁, by₂]; exact ⟨by ring, by ring, by ring, by ring⟩
  have hLq_R : 8 * R ≤ Lq ∧ Lq ≤ 16 * R := by omega
  have hLT_R : 8 * R ≤ LT ∧ LT ≤ 16 * R := by omega
  set xq : ℤ := ax₁ + Lq / 2; set yq : ℤ := ay₁ + Lq / 2
  have hq_mem : ∀ s : ℤ × ℤ, ax₁ ≤ s.1 → s.1 < ax₂ → ay₁ ≤ s.2 → s.2 < ay₂ →
      s ∈ gridRefineSquare k q.1 q.2 :=
        fun _ h1 h2 h3 h4 ↦ mem_gridRefineSquare_iff.mpr ⟨h1, h2, h3, h4⟩
  have hT_mem : ∀ s : ℤ × ℤ, bx₁ ≤ s.1 → s.1 < bx₂ → by₁ ≤ s.2 → s.2 < by₂ →
      s ∈ gridRefineSquare k q_T.1 q_T.2 := fun _ h1 h2 h3 h4 ↦
    mem_gridRefineSquare_iff.mpr ⟨h1, h2, h3, h4⟩
  have hBU : 0 ≤ B_U := (abs_nonneg _).trans ((hq_U _ (hq_mem (xq, yq) (by omega) (by omega)
    (by omega) (by omega))).1 (hq_mem (xq + 1, yq) (by omega) (by omega) (by omega) (by omega)))
  set B_step : ℝ := 30000 * M / (R : ℝ) + B_U
  have hB_nn : 0 ≤ B_step := by dsimp [B_step]; positivity
  have hq_cell : ∀ s ∈ gridRefineSquare k q.1 q.2,
      s ∉ Ω ∧ s ∈ diskGrid k ∧ discLapNeu Ω F s = 0 := fun s hs ↦ by
    have hnot := hq_disj s hs; have h1 := hq_disk s hs
    exact ⟨hnot, h1.1, by rw [hF_lap s (Finset.mem_sdiff.mpr ⟨h1.1, hnot⟩), h1.2, neg_zero]⟩
  have hF_abs : ∀ s, |F s| ≤ M := fun s ↦ by rw [abs_of_nonneg (hF_bd s).1]; exact (hF_bd s).2
  change ∃ p_Ω ∈ gridRefineSquare k q_T.1 q_T.2, |v p_Ω - v (xq, yq)| ≤ (25 * (R : ℝ)) * B_step
  rcases hcases with ⟨hv, hov⟩ | ⟨hh, hov⟩
  · set y_mid : ℤ := max ay₁ by₁ + 4 * R
    have hym := edge_mid_bounds (show max ay₁ by₁ + 8 * R ≤ min ay₂ by₂ by
      simpa [ay₁, ay₂, by₁, by₂, h8R] using hov)
    have hlegA : |v (xq, y_mid) - v (xq, yq)| ≤ (16 * (R : ℝ)) * B_step := by
      refine (abs_discConj_sub_vert_gridSquare hM hF_lap hF_bd hq_disj hq_disk
        (fun r hr hr1 ↦ (hq_U r hr).1 hr1) hR_ge (show ax₁ + R ≤ xq by omega)
        (show xq + R < ax₂ by omega) (show ay₁ + R ≤ min yq y_mid by omega)
        (show max yq y_mid + R < ay₂ by omega)).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |y_mid - yq| ≤ 16 * R)) hB_nn)
    rcases hv with hv' | hv'
    · refine ⟨(bx₁, y_mid), hT_mem _ le_rfl (by omega) (by omega) (by omega), ?_⟩
      have hlegB : |v (bx₁, y_mid) - v (xq, y_mid)| ≤ (9 * (R : ℝ)) * B_step := by
        refine (abs_discConj_sub_horiz hdiv (B := B_step) fun i hi1 hi2 ↦ ?_).trans ?_
        · by_cases hi_lt : i < bx₁
          · have hr0 := hq_mem (i, y_mid) (by omega) (by omega) (by omega) (by omega)
            have hr2 := hq_mem (i, y_mid + 1) (by omega) (by omega) (by omega) (by omega)
            have hbox_l : ∀ s ∈ discBox (i, y_mid) R, s.1 ≤ ax₂ - 1 →
                s ∈ gridRefineSquare k q.1 q.2 := fun s hs _ ↦ by
              have := mem_discBox_bounds hs
              exact hq_mem s (by omega) (by omega) (by omega) (by omega)
            have hF := (abs_discGrad_le_of_discLapNeu_halfLeft (Ω := Ω) (c := (i, y_mid))
              (x₀ := ax₂ - 1) (R := R) hR_ge (by omega) hM
              (fun y _ _ ↦ hqT_sub _ (hT_mem _ (by omega) (by omega) (by omega) (by omega)))
              (fun s hs hs1 ↦ (hq_cell s (hbox_l s hs hs1)).1) (fun s _ _ ↦ hF_abs s)
              (fun s hs hs1 ↦ (hq_cell s (hbox_l s hs hs1)).2.2)).2
            have hJy : Jy (i, y_mid) = discDy F (i, y_mid) + discDy U (i, y_mid) := by
              simp only [Jy, discFluxY_def, discDy_def, (hq_cell _ hr0).1, (hq_cell _ hr2).1,
                or_self, ↓reduceIte]
            refine ⟨(hq_cell _ hr0).2.1, ?_⟩
            rw [hJy]; exact (abs_add_le _ _).trans (add_le_add hF ((hq_U _ hr0).2 hr2))
          · have hi_eq : i = bx₁ := by omega
            subst hi_eq
            have hr0 := hT_mem (bx₁, y_mid) le_rfl (by omega) (by omega) (by omega)
            have hr2 := hT_mem (bx₁, y_mid + 1) le_rfl (by omega) (by omega) (by omega)
            have hJy : Jy (bx₁, y_mid) = discDy U (bx₁, y_mid) := by
              simp only [Jy, discFluxY_def, discDy_def, hqT_sub _ hr0, true_or, ↓reduceIte,
                zero_add]
            refine ⟨hqT_disk _ hr0, ?_⟩
            have hpos : (0 : ℝ) ≤ 30000 * M / (R : ℝ) := by positivity
            rw [hJy]; exact ((hqT_U _ hr0).2 hr2).trans (by dsimp [B_step]; linarith)
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |bx₁ - xq| ≤ 9 * R)) hB_nn
      linarith [abs_sub_tri (a := v (bx₁, y_mid)) (b := v (xq, y_mid)) (c := v (xq, yq))]
    · refine ⟨(ax₁ - 1, y_mid), hT_mem _ (by omega) (by omega) (by omega) (by omega), ?_⟩
      have hlegB : |v (ax₁ - 1, y_mid) - v (xq, y_mid)| ≤ (9 * (R : ℝ)) * B_step := by
        refine (abs_discConj_sub_horiz hdiv (B := B_step) fun i hi1 hi2 ↦ ?_).trans ?_
        · have hr0 := hq_mem (i, y_mid) (by omega) (by omega) (by omega) (by omega)
          have hr2 := hq_mem (i, y_mid + 1) (by omega) (by omega) (by omega) (by omega)
          have hbox_r : ∀ s ∈ discBox (i, y_mid) R, ax₁ ≤ s.1 →
              s ∈ gridRefineSquare k q.1 q.2 := fun s hs _ ↦ by
            have := mem_discBox_bounds hs
            exact hq_mem s (by omega) (by omega) (by omega) (by omega)
          have hF := (abs_discGrad_le_of_discLapNeu_halfRight (Ω := Ω) (c := (i, y_mid))
            (x₀ := ax₁) (R := R) hR_ge (by omega) hM
            (fun y _ _ ↦ hqT_sub _ (hT_mem _ (by omega) (by omega) (by omega) (by omega)))
            (fun s hs hs1 ↦ (hq_cell s (hbox_r s hs hs1)).1) (fun s _ _ ↦ hF_abs s)
            (fun s hs hs1 ↦ (hq_cell s (hbox_r s hs hs1)).2.2)).2
          have hJy : Jy (i, y_mid) = discDy F (i, y_mid) + discDy U (i, y_mid) := by
            simp only [Jy, discFluxY_def, discDy_def, (hq_cell _ hr0).1, (hq_cell _ hr2).1,
              or_self, ↓reduceIte]
          refine ⟨(hq_cell _ hr0).2.1, ?_⟩
          rw [hJy]; exact (abs_add_le _ _).trans (add_le_add hF ((hq_U _ hr0).2 hr2))
        · have hle : |((ax₁ - 1 : ℤ) : ℝ) - (xq : ℝ)| ≤ 9 * (R : ℝ) := by
            rw [← Int.cast_sub, ← Int.cast_abs]
            exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |(ax₁ - 1) - xq| ≤ 9 * R)
          exact mul_le_mul_of_nonneg_right hle hB_nn
      linarith [abs_sub_tri (a := v (ax₁ - 1, y_mid)) (b := v (xq, y_mid)) (c := v (xq, yq))]
  · set x_mid : ℤ := max ax₁ bx₁ + 4 * R
    have hxm := edge_mid_bounds (show max ax₁ bx₁ + 8 * R ≤ min ax₂ bx₂ by
      simpa [ax₁, ax₂, bx₁, bx₂, h8R] using hov)
    have hlegA : |v (x_mid, yq) - v (xq, yq)| ≤ (16 * (R : ℝ)) * B_step := by
      refine (abs_discConj_sub_horiz_gridSquare hM hdiv hF_lap hF_bd hq_disj hq_disk
        (fun r hr hr2 ↦ (hq_U r hr).2 hr2) hR_ge (show ax₁ + R ≤ min xq x_mid by omega)
        (show max xq x_mid + R < ax₂ by omega) (show ay₁ + R ≤ yq by omega)
        (show yq + R < ay₂ by omega)).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |x_mid - xq| ≤ 16 * R)) hB_nn)
    rcases hh with hh' | hh'
    · refine ⟨(x_mid, by₁), hT_mem _ (by omega) (by omega) le_rfl (by omega), ?_⟩
      have hlegB : |v (x_mid, by₁) - v (x_mid, yq)| ≤ (9 * (R : ℝ)) * B_step := by
        refine (abs_discConj_sub_vert (B := B_step) fun y hy1 hy2 ↦ ?_).trans ?_
        · by_cases hy_lt : y < by₁
          · have hr0 := hq_mem (x_mid, y) (by omega) (by omega) (by omega) (by omega)
            have hr1 := hq_mem (x_mid + 1, y) (by omega) (by omega) (by omega) (by omega)
            have hbox_d : ∀ s ∈ discBox (x_mid, y) R, s.2 ≤ ay₂ - 1 →
                s ∈ gridRefineSquare k q.1 q.2 := fun s hs _ ↦ by
              have := mem_discBox_bounds hs
              exact hq_mem s (by omega) (by omega) (by omega) (by omega)
            have hF := (abs_discGrad_le_of_discLapNeu_halfDown (Ω := Ω) (c := (x_mid, y))
              (y₀ := ay₂ - 1) (R := R) hR_ge (by omega) hM
              (fun x _ _ ↦ hqT_sub _ (hT_mem _ (by omega) (by omega) (by omega) (by omega)))
              (fun s hs hs2 ↦ (hq_cell s (hbox_d s hs hs2)).1) (fun s _ _ ↦ hF_abs s)
              (fun s hs hs2 ↦ (hq_cell s (hbox_d s hs hs2)).2.2)).1
            have hJx : Jx (x_mid, y) = discDx F (x_mid, y) + discDx U (x_mid, y) := by
              simp only [Jx, discFluxX_def, discDx_def, (hq_cell _ hr0).1, (hq_cell _ hr1).1,
                or_self, ↓reduceIte]
            rw [hJx]; exact (abs_add_le _ _).trans (add_le_add hF ((hq_U _ hr0).1 hr1))
          · have hy_eq : y = by₁ := by omega
            subst hy_eq
            have hr0 := hT_mem (x_mid, by₁) (by omega) (by omega) le_rfl (by omega)
            have hr1 := hT_mem (x_mid + 1, by₁) (by omega) (by omega) le_rfl (by omega)
            have hJx : Jx (x_mid, by₁) = discDx U (x_mid, by₁) := by
              simp only [Jx, discFluxX_def, discDx_def, hqT_sub _ hr0, true_or, ↓reduceIte,
                zero_add]
            have hpos : (0 : ℝ) ≤ 30000 * M / (R : ℝ) := by positivity
            rw [hJx]; exact ((hqT_U _ hr0).1 hr1).trans (by dsimp [B_step]; linarith)
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |by₁ - yq| ≤ 9 * R)) hB_nn
      linarith [abs_sub_tri (a := v (x_mid, by₁)) (b := v (x_mid, yq)) (c := v (xq, yq))]
    · refine ⟨(x_mid, ay₁ - 1), hT_mem _ (by omega) (by omega) (by omega) (by omega), ?_⟩
      have hlegB : |v (x_mid, ay₁ - 1) - v (x_mid, yq)| ≤ (9 * (R : ℝ)) * B_step := by
        refine (abs_discConj_sub_vert (B := B_step) fun y hy1 hy2 ↦ ?_).trans ?_
        · have hr0 := hq_mem (x_mid, y) (by omega) (by omega) (by omega) (by omega)
          have hr1 := hq_mem (x_mid + 1, y) (by omega) (by omega) (by omega) (by omega)
          have hbox_u : ∀ s ∈ discBox (x_mid, y) R, ay₁ ≤ s.2 →
              s ∈ gridRefineSquare k q.1 q.2 := fun s hs _ ↦ by
            have := mem_discBox_bounds hs
            exact hq_mem s (by omega) (by omega) (by omega) (by omega)
          have hF := (abs_discGrad_le_of_discLapNeu_halfUp (Ω := Ω) (c := (x_mid, y))
            (y₀ := ay₁) (R := R) hR_ge (by omega) hM
            (fun x _ _ ↦ hqT_sub _ (hT_mem _ (by omega) (by omega) (by omega) (by omega)))
            (fun s hs hs2 ↦ (hq_cell s (hbox_u s hs hs2)).1) (fun s _ _ ↦ hF_abs s)
            (fun s hs hs2 ↦ (hq_cell s (hbox_u s hs hs2)).2.2)).1
          have hJx : Jx (x_mid, y) = discDx F (x_mid, y) + discDx U (x_mid, y) := by
            simp only [Jx, discFluxX_def, discDx_def, (hq_cell _ hr0).1, (hq_cell _ hr1).1,
              or_self, ↓reduceIte]
          rw [hJx]; exact (abs_add_le _ _).trans (add_le_add hF ((hq_U _ hr0).1 hr1))
        · have hle : |((ay₁ - 1 : ℤ) : ℝ) - (yq : ℝ)| ≤ 9 * (R : ℝ) := by
            rw [← Int.cast_sub, ← Int.cast_abs]
            exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |(ay₁ - 1) - yq| ≤ 9 * R)
          exact mul_le_mul_of_nonneg_right hle hB_nn
      linarith [abs_sub_tri (a := v (x_mid, ay₁ - 1)) (b := v (x_mid, yq)) (c := v (xq, yq))]

/-! ### Section 2: `CarlesonContour` Collar and Edge-Bridge Specialization -/

/-- Packaged discrete potential/flux hypotheses at a single fine level `k ≥ d.cc.M₀ + 8`. -/
private structure ConjEnv {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) (k : ℕ) where
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  hA₁ : ∀ a ∈ A₁, ‖a‖ < 1
  hk : d.cc.M₀ + 8 ≤ k
  U : ℤ × ℤ → ℝ
  F : ℤ × ℤ → ℝ
  C_u : ℝ
  hC_u : 0 ≤ C_u
  hU_lap : ∀ p ∈ diskGrid k, discLap U p =
    (dyadicSide k) ^ 2 * planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p)
  hU_grad : ∀ p, ‖dyadicCenter k p‖ ≤ (3 + d.r₀) / 4 →
    |discDx (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
      C_u * (dyadicSide k) ^ 2 ∧
    |discDy (fun q ↦ U q - truncLogPotential δ u₁ A₁ (dyadicCenter k q)) p| ≤
      C_u * (dyadicSide k) ^ 2
  hF_lap : ∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p = -discLap U p
  hF_bd : ∀ p, 0 ≤ F p ∧ F p ≤ potentialBound δ
  hdiv : ∀ q ∈ diskGrid k, discDiv (discFluxX (omegaGrid d k) U F)
    (discFluxY (omegaGrid d k) U F) q = 0

private lemma ConjEnv.scalars {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    {d : CarlesonContour δ u₁ u₂ A₁ A₂} {k : ℕ} (E : ConjEnv d k) :
    0 < δ ∧ 0 ≤ E.C_u ∧ 0 ≤ potentialBound δ ∧ 0 < dyadicSide k :=
  ⟨E.hδ0, E.hC_u, (potentialBound_pos E.hδ0 E.hδ1).le, dyadicSide_pos k⟩

private lemma abs_log_sub_le_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log b - Real.log a| ≤ |b - a| / min a b := by
  have hle : ∀ {x y : ℝ}, 0 < x → x ≤ y → |Real.log y - Real.log x| ≤ (y - x) / x := by
    intro x y hx hxy; have hy : 0 < y := hx.trans_le hxy
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hxy)), ← Real.log_div hy.ne' hx.ne']
    calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
      _ = (y - x) / x := by field_simp [hx.ne']
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hle ha hab
  · rw [min_eq_right hba, abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

private lemma dist_le_two_side_of_dilate_sq {n : ℕ} {q : ℤ × ℤ} {z z₀ : ℂ}
    (hz : z ∈ dyadicDilateQuarter n q) (hz₀ : z₀ ∈ dyadicSquare n q) :
    ‖z - z₀‖ ≤ 2 * dyadicSide n := by
  have hs := dyadicSide_pos n
  have hre : |z.re - z₀.re| ≤ (5 / 4 : ℝ) * dyadicSide n := by
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1, hz₀.1, hz₀.2.1]
  have him : |z.im - z₀.im| ≤ (5 / 4 : ℝ) * dyadicSide n := by
    rw [abs_le]; constructor <;> linarith [hz.2.2.1, hz.2.2.2, hz₀.2.2.1, hz₀.2.2.2]
  have hsq : ‖z - z₀‖ ^ 2 ≤ (2 * dyadicSide n) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg (dyadicSide n), sq_abs (z.re - z₀.re), sq_abs (z.im - z₀.im),
      pow_le_pow_left₀ (abs_nonneg _) hre 2, pow_le_pow_left₀ (abs_nonneg _) him 2]
  nlinarith [norm_nonneg (z - z₀)]

/-- On `dyadicDilateQuarter q.1 q.2` of any Whitney square `q ∈ W_all` touching `S_Ω`, every
level-`k` cell (`k ≥ M₀ + 8`) lies in `diskGrid k` with `‖c‖ ≤ (3 + r₀)/4`, `discLap U = 0`, and
adjacent `U`-steps bounded uniformly by `(1 / (100 * δ)) / 2^(k - q.1) + C_u * η^2`. -/
private lemma dilateQuarter_norm_and_fluxU {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} {d : CarlesonContour δ u₁ u₂ A₁ A₂} {k : ℕ} (E : ConjEnv d k)
    {q : ℕ × ℤ × ℤ} (hq : q ∈ d.cc.wAll) (htouch : ∃ q' ∈ d.cc.sOmega, sqTouch q q') :
    (∀ r : ℤ × ℤ, dyadicCenter k r ∈ dyadicDilateQuarter q.1 q.2 →
      r ∈ diskGrid k ∧ ‖dyadicCenter k r‖ ≤ (3 + d.r₀) / 4 ∧ discLap E.U r = 0) ∧
    (∀ r : ℤ × ℤ, dyadicCenter k r ∈ dyadicDilateQuarter q.1 q.2 →
      (dyadicCenter k (r.1 + 1, r.2) ∈ dyadicDilateQuarter q.1 q.2 →
        |discDx E.U r| ≤ (1 / (100 * δ)) / ((2 : ℝ) ^ (k - q.1)) + E.C_u * (dyadicSide k) ^ 2) ∧
      (dyadicCenter k (r.1, r.2 + 1) ∈ dyadicDilateQuarter q.1 q.2 →
        |discDy E.U r| ≤
          (1 / (100 * δ)) / ((2 : ℝ) ^ (k - q.1)) + E.C_u * (dyadicSide k) ^ 2)) := by
  set B₁ : ℂ → ℂ := blaschkeProduct u₁ A₁
  set u₀ : ℂ → ℝ := truncLogPotential δ u₁ A₁
  set η : ℝ := dyadicSide k
  have hη : 0 < η := dyadicSide_pos k
  have hqM : q.1 + 8 ≤ d.cc.M₀ := d.cc.hM q hq
  have hqk : q.1 ≤ k := by have := E.hk; omega
  have hA₁' : IsUnitDiscBlaschkeZeros A₁ := isUnitDiscBlaschkeZeros_iff.mpr E.hA₁
  have hB₁_diff : DifferentiableOn ℂ B₁ (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u₁ hA₁'
  have hB₁_le1 : ∀ w ∈ ball (0 : ℂ) 1, ‖B₁ w‖ ≤ 1 := fun w hw ↦
    norm_blaschkeProduct_le_one u₁ hA₁' hw
  rcases htouch with ⟨q', hq'Ω, z_m, hzm_q, hzm_q'⟩
  have hzm_rad : ‖z_m‖ ≤ d.r₀ := d.cc.hS_Ω_rad q' hq'Ω z_m hzm_q'
  have hzm_low : 896 * dyadicSide q.1 ≤ 1 - ‖z_m‖ := by
    have hlow := (isWhitneySub_bounds (d.cc.hW q hq) hzm_q).1
    have h2m := contourSubdiv_pow_ge E.hδ0 E.hδ1
    nlinarith [dyadicSide_pos q.1]
  have hgeom : ∀ z ∈ dyadicDilateQuarter q.1 q.2,
      z ∈ ball (0 : ℂ) 1 ∧ ‖z‖ ≤ (3 + d.r₀) / 4 ∧ 894 * dyadicSide q.1 ≤ 1 - ‖z‖ ∧
      (3 / 4 : ℝ) * δ ≤ ‖B₁ z‖ := by
    intro z hz
    have hB₁_z := d.hB₁_touch_dilate q hq ⟨q', hq'Ω, z_m, hzm_q, hzm_q'⟩ z hz
    have hdist : ‖z - z_m‖ ≤ 2 * dyadicSide q.1 := dist_le_two_side_of_dilate_sq hz hzm_q
    have htri : ‖z‖ ≤ ‖z_m‖ + ‖z - z_m‖ := by
      have := norm_add_le z_m (z - z_m); rwa [add_sub_cancel] at this
    exact ⟨hB₁_z.1, by linarith [d.hr₀_lt, dyadicSide_pos q.1], by linarith, hB₁_z.2⟩
  have hpart1 : ∀ r : ℤ × ℤ, dyadicCenter k r ∈ dyadicDilateQuarter q.1 q.2 →
      r ∈ diskGrid k ∧ ‖dyadicCenter k r‖ ≤ (3 + d.r₀) / 4 ∧ discLap E.U r = 0 := by
    intro r hr; obtain ⟨hb, hrad, _, _⟩ := hgeom _ hr
    have hrD : r ∈ diskGrid k := mem_diskGrid_iff.mpr hb
    refine ⟨hrD, hrad, ?_⟩
    rw [E.hU_lap r hrD, planarLaplacian_truncLogPotential_eq_zero_of_gt E.hδ0 u₁ A₁ hB₁_diff hb
      (by linarith [E.hδ0]), mul_zero]
  have hstep_u0 : ∀ {z w : ℂ}, z ∈ dyadicDilateQuarter q.1 q.2 → w ∈ dyadicDilateQuarter q.1 q.2 →
      ‖w - z‖ = η → |u₀ w - u₀ z| ≤ (1 / (100 * δ)) / ((2 : ℝ) ^ (k - q.1)) := by
    intro z w hz hw hdist
    obtain ⟨hzb, _, hz1, hzB⟩ := hgeom z hz; obtain ⟨_, _, _, hwB⟩ := hgeom w hw
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hzb)
    have hside : dyadicSide q.1 = (2 : ℝ) ^ (k - q.1) * η := dyadicSide_eq_pow_mul hqk
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - q.1) := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - q.1) := one_le_pow₀ (by norm_num)
    have hd_half : ‖w - z‖ ≤ (1 - ‖z‖) / 2 := by rw [hdist]; nlinarith [dyadicSide_pos q.1]
    have hosc := norm_sub_le_of_holo_ball hB₁_diff hB₁_le1 hzb hd_half
    have hu0z : u₀ z = Real.log ‖B₁ z‖ :=
      truncLogPotential_eq_log_norm_of_ge E.hδ0 u₁ A₁ (by linarith [E.hδ0])
    have hu0w : u₀ w = Real.log ‖B₁ w‖ :=
      truncLogPotential_eq_log_norm_of_ge E.hδ0 u₁ A₁ (by linarith [E.hδ0])
    rw [hu0w, hu0z]
    have hlog := abs_log_sub_le_div_min (by linarith [E.hδ0] : 0 < ‖B₁ z‖)
      (by linarith [E.hδ0] : 0 < ‖B₁ w‖)
    have hmin : (3 / 4 : ℝ) * δ ≤ min ‖B₁ z‖ ‖B₁ w‖ := le_min hzB hwB
    have hnum : |‖B₁ w‖ - ‖B₁ z‖| ≤ (4 / (1 - ‖z‖)) * η := by
      rw [← hdist]; exact (abs_norm_sub_norm_le _ _).trans hosc
    have hδ0 := E.hδ0
    have h1 : |Real.log ‖B₁ w‖ - Real.log ‖B₁ z‖| ≤ ((4 / (1 - ‖z‖)) * η) / ((3 / 4 : ℝ) * δ) :=
      hlog.trans (div_le_div₀ (by positivity) hnum (by positivity) hmin)
    have h2 : ((4 / (1 - ‖z‖)) * η) / ((3 / 4 : ℝ) * δ) ≤
        (1 / (100 * δ)) / ((2 : ℝ) ^ (k - q.1)) := by
      rw [div_le_div_iff₀ (by positivity) hpow_pos]
      have hrew1 : ((4 / (1 - ‖z‖)) * η) * (2 : ℝ) ^ (k - q.1) =
          4 * dyadicSide q.1 / (1 - ‖z‖) := by
        rw [hside]; field_simp [h1z_pos.ne']
      rw [hrew1]
      have h3 : 4 * dyadicSide q.1 / (1 - ‖z‖) ≤ 4 / 894 := by
        rw [div_le_div_iff₀ h1z_pos (by norm_num : (0 : ℝ) < 894)]; linarith
      have h4 : (4 / 894 : ℝ) ≤ (1 / (100 * δ)) * ((3 / 4 : ℝ) * δ) := by
        have : (1 / (100 * δ)) * ((3 / 4 : ℝ) * δ) = 3 / 400 := by field_simp [hδ0.ne']; ring
        rw [this]; norm_num
      exact h3.trans h4
    exact h1.trans h2
  refine ⟨hpart1, fun r hr ↦ ⟨fun hr1 ↦ ?_, fun hr2 ↦ ?_⟩⟩
  · have hdist : ‖dyadicCenter k (r.1 + 1, r.2) - dyadicCenter k r‖ = η := by
      have : dyadicCenter k (r.1 + 1, r.2) - dyadicCenter k r = (η : ℂ) := by
        apply Complex.ext <;> simp [wCenter_def, η]; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hη.le]
    have hsplit : discDx E.U r =
        discDx (fun p ↦ E.U p - u₀ (dyadicCenter k p)) r +
          (u₀ (dyadicCenter k (r.1 + 1, r.2)) - u₀ (dyadicCenter k r)) := by
      dsimp [discDx_def]; ring
    rw [hsplit]
    have herr := (E.hU_grad r (hpart1 r hr).2.1).1
    have hdu := hstep_u0 hr hr1 hdist
    exact (abs_add_le _ _).trans (by linarith)
  · have hdist : ‖dyadicCenter k (r.1, r.2 + 1) - dyadicCenter k r‖ = η := by
      have : dyadicCenter k (r.1, r.2 + 1) - dyadicCenter k r = (η : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [wCenter_def, η]; ring
      rw [this, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hη.le]
    have hsplit : discDy E.U r =
        discDy (fun p ↦ E.U p - u₀ (dyadicCenter k p)) r +
          (u₀ (dyadicCenter k (r.1, r.2 + 1)) - u₀ (dyadicCenter k r)) := by
      dsimp [discDy_def]; ring
    rw [hsplit]
    have herr := (E.hU_grad r (hpart1 r hr).2.1).2
    have hdu := hstep_u0 hr hr2 hdist
    exact (abs_add_le _ _).trans (by linarith)

/-- Every level-`k` cell in `gridRefineSquare k n p` (`n ≤ k`) has its center inside
`dyadicOpenSquare n p`. -/
private lemma dyadicCenter_mem_openSquare_of_gridRefineSquare {k n : ℕ} (hnk : n ≤ k)
    {p r : ℤ × ℤ} (hr : r ∈ gridRefineSquare k n p) :
    dyadicCenter k r ∈ dyadicOpenSquare n p := by
  rcases mem_gridRefineSquare_iff.mp hr with ⟨hx1, hx2, hy1, hy2⟩
  have hs := dyadicSide_eq_pow_mul hnk; have hk : 0 < dyadicSide k := dyadicSide_pos k
  have hx1' : (p.1 : ℝ) * (2 : ℝ) ^ (k - n) ≤ (r.1 : ℝ) := by exact_mod_cast hx1
  have hx2' : (r.1 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) * (2 : ℝ) ^ (k - n) := by exact_mod_cast (by omega :
    r.1 + 1 ≤ (p.1 + 1) * (2 : ℤ) ^ (k - n))
  have hy1' : (p.2 : ℝ) * (2 : ℝ) ^ (k - n) ≤ (r.2 : ℝ) := by exact_mod_cast hy1
  have hy2' : (r.2 : ℝ) + 1 ≤ ((p.2 : ℝ) + 1) * (2 : ℝ) ^ (k - n) := by exact_mod_cast (by omega :
    r.2 + 1 ≤ (p.2 + 1) * (2 : ℤ) ^ (k - n))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [wCenter_def] <;> rw [hs] <;> nlinarith

/-- Every cell `r ∈ omegaGrid d k` (`k ≥ d.cc.M₀`) belongs to `gridRefineSquare k q'.1 q'.2` for
some Whitney square `q' ∈ d.cc.sOmega`. -/
private lemma exists_S_Ω_of_mem_omegaGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hkM : d.cc.M₀ ≤ k)
    {r : ℤ × ℤ} (hr : r ∈ omegaGrid d k) :
    ∃ q' ∈ d.cc.sOmega, r ∈ gridRefineSquare k q'.1 q'.2 := by
  simp only [omegaGrid_def, gridRefineSet_def] at hr
  rcases Finset.mem_biUnion.mp hr with ⟨t, ht, hrt⟩
  simp only [gridRefine_def] at ht
  rcases Finset.mem_biUnion.mp ht with ⟨q', hq'Ω, htq'⟩
  have hq'M : q'.1 ≤ d.cc.M₀ := by have := d.cc.hM q' (d.cc.hS_Ω_sub hq'Ω); omega
  rcases mem_gridRefineSquare_iff.mp hrt with ⟨rx1, rx2, ry1, ry2⟩
  rcases mem_gridRefineSquare_iff.mp htq' with ⟨tx1, tx2, ty1, ty2⟩
  have hpow : (2 : ℤ) ^ (k - q'.1) = (2 : ℤ) ^ (d.cc.M₀ - q'.1) * (2 : ℤ) ^ (k - d.cc.M₀) := by
    rw [← pow_add, show (d.cc.M₀ - q'.1) + (k - d.cc.M₀) = k - q'.1 by omega]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - d.cc.M₀) := pow_pos (by norm_num) _
  refine ⟨q', hq'Ω, mem_gridRefineSquare_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hpow, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right tx1 hpos.le).trans rx1
  · rw [hpow, ← mul_assoc]; exact rx2.trans_le (mul_le_mul_of_nonneg_right (by omega) hpos.le)
  · rw [hpow, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right ty1 hpos.le).trans ry1
  · rw [hpow, ← mul_assoc]; exact ry2.trans_le (mul_le_mul_of_nonneg_right (by omega) hpos.le)

/-- Any level-`k` cell inside an exterior Whitney square `q ∈ W_all \ S_Ω` avoids `omegaGrid`. -/
private lemma gridRefineSquare_disjoint_omegaGrid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ}
    {A₂ : Finset ℂ} (d : CarlesonContour δ u₁ u₂ A₁ A₂) {k : ℕ} (hkM : d.cc.M₀ ≤ k)
    {q : ℕ × ℤ × ℤ} (hq : q ∈ d.cc.wAll \ d.cc.sOmega) {r : ℤ × ℤ}
    (hr : r ∈ gridRefineSquare k q.1 q.2) : r ∉ omegaGrid d k := by
  intro hmem
  rcases exists_S_Ω_of_mem_omegaGrid d hkM hmem with ⟨q', hq'Ω, hrq'⟩
  rcases Finset.mem_sdiff.mp hq with ⟨hqW, hqNotΩ⟩
  have hne : q ≠ q' := fun heq ↦ hqNotΩ (heq ▸ hq'Ω)
  have hqk : q.1 ≤ k := by have := d.cc.hM q hqW; omega
  have hq'k : q'.1 ≤ k := by have := d.cc.hM q' (d.cc.hS_Ω_sub hq'Ω); omega
  exact Set.disjoint_left.mp
    (isWhitneySub_disjoint_open (d.cc.hW q hqW) (d.cc.hW q' (d.cc.hS_Ω_sub hq'Ω)) hne)
    (dyadicCenter_mem_openSquare_of_gridRefineSquare hqk hr)
    (dyadicCenter_mem_openSquare_of_gridRefineSquare hq'k hrq')

/-- Packaging `dilateQuarter_norm_and_fluxU` for cells inside `gridRefineSquare k q.1 q.2` with
denominator lowered to any `0 < Lmin ≤ 2^(k - q.1)`. -/
private lemma sq_dilate_props {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    {d : CarlesonContour δ u₁ u₂ A₁ A₂} {k : ℕ} (E : ConjEnv d k)
    {q : ℕ × ℤ × ℤ} (hq : q ∈ d.cc.wAll) (htouch : ∃ q' ∈ d.cc.sOmega, sqTouch q q')
    {Lmin : ℤ} (hLmin_pos : 0 < Lmin) (hLmin_le : Lmin ≤ (2 : ℤ) ^ (k - q.1)) :
    (∀ s ∈ gridRefineSquare k q.1 q.2, s ∈ diskGrid k ∧ discLap E.U s = 0) ∧
    (∀ r ∈ gridRefineSquare k q.1 q.2,
      ((r.1 + 1, r.2) ∈ gridRefineSquare k q.1 q.2 →
        |discDx E.U r| ≤ (1 / (100 * δ)) / (Lmin : ℝ) + E.C_u * (dyadicSide k) ^ 2) ∧
      ((r.1, r.2 + 1) ∈ gridRefineSquare k q.1 q.2 →
        |discDy E.U r| ≤ (1 / (100 * δ)) / (Lmin : ℝ) + E.C_u * (dyadicSide k) ^ 2)) := by
  have hqk : q.1 ≤ k := by have := d.cc.hM q hq; have := E.hk; omega
  have hdil := dilateQuarter_norm_and_fluxU E hq htouch
  have hmem_dil : ∀ s ∈ gridRefineSquare k q.1 q.2,
      dyadicCenter k s ∈ dyadicDilateQuarter q.1 q.2 := fun s hs ↦
    dyadicSquare_subset_dilateQuarter q.1 q.2 (by
      rw [← biUnion_gridRefineSquare_eq hqk q.2]
      exact Set.mem_biUnion hs (dyadicCenter_mem_square k s))
  have hL_pos_r : (0 : ℝ) < (Lmin : ℝ) := by exact_mod_cast hLmin_pos
  have hL_le_r : (Lmin : ℝ) ≤ (2 : ℝ) ^ (k - q.1) := by exact_mod_cast hLmin_le
  have hδ0 := E.hδ0
  have hdiv_le : (1 / (100 * δ)) / ((2 : ℝ) ^ (k - q.1)) ≤ (1 / (100 * δ)) / (Lmin : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hL_pos_r hL_le_r
  refine ⟨fun s hs ↦ ⟨(hdil.1 s (hmem_dil s hs)).1, (hdil.1 s (hmem_dil s hs)).2.2⟩,
    fun r hr ↦ ⟨fun hr1 ↦ ?_, fun hr2 ↦ ?_⟩⟩
  · have h := (hdil.2 r (hmem_dil r hr)).1 (hmem_dil _ hr1); linarith
  · have h := (hdil.2 r (hmem_dil r hr)).2 (hmem_dil _ hr2); linarith

/-- Shared step-size scaling bound for `c * R * B_step` when `8 * R = Lmin` and `Lmin * η ≤ 1`. -/
private lemma scaled_B_step_bound {δ M C_u η : ℝ} {R Lmin : ℤ} {c : ℝ}
    (hδ0 : 0 < δ) (hC_u : 0 ≤ C_u) (hη : 0 < η) (hR : 0 < R) (h8R : 8 * R = Lmin)
    (hLmin_η : (Lmin : ℝ) * η ≤ 1) (hc_nn : 0 ≤ c) (hc_le : c ≤ 80) :
    c * (R : ℝ) * (30000 * M / (R : ℝ) + ((1 / (100 * δ)) / (Lmin : ℝ) + C_u * η ^ 2)) ≤
      (c * 30000) * M + 1 / δ + (c / 8) * C_u * η := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have h8Rr : 8 * (R : ℝ) = (Lmin : ℝ) := by exact_mod_cast h8R
  have h1 : c * (R : ℝ) * (30000 * M / (R : ℝ)) = (c * 30000) * M := by field_simp [hR_pos.ne']
  have h2 : c * (R : ℝ) * ((1 / (100 * δ)) / (Lmin : ℝ)) ≤ 1 / δ := by
    rw [← h8Rr]
    have heq : c * (R : ℝ) * ((1 / (100 * δ)) / (8 * (R : ℝ))) = (c / 800) * (1 / δ) := by
      field_simp [hR_pos.ne']; ring
    rw [heq]; nlinarith [show 0 < 1 / δ by positivity]
  have h3 : c * (R : ℝ) * (C_u * η ^ 2) ≤ (c / 8) * C_u * η := by
    have heq : c * (R : ℝ) * (C_u * η ^ 2) = (c / 8) * (((Lmin : ℝ) * η) * (C_u * η)) := by
      rw [← h8Rr]; ring
    rw [heq]; nlinarith [mul_le_mul_of_nonneg_right hLmin_η (mul_nonneg hC_u hη.le)]
  have hdist : c * (R : ℝ) * (30000 * M / (R : ℝ) + ((1 / (100 * δ)) / (Lmin : ℝ) + C_u * η ^ 2)) =
      c * (R : ℝ) * (30000 * M / (R : ℝ)) + c * (R : ℝ) * ((1 / (100 * δ)) / (Lmin : ℝ)) +
        c * (R : ℝ) * (C_u * η ^ 2) := by ring
  linarith

private lemma pow_side_le_one {n k : ℕ} {L : ℤ} (hnk : n ≤ k) (hL : L ≤ (2 : ℤ) ^ (k - n)) :
    (L : ℝ) * dyadicSide k ≤ 1 := by
  have h1 := dyadicSide_eq_pow_mul hnk
  have h2 : dyadicSide n ≤ 1 := by
    have := dyadicSide_anti (Nat.zero_le n); simpa [dyadicSide_def] using this
  have hLr : (L : ℝ) ≤ (2 : ℝ) ^ (k - n) := by exact_mod_cast hL
  nlinarith [dyadicSide_pos k]

private lemma edgeTouch_scale_aux {k n₁ n₂ : ℕ} (hn₁ : n₁ + 4 ≤ k) (hn₂ : n₂ + 4 ≤ k) :
    let L₁ : ℤ := (2 : ℤ) ^ (k - n₁)
    let L₂ : ℤ := (2 : ℤ) ^ (k - n₂)
    let Lmin : ℤ := min L₁ L₂
    0 < Lmin ∧ 8 * (Lmin / 8) = Lmin ∧ 0 < Lmin / 8 ∧ (Lmin : ℝ) * dyadicSide k ≤ 1 := by
  intro L₁ L₂ Lmin
  have hLmin_pos : 0 < Lmin := lt_min (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  have h8R : 8 * (Lmin / 8) = Lmin := by
    have h8 : (8 : ℤ) = (2 : ℤ) ^ (3 : ℕ) := by norm_num
    refine Int.mul_ediv_cancel' ?_
    rcases min_choice L₁ L₂ with h | h <;> rw [show Lmin = _ from h, h8]
    · exact pow_dvd_pow 2 (by omega)
    · exact pow_dvd_pow 2 (by omega)
  have h16 : (16 : ℤ) ≤ Lmin := by
    have : (16 : ℤ) = (2 : ℤ) ^ (4 : ℕ) := by norm_num
    rw [this]; exact le_min (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ (by norm_num) (by omega))
  exact ⟨hLmin_pos, h8R, by omega, pow_side_le_one (by omega) (min_le_left L₁ L₂)⟩

private lemma clamp_dist_le {a b x D : ℤ} (ha : a ≤ x) (hb : x < b) (hD : a + D ≤ b - 1 - D)
    (hD0 : 0 ≤ D) : |max (a + D) (min (b - 1 - D) x) - x| ≤ D := by
  rw [abs_le]; constructor
  · rcases le_total (b - 1 - D) x with h | h
    · rw [min_eq_left h, max_eq_right (by omega)]; omega
    · rw [min_eq_right h]; have := le_max_right (a + D) x; omega
  · rcases le_total (b - 1 - D) x with h | h
    · rw [min_eq_left h, max_eq_right (by omega)]; omega
    · rw [min_eq_right h]
      have := max_le (a := a + D) (b := x) (c := x + D) (by omega) (by omega); omega

private lemma mem_dilateQuarter_of_int_bounds {k n : ℕ} {q s : ℤ × ℤ} (hnk : n ≤ k)
    (hx1 : (4 * q.1 - 1) * (2 : ℤ) ^ (k - n) ≤ 4 * s.1)
    (hx2 : 4 * (s.1 + 1) ≤ (4 * q.1 + 5) * (2 : ℤ) ^ (k - n))
    (hy1 : (4 * q.2 - 1) * (2 : ℤ) ^ (k - n) ≤ 4 * s.2)
    (hy2 : 4 * (s.2 + 1) ≤ (4 * q.2 + 5) * (2 : ℤ) ^ (k - n)) :
    dyadicCenter k s ∈ dyadicDilateQuarter n q := by
  set L : ℤ := (2 : ℤ) ^ (k - n)
  have hη : 0 < dyadicSide k := dyadicSide_pos k
  have hside : dyadicSide n = (L : ℝ) * dyadicSide k := by
    dsimp [L]; push_cast; exact dyadicSide_eq_pow_mul hnk
  have hb : ∀ q_c t : ℤ, (4 * q_c - 1) * L ≤ 4 * t → 4 * (t + 1) ≤ (4 * q_c + 5) * L →
      ((q_c : ℝ) - 1 / 4) * (L : ℝ) < (t : ℝ) + 1 / 2 ∧
      (t : ℝ) + 1 / 2 < ((q_c : ℝ) + 5 / 4) * (L : ℝ) := by
    intro q_c t h1 h2
    have h1r : ((4 * q_c - 1 : ℤ) : ℝ) * (L : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast h1
    have h2r : 4 * ((t : ℝ) + 1) ≤ ((4 * q_c + 5 : ℤ) : ℝ) * (L : ℝ) := by exact_mod_cast h2
    push_cast at h1r h2r; exact ⟨by linarith, by linarith⟩
  obtain ⟨hx_lo, hx_hi⟩ := hb q.1 s.1 hx1 hx2
  obtain ⟨hy_lo, hy_hi⟩ := hb q.2 s.2 hy1 hy2
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((q.1 : ℝ) - 1 / 4) * dyadicSide n < ((s.1 : ℝ) + 1 / 2) * dyadicSide k
    rw [hside, ← mul_assoc]; exact mul_lt_mul_of_pos_right hx_lo hη
  · change ((s.1 : ℝ) + 1 / 2) * dyadicSide k < ((q.1 : ℝ) + 5 / 4) * dyadicSide n
    rw [hside, ← mul_assoc]; exact mul_lt_mul_of_pos_right hx_hi hη
  · change ((q.2 : ℝ) - 1 / 4) * dyadicSide n < ((s.2 : ℝ) + 1 / 2) * dyadicSide k
    rw [hside, ← mul_assoc]; exact mul_lt_mul_of_pos_right hy_lo hη
  · change ((s.2 : ℝ) + 1 / 2) * dyadicSide k < ((q.2 : ℝ) + 5 / 4) * dyadicSide n
    rw [hside, ← mul_assoc]; exact mul_lt_mul_of_pos_right hy_hi hη

private lemma collar_scale_bound {L D Lq M δ C_u η cM : ℝ} (hL : 0 ≤ L) (hLq : 0 < Lq)
    (hδ0 : 0 < δ) (hC_u : 0 ≤ C_u) (hη : 0 < η) (hL_le : L ≤ Lq) (hLq_η : Lq * η ≤ 1)
    (hcM : L * (30000 * M / D) = cM) :
    L * (30000 * M / D + ((1 / (100 * δ)) / Lq + C_u * η ^ 2)) ≤
      cM + 1 / (100 * δ) + C_u * η := by
  have h2 : L * ((1 / (100 * δ)) / Lq) ≤ 1 / (100 * δ) := by
    calc L * ((1 / (100 * δ)) / Lq) = (1 / (100 * δ)) * (L / Lq) := by ring
      _ ≤ (1 / (100 * δ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hLq).mpr hL_le)
          (by positivity)
      _ = 1 / (100 * δ) := mul_one _
  have h3 : L * (C_u * η ^ 2) ≤ C_u * η := by
    have hLη : L * η ≤ 1 := by nlinarith
    have : L * (C_u * η ^ 2) = (L * η) * (C_u * η) := by ring
    rw [this]; nlinarith [mul_nonneg hC_u hη.le]
  have hdist : L * (30000 * M / D + ((1 / (100 * δ)) / Lq + C_u * η ^ 2)) =
      L * (30000 * M / D) + L * ((1 / (100 * δ)) / Lq) + L * (C_u * η ^ 2) := by ring
  linarith

/-- Connects any collar cell `p ∈ gridRefineSquare k w.1 w.2` (`w ∈ A2 j`) to the center cell
`sqMidCell k (parent8 w)`. -/
private lemma collar_cell_to_parent_mid {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    {d : CarlesonContour δ u₁ u₂ A₁ A₂} {k : ℕ} (E : ConjEnv d k)
    {j : Fin d.cc.N} {w : ℕ × ℤ × ℤ} (hw : w ∈ d.cc.A2 j) {p : ℤ × ℤ}
    (hp : p ∈ gridRefineSquare k w.1 w.2) :
    |discConj (discFluxX (omegaGrid d k) E.U E.F) (discFluxY (omegaGrid d k) E.U E.F)
        (sqMidCell k (parent8 w)) -
      discConj (discFluxX (omegaGrid d k) E.U E.F) (discFluxY (omegaGrid d k) E.U E.F) p| ≤
      30000 * (2 * (1 + 2 ^ 12)) * potentialBound δ + 1 / δ + 4 * E.C_u * dyadicSide k := by
  obtain ⟨hδ0, hC_u, hM, hη⟩ := E.scalars
  set M : ℝ := potentialBound δ; set η : ℝ := dyadicSide k
  set Jx := discFluxX (omegaGrid d k) E.U E.F; set Jy := discFluxY (omegaGrid d k) E.U E.F
  set v := discConj Jx Jy; set q : ℕ × ℤ × ℤ := parent8 w
  have hq_ext : q ∈ d.cc.wAll \ d.cc.sOmega := d.cc.hA2_parent_not_Ω j w hw
  have hqW : q ∈ d.cc.wAll := (Finset.mem_sdiff.mp hq_ext).1
  have hq_touch : ∃ q' ∈ d.cc.sOmega, sqTouch q q' := by
    obtain ⟨q', hq'T, ht⟩ := d.cc.hA2_parent_touch j w hw; exact ⟨q', d.cc.hT_sub j hq'T, ht⟩
  have hw_sub8 : w ∈ subdiv8Square q := by
    rcases Finset.mem_biUnion.mp (d.cc.hC_sub j (d.cc.hA2_sub j hw)) with ⟨q₀, _, hwq₀⟩
    have hpar : q = q₀ := parent8_of_mem_subdiv8Square hwq₀
    exact hpar ▸ hwq₀
  have hw1 : w.1 = q.1 + 8 := (mem_subdiv8Square_iff.mp hw_sub8).1
  have hqM : q.1 + 8 ≤ d.cc.M₀ := d.cc.hM q hqW
  have hkM : d.cc.M₀ ≤ k := by have := E.hk; omega
  have hqk : q.1 + 16 ≤ k := by have := E.hk; omega
  have hwk : w.1 + 8 ≤ k := by omega
  set Lw : ℤ := (2 : ℤ) ^ (k - w.1); set Lq : ℤ := (2 : ℤ) ^ (k - q.1)
  have hLw_ge : (256 : ℤ) ≤ Lw := by
    have : (256 : ℤ) = (2 : ℤ) ^ (8 : ℕ) := by norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hLq_eq : Lq = 256 * Lw := by
    dsimp [Lq, Lw]; rw [show k - q.1 = (k - w.1) + 8 by omega, pow_add]; ring
  set D : ℤ := Lw / 16
  have h16D : 16 * D = Lw := by
    have : (16 : ℤ) = (2 : ℤ) ^ (4 : ℕ) := by norm_num
    exact Int.mul_ediv_cancel' (this ▸ pow_dvd_pow 2 (by omega))
  have hD_ge : 16 ≤ D := by omega
  have hLq_D : Lq = 4096 * D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < D)
  have hLq_pos : (0 : ℝ) < (Lq : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < Lq)
  have hLq_η : (Lq : ℝ) * η ≤ 1 := pow_side_le_one (by omega : q.1 ≤ k) le_rfl
  have hD_η : (D : ℝ) * η = dyadicSide w.1 / 16 := by
    have hLw_η : (Lw : ℝ) * η = dyadicSide w.1 := by
      dsimp [Lw, η]; push_cast; exact (dyadicSide_eq_pow_mul (by omega : w.1 ≤ k)).symm
    have h16 : (16 : ℝ) * (D : ℝ) = (Lw : ℝ) := by exact_mod_cast h16D
    nlinarith
  have hdil := dilateQuarter_norm_and_fluxU E hqW hq_touch
  have hsq := sq_dilate_props E hqW hq_touch (by positivity) le_rfl
  set ax₁ : ℤ := q.2.1 * Lq; set ax₂ : ℤ := (q.2.1 + 1) * Lq
  set ay₁ : ℤ := q.2.2 * Lq; set ay₂ : ℤ := (q.2.2 + 1) * Lq
  have hd : ax₂ = ax₁ + Lq ∧ ay₂ = ay₁ + Lq :=
    ⟨by dsimp [ax₁, ax₂]; ring, by dsimp [ay₁, ay₂]; ring⟩
  have hp_sq_w : dyadicCenter k p ∈ dyadicSquare w.1 w.2 := by
    rw [← biUnion_gridRefineSquare_eq (by omega : w.1 ≤ k) w.2]
    exact Set.mem_biUnion hp (dyadicCenter_mem_square k p)
  have hp_in_q : p ∈ gridRefineSquare k q.1 q.2 :=
    mem_gridRefineSquare_of_center_mem (by omega) (dyadicSquare_subset_parent8 hw_sub8 hp_sq_w)
  have hp_coords : ax₁ ≤ p.1 ∧ p.1 < ax₂ ∧ ay₁ ≤ p.2 ∧ p.2 < ay₂ := by
    simpa [mem_gridRefineSquare_iff, ax₁, ax₂, ay₁, ay₂, Lq] using hp_in_q
  set p_in : ℤ × ℤ :=
    (max (ax₁ + D) (min (ax₂ - 1 - D) p.1), max (ay₁ + D) (min (ay₂ - 1 - D) p.2))
  have hp_in_box : ax₁ + D ≤ p_in.1 ∧ p_in.1 ≤ ax₂ - 1 - D ∧
      ay₁ + D ≤ p_in.2 ∧ p_in.2 ≤ ay₂ - 1 - D := by
    dsimp [p_in]; exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _),
      le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
  have hp_in_dist : |p_in.1 - p.1| ≤ D ∧ |p_in.2 - p.2| ≤ D :=
    ⟨clamp_dist_le hp_coords.1 hp_coords.2.1 (by omega) (by omega),
      clamp_dist_le hp_coords.2.2.1 hp_coords.2.2.2 (by omega) (by omega)⟩
  set B_U : ℝ := (1 / (100 * δ)) / (Lq : ℝ) + E.C_u * η ^ 2
  set B_step : ℝ := 30000 * M / (D : ℝ) + B_U
  have hB_nn : 0 ≤ B_step := by dsimp [B_step, B_U]; positivity
  have hB_flux : ∀ r : ℤ × ℤ,
      (∀ s ∈ discBox r D, s ∉ omegaGrid d k ∧ dyadicCenter k s ∈ dyadicDilateQuarter q.1 q.2) →
      r ∈ diskGrid k ∧ |Jx r| ≤ B_step ∧ |Jy r| ≤ B_step := by
    intro r hr_box
    have hr0 := self_mem_discBox r (R := D) (by omega)
    have hr1 := east_mem_discBox r (R := D) (by omega)
    have hr2 := north_mem_discBox r (R := D) (by omega)
    have hF_g := abs_discGrad_F_of_free_box hM E.hF_lap E.hF_bd (by omega : 2 ≤ D)
      (fun s hs ↦ ⟨(hr_box s hs).1, (hdil.1 s (hr_box s hs).2).1, (hdil.1 s (hr_box s hs).2).2.2⟩)
    have hU_x := (hdil.2 r (hr_box r hr0).2).1 (hr_box _ hr1).2
    have hU_y := (hdil.2 r (hr_box r hr0).2).2 (hr_box _ hr2).2
    rw [show Jx r = discDx E.F r + discDx E.U r by
        simp only [Jx, discFluxX_def, discDx_def, (hr_box r hr0).1, (hr_box _ hr1).1, or_self,
          ↓reduceIte],
      show Jy r = discDy E.F r + discDy E.U r by
        simp only [Jy, discFluxY_def, discDy_def, (hr_box r hr0).1, (hr_box _ hr2).1, or_self,
          ↓reduceIte]]
    refine ⟨(hdil.1 r (hr_box r hr0).2).1,
      (abs_add_le _ _).trans (by dsimp [B_step, B_U, Lq]; push_cast; linarith),
      (abs_add_le _ _).trans (by dsimp [B_step, B_U, Lq]; push_cast; linarith)⟩
  have hnear_p : ∀ r : ℤ × ℤ, |r.1 - p.1| ≤ D → |r.2 - p.2| ≤ D →
      ∀ s ∈ discBox r D, s ∉ omegaGrid d k ∧ dyadicCenter k s ∈ dyadicDilateQuarter q.1 q.2 := by
    intro r hrx hry s hs; have := mem_discBox_bounds hs
    have hrx' := abs_le.mp hrx; have hry' := abs_le.mp hry
    have hdx_s : |s.1 - p.1| ≤ 2 * D := abs_le.mpr ⟨by omega, by omega⟩
    have hdy_s : |s.2 - p.2| ≤ 2 * D := abs_le.mpr ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · intro hsΩ
      rcases exists_S_Ω_of_mem_omegaGrid d hkM hsΩ with ⟨q', hq'Ω, hsq'⟩
      have hq'k : q'.1 ≤ k := by have := d.cc.hM q' (d.cc.hS_Ω_sub hq'Ω); omega
      have hcs_sq : dyadicCenter k s ∈ dyadicSquare q'.1 q'.2 := by
        rw [← biUnion_gridRefineSquare_eq hq'k q'.2]
        exact Set.mem_biUnion hsq' (dyadicCenter_mem_square k s)
      have hsep := d.cc.hA2_sep_Ω j w hw _ hp_sq_w q' hq'Ω _ hcs_sq
      have hdist_sq : ‖dyadicCenter k p - dyadicCenter k s‖ ^ 2 ≤ 8 * ((D : ℝ) * η) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have hre : (dyadicCenter k p).re - (dyadicCenter k s).re =
            ((p.1 - s.1 : ℤ) : ℝ) * η := by dsimp [wCenter_def, η]; push_cast; ring
        have him : (dyadicCenter k p).im - (dyadicCenter k s).im =
            ((p.2 - s.2 : ℤ) : ℝ) * η := by dsimp [wCenter_def, η]; push_cast; ring
        have hxr : |((p.1 - s.1 : ℤ) : ℝ)| ≤ 2 * (D : ℝ) :=
          by exact_mod_cast (show |p.1 - s.1| ≤ 2 * D by rw [abs_sub_comm]; exact hdx_s)
        have hyr : |((p.2 - s.2 : ℤ) : ℝ)| ≤ 2 * (D : ℝ) :=
          by exact_mod_cast (show |p.2 - s.2| ≤ 2 * D by rw [abs_sub_comm]; exact hdy_s)
        rw [hre, him]
        nlinarith [sq_nonneg η, sq_abs ((p.1 - s.1 : ℤ) : ℝ), sq_abs ((p.2 - s.2 : ℤ) : ℝ),
          pow_le_pow_left₀ (abs_nonneg _) hxr 2, pow_le_pow_left₀ (abs_nonneg _) hyr 2]
      have hsw := dyadicSide_pos w.1
      have hsep_sq : ((1 / 2 : ℝ) * dyadicSide w.1) ^ 2 ≤
          ‖dyadicCenter k p - dyadicCenter k s‖ ^ 2 := pow_le_pow_left₀ (by positivity) hsep 2
      rw [hD_η] at hdist_sq; nlinarith
    · have hdx' := abs_le.mp hdx_s; have hdy' := abs_le.mp hdy_s
      have h4x1 : (4 * q.2.1 - 1) * Lq = 4 * ax₁ - Lq := by dsimp [ax₁]; ring
      have h4x2 : (4 * q.2.1 + 5) * Lq = 4 * ax₂ + Lq := by dsimp [ax₂]; ring
      have h4y1 : (4 * q.2.2 - 1) * Lq = 4 * ay₁ - Lq := by dsimp [ay₁]; ring
      have h4y2 : (4 * q.2.2 + 5) * Lq = 4 * ay₂ + Lq := by dsimp [ay₂]; ring
      exact mem_dilateQuarter_of_int_bounds (by omega)
        (show (4 * q.2.1 - 1) * Lq ≤ 4 * s.1 by omega)
        (show 4 * (s.1 + 1) ≤ (4 * q.2.1 + 5) * Lq by omega)
        (show (4 * q.2.2 - 1) * Lq ≤ 4 * s.2 by omega)
        (show 4 * (s.2 + 1) ≤ (4 * q.2.2 + 5) * Lq by omega)
  have hleg1a : |v (p_in.1, p.2) - v p| ≤ (D : ℝ) * B_step := by
    refine (abs_discConj_sub_horiz E.hdiv (B := B_step) fun i hi1 hi2 ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_in_dist.1) hB_nn)
    have := abs_le.mp hp_in_dist.1
    have hfb := hB_flux (i, p.2) (hnear_p (i, p.2) (abs_le.mpr ⟨by omega, by omega⟩)
      (by simp; omega))
    exact ⟨hfb.1, hfb.2.2⟩
  have hleg1b : |v p_in - v (p_in.1, p.2)| ≤ (D : ℝ) * B_step := by
    refine (abs_discConj_sub_vert (B := B_step) fun y hy1 hy2 ↦ ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp_in_dist.2) hB_nn)
    have := abs_le.mp hp_in_dist.2
    exact (hB_flux (p_in.1, y) (hnear_p (p_in.1, y) hp_in_dist.1
      (abs_le.mpr ⟨by omega, by omega⟩))).2.1
  set mid : ℤ × ℤ := sqMidCell k q
  have hmid_box : ax₁ + D ≤ mid.1 ∧ mid.1 ≤ ax₂ - 1 - D ∧
      ay₁ + D ≤ mid.2 ∧ mid.2 ≤ ay₂ - 1 - D := by
    have hhalf : Lq / 2 = 2048 * D := by omega
    dsimp [mid, sqMidCell, ax₁, ax₂, ay₁, ay₂, Lq] at hd ⊢; omega
  have hleg2a : |v (mid.1, p_in.2) - v p_in| ≤ (Lq : ℝ) * B_step := by
    refine (abs_discConj_sub_horiz_gridSquare hM E.hdiv E.hF_lap E.hF_bd
      (fun s hs ↦ gridRefineSquare_disjoint_omegaGrid d hkM hq_ext hs)
      hsq.1 (fun r hr hr2 ↦ (hsq.2 r hr).2 hr2) (by omega : 2 ≤ D)
      (show ax₁ + D ≤ min p_in.1 mid.1 by omega) (show max p_in.1 mid.1 + D < ax₂ by omega)
      (show ay₁ + D ≤ p_in.2 by omega) (show p_in.2 + D < ay₂ by omega)).trans
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |mid.1 - p_in.1| ≤ Lq)) hB_nn)
  have hleg2b : |v mid - v (mid.1, p_in.2)| ≤ (Lq : ℝ) * B_step := by
    refine (abs_discConj_sub_vert_gridSquare hM E.hF_lap E.hF_bd
      (fun s hs ↦ gridRefineSquare_disjoint_omegaGrid d hkM hq_ext hs)
      hsq.1 (fun r hr hr1 ↦ (hsq.2 r hr).1 hr1) (by omega : 2 ≤ D)
      (show ax₁ + D ≤ mid.1 by omega) (show mid.1 + D < ax₂ by omega)
      (show ay₁ + D ≤ min p_in.2 mid.2 by omega)
      (show max p_in.2 mid.2 + D < ay₂ by omega)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |mid.2 - p_in.2| ≤ Lq)) hB_nn)
  have htri : |v mid - v p| ≤ |v mid - v (mid.1, p_in.2)| + |v (mid.1, p_in.2) - v p_in| +
      |v p_in - v (p_in.1, p.2)| + |v (p_in.1, p.2) - v p| := by
    linarith [abs_sub_tri3 (a := v mid) (b := v (mid.1, p_in.2)) (c := v p_in)
      (d := v (p_in.1, p.2)), abs_sub_tri (a := v mid) (b := v (p_in.1, p.2)) (c := v p)]
  have hLq_Dr : (Lq : ℝ) = 4096 * (D : ℝ) := by exact_mod_cast hLq_D
  have hDB : (D : ℝ) * B_step ≤ 30000 * M + 1 / (100 * δ) + E.C_u * η :=
    collar_scale_bound hD_pos.le hLq_pos hδ0 hC_u hη (by linarith) hLq_η
      (by field_simp [hD_pos.ne'])
  have hLqB : (Lq : ℝ) * B_step ≤ 30000 * (2 ^ 12 : ℝ) * M + 1 / (100 * δ) + E.C_u * η :=
    collar_scale_bound hLq_pos.le hLq_pos hδ0 hC_u hη le_rfl hLq_η
      (by rw [hLq_Dr]; field_simp [hD_pos.ne']; ring)
  have hinv_le : 4 * (1 / (100 * δ)) ≤ 1 / δ := by
    have : 4 * (1 / (100 * δ)) = (4 / 100) * (1 / δ) := by ring
    rw [this]; nlinarith [show (0 : ℝ) < 1 / δ by positivity]
  have hM_sum : 2 * (30000 * M) + 2 * (30000 * (2 ^ 12 : ℝ) * M) =
      30000 * (2 * (1 + 2 ^ 12)) * M := by ring
  linarith

/-- Specialization of `abs_discConj_sqMid_sub_le_of_edgeTouch` to `ConjEnv d k`. -/
private lemma ext_sq_edge_bridge {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    {d : CarlesonContour δ u₁ u₂ A₁ A₂} {k : ℕ} (E : ConjEnv d k)
    {q₁ q₂ : ℕ × ℤ × ℤ} (hq₁ : q₁ ∈ d.cc.wAll \ d.cc.sOmega) (hq₂ : q₂ ∈ d.cc.wAll \ d.cc.sOmega)
    (ht₁ : ∃ q' ∈ d.cc.sOmega, sqTouch q₁ q') (ht₂ : ∃ q' ∈ d.cc.sOmega, sqTouch q₂ q')
    (he : edgeTouch q₁ q₂) :
    |discConj (discFluxX (omegaGrid d k) E.U E.F) (discFluxY (omegaGrid d k) E.U E.F)
        (sqMidCell k q₂) -
      discConj (discFluxX (omegaGrid d k) E.U E.F) (discFluxY (omegaGrid d k) E.U E.F)
        (sqMidCell k q₁)| ≤
      30000 * 48 * potentialBound δ + 1 / δ + 6 * E.C_u * dyadicSide k := by
  obtain ⟨hδ0, hC_u, hM, hη⟩ := E.scalars
  have hkM : d.cc.M₀ ≤ k := by have := E.hk; omega
  have hq₁W := (Finset.mem_sdiff.mp hq₁).1; have hq₂W := (Finset.mem_sdiff.mp hq₂).1
  have hq₁k : q₁.1 + 4 ≤ k := by have := d.cc.hM q₁ hq₁W; have := E.hk; omega
  have hq₂k : q₂.1 + 4 ≤ k := by have := d.cc.hM q₂ hq₂W; have := E.hk; omega
  obtain ⟨hLmin_pos, h8R, hR_pos, hLmin_η⟩ := edgeTouch_scale_aux hq₁k hq₂k
  have hsq₁ := sq_dilate_props E hq₁W ht₁ hLmin_pos (min_le_left _ _)
  have hsq₂ := sq_dilate_props E hq₂W ht₂ hLmin_pos (min_le_right _ _)
  have hgen := abs_discConj_sqMid_sub_le_of_edgeTouch hM E.hdiv E.hF_lap E.hF_bd
    (d.cc.hW q₁ hq₁W) (d.cc.hW q₂ hq₂W) hq₁k hq₂k he
    (fun s hs ↦ gridRefineSquare_disjoint_omegaGrid d hkM hq₁ hs)
    (fun s hs ↦ gridRefineSquare_disjoint_omegaGrid d hkM hq₂ hs)
    hsq₁.1 hsq₂.1 hsq₁.2 hsq₂.2
  have h48 := scaled_B_step_bound (M := potentialBound δ) (c := 48) hδ0 hC_u hη hR_pos h8R
    hLmin_η (by norm_num) (by norm_num)
  linarith

/-- Specialization of `exists_mem_gridRefineSquare_abs_discConj_sub_le_of_edgeTouch_obstacle`
to `ConjEnv d k`. -/
private lemma omega_edge_bridge {δ : ℝ} {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    {d : CarlesonContour δ u₁ u₂ A₁ A₂} {k : ℕ} (E : ConjEnv d k)
    {j : Fin d.cc.N} {q q_T : ℕ × ℤ × ℤ} (hq : q ∈ d.cc.wAll \ d.cc.sOmega)
    (hq_T : q_T ∈ d.cc.T j) (he : edgeTouch q q_T) :
    ∃ p_Ω ∈ gridRefineSquare k q_T.1 q_T.2,
      |discConj (discFluxX (omegaGrid d k) E.U E.F) (discFluxY (omegaGrid d k) E.U E.F) p_Ω -
        discConj (discFluxX (omegaGrid d k) E.U E.F) (discFluxY (omegaGrid d k) E.U E.F)
          (sqMidCell k q)| ≤
        30000 * 25 * potentialBound δ + 1 / δ + 4 * E.C_u * dyadicSide k := by
  obtain ⟨hδ0, hC_u, hM, hη⟩ := E.scalars
  have hkM : d.cc.M₀ ≤ k := by have := E.hk; omega
  have hqW := (Finset.mem_sdiff.mp hq).1
  have hqTW : q_T ∈ d.cc.wAll := d.cc.hS_Ω_sub (d.cc.hT_sub j hq_T)
  have hqk : q.1 + 4 ≤ k := by have := d.cc.hM q hqW; have := E.hk; omega
  have hqTk : q_T.1 + 4 ≤ k := by have := d.cc.hM q_T hqTW; have := E.hk; omega
  have ht_q : ∃ q' ∈ d.cc.sOmega, sqTouch q q' := ⟨q_T, d.cc.hT_sub j hq_T, sqTouch_of_edgeTouch he⟩
  have ht_T : ∃ q' ∈ d.cc.sOmega, sqTouch q_T q' :=
    ⟨q_T, d.cc.hT_sub j hq_T,
      ⟨dyadicCenter q_T.1 q_T.2, dyadicCenter_mem_square _ _, dyadicCenter_mem_square _ _⟩⟩
  obtain ⟨hLmin_pos, h8R, hR_pos, hLmin_η⟩ := edgeTouch_scale_aux hqk hqTk
  have hsq_q := sq_dilate_props E hqW ht_q hLmin_pos (min_le_left _ _)
  have hsq_T := sq_dilate_props E hqTW ht_T hLmin_pos (min_le_right _ _)
  obtain ⟨p_Ω, hp_Ω, hgen⟩ := exists_mem_gridRefineSquare_abs_discConj_sub_le_of_edgeTouch_obstacle
    hM E.hdiv E.hF_lap E.hF_bd (d.cc.hW q hqW) (d.cc.hW q_T hqTW) hqk hqTk he
    (fun s hs ↦ gridRefineSquare_disjoint_omegaGrid d hkM hq hs)
    (fun s hs ↦ gridRefineSquare_T_subset_omegaGrid d hkM hq_T hs)
    hsq_q.1 (fun s hs ↦ (hsq_T.1 s hs).1) hsq_q.2 hsq_T.2
  have h25 := scaled_B_step_bound (M := potentialBound δ) (c := 25) hδ0 hC_u hη hR_pos h8R
    hLmin_η (by norm_num) (by norm_num)
  have hCuη : 0 ≤ E.C_u * dyadicSide k := mul_nonneg hC_u hη.le
  exact ⟨p_Ω, hp_Ω, by linarith⟩

/-! ### Section 3: Main Uniform Discrete Conjugate Collar Theorem -/

/-- **Main Uniform Discrete Conjugate Family**: for all sufficiently fine grids `k ≥ K`, there
exist discrete potential `(U, F)`, exact discrete harmonic conjugate `v = discConj Jx Jy`, and
component constants `c : Fin d.cc.N → ℝ` satisfying the uniform `δ`-only collar bound
`|v p - (d.L (dyadicCenter k p)).im - c j| ≤ conjCollarBound δ` on every `w ∈ A2 j`. -/
public theorem exists_discrete_conjugate_family {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (hcor : ∀ z ∈ ball (0 : ℂ) 1,
      δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖)
    (d : CarlesonContour δ u₁ u₂ A₁ A₂) :
    ∃ K : ℕ, d.cc.M₀ + 8 ≤ K ∧ ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ k ≥ K, ∃ U F v : ℤ × ℤ → ℝ, ∃ c : Fin d.cc.N → ℝ,
        (∀ p ∉ diskGrid k, U p = 0) ∧
        (∀ p ∈ diskGrid k,
          discLap U p = (dyadicSide k) ^ 2 *
            planarLaplacian (truncLogPotential δ u₁ A₁) (dyadicCenter k p)) ∧
        (∀ p, U p ≤ 0) ∧
        (∀ p ∈ diskGrid k,
          |U p - truncLogPotential δ u₁ A₁ (dyadicCenter k p)| ≤ C_u * dyadicSide k) ∧
        (∀ p ∉ vGrid d k, F p = 0) ∧
        (∀ p ∈ vGrid d k, discLapNeu (omegaGrid d k) F p = -discLap U p) ∧
        (∀ p, 0 ≤ F p ∧ F p ≤ potentialBound δ) ∧
        (∀ p ∈ diskGrid k, discDiv (discFluxX (omegaGrid d k) U F)
          (discFluxY (omegaGrid d k) U F) p = 0) ∧
        v = discConj (discFluxX (omegaGrid d k) U F) (discFluxY (omegaGrid d k) U F) ∧
        (∀ j : Fin d.cc.N, ∀ w ∈ d.cc.A2 j, ∀ p ∈ gridRefineSquare k w.1 w.2,
          |v p - (d.L (dyadicCenter k p)).im - c j| ≤ conjCollarBound δ) := by
  obtain ⟨K₀, hK₀, C_u, hC_u, hpot⟩ := exists_discrete_potential_family hδ0 hδ1 hA₁ hA₂ hcor d
  obtain ⟨K_T, hKT, C_T, hCT, hcomp⟩ := exists_component_constants hδ0 d hC_u
  have hden_pos : 0 < 14 * C_u + C_T + 1 := by linarith
  obtain ⟨k_err, hk_err⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hden_pos)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  let K : ℕ := max (max K₀ K_T) k_err
  have hK_M : d.cc.M₀ + 8 ≤ K := hKT.trans ((le_max_right K₀ K_T).trans (le_max_left _ _))
  refine ⟨K, hK_M, C_u, hC_u, fun k hk ↦ ?_⟩
  have hk0 : K₀ ≤ k := ((le_max_left K₀ K_T).trans (le_max_left _ _)).trans hk
  have hkT : K_T ≤ k := ((le_max_right K₀ K_T).trans (le_max_left _ _)).trans hk
  have hk_e : k_err ≤ k := (le_max_right _ _).trans hk
  have hkM8 : d.cc.M₀ + 8 ≤ k := hK_M.trans hk
  have hkM : d.cc.M₀ ≤ k := by omega
  obtain ⟨U, F, hU_out, hU_lap, hU_nonpos, hU_err, hU_grad, hF_out, hF_lap, hF_bd⟩ := hpot k hk0
  have hA₁' : IsUnitDiscBlaschkeZeros A₁ := isUnitDiscBlaschkeZeros_iff.mpr hA₁
  obtain ⟨R₁, hR₁, hB₁_R⟩ := exists_radius_differentiableOn_blaschkeProduct u₁ A₁ hA₁'
  have hU_lap_Ω : ∀ p ∈ omegaGrid d k, discLap U p = 0 := fun p hpΩ ↦ by
    have hpD : p ∈ diskGrid k := omegaGrid_subset_diskGrid d hkM hpΩ
    rw [hU_lap p hpD,
      planarLaplacian_truncLogPotential_eq_zero_of_mem_omegaGrid hδ0 hB₁_R hR₁ d hkM hpΩ, mul_zero]
  have hdiv : ∀ p ∈ diskGrid k, discDiv (discFluxX (omegaGrid d k) U F)
      (discFluxY (omegaGrid d k) U F) p = 0 := fun p hp ↦
    discDiv_flux_eq_zero hU_lap_Ω hF_lap hp
  obtain ⟨c, hc⟩ := hcomp k hkT U F hdiv hU_grad
  let E : ConjEnv d k := ⟨hδ0, hδ1, hA₁, hkM8, U, F, C_u, hC_u, hU_lap, hU_grad, hF_lap, hF_bd,
    hdiv⟩
  set v := discConj (discFluxX (omegaGrid d k) U F) (discFluxY (omegaGrid d k) U F)
  set η : ℝ := dyadicSide k
  have hη_err : (14 * C_u + C_T) * η ≤ 1 := by
    have hle : η < 1 / (14 * C_u + C_T + 1) :=
      (dyadicSide_anti hk_e).trans_lt (by simpa [dyadicSide_def] using hk_err)
    have hmul : η * (14 * C_u + C_T + 1) ≤ 1 := (le_div_iff₀ hden_pos).mp hle.le
    nlinarith [dyadicSide_pos k]
  refine ⟨U, F, v, c, hU_out, hU_lap, hU_nonpos, hU_err, hF_out, hF_lap, hF_bd, hdiv, rfl, ?_⟩
  intro j w hw p hp
  set q : ℕ × ℤ × ℤ := parent8 w
  have hq_ext : q ∈ d.cc.wAll \ d.cc.sOmega := d.cc.hA2_parent_not_Ω j w hw
  obtain ⟨q₀, hq₀T, htouch_q₀, hL_anch⟩ := d.hL_A2_anchor j w hw
  have hw_k : w.1 ≤ k := by
    rcases Finset.mem_biUnion.mp (d.cc.hC_sub j (d.cc.hA2_sub j hw)) with ⟨q', _, hwq'⟩
    have hpar : q = q' := parent8_of_mem_subdiv8Square hwq'
    have hw1 : w.1 = q.1 + 8 := hpar ▸ (mem_subdiv8Square_iff.mp hwq').1
    have := d.cc.hM q (Finset.mem_sdiff.mp hq_ext).1; omega
  have hcp_sq : dyadicCenter k p ∈ dyadicSquare w.1 w.2 := by
    rw [← biUnion_gridRefineSquare_eq hw_k w.2]
    exact Set.mem_biUnion hp (dyadicCenter_mem_square k p)
  have hcollar : |v (sqMidCell k q) - v p| ≤
      30000 * (2 * (1 + 2 ^ 12)) * potentialBound δ + 1 / δ + 4 * C_u * η :=
    collar_cell_to_parent_mid E hw hp
  have hCuη : 0 ≤ C_u * η := mul_nonneg hC_u (dyadicSide_pos k).le
  have hbridge_bound : ∃ q' ∈ d.cc.T j, sqTouch q' q₀ ∧ ∃ p_Ω ∈ gridRefineSquare k q'.1 q'.2,
      |v p_Ω - v (sqMidCell k q)| ≤
        30000 * (48 + 25) * potentialBound δ + 2 / δ + 10 * C_u * η := by
    rcases d.cc.hbridge j q hq_ext q₀ hq₀T htouch_q₀ with
      ⟨q', hq'T, _, hq'q₀, he⟩ | ⟨q₁, hq₁_ext, _, he1, he2⟩
    · obtain ⟨p_Ω, hp_Ω, hω⟩ := omega_edge_bridge E hq_ext hq'T he
      change |v p_Ω - v (sqMidCell k q)| ≤
        30000 * 25 * potentialBound δ + 1 / δ + 4 * C_u * η at hω
      refine ⟨q', hq'T, hq'q₀, p_Ω, hp_Ω, ?_⟩
      linarith [potentialBound_pos hδ0 hδ1, show (0 : ℝ) < 1 / δ by positivity, hCuη,
        show 2 / δ = 1 / δ + 1 / δ by ring,
        show 4 * C_u * η = 4 * (C_u * η) by ring, show 10 * C_u * η = 10 * (C_u * η) by ring]
    · have ht_q : ∃ q' ∈ d.cc.sOmega, sqTouch q q' := ⟨q₀, d.cc.hT_sub j hq₀T, htouch_q₀⟩
      have ht_q₁ : ∃ q' ∈ d.cc.sOmega, sqTouch q₁ q' :=
        ⟨q₀, d.cc.hT_sub j hq₀T, sqTouch_of_edgeTouch he2⟩
      have hext := ext_sq_edge_bridge E hq_ext hq₁_ext ht_q ht_q₁ he1
      change |v (sqMidCell k q₁) - v (sqMidCell k q)| ≤
        30000 * 48 * potentialBound δ + 1 / δ + 6 * C_u * η at hext
      obtain ⟨p_Ω, hp_Ω, hω⟩ := omega_edge_bridge E hq₁_ext hq₀T he2
      change |v p_Ω - v (sqMidCell k q₁)| ≤
        30000 * 25 * potentialBound δ + 1 / δ + 4 * C_u * η at hω
      refine ⟨q₀, hq₀T, ⟨dyadicCenter q₀.1 q₀.2, dyadicCenter_mem_square _ _,
        dyadicCenter_mem_square _ _⟩, p_Ω, hp_Ω, ?_⟩
      linarith [abs_sub_tri (a := v p_Ω) (b := v (sqMidCell k q₁)) (c := v (sqMidCell k q)),
        show 2 / δ = 1 / δ + 1 / δ by ring]
  obtain ⟨q', hq'T, hq'q₀, p_Ω, hp_Ω, hbr⟩ := hbridge_bound
  have hq'k : q'.1 ≤ k := by have := d.cc.hM q' (d.cc.hS_Ω_sub (d.cc.hT_sub j hq'T)); omega
  have hcpΩ_sq : dyadicCenter k p_Ω ∈ dyadicSquare q'.1 q'.2 := by
    rw [← biUnion_gridRefineSquare_eq hq'k q'.2]
    exact Set.mem_biUnion hp_Ω (dyadicCenter_mem_square k p_Ω)
  have hL_im : |(d.L (dyadicCenter k p)).im - (d.L (dyadicCenter k p_Ω)).im| ≤ 1 :=
    (by simp : |(d.L (dyadicCenter k p)).im - (d.L (dyadicCenter k p_Ω)).im| =
        |(d.L (dyadicCenter k p) - d.L (dyadicCenter k p_Ω)).im|) ▸
      (Complex.abs_im_le_norm _).trans (hL_anch _ hcp_sq q' hq'T hq'q₀ _ hcpΩ_sq)
  have hcomp_pΩ : |v p_Ω - (d.L (dyadicCenter k p_Ω)).im - c j| ≤ C_T * η := hc j q' hq'T p_Ω hp_Ω
  have htri1 : |v p - v p_Ω| ≤ |v (sqMidCell k q) - v p| + |v p_Ω - v (sqMidCell k q)| := by
    rw [abs_sub_comm (v (sqMidCell k q)) (v p), abs_sub_comm (v p_Ω) (v (sqMidCell k q))]
    exact abs_sub_tri
  have htri : |v p - (d.L (dyadicCenter k p)).im - c j| ≤ |v p - v p_Ω| +
      |v p_Ω - (d.L (dyadicCenter k p_Ω)).im - c j| +
      |(d.L (dyadicCenter k p)).im - (d.L (dyadicCenter k p_Ω)).im| := abs_sub_swap_tri
  rw [conjCollarBound_def, discreteConjOscBound_def]
  linarith [potentialBound_pos hδ0 hδ1, show (0 : ℝ) < 1 / δ by positivity,
    show 4 * (1 / δ) = 1 / δ + 2 / δ + 1 / δ by ring,
    show (14 * C_u + C_T) * η = 4 * C_u * η + 10 * C_u * η + C_T * η by ring,
    show 30000 * (2 * (1 + 2 ^ 12) + 48 + 25) * potentialBound δ =
      30000 * (2 * (1 + 2 ^ 12)) * potentialBound δ + 30000 * (48 + 25) * potentialBound δ by ring]

end PaperLib.Analysis.CoronaCauchyBeltrami
