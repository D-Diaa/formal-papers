/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PaperLib.Combinatorics.HypergraphMatching.SamuelsClutter

/-!
# Samuels' Conjecture for Three Variables, Concavity Helpers, and Equal-Mean Thresholds

This module establishes the rational second-derivative concavity helpers (`invPowTerm`), the
symmetric-bilinear box-face reduction (`symm_bilinear_nonneg_of_box_faces`), the universal
3-variable star and singleton-clutter inequalities (`star2_clutter_bound`, `vert3_clutter_bound`,
`c31_line_bound`), the complete proof of Samuels' conjecture for `1 ≤ l ≤ 3`
(`samuelsConjectureFor_of_le_three`), and the extended equal-mean thresholds for `l = 3, 4`
(`samuelsMinQ_const_three_eq`, `samuelsMinQ_const_three_lt_at_three_tenths`,
`samuelsMinQ_const_four_eq`), corresponding.

## Main declarations

* `ProbabilityTheory.invPowTerm`, `ProbabilityTheory.symm_bilinear_nonneg_of_box_faces`
* `ProbabilityTheory.exists_samuelsQSubset_le_zeroAtomSurvival_three`,
  `ProbabilityTheory.samuelsConjectureFor_of_le_three`
* `ProbabilityTheory.samuelsMinQ_const_three_eq`,
  `ProbabilityTheory.samuelsMinQ_const_three_lt_at_three_tenths`,
  `ProbabilityTheory.samuelsMinQ_const_four_eq`
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Rational Second-Derivative Engine and Bilinear Box-Face Reduction -/

section AlgebraicHelpers

/-- Weighted combination of inverse powers `A₁ / L(x) + A₂ / L(x)^2 + A₃ / L(x)^3` of an affine
form `L(x) = α * x + β`. -/
noncomputable def invPowTerm (A₁ A₂ A₃ α β x : ℝ) : ℝ :=
  A₁ / (α * x + β) + A₂ / (α * x + β) ^ 2 + A₃ / (α * x + β) ^ 3

/-- Formal first derivative of `invPowTerm`. -/
noncomputable def invPowTerm' (A₁ A₂ A₃ α β x : ℝ) : ℝ :=
  -α * (A₁ / (α * x + β) ^ 2 + 2 * A₂ / (α * x + β) ^ 3 + 3 * A₃ / (α * x + β) ^ 4)

/-- Formal second derivative of `invPowTerm`. -/
noncomputable def invPowTerm'' (A₁ A₂ A₃ α β x : ℝ) : ℝ :=
  α ^ 2 * (2 * A₁ * (α * x + β) ^ 2 + 6 * A₂ * (α * x + β) + 12 * A₃) / (α * x + β) ^ 5

/-- Definitional expansion of `invPowTerm`. -/
theorem invPowTerm_def (A₁ A₂ A₃ α β x : ℝ) :
    invPowTerm A₁ A₂ A₃ α β x =
      A₁ / (α * x + β) + A₂ / (α * x + β) ^ 2 + A₃ / (α * x + β) ^ 3 := by rfl

/-- Definitional expansion of `invPowTerm''`. -/
theorem invPowTerm''_def (A₁ A₂ A₃ α β x : ℝ) :
    invPowTerm'' A₁ A₂ A₃ α β x =
      α ^ 2 * (2 * A₁ * (α * x + β) ^ 2 + 6 * A₂ * (α * x + β) + 12 * A₃) /
        (α * x + β) ^ 5 := by rfl

/-- First derivative of `invPowTerm` wherever `α * x + β ≠ 0`. -/
theorem hasDerivAt_invPowTerm (A₁ A₂ A₃ α β : ℝ) {x : ℝ} (hu : α * x + β ≠ 0) :
    HasDerivAt (invPowTerm A₁ A₂ A₃ α β) (invPowTerm' A₁ A₂ A₃ α β x) x := by
  have hL : HasDerivAt (fun y ↦ α * y + β) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const β
  have h1 := (hL.inv hu).const_mul A₁
  have h2 := ((hL.pow 2).inv (pow_ne_zero 2 hu)).const_mul A₂
  have h3 := ((hL.pow 3).inv (pow_ne_zero 3 hu)).const_mul A₃
  have hsum := (h1.add h2).add h3
  convert hsum using 1
  · ext y; simp only [Pi.add_apply, Pi.pow_apply, Pi.inv_apply, invPowTerm]; ring
  · simp only [Pi.pow_apply]; unfold invPowTerm'; field_simp; ring

/-- Second derivative of `invPowTerm` wherever `α * x + β ≠ 0`. -/
theorem hasDerivAt_invPowTerm' (A₁ A₂ A₃ α β : ℝ) {x : ℝ} (hu : α * x + β ≠ 0) :
    HasDerivAt (invPowTerm' A₁ A₂ A₃ α β) (invPowTerm'' A₁ A₂ A₃ α β x) x := by
  have hL : HasDerivAt (fun y ↦ α * y + β) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const β
  have h2 := ((hL.pow 2).inv (pow_ne_zero 2 hu)).const_mul (-α * A₁)
  have h3 := ((hL.pow 3).inv (pow_ne_zero 3 hu)).const_mul (-α * (2 * A₂))
  have h4 := ((hL.pow 4).inv (pow_ne_zero 4 hu)).const_mul (-α * (3 * A₃))
  have hsum := (h2.add h3).add h4
  convert hsum using 1
  · ext y; simp only [Pi.add_apply, Pi.pow_apply, Pi.inv_apply, invPowTerm']; ring
  · simp only [Pi.pow_apply]; unfold invPowTerm''; field_simp; ring

/-- Concavity of `1 - invPowTerm A - invPowTerm B` on `[t₁, t₂]` whenever the sum of their formal
second derivatives is nonnegative on `[t₁, t₂]`. -/
theorem min_le_one_sub_two_invPowTerm {A₁ A₂ A₃ α₁ β₁ B₁ B₂ B₃ α₂ β₂ t₁ t t₂ : ℝ}
    (h1 : t₁ ≤ t) (h2 : t ≤ t₂)
    (hu₁ : ∀ x ∈ Set.Icc t₁ t₂, 0 < α₁ * x + β₁)
    (hu₂ : ∀ x ∈ Set.Icc t₁ t₂, 0 < α₂ * x + β₂)
    (hd2 : ∀ x ∈ Set.Icc t₁ t₂,
      0 ≤ invPowTerm'' A₁ A₂ A₃ α₁ β₁ x + invPowTerm'' B₁ B₂ B₃ α₂ β₂ x) :
    let f := fun x ↦ 1 - invPowTerm A₁ A₂ A₃ α₁ β₁ x - invPowTerm B₁ B₂ B₃ α₂ β₂ x
    min (f t₁) (f t₂) ≤ f t := by
  intro f
  refine min_le_of_hasDerivAt2_nonpos h1 h2
    (f' := fun x ↦ -(invPowTerm' A₁ A₂ A₃ α₁ β₁ x + invPowTerm' B₁ B₂ B₃ α₂ β₂ x))
    (f'' := fun x ↦ -(invPowTerm'' A₁ A₂ A₃ α₁ β₁ x + invPowTerm'' B₁ B₂ B₃ α₂ β₂ x))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ neg_nonpos.mpr (hd2 x hx))
  · have ha := hasDerivAt_invPowTerm A₁ A₂ A₃ α₁ β₁ (hu₁ x hx).ne'
    have hb := hasDerivAt_invPowTerm B₁ B₂ B₃ α₂ β₂ (hu₂ x hx).ne'
    have hsub := (hasDerivAt_const x (1 : ℝ)).sub (ha.add hb)
    convert hsub using 1
    · ext y; simp only [Pi.sub_apply, Pi.add_apply, f]; ring
    · ring
  · have ha := hasDerivAt_invPowTerm' A₁ A₂ A₃ α₁ β₁ (hu₁ x hx).ne'
    have hb := hasDerivAt_invPowTerm' B₁ B₂ B₃ α₂ β₂ (hu₂ x hx).ne'
    exact (ha.add hb).neg

/-- Concavity of `1 - invPowTerm A - invPowTerm B - invPowTerm C` on `[t₁, t₂]` whenever the sum
of their formal second derivatives is nonnegative on `[t₁, t₂]`. -/
theorem min_le_one_sub_three_invPowTerm
    {A₁ A₂ A₃ α₁ β₁ B₁ B₂ B₃ α₂ β₂ C₁ C₂ C₃ α₃ β₃ t₁ t t₂ : ℝ}
    (h1 : t₁ ≤ t) (h2 : t ≤ t₂)
    (hu₁ : ∀ x ∈ Set.Icc t₁ t₂, 0 < α₁ * x + β₁)
    (hu₂ : ∀ x ∈ Set.Icc t₁ t₂, 0 < α₂ * x + β₂)
    (hu₃ : ∀ x ∈ Set.Icc t₁ t₂, 0 < α₃ * x + β₃)
    (hd2 : ∀ x ∈ Set.Icc t₁ t₂,
      0 ≤ invPowTerm'' A₁ A₂ A₃ α₁ β₁ x + invPowTerm'' B₁ B₂ B₃ α₂ β₂ x +
        invPowTerm'' C₁ C₂ C₃ α₃ β₃ x) :
    let f := fun x ↦ 1 - invPowTerm A₁ A₂ A₃ α₁ β₁ x - invPowTerm B₁ B₂ B₃ α₂ β₂ x -
      invPowTerm C₁ C₂ C₃ α₃ β₃ x
    min (f t₁) (f t₂) ≤ f t := by
  intro f
  refine min_le_of_hasDerivAt2_nonpos h1 h2
    (f' := fun x ↦ -(invPowTerm' A₁ A₂ A₃ α₁ β₁ x + invPowTerm' B₁ B₂ B₃ α₂ β₂ x +
      invPowTerm' C₁ C₂ C₃ α₃ β₃ x))
    (f'' := fun x ↦ -(invPowTerm'' A₁ A₂ A₃ α₁ β₁ x + invPowTerm'' B₁ B₂ B₃ α₂ β₂ x +
      invPowTerm'' C₁ C₂ C₃ α₃ β₃ x))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ neg_nonpos.mpr (hd2 x hx))
  · have ha := hasDerivAt_invPowTerm A₁ A₂ A₃ α₁ β₁ (hu₁ x hx).ne'
    have hb := hasDerivAt_invPowTerm B₁ B₂ B₃ α₂ β₂ (hu₂ x hx).ne'
    have hc := hasDerivAt_invPowTerm C₁ C₂ C₃ α₃ β₃ (hu₃ x hx).ne'
    have hsub := (hasDerivAt_const x (1 : ℝ)).sub ((ha.add hb).add hc)
    convert hsub using 1
    · ext y; simp only [Pi.sub_apply, Pi.add_apply, f]; ring
    · ring
  · have ha := hasDerivAt_invPowTerm' A₁ A₂ A₃ α₁ β₁ (hu₁ x hx).ne'
    have hb := hasDerivAt_invPowTerm' B₁ B₂ B₃ α₂ β₂ (hu₂ x hx).ne'
    have hc := hasDerivAt_invPowTerm' C₁ C₂ C₃ α₃ β₃ (hu₃ x hx).ne'
    exact ((ha.add hb).add hc).neg

/-- An affine function nonnegative at both endpoints of `[a, b]` is nonnegative on `[a, b]`. -/
theorem affine_nonneg_of_endpoints {c₀ c₁ a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : 0 ≤ c₀ + c₁ * a) (hb : 0 ≤ c₀ + c₁ * b) : 0 ≤ c₀ + c₁ * x := by
  by_cases hc : 0 ≤ c₁ <;> nlinarith

/-- **Symmetric-Bilinear Box-Face Reduction**: if `F(x, y) = A + B * (x + y) + C * (x * y)` is
nonnegative on all five box/diagonal boundary faces (`x = x₀`, `x = x₁`, `x = y`, `y = y₀`,
`y = y₁`) intersected with `x ≤ y` and `x + y ≤ S`, then `0 ≤ F(x, y)` on the entire truncated
box `{x₀ ≤ x ≤ x₁, y₀ ≤ y ≤ y₁, x ≤ y, x + y ≤ S}`. -/
theorem symm_bilinear_nonneg_of_box_faces {A B C x₀ x₁ y₀ y₁ S x y : ℝ}
    (hx₀ : x₀ ≤ x) (hx₁ : x ≤ x₁) (hy₀ : y₀ ≤ y) (hy₁ : y ≤ y₁)
    (hxy : x ≤ y) (hsum : x + y ≤ S)
    (hf_x0 : ∀ y', y₀ ≤ y' → y' ≤ y₁ → x₀ ≤ y' → x₀ + y' ≤ S →
      0 ≤ A + B * (x₀ + y') + C * (x₀ * y'))
    (hf_x1 : ∀ y', y₀ ≤ y' → y' ≤ y₁ → x₁ ≤ y' → x₁ + y' ≤ S →
      0 ≤ A + B * (x₁ + y') + C * (x₁ * y'))
    (hf_eq : ∀ t, x₀ ≤ t → t ≤ x₁ → y₀ ≤ t → t ≤ y₁ → 2 * t ≤ S →
      0 ≤ A + B * (2 * t) + C * (t * t))
    (hf_y0 : ∀ x', x₀ ≤ x' → x' ≤ x₁ → x' ≤ y₀ → x' + y₀ ≤ S →
      0 ≤ A + B * (x' + y₀) + C * (x' * y₀))
    (hf_y1 : ∀ x', x₀ ≤ x' → x' ≤ x₁ → x' ≤ y₁ → x' + y₁ ≤ S →
      0 ≤ A + B * (x' + y₁) + C * (x' * y₁)) :
    0 ≤ A + B * (x + y) + C * (x * y) := by
  let xm := min x₁ (min y (S - y))
  have hxm_ge : x ≤ xm := le_min hx₁ (le_min hxy (by linarith))
  have hleft : 0 ≤ (A + B * y) + (B + C * y) * x₀ := by
    have := hf_x0 y hy₀ hy₁ (hx₀.trans hxy) (by linarith); linarith
  suffices hright : 0 ≤ (A + B * y) + (B + C * y) * xm by
    have := affine_nonneg_of_endpoints hx₀ hxm_ge hleft hright; linarith
  dsimp only [xm]
  rcases min_cases x₁ (min y (S - y)) with ⟨hEq1, hle1⟩ | ⟨hEq1, hle1⟩
  · rw [hEq1]
    have h1 : x₁ ≤ y := hle1.trans (min_le_left _ _)
    have h2 : x₁ + y ≤ S := by have := hle1.trans (min_le_right _ _); linarith
    have := hf_x1 y hy₀ hy₁ h1 h2; linarith
  · rw [hEq1]
    rcases min_cases y (S - y) with ⟨hEq2, _⟩ | ⟨hEq2, hle2⟩
    · rw [hEq2]
      have hy_x1 : y ≤ x₁ := by rw [← hEq2]; exact hle1.le
      have := hf_eq y (hx₀.trans hxy) hy_x1 hy₀ hy₁ (by linarith); linarith
    · rw [hEq2]
      let y_lo := max y₀ (max (S / 2) (S - x₁))
      let y_hi := min y₁ (S - x₀)
      have hy_ge_lo : y_lo ≤ y := max_le hy₀ (max_le (by linarith) (by linarith [hle1.le, hEq2]))
      have hy_le_hi : y ≤ y_hi := le_min hy₁ (by linarith [hx₀.trans hxm_ge, hEq1, hEq2])
      have hS2_lo : S / 2 ≤ y_lo := (le_max_left _ _).trans (le_max_right _ _)
      have hprod_lo : y * (S - y) ≤ y_lo * (S - y_lo) := by
        have : y_lo * (S - y_lo) - y * (S - y) = (y - y_lo) * (y + y_lo - S) := by ring
        nlinarith
      have hprod_hi : y_hi * (S - y_hi) ≤ y * (S - y) := by
        have : y * (S - y) - y_hi * (S - y_hi) = (y_hi - y) * (y_hi + y - S) := by ring
        nlinarith
      have h_at_lo : 0 ≤ (A + B * S) + C * (y_lo * (S - y_lo)) := by
        have hlo_le_hi : y_lo ≤ y_hi := hy_ge_lo.trans hy_le_hi
        have hylo_y1 : y_lo ≤ y₁ := hlo_le_hi.trans (min_le_left _ _)
        have hSylo_x0 : x₀ ≤ S - y_lo := by have := hlo_le_hi.trans (min_le_right _ _); linarith
        rcases max_cases y₀ (max (S / 2) (S - x₁)) with ⟨hL, hge⟩ | ⟨hL, hge⟩
        · have hy_eq : y_lo = y₀ := hL
          rw [hy_eq] at hylo_y1 hSylo_x0 ⊢
          have hSy0_x1 : S - y₀ ≤ x₁ := by
            have := (le_max_right (S / 2) (S - x₁)).trans hge; linarith
          have hSy0_y0 : S - y₀ ≤ y₀ := by
            have := (le_max_left (S / 2) (S - x₁)).trans hge; linarith
          have := hf_y0 (S - y₀) hSylo_x0 hSy0_x1 hSy0_y0 (by linarith); linarith
        · rcases max_cases (S / 2) (S - x₁) with ⟨hM, hgeM⟩ | ⟨hM, hgeM⟩
          · have hy_eq : y_lo = S / 2 := hL.trans hM
            rw [hy_eq] at hylo_y1 hSylo_x0 ⊢
            rw [hM] at hge
            have := hf_eq (S / 2) (by linarith) (by linarith) hge.le hylo_y1 (by linarith)
            linarith
          · have hy_eq : y_lo = S - x₁ := hL.trans hM
            rw [hy_eq] at hylo_y1 hSylo_x0 ⊢
            rw [hM] at hge
            have := hf_x1 (S - x₁) hge.le hylo_y1 (by linarith) (by linarith); linarith
      have h_at_hi : 0 ≤ (A + B * S) + C * (y_hi * (S - y_hi)) := by
        have hlo_le_hi : y_lo ≤ y_hi := hy_ge_lo.trans hy_le_hi
        have hyhi_y0 : y₀ ≤ y_hi := (le_max_left _ _).trans hlo_le_hi
        have hSyhi_x1 : S - y_hi ≤ x₁ := by
          have := ((le_max_right _ _).trans (le_max_right y₀ _)).trans hlo_le_hi; linarith
        have hSyhi_yhi : S - y_hi ≤ y_hi := by linarith [hS2_lo.trans hlo_le_hi]
        rcases min_cases y₁ (S - x₀) with ⟨hR, hleR⟩ | ⟨hR, hleR⟩
        · have hy_eq : y_hi = y₁ := hR
          rw [hy_eq] at hyhi_y0 hSyhi_x1 hSyhi_yhi ⊢
          have := hf_y1 (S - y₁) (by linarith) hSyhi_x1 hSyhi_yhi (by linarith); linarith
        · have hy_eq : y_hi = S - x₀ := hR
          rw [hy_eq] at hyhi_y0 hSyhi_x1 hSyhi_yhi ⊢
          have := hf_x0 (S - x₀) hyhi_y0 hleR.le (by linarith) (by linarith); linarith
      have := affine_nonneg_of_endpoints hprod_hi hprod_lo h_at_hi h_at_lo
      linarith

end AlgebraicHelpers

/-! ### Explicit Subset Expansions on `Fin 3` and the `l = 3` Proof -/

section ThreeVariables

/-- Expansion of a sum over all 8 subsets of `Fin 3`. -/
theorem sum_finset_fin3 (F : Finset (Fin 3) → ℝ) :
    (∑ S : Finset (Fin 3), F S) =
      F ∅ + F {0} + F {1} + F {2} + F {0, 1} + F {0, 2} + F {1, 2} + F {0, 1, 2} := by
  rw [sum_finset_succAbove (0 : Fin 3), sum_finset_succAbove (0 : Fin 2),
    sum_finset_succAbove (0 : Fin 1)]
  have huniv0 : (univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp only [mem_univ, mem_singleton, true_iff]
    ext x; exact Fin.elim0 x
  change ∑ R ∈ (univ : Finset (Finset (Fin 0))), _ = _
  rw [huniv0, sum_singleton]
  have h10 : ({0} : Finset (Fin 1)).map (0 : Fin 2).succAboveEmb = {1} := by decide
  have h21 : ({1} : Finset (Fin 2)).map (0 : Fin 3).succAboveEmb = {2} := by decide
  have h20 : ({0} : Finset (Fin 2)).map (0 : Fin 3).succAboveEmb = {1} := by decide
  have h201 : ({0, 1} : Finset (Fin 2)).map (0 : Fin 3).succAboveEmb = {1, 2} := by decide
  simp only [map_empty, insert_empty_eq, h10, h21, h20, h201]
  ring

private lemma clutterProb_c31_eq (μ w : Fin 3 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) μ w =
      (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) +
        (μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) +
        (μ 1 / w 1) * (1 - μ 0 / w 0) * (1 - μ 2 / w 2) +
        (μ 2 / w 2) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) := by
  classical
  let C := univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1
  change clutterProb C μ w = _
  rw [clutterProb_eq_sum_univ_ite, sum_finset_fin3]
  have hmC : (∅ : Finset (Fin 3)) ∈ C ∧ ({0} : Finset (Fin 3)) ∈ C ∧
      ({1} : Finset (Fin 3)) ∈ C ∧ ({2} : Finset (Fin 3)) ∈ C ∧
      ({0, 1} : Finset (Fin 3)) ∉ C ∧ ({0, 2} : Finset (Fin 3)) ∉ C ∧
      ({1, 2} : Finset (Fin 3)) ∉ C ∧ ({0, 1, 2} : Finset (Fin 3)) ∉ C := by
    simp only [C, mem_filter, mem_univ, true_and]; decide
  have hc0 : univ \ (∅ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hc1 : univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
  have hc2 : univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
  have hc3 : univ \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
  simp only [hmC.1, hmC.2.1, hmC.2.2.1, hmC.2.2.2.1, hmC.2.2.2.2.1, hmC.2.2.2.2.2.1,
    hmC.2.2.2.2.2.2.1, hmC.2.2.2.2.2.2.2, ↓reduceIte, hc0, hc1, hc2, hc3]
  rw [prod_empty, prod_insert (by decide), prod_pair (by decide), prod_singleton,
    prod_singleton, prod_pair (by decide), prod_singleton, prod_pair (by decide)]
  ring

/-- **Star-2 Bound**: on `C = {S ⊆ Fin 3 : ¬ ({0, 2} ⊆ S ∨ {1, 2} ⊆ S)}` and
`w = ![1 - t, 1 - t, t]` (`t ∈ (0, 1)`), `clutterProb C μ w` is bounded below by either
`samuelsQSubset μ {2}` or `samuelsQSubset μ {0, 1}`. -/
theorem star2_clutter_bound {μ : Fin 3 → ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ 1 - t ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 3), #T < 3 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 3) ↦ ¬ ({0, 2} ⊆ S ∨ {1, 2} ⊆ S))
          μ ![1 - t, 1 - t, t] := by
  classical
  let C := univ.filter fun S : Finset (Fin 3) ↦ ¬ ({0, 2} ⊆ S ∨ {1, 2} ⊆ S)
  let a₀ := μ 0; let a₁ := μ 1; let a₂ := μ 2
  have ha₀_nn : 0 ≤ a₀ := hμ0 0
  have ha₁_nn : 0 ≤ a₁ := hμ0 1
  have ha₂_nn : 0 ≤ a₂ := hμ0 2
  have hsum3 : a₀ + a₁ + a₂ < 1 := by
    simpa [a₀, a₁, a₂, Fin.sum_univ_three, add_assoc] using hsum
  have hprob_eq : ∀ x : ℝ,
      clutterProb C μ ![1 - x, 1 - x, x] =
        1 - (a₂ / x) * (1 - (1 - a₀ / (1 - x)) * (1 - a₁ / (1 - x))) := by
    intro x
    rw [clutterProb_eq_sum_univ_ite, sum_finset_fin3]
    have hmem : (∅ : Finset (Fin 3)) ∈ C ∧ ({0} : Finset (Fin 3)) ∈ C ∧
        ({1} : Finset (Fin 3)) ∈ C ∧ ({2} : Finset (Fin 3)) ∈ C ∧
        ({0, 1} : Finset (Fin 3)) ∈ C ∧ ({0, 2} : Finset (Fin 3)) ∉ C ∧
        ({1, 2} : Finset (Fin 3)) ∉ C ∧ ({0, 1, 2} : Finset (Fin 3)) ∉ C := by
      simp only [C, mem_filter, mem_univ, true_and]; decide
    have hc0 : univ \ (∅ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hc1 : univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    have hc2 : univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
    have hc3 : univ \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
    have hc4 : univ \ ({0, 1} : Finset (Fin 3)) = {2} := by decide
    simp only [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1, hmem.2.2.2.2.2.1,
      hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2, ↓reduceIte, hc0, hc1, hc2, hc3, hc4]
    repeat rw [prod_insert (by decide)]
    simp only [prod_empty, prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, a₀, a₁, a₂]
    ring
  have hQ01 : samuelsQSubset μ {0, 1} = 1 - a₂ / (1 - a₀ - a₁) := by
    rw [samuelsQSubset_def]
    have hc : univ \ ({0, 1} : Finset (Fin 3)) = {2} := by decide
    rw [hc, prod_singleton, sum_pair (by decide)]; dsimp only [a₀, a₁, a₂]; ring
  have hQ2 : samuelsQSubset μ {2} = (1 - a₀ / (1 - a₂)) * (1 - a₁ / (1 - a₂)) := by
    rw [samuelsQSubset_def]
    have hc : univ \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
    rw [hc, prod_pair (by decide), sum_singleton]
  by_cases hhi : 1 - a₀ - a₁ ≤ t
  · refine ⟨{0, 1}, by decide, ?_⟩
    rw [hQ01, hprob_eq t]
    have hP_nn : 0 ≤ (1 - a₀ / (1 - t)) * (1 - a₁ / (1 - t)) :=
      mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hμ_le.1))
        (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hμ_le.2.1))
    have h1 : (a₂ / t) * (1 - (1 - a₀ / (1 - t)) * (1 - a₁ / (1 - t))) ≤ a₂ / t :=
      mul_le_of_le_one_right (div_nonneg ha₂_nn ht0.le) (by linarith)
    have h2 : a₂ / t ≤ a₂ / (1 - a₀ - a₁) :=
      div_le_div_of_nonneg_left ha₂_nn (by linarith) hhi
    linarith
  · push Not at hhi
    by_cases ha₂0 : a₂ = 0
    · refine ⟨{0, 1}, by decide, ?_⟩
      rw [hQ01, hprob_eq t, ha₂0]; simp
    · let s := a₀ + a₁; let p := a₀ * a₁
      by_cases hs0 : s = 0
      · refine ⟨{2}, by decide, ?_⟩
        have ha₀0 : a₀ = 0 := by dsimp only [s] at hs0; linarith
        have ha₁0 : a₁ = 0 := by dsimp only [s] at hs0; linarith
        rw [hQ2, hprob_eq t, ha₀0, ha₁0]; simp
      · have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂_nn (Ne.symm ha₂0)
        have hs_lt1 : s < 1 := by dsimp only [s]; linarith
        have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp only [s]; linarith) (Ne.symm hs0)
        have hs_sub_p : 0 ≤ s - p := by
          have h1 : a₁ ≤ 1 := by linarith [hμ0 0, hμ0 2]
          dsimp only [s, p]; nlinarith [hμ0 0, hμ0 1]
        let A₁ := a₂ * (s - p)
        let B₁ := a₂ * (s - p); let B₂ := -a₂ * p
        have hpf : ∀ x ∈ Set.Icc a₂ (1 - s),
            1 - (a₂ / x) * (1 - (1 - a₀ / (1 - x)) * (1 - a₁ / (1 - x))) =
              1 - invPowTerm A₁ 0 0 1 0 x - invPowTerm B₁ B₂ 0 (-1) 1 x := by
          intro x hx
          have hx0 : x ≠ 0 := (ha₂_pos.trans_le hx.1).ne'
          have hu0 : 1 - x ≠ 0 := (by linarith [hx.2] : 0 < 1 - x).ne'
          unfold invPowTerm; dsimp only [A₁, B₁, B₂, s, p]
          have hu_rw : -1 * x + 1 = 1 - x := by ring
          have hx_rw : 1 * x + 0 = x := by ring
          rw [hu_rw, hx_rw]; field_simp; ring
        have hmin := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := 0) (A₃ := 0)
          (α₁ := 1) (β₁ := 0) (B₁ := B₁) (B₂ := B₂) (B₃ := 0) (α₂ := -1) (β₂ := 1)
          (t₁ := a₂) (t := t) (t₂ := 1 - s) hμ_le.2.2 (by dsimp only [s]; linarith)
          (fun x hx ↦ by linarith [ha₂_pos, hx.1])
          (fun x hx ↦ by linarith [hx.2])
          (fun x hx ↦ ?_)
        · dsimp only at hmin
          rw [← hpf a₂ ⟨le_rfl, by dsimp only [s]; linarith⟩,
            ← hpf (1 - s) ⟨by dsimp only [s]; linarith, le_rfl⟩,
            ← hpf t ⟨hμ_le.2.2, by dsimp only [s]; linarith⟩] at hmin
          rw [hprob_eq t]
          rcases min_cases
            (1 - (a₂ / a₂) * (1 - (1 - a₀ / (1 - a₂)) * (1 - a₁ / (1 - a₂))))
            (1 - (a₂ / (1 - s)) * (1 - (1 - a₀ / (1 - (1 - s))) * (1 - a₁ / (1 - (1 - s))))) with
            ⟨hEq, _⟩ | ⟨hEq, _⟩
          · rw [hEq] at hmin
            refine ⟨{2}, by decide, ?_⟩
            rw [hQ2]
            have h1 : 1 - (a₂ / a₂) * (1 - (1 - a₀ / (1 - a₂)) * (1 - a₁ / (1 - a₂))) =
                (1 - a₀ / (1 - a₂)) * (1 - a₁ / (1 - a₂)) := by
              rw [div_self ha₂_pos.ne']; ring
            dsimp only [a₀, a₁, a₂] at h1 hmin; linarith
          · rw [hEq] at hmin
            refine ⟨{0, 1}, by decide, ?_⟩
            rw [hQ01]
            have hP_s : 0 ≤ (1 - a₀ / s) * (1 - a₁ / s) :=
              mul_nonneg
                (sub_nonneg.mpr ((div_le_one hs_pos).mpr (by dsimp only [s]; linarith [hμ0 1])))
                (sub_nonneg.mpr ((div_le_one hs_pos).mpr (by dsimp only [s]; linarith [hμ0 0])))
            have hs_sub : 1 - (1 - s) = s := by ring
            rw [hs_sub] at hmin
            have hle_1 : (a₂ / (1 - s)) * (1 - (1 - a₀ / s) * (1 - a₁ / s)) ≤ a₂ / (1 - s) :=
              mul_le_of_le_one_right (div_nonneg ha₂_pos.le (by linarith)) (by linarith)
            have hs_den : 1 - s = 1 - a₀ - a₁ := by dsimp only [s]; ring
            rw [← hs_den]; linarith
        · unfold invPowTerm''
          have hx_pos : 0 < 1 * x + 0 := by linarith [ha₂_pos, hx.1]
          have hu_pos : 0 < -1 * x + 1 := by linarith [hx.2]
          refine add_nonneg (div_nonneg (by dsimp only [A₁]; positivity) (pow_pos hx_pos 5).le)
            (div_nonneg ?_ (pow_pos hu_pos 5).le)
          let u := -1 * x + 1
          have hu_ge_s : s ≤ u := by dsimp only [u]; linarith [hx.2]
          have hcore : 0 ≤ (s - p) * s - 3 * p := by
            have hid : (s - p) * s - 3 * p =
                (a₀ - a₁) ^ 2 * (3 + s) / 4 + s ^ 2 * (1 - s) / 4 := by
              dsimp only [s, p]; ring
            have h1s : 0 ≤ 1 - s := by linarith
            have h3s : 0 ≤ 3 + s := by linarith
            rw [hid]; positivity
          have hquad : 0 ≤ 2 * B₁ * u ^ 2 + 6 * B₂ * u := by
            have hid : 2 * B₁ * u ^ 2 + 6 * B₂ * u =
                2 * a₂ * u * (((s - p) * s - 3 * p) + (s - p) * (u - s)) := by
              dsimp only [B₁, B₂]; ring
            have hus : 0 ≤ u - s := sub_nonneg.mpr hu_ge_s
            rw [hid]; positivity
          linarith

/-- Bilinear polynomial nonnegativity core of `vert3_clutter_bound` on sorted `m₀ ≤ t₁ ≤ m₂`. -/
theorem vert3_sorted_poly_nonneg {m₀ t₁ m₂ : ℝ} (hm0 : 0 ≤ m₀) (hm01 : m₀ ≤ t₁)
    (hm12 : t₁ ≤ m₂) (hm2_half : m₂ ≤ 1 / 2) (hmsum : m₀ + t₁ + m₂ ≤ 1) :
    let A_c : ℝ := 0
    let B_c := (-4 * t₁) * (1 - t₁) ^ 2 + (1 - t₁)
    let C_c := (16 * t₁ - 4) * (1 - t₁) ^ 2 - 1
    0 ≤ A_c + B_c * (m₀ + m₂) + C_c * (m₀ * m₂) := by
  intro A_c B_c C_c
  have ht₁0 : 0 ≤ t₁ := hm0.trans hm01
  have ht₁_half : t₁ ≤ 1 / 2 := hm12.trans hm2_half
  have hv_0_m : 0 ≤ A_c + B_c * (0 + t₁) + C_c * (0 * t₁) := by
    let u := 1 / 2 - t₁; have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * (0 + t₁) + C_c * (0 * t₁) =
        16 * t₁ * u ^ 4 + 24 * t₁ ^ 2 * u ^ 3 + 8 * t₁ ^ 3 * u ^ 2 := by
      dsimp only [A_c, B_c, C_c, u]; ring
    rw [hsimp]; positivity
  have hv_0_h : 0 ≤ A_c + B_c * (0 + 1 / 2) + C_c * (0 * (1 / 2)) := by
    let u := 1 / 2 - t₁; have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * (0 + 1 / 2) + C_c * (0 * (1 / 2)) =
        16 * u ^ 5 + 40 * t₁ * u ^ 4 + 32 * t₁ ^ 2 * u ^ 3 + 8 * t₁ ^ 3 * u ^ 2 := by
      dsimp only [A_c, B_c, C_c, u]; ring
    rw [hsimp]; positivity
  have hv_m_m : t₁ ≤ 1 / 3 → 0 ≤ A_c + B_c * (t₁ + t₁) + C_c * (t₁ * t₁) := fun h3 ↦ by
    let u := 1 / 3 - t₁; have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * (t₁ + t₁) + C_c * (t₁ * t₁) =
        162 * t₁ * u ^ 4 + 243 * t₁ ^ 2 * u ^ 3 + 117 * t₁ ^ 3 * u ^ 2 +
          21 * t₁ ^ 4 * u + t₁ ^ 5 := by
      dsimp only [A_c, B_c, C_c, u]; ring
    rw [hsimp]; positivity
  have hv_m_h : t₁ ≤ 1 / 4 → 0 ≤ A_c + B_c * (t₁ + 1 / 2) + C_c * (t₁ * (1 / 2)) := fun h4 ↦ by
    let u := 1 / 4 - t₁; have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * (t₁ + 1 / 2) + C_c * (t₁ * (1 / 2)) =
        512 * u ^ 5 + 1536 * t₁ * u ^ 4 + 1728 * t₁ ^ 2 * u ^ 3 + 896 * t₁ ^ 3 * u ^ 2 +
          208 * t₁ ^ 4 * u + 16 * t₁ ^ 5 := by
      dsimp only [A_c, B_c, C_c, u]; ring
    rw [hsimp]; positivity
  have hv_m_12m : 1 / 4 ≤ t₁ → t₁ ≤ 1 / 3 →
      0 ≤ A_c + B_c * (t₁ + (1 - 2 * t₁)) + C_c * (t₁ * (1 - 2 * t₁)) := fun h4 h3 ↦ by
    let a := t₁ - 1 / 4; let u := 1 / 3 - t₁
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * (t₁ + (1 - 2 * t₁)) + C_c * (t₁ * (1 - 2 * t₁)) =
        3888 * u ^ 5 + 11664 * a * u ^ 4 + 15552 * a ^ 2 * u ^ 3 + 12096 * a ^ 3 * u ^ 2 +
          5376 * a ^ 4 * u + 1024 * a ^ 5 := by
      dsimp only [A_c, B_c, C_c, a, u]; ring
    rw [hsimp]; positivity
  have hv_12m_m : 1 / 3 ≤ t₁ →
      0 ≤ A_c + B_c * ((1 - 2 * t₁) + t₁) + C_c * ((1 - 2 * t₁) * t₁) := fun h3 ↦ by
    let a := t₁ - 1 / 3; let u := 1 / 2 - t₁
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * ((1 - 2 * t₁) + t₁) + C_c * ((1 - 2 * t₁) * t₁) =
        32 * u ^ 5 + 144 * a * u ^ 4 + 360 * a ^ 2 * u ^ 3 + 216 * a ^ 3 * u ^ 2 := by
      dsimp only [A_c, B_c, C_c, a, u]; ring
    rw [hsimp]; positivity
  have hv_hm_h : 1 / 4 ≤ t₁ →
      0 ≤ A_c + B_c * ((1 / 2 - t₁) + 1 / 2) + C_c * ((1 / 2 - t₁) * (1 / 2)) := fun h4 ↦ by
    let a := t₁ - 1 / 4; let u := 1 / 2 - t₁
    have ha : 0 ≤ a := by dsimp only [a]; linarith
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hsimp : A_c + B_c * ((1 / 2 - t₁) + 1 / 2) + C_c * ((1 / 2 - t₁) * (1 / 2)) =
        16 * u ^ 5 + 112 * a * u ^ 4 + 160 * a ^ 2 * u ^ 3 + 64 * a ^ 3 * u ^ 2 := by
      dsimp only [A_c, B_c, C_c, a, u]; ring
    rw [hsimp]; positivity
  refine symm_bilinear_nonneg_of_box_faces (S := 1 - t₁) hm0 hm01 hm12 hm2_half
    (hm01.trans hm12) (by linarith) ?_ ?_ ?_ ?_ ?_
  · intro y' hy₀ hy₁ _ _
    have := affine_nonneg_of_endpoints (c₀ := A_c) (c₁ := B_c) hy₀ hy₁
      (by linarith [hv_0_m]) (by linarith [hv_0_h])
    linarith
  · intro y' hy₀ hy₁ _ hsum'
    have ht₁3 : t₁ ≤ 1 / 3 := by linarith
    rcases min_cases (1 / 2 : ℝ) (1 - 2 * t₁) with ⟨_, hle⟩ | ⟨_, hle⟩
    · have := affine_nonneg_of_endpoints (c₀ := A_c + B_c * t₁) (c₁ := B_c + C_c * t₁)
        hy₀ hy₁ (by linarith [hv_m_m ht₁3]) (by linarith [hv_m_h (by linarith)])
      linarith
    · have := affine_nonneg_of_endpoints (c₀ := A_c + B_c * t₁) (c₁ := B_c + C_c * t₁)
        hy₀ (by linarith : y' ≤ 1 - 2 * t₁) (by linarith [hv_m_m ht₁3])
        (by linarith [hv_m_12m (by linarith) ht₁3])
      linarith
  · intro t _ ht_le hy₀ _ h2t
    have ht_eq : t = t₁ := le_antisymm ht_le hy₀
    subst ht_eq; simpa [two_mul] using hv_m_m (by linarith)
  · intro x' hx₀ hx₁ _ hsum'
    rcases min_cases t₁ (1 - 2 * t₁) with ⟨_, hle⟩ | ⟨_, hle⟩
    · have := affine_nonneg_of_endpoints (c₀ := A_c + B_c * t₁) (c₁ := B_c + C_c * t₁)
        hx₀ hx₁ (by linarith [hv_0_m]) (by linarith [hv_m_m (by linarith)])
      linarith
    · have := affine_nonneg_of_endpoints (c₀ := A_c + B_c * t₁) (c₁ := B_c + C_c * t₁)
        hx₀ (by linarith : x' ≤ 1 - 2 * t₁) (by linarith [hv_0_m])
        (by linarith [hv_12m_m (by linarith)])
      linarith
  · intro x' hx₀ hx₁ _ hsum'
    rcases min_cases t₁ (1 / 2 - t₁) with ⟨_, hle⟩ | ⟨_, hle⟩
    · have := affine_nonneg_of_endpoints (c₀ := A_c + B_c * (1 / 2)) (c₁ := B_c + C_c * (1 / 2))
        hx₀ hx₁ (by linarith [hv_0_h]) (by linarith [hv_m_h (by linarith)])
      linarith
    · have := affine_nonneg_of_endpoints (c₀ := A_c + B_c * (1 / 2)) (c₁ := B_c + C_c * (1 / 2))
        hx₀ (by linarith : x' ≤ 1 / 2 - t₁) (by linarith [hv_0_h])
        (by linarith [hv_hm_h (by linarith)])
      linarith

/-- **Vertex-3 Bound**: at `w = ![1 / 2, 1 / 2, 1 / 2]` on `C_{3.1} = {S : #S ≤ 1}`, if
`0 ≤ μ i ≤ 1 / 2` and `∑ i, μ i < 1`, then `samuelsQSubset μ T ≤ clutterProb C_{3.1} μ w` for some
singleton `T`. -/
theorem vert3_clutter_bound {μ : Fin 3 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ_half : ∀ i, μ i ≤ 1 / 2)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 3), #T < 3 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) μ ![1 / 2, 1 / 2, 1 / 2] := by
  classical
  let σ : Equiv.Perm (Fin 3) := Tuple.sort μ
  let m : Fin 3 → ℝ := μ ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort μ
  have hm0 : 0 ≤ m 0 := hμ0 (σ 0)
  have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide)
  have hm2_half : m 2 ≤ 1 / 2 := hμ_half (σ 2)
  have hmsum : m 0 + m 1 + m 2 < 1 := by
    have hs : ∑ i, m i = ∑ i, μ i := Equiv.sum_comp σ μ
    rw [Fin.sum_univ_three] at hs; linarith
  let C := univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1
  have hC_perm : C.map (Equiv.finsetCongr σ.symm).toEmbedding = C := by
    ext S; simp only [C, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, by ext x; simp [Equiv.finsetCongr]⟩⟩
    · rintro ⟨R, hR, rfl⟩
      have hc : #(Equiv.finsetCongr σ.symm R) = #R := card_map _
      omega
    · have hc : #(Equiv.finsetCongr σ S) = #S := card_map _
      omega
  have hw_perm : (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = ![1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> rfl
  have hcl_eq : clutterProb C m ![1 / 2, 1 / 2, 1 / 2] =
      clutterProb C μ ![1 / 2, 1 / 2, 1 / 2] := by
    rw [← hw_perm]
    have hcomp : ((fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∘ σ) = fun _ : Fin 3 ↦ (1 / 2 : ℝ) := rfl
    conv_lhs => rw [← hC_perm, ← hcomp]
    exact clutterProb_comp_perm C μ (fun _ ↦ 1 / 2) σ
  refine ⟨({1} : Finset (Fin 3)).map σ.toEmbedding, by rw [card_map]; decide, ?_⟩
  rw [← samuelsQSubset_comp_perm μ σ {1}, ← hcl_eq, clutterProb_c31_eq]
  have hQ1 : samuelsQSubset m {1} =
      ((1 - m 1 - m 0) * (1 - m 1 - m 2)) / (1 - m 1) ^ 2 := by
    rw [samuelsQSubset_def]
    have hc : univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
    have hd : 1 - m 1 ≠ 0 := by linarith
    rw [hc, prod_pair (by decide), sum_singleton]; field_simp
  rw [hQ1, div_le_iff₀ (pow_pos (by linarith : 0 < 1 - m 1) 2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hnn := vert3_sorted_poly_nonneg hm0 hm01 hm12 hm2_half hmsum.le
  have hbil : ((1 - m 0 / (1 / 2)) * (1 - m 1 / (1 / 2)) * (1 - m 2 / (1 / 2)) +
      (m 0 / (1 / 2)) * (1 - m 1 / (1 / 2)) * (1 - m 2 / (1 / 2)) +
      (m 1 / (1 / 2)) * (1 - m 0 / (1 / 2)) * (1 - m 2 / (1 / 2)) +
      (m 2 / (1 / 2)) * (1 - m 0 / (1 / 2)) * (1 - m 1 / (1 / 2))) * (1 - m 1) ^ 2 -
      (1 - m 1 - m 0) * (1 - m 1 - m 2) =
      0 + ((-4 * m 1) * (1 - m 1) ^ 2 + (1 - m 1)) * (m 0 + m 2) +
        ((16 * m 1 - 4) * (1 - m 1) ^ 2 - 1) * (m 0 * m 2) := by ring
  dsimp only at hnn; linarith

/-- **Line-3.1 Bound**: along `w = ![s, 1 - s, 1 - s]` (`s ∈ (0, 1 / 2]`) on
`C_{3.1} = {S : #S ≤ 1}`, partial-fraction concavity in `s` reduces `clutterProb C_{3.1} μ w` to
`s = μ 0`,
`s = 1 - max (μ 1) (μ 2)`, or `s = 1 / 2` (`vert3_clutter_bound`). -/
theorem c31_line_bound {μ : Fin 3 → ℝ} {s : ℝ} (hs0 : 0 < s) (hs_half : s ≤ 1 / 2)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ s ∧ μ 1 ≤ 1 - s ∧ μ 2 ≤ 1 - s)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 3), #T < 3 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) μ ![s, 1 - s, 1 - s] := by
  let a := μ 0; let b := μ 1; let c := μ 2
  have ha_nn : 0 ≤ a := hμ0 0
  have hb_nn : 0 ≤ b := hμ0 1
  have hc_nn : 0 ≤ c := hμ0 2
  have hsum3 : a + b + c < 1 := by simpa [a, b, c, Fin.sum_univ_three, add_assoc] using hsum
  let C := univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1
  let s_hi := min (1 / 2 : ℝ) (1 - max b c)
  have hs_le_hi : s ≤ s_hi := le_min hs_half (by linarith [max_le hμ_le.2.1 hμ_le.2.2])
  -- Right-endpoint evaluation helper at `s = s_hi`:
  have h_right : ∃ T : Finset (Fin 3), #T < 3 ∧
      samuelsQSubset μ T ≤ clutterProb C μ ![s_hi, 1 - s_hi, 1 - s_hi] := by
    dsimp only [s_hi]
    rcases min_cases (1 / 2 : ℝ) (1 - max b c) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
    · rw [hEq]; norm_num
      have hmbc : max b c ≤ 1 / 2 := by linarith
      refine vert3_clutter_bound hμ0 (fun i ↦ ?_) hsum
      fin_cases i
      · exact hμ_le.1.trans hs_half
      · exact (le_max_left b c).trans hmbc
      · exact (le_max_right b c).trans hmbc
    · rw [hEq]
      have hmax_ge : 1 / 2 ≤ max b c := by linarith
      rcases max_cases b c with ⟨hM, hbc⟩ | ⟨hM, hcb⟩
      · rw [hM] at hmax_ge ⊢
        refine ⟨{1}, by decide, ?_⟩
        rw [clutterProb_c31_eq, samuelsQSubset_def]
        have hc : univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
        rw [hc, prod_pair (by decide), sum_singleton]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hb_pos : 0 < b := by linarith
        have h1b_pos : 0 < 1 - b := by linarith
        have hb0 : μ 1 ≠ 0 := hb_pos.ne'
        have hsub : 1 - (1 - b) = μ 1 := by dsimp only [b]; ring
        change (1 - a / (1 - b)) * (1 - c / (1 - b)) ≤ _
        simp only [hsub, div_self hb0, sub_self, mul_zero, zero_mul, add_zero, zero_add, one_mul]
        have h1 : c / b ≤ c / (1 - b) := div_le_div_of_nonneg_left hc_nn h1b_pos (by linarith)
        have h2 : 0 ≤ 1 - a / (1 - b) := sub_nonneg.mpr ((div_le_one h1b_pos).mpr (by linarith))
        dsimp only [a, b, c] at h1 h2 ⊢
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - μ 2 / (1 - μ 1) ≤ 1 - μ 2 / μ 1) h2]
      · rw [hM] at hmax_ge ⊢
        refine ⟨{2}, by decide, ?_⟩
        rw [clutterProb_c31_eq, samuelsQSubset_def]
        have hc : univ \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
        rw [hc, prod_pair (by decide), sum_singleton]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hc_pos : 0 < c := by linarith
        have h1c_pos : 0 < 1 - c := by linarith
        have hc0 : μ 2 ≠ 0 := hc_pos.ne'
        have hsub : 1 - (1 - c) = μ 2 := by dsimp only [c]; ring
        change (1 - a / (1 - c)) * (1 - b / (1 - c)) ≤ _
        simp only [hsub, div_self hc0, sub_self, mul_zero, add_zero, zero_add, one_mul]
        have h1 : b / c ≤ b / (1 - c) := div_le_div_of_nonneg_left hb_nn h1c_pos (by linarith)
        have h2 : 0 ≤ 1 - a / (1 - c) := sub_nonneg.mpr ((div_le_one h1c_pos).mpr (by linarith))
        dsimp only [a, b, c] at h1 h2 ⊢
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - μ 1 / (1 - μ 2) ≤ 1 - μ 1 / μ 2) h2]
  by_cases ha0 : a = 0
  · rcases h_right with ⟨T, hT, hle_r⟩
    refine ⟨T, hT, hle_r.trans ?_⟩
    rw [clutterProb_c31_eq, clutterProb_c31_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have ha' : μ 0 = 0 := ha0
    simp only [ha', zero_div, sub_zero, one_mul, zero_mul, add_zero]
    have h1 : 1 - s_hi ≤ 1 - s := by linarith
    have h1shi_pos : 0 < 1 - s_hi := by
      have : s_hi ≤ 1 / 2 := min_le_left _ _; linarith
    have h1s_pos : 0 < 1 - s := by linarith
    have hsq : (1 - s_hi) ^ 2 ≤ (1 - s) ^ 2 := by nlinarith
    have hbc_le : b * c / (1 - s) ^ 2 ≤ b * c / (1 - s_hi) ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hb_nn hc_nn) (pow_pos h1shi_pos 2) hsq
    have h1shi_ne : 1 - s_hi ≠ 0 := h1shi_pos.ne'
    have h1s_ne : 1 - s ≠ 0 := h1s_pos.ne'
    have hid1 : (1 - μ 1 / (1 - s_hi)) * (1 - μ 2 / (1 - s_hi)) +
        (μ 1 / (1 - s_hi)) * (1 - μ 2 / (1 - s_hi)) +
        (μ 2 / (1 - s_hi)) * (1 - μ 1 / (1 - s_hi)) = 1 - b * c / (1 - s_hi) ^ 2 := by
      dsimp only [b, c]; field_simp; ring
    have hid2 : (1 - μ 1 / (1 - s)) * (1 - μ 2 / (1 - s)) +
        (μ 1 / (1 - s)) * (1 - μ 2 / (1 - s)) +
        (μ 2 / (1 - s)) * (1 - μ 1 / (1 - s)) = 1 - b * c / (1 - s) ^ 2 := by
      dsimp only [b, c]; field_simp; ring
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne (hμ0 0) (Ne.symm ha0)
    let A₁ := a * (b + c - 2 * b * c)
    let B₁ := A₁; let B₂ := b * c * (1 - 2 * a)
    have hA₁_nn : 0 ≤ A₁ := by
      have hb1 : b ≤ 1 := by linarith [hμ0 0, hμ0 2]
      have hc1 : c ≤ 1 := by linarith [hμ0 0, hμ0 1]
      have h1b : 0 ≤ 1 - b := by linarith
      have h1c : 0 ≤ 1 - c := by linarith
      have : b + c - 2 * b * c = b * (1 - c) + c * (1 - b) := by ring
      dsimp only [A₁]; rw [this]; positivity
    have hB₂_nn : 0 ≤ B₂ := by
      have ha_half : 0 ≤ 1 - 2 * a := by linarith [hμ_le.1, hs_half]
      dsimp only [B₂]; positivity
    have hpf : ∀ x ∈ Set.Icc a s_hi,
        clutterProb C μ ![x, 1 - x, 1 - x] =
          1 - invPowTerm A₁ 0 0 1 0 x - invPowTerm B₁ B₂ 0 (-1) 1 x := by
      intro x hx
      have hx0 : x ≠ 0 := (ha_pos.trans_le hx.1).ne'
      have hu0 : 1 - x ≠ 0 := (by have := hx.2.trans (min_le_left _ _); linarith : 0 < 1 - x).ne'
      rw [clutterProb_c31_eq]; unfold invPowTerm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hu_rw : -1 * x + 1 = 1 - x := by ring
      have hx_rw : 1 * x + 0 = x := by ring
      rw [hu_rw, hx_rw]; dsimp only [A₁, B₁, B₂, a, b, c]; field_simp; ring
    have hmin := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := 0) (A₃ := 0)
      (α₁ := 1) (β₁ := 0) (B₁ := B₁) (B₂ := B₂) (B₃ := 0) (α₂ := -1) (β₂ := 1)
      (t₁ := a) (t := s) (t₂ := s_hi) hμ_le.1 hs_le_hi
      (fun x hx ↦ by linarith [ha_pos, hx.1])
      (fun x hx ↦ by have := hx.2.trans (min_le_left _ _); linarith)
      (fun x hx ↦ by
        unfold invPowTerm''
        have hx_pos : 0 < 1 * x + 0 := by linarith [ha_pos, hx.1]
        have hu_pos : 0 < -1 * x + 1 := by have := hx.2.trans (min_le_left _ _); linarith
        exact add_nonneg (div_nonneg (by positivity) (pow_pos hx_pos 5).le)
          (div_nonneg (by positivity) (pow_pos hu_pos 5).le))
    dsimp only at hmin
    rw [← hpf a ⟨le_rfl, hμ_le.1.trans hs_le_hi⟩,
      ← hpf s_hi ⟨hμ_le.1.trans hs_le_hi, le_rfl⟩,
      ← hpf s ⟨hμ_le.1, hs_le_hi⟩] at hmin
    rcases min_cases (clutterProb C μ ![a, 1 - a, 1 - a])
      (clutterProb C μ ![s_hi, 1 - s_hi, 1 - s_hi]) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hEq] at hmin
      refine ⟨{0}, by decide, ?_⟩
      have hQa : samuelsQSubset μ {0} = clutterProb C μ ![a, 1 - a, 1 - a] := by
        rw [samuelsQSubset_def, clutterProb_c31_eq]
        have hc : univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
        rw [hc, prod_pair (by decide), sum_singleton]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        change (1 - b / (1 - a)) * (1 - c / (1 - a)) = _
        dsimp only [a, b, c] at ha_pos ⊢
        rw [div_self ha_pos.ne']; ring
      rw [hQa]; exact hmin
    · rw [hEq] at hmin
      rcases h_right with ⟨T, hT, hle_r⟩
      exact ⟨T, hT, hle_r.trans hmin⟩

private lemma fin3_card2_mem0 {B : Finset (Fin 3)} (hc : #B = 2) (h0 : 0 ∈ B) :
    B = {0, 1} ∨ B = {0, 2} := by revert B; decide

private lemma fin3_card2_mem1 {B : Finset (Fin 3)} (hc : #B = 2) (h1 : 1 ∈ B) :
    B = {0, 1} ∨ B = {1, 2} := by revert B; decide

private lemma fin3_card2_mem2 {B : Finset (Fin 3)} (hc : #B = 2) (h2 : 2 ∈ B) :
    B = {0, 2} ∨ B = {1, 2} := by revert B; decide

private lemma fin3_star2_cases {S : Finset (Fin 3)} (h : ¬ ({0, 2} ⊆ S ∨ {1, 2} ⊆ S)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} := by revert S; decide

/-- Interior sorted chamber dispatch for `l = 3`. -/
private lemma interior_three_clutter_bound {μ v w : Fin 3 → ℝ}
    (hv_mono : Monotone v) (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1)
    (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 3),
      B ∉ univ.filter (fun S : Finset (Fin 3) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP1 : ∀ r : Fin 3, ∃ B : Finset (Fin 3),
      B ∉ univ.filter (fun S : Finset (Fin 3) ↦ ∑ k ∈ S, v k < 1) ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1)
    (hP2 : ∀ i j : Fin 3, i ≠ j → ∃ B : Finset (Fin 3),
      B ∉ univ.filter (fun S : Finset (Fin 3) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 3), #T < 3 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 3) ↦ ∑ k ∈ S, v k < 1) μ w := by
  classical
  let C := univ.filter fun S : Finset (Fin 3) ↦ ∑ k ∈ S, v k < 1
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hw_bnd k).1
  have hμw : ∀ k, μ k ≤ w k := fun k ↦ (hw_bnd k).1.le
  -- Every tight `B ∉ C` has `#B = 2`!
  have htight_card2 : ∀ B : Finset (Fin 3), B ∉ C → ∑ k ∈ B, w k = 1 → #B = 2 := by
    intro B hnotC hB1
    have hle3 : #B ≤ 3 := (card_le_univ B).trans_eq (Fintype.card_fin 3)
    have hne0 : #B ≠ 0 := fun h0 ↦ hnotC (mem_filter.mpr ⟨mem_univ _,
      by rw [card_eq_zero.mp h0, sum_empty]; exact zero_lt_one⟩)
    have hne1 : #B ≠ 1 := fun h1 ↦ by
      rcases card_eq_one.mp h1 with ⟨r, rfl⟩
      exact hnotC (mem_filter.mpr ⟨mem_univ _, by rw [sum_singleton]; exact hv1 r⟩)
    have hne3 : #B ≠ 3 := fun h3 ↦ by
      have hBu : B = univ := eq_of_subset_of_card_le (subset_univ B) (by simp [h3])
      rcases hP2 0 1 (by decide) with ⟨B', hnotC', hB'1, hsep⟩
      have hB'u : B' = univ := by
        by_contra hne_u
        have hsub_u : B' ⊂ univ := (subset_univ B').ssubset_of_ne hne_u
        rcases exists_of_ssubset hsub_u with ⟨x, _, hxB'⟩
        have hlt1 : ∑ k ∈ B', w k < ∑ k ∈ univ, w k := by
          have : ∑ k ∈ univ, w k = w x + ∑ k ∈ univ.erase x, w k :=
            (add_sum_erase univ w (mem_univ x)).symm
          have hle_er : ∑ k ∈ B', w k ≤ ∑ k ∈ univ.erase x, w k :=
            sum_le_sum_of_subset_of_nonneg
              (fun y hy ↦ mem_erase.mpr ⟨fun h ↦ hxB' (h ▸ hy), mem_univ y⟩)
              fun k _ _ ↦ (hw_pos k).le
          linarith [hw_pos x]
        rw [← hBu, hB1] at hlt1; linarith
      exact hsep (by rw [hB'u]; simp)
    omega
  -- From `(P1) 0`, either `{0, 1}` or `{0, 2}` is `∉ C`, so `1 ≤ v 0 + v 2 ≤ v 1 + v 2`:
  rcases hP1 0 with ⟨B₀, hB₀_notC, h0B₀, hB₀1⟩
  have hv02_ge1 : 1 ≤ v 0 + v 2 := by
    have hc2 := htight_card2 B₀ hB₀_notC hB₀1
    have hB₀_cases : B₀ = {0, 1} ∨ B₀ = {0, 2} := fin3_card2_mem0 hc2 h0B₀
    have hnot_lt : ¬ (∑ k ∈ B₀, v k < 1) := fun h ↦ hB₀_notC (mem_filter.mpr ⟨mem_univ _, h⟩)
    rcases hB₀_cases with rfl | rfl
    · rw [sum_pair (by decide)] at hnot_lt
      have : v 1 ≤ v 2 := hv_mono (by decide); linarith
    · rw [sum_pair (by decide)] at hnot_lt; linarith
  have h02_notC : ({0, 2} : Finset (Fin 3)) ∉ C := fun h ↦ by
    have := (mem_filter.mp h).2; rw [sum_pair (by decide)] at this; linarith
  have h12_notC : ({1, 2} : Finset (Fin 3)) ∉ C := fun h ↦ by
    have := (mem_filter.mp h).2; rw [sum_pair (by decide)] at this
    have : v 0 ≤ v 1 := hv_mono (by decide); linarith
  by_cases h01_in : ({0, 1} : Finset (Fin 3)) ∈ C
  · -- Chamber 3.2 (`Star2`): `{0, 2}` and `{1, 2}` are the ONLY size-2 sets `∉ C`, so both tight!
    rcases hP1 1 with ⟨B₁, hB₁_notC, h1B₁, hB₁1⟩
    have hcB₀ := htight_card2 B₀ hB₀_notC hB₀1
    have hcB₁ := htight_card2 B₁ hB₁_notC hB₁1
    have hB₀_eq : B₀ = {0, 2} := by
      have : B₀ = {0, 1} ∨ B₀ = {0, 2} := fin3_card2_mem0 hcB₀ h0B₀
      exact this.resolve_left fun h ↦ hB₀_notC (h ▸ h01_in)
    have hB₁_eq : B₁ = {1, 2} := by
      have : B₁ = {0, 1} ∨ B₁ = {1, 2} := fin3_card2_mem1 hcB₁ h1B₁
      exact this.resolve_left fun h ↦ hB₁_notC (h ▸ h01_in)
    rw [hB₀_eq, sum_pair (by decide)] at hB₀1
    rw [hB₁_eq, sum_pair (by decide)] at hB₁1
    have hw_eq : w = ![1 - w 2, 1 - w 2, w 2] := by
      ext i; fin_cases i <;> simp <;> linarith
    have hC_sub : (univ.filter fun S : Finset (Fin 3) ↦ ¬ ({0, 2} ⊆ S ∨ {1, 2} ⊆ S)) ⊆ C := by
      intro S hS
      have hnot : ¬ ({0, 2} ⊆ S ∨ {1, 2} ⊆ S) := (mem_filter.mp hS).2
      have hcases := fin3_star2_cases hnot
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, by simp⟩
      · exact mem_filter.mpr ⟨mem_univ _, by simpa using hv1 0⟩
      · exact mem_filter.mpr ⟨mem_univ _, by simpa using hv1 1⟩
      · exact mem_filter.mpr ⟨mem_univ _, by simpa using hv1 2⟩
      · exact h01_in
    rcases star2_clutter_bound (μ := μ) (t := w 2) (hw_pos 2) (hw_bnd 2).2 hμ0
      ⟨by linarith [hμw 0], by linarith [hμw 1], hμw 2⟩ hsum with ⟨T, hT, hle⟩
    refine ⟨T, hT, hle.trans ?_⟩
    rw [← hw_eq]
    exact clutterProb_mono_subset hC_sub hw_pos hμ0 hμw
  · -- Chamber 3.1 (`{|S| ≤ 1}`): at least two of `{0, 1}, {0, 2}, {1, 2}` are tight!
    have hC31_sub : (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ⊆ C := by
      intro S hS
      have hle1 : #S ≤ 1 := (mem_filter.mp hS).2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [card_eq_zero.mp h0]; exact mem_filter.mpr ⟨mem_univ _, by simp⟩
      · rcases card_eq_one.mp h1 with ⟨r, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, by simpa using hv1 r⟩
    rcases hP1 1 with ⟨B₁, hB₁_notC, h1B₁, hB₁1⟩
    rcases hP1 2 with ⟨B₂, hB₂_notC, h2B₂, hB₂1⟩
    have hcB₀ := htight_card2 B₀ hB₀_notC hB₀1
    have hcB₁ := htight_card2 B₁ hB₁_notC hB₁1
    have hcB₂ := htight_card2 B₂ hB₂_notC hB₂1
    have h0_or : B₀ = {0, 1} ∨ B₀ = {0, 2} := fin3_card2_mem0 hcB₀ h0B₀
    have h1_or : B₁ = {0, 1} ∨ B₁ = {1, 2} := fin3_card2_mem1 hcB₁ h1B₁
    have h2_or : B₂ = {0, 2} ∨ B₂ = {1, 2} := fin3_card2_mem2 hcB₂ h2B₂
    -- Helper applying `c31_line_bound` under a permutation `σ : Equiv.Perm (Fin 3)`:
    have apply_c31 : ∀ (σ : Equiv.Perm (Fin 3)),
        w (σ 0) ≤ 1 / 2 → w (σ 1) = 1 - w (σ 0) → w (σ 2) = 1 - w (σ 0) →
        ∃ T : Finset (Fin 3), #T < 3 ∧ samuelsQSubset μ T ≤ clutterProb C μ w := by
      intro σ hs_half hw1 hw2
      let C31 := univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1
      have hw_vec : (w ∘ σ) = ![w (σ 0), 1 - w (σ 0), 1 - w (σ 0)] := by
        ext i; fin_cases i <;> simp [hw1, hw2]
      have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
        change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
      rcases c31_line_bound (μ := μ ∘ σ) (s := w (σ 0)) (hw_pos (σ 0)) hs_half
        (fun i ↦ hμ0 (σ i)) ⟨hμw (σ 0), hw1 ▸ hμw (σ 1), hw2 ▸ hμw (σ 2)⟩ hsum_σ with
        ⟨T', hT', hle'⟩
      have hC31_perm : C31.map (Equiv.finsetCongr σ.symm).toEmbedding = C31 := by
        ext S; simp only [C31, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, by ext x; simp [Equiv.finsetCongr]⟩⟩
        · rintro ⟨R, hR, rfl⟩; have hc : #(Equiv.finsetCongr σ.symm R) = #R := card_map _; omega
        · have hc : #(Equiv.finsetCongr σ S) = #S := card_map _; omega
      change samuelsQSubset (μ ∘ σ) T' ≤
        clutterProb C31 (μ ∘ σ) ![w (σ 0), 1 - w (σ 0), 1 - w (σ 0)] at hle'
      rw [← hw_vec, ← hC31_perm, clutterProb_comp_perm C31 μ w σ,
        samuelsQSubset_comp_perm μ σ T'] at hle'
      exact ⟨T'.map σ.toEmbedding, by rwa [card_map],
        hle'.trans (clutterProb_mono_subset hC31_sub hw_pos hμ0 hμw)⟩
    have hw01_ge := hw_forb {0, 1} h01_in; rw [sum_pair (by decide)] at hw01_ge
    have hw02_ge := hw_forb {0, 2} h02_notC; rw [sum_pair (by decide)] at hw02_ge
    have hw12_ge := hw_forb {1, 2} h12_notC; rw [sum_pair (by decide)] at hw12_ge
    rcases h0_or with rfl | rfl
    · rw [sum_pair (by decide)] at hB₀1
      rcases h2_or with rfl | rfl
      · rw [sum_pair (by decide)] at hB₂1
        exact apply_c31 1 (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rw [sum_pair (by decide)] at hB₂1
        exact apply_c31 (Equiv.swap 0 1) (by simp; linarith)
          (by simp; linarith) (by simp [Equiv.swap_apply_of_ne_of_ne]; linarith)
    · rw [sum_pair (by decide)] at hB₀1
      rcases h1_or with rfl | rfl
      · rw [sum_pair (by decide)] at hB₁1
        exact apply_c31 1 (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · rw [sum_pair (by decide)] at hB₁1
        exact apply_c31 (Equiv.swap 0 2) (by simp; linarith)
          (by simp [Equiv.swap_apply_of_ne_of_ne]; linarith) (by simp; linarith)

/-- Zero-atom survival bound for `l = 3`. -/
theorem exists_samuelsQSubset_le_zeroAtomSurvival_three (q v : Fin 3 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, q i * v i < 1) :
    ∃ T : Finset (Fin 3), #T < 3 ∧
      samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v := by
  by_cases hbd : ∃ r : Fin 3, q r = 0 ∨ v r = 0 ∨ 1 ≤ v r ∨ q r = 1
  · rcases hbd with ⟨r, hr⟩
    exact exists_samuelsQSubset_le_of_boundary exists_samuelsQSubset_le_zeroAtomSurvival_two
      q v hq hv hsum r hr
  · push Not at hbd
    let σ : Equiv.Perm (Fin 3) := Tuple.sort v
    let qs := q ∘ σ; let vs := v ∘ σ
    let μs : Fin 3 → ℝ := fun i ↦ qs i * vs i
    have hqs_pos : ∀ i, 0 < qs i := fun i ↦ lt_of_le_of_ne (hq (σ i)).1 (hbd (σ i)).1.symm
    have hvs_pos : ∀ i, 0 < vs i := fun i ↦ lt_of_le_of_ne (hv (σ i)) (hbd (σ i)).2.1.symm
    have hvs_lt1 : ∀ i, vs i < 1 := fun i ↦ (hbd (σ i)).2.2.1
    have hqs_lt1 : ∀ i, qs i < 1 := fun i ↦ lt_of_le_of_ne (hq (σ i)).2 (hbd (σ i)).2.2.2
    have hμs_pos : ∀ i, 0 < μs i := fun i ↦ mul_pos (hqs_pos i) (hvs_pos i)
    have hμsv : ∀ i, μs i < vs i := fun i ↦ mul_lt_of_lt_one_left (hvs_pos i) (hqs_lt1 i)
    have hsum_s : ∑ i, μs i < 1 := by
      have : ∑ i, μs i = ∑ i, q i * v i := Equiv.sum_comp σ (fun i ↦ q i * v i)
      linarith
    suffices hs : ∃ T' : Finset (Fin 3), #T' < 3 ∧ samuelsQSubset μs T' ≤ zeroAtomSurvival qs vs by
      rcases hs with ⟨T', hT', hle'⟩
      have hμs_eq : μs = (fun i ↦ q i * v i) ∘ σ := rfl
      rw [hμs_eq, samuelsQSubset_comp_perm, zeroAtomSurvival_comp_perm] at hle'
      exact ⟨T'.map σ.toEmbedding, by rwa [card_map], hle'⟩
    rcases exists_reduced_clutter_minimizer hμs_pos hμsv hvs_lt1 with
      ⟨w, hw_box, hw_forb, hw_prob, ⟨r, hwr⟩ | ⟨hbnd, hP1, hP2⟩⟩
    · have hw_pos : ∀ i, 0 < w i := fun i ↦ (hμs_pos i).trans_le (hw_box i).1
      let q_w : Fin 3 → ℝ := fun i ↦ μs i / w i
      have hqw_mem : ∀ i, q_w i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        ⟨div_nonneg (hμs_pos i).le (hw_pos i).le, (div_le_one (hw_pos i)).mpr (hw_box i).1⟩
      have hqw_v : (fun i ↦ q_w i * w i) = μs := by
        ext i; exact div_mul_cancel₀ (μs i) (hw_pos i).ne'
      have hqr1 : q_w r = 1 := by dsimp only [q_w]; rw [hwr, div_self (hμs_pos r).ne']
      rcases exists_samuelsQSubset_le_of_boundary exists_samuelsQSubset_le_zeroAtomSurvival_two
        q_w w hqw_mem (fun i ↦ (hw_pos i).le) (by rw [hqw_v]; exact hsum_s) r
        (Or.inr (Or.inr (Or.inr hqr1))) with ⟨T', hT', hle'⟩
      rw [hqw_v] at hle'
      refine ⟨T', hT', hle'.trans ((zeroAtomSurvival_le_clutterProb _ hw_pos
        (fun i ↦ (hμs_pos i).le) (fun i ↦ (hw_box i).1) hw_forb).trans ?_)⟩
      rwa [← zeroAtomSurvival_eq_clutterProb qs vs hvs_pos] at hw_prob
    · rcases interior_three_clutter_bound (Tuple.monotone_sort v) hμs_pos hvs_lt1 hbnd hw_forb
        hP1 hP2 hsum_s with ⟨T', hT', hle'⟩
      refine ⟨T', hT', hle'.trans ?_⟩
      rwa [← zeroAtomSurvival_eq_clutterProb qs vs hvs_pos] at hw_prob

/-- Samuels' Conjecture holds unconditionally for `1 ≤ l ≤ 3`. -/
theorem samuelsConjectureFor_of_le_three {l : ℕ} (hl1 : 1 ≤ l) (hl3 : l ≤ 3) {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hmono : Monotone μ) (hsum : ∑ i, μ i < 1) :
    SamuelsConjectureFor μ := by
  by_cases hl2 : l ≤ 2
  · exact samuelsConjectureFor_of_le_two hl1 hl2 hnn hmono hsum
  · have hl_eq : l = 3 := by omega
    subst hl_eq
    rw [samuelsConjectureFor_def]
    exact le_antisymm (samuelsInf_le_samuelsMinQ hl1 hnn hsum)
      (samuelsMinQ_le_samuelsInf_of_zeroAtom hnn hmono hsum
        exists_samuelsQSubset_le_zeroAtomSurvival_three)

end ThreeVariables

/-! ### Extended Equal-Mean Thresholds for `l = 3` and `l = 4` -/

section EqualMeanThreeFour

/-- Extended equal-mean threshold for $l = 3$: $\min_{0 \le t < 3} Q_t(x, x, x) = (1 - x)^3$
holds for all $0 \le x \le 277 / 1000$. -/
theorem samuelsMinQ_const_three_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 277 / 1000) :
    samuelsMinQ (fun _ : Fin 3 ↦ x) = (1 - x) ^ 3 := by
  have hQ0 : samuelsQ (fun _ : Fin 3 ↦ x) 0 = (1 - x) ^ 3 := by
    simp [samuelsQ_def, card_univ, Fintype.card_fin]
  let u : ℝ := 277 / 1000 - x
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  apply le_antisymm
  · rw [← hQ0]; exact samuelsMinQ_le_samuelsQ _ (by omega)
  · rw [le_samuelsMinQ_iff (by omega)]
    intro t ht
    interval_cases t
    · rw [hQ0]
    · have hden : 0 < 1 - (1 : ℝ) * x := by linarith
      rw [samuelsQ_const_eq (by omega) x (by push_cast; exact hden.ne')]
      push_cast
      rw [div_pow, le_div_iff₀ (pow_pos hden 2)]
      have hid : (1 - ((1 : ℝ) + 1) * x) ^ 2 - (1 - x) ^ 3 * (1 - (1 : ℝ) * x) ^ 2 =
          x * ((4907674441 / 1000000000000 : ℝ) + (381479817 / 250000000 : ℝ) * u +
            (3152687 / 500000 : ℝ) * u ^ 2 + (973 / 250 : ℝ) * u ^ 3 + u ^ 4) := by
        dsimp only [u]; ring
      have hpos : 0 ≤ x * ((4907674441 / 1000000000000 : ℝ) + (381479817 / 250000000 : ℝ) * u +
          (3152687 / 500000 : ℝ) * u ^ 2 + (973 / 250 : ℝ) * u ^ 3 + u ^ 4) := by positivity
      linarith
    · have hden : 0 < 1 - (2 : ℝ) * x := by linarith
      rw [samuelsQ_const_eq (by omega) x (by push_cast; exact hden.ne')]
      push_cast
      rw [pow_one, le_div_iff₀ hden]
      have hid : (1 - ((2 : ℝ) + 1) * x) - (1 - x) ^ 3 * (1 - (2 : ℝ) * x) =
          x * ((797567 / 500000000 : ℝ) + (2791187 / 500000 : ℝ) * u +
            (2669 / 500 : ℝ) * u ^ 2 + 2 * u ^ 3) := by
        dsimp only [u]; ring
      have hpos : 0 ≤ x * ((797567 / 500000000 : ℝ) + (2791187 / 500000 : ℝ) * u +
          (2669 / 500 : ℝ) * u ^ 2 + 2 * u ^ 3) := by positivity
      linarith

/-- At $l = 3$ and $x = 3 / 10$, $\min_{0 \le t < 3} Q_t(x, x, x) < (1 - x)^3$ ($Q_1 < Q_0$). -/
theorem samuelsMinQ_const_three_lt_at_three_tenths :
    samuelsMinQ (fun _ : Fin 3 ↦ (3 / 10 : ℝ)) < (1 - (3 / 10 : ℝ)) ^ 3 := by
  have hle := samuelsMinQ_le_samuelsQ (fun _ : Fin 3 ↦ (3 / 10 : ℝ)) (t := 1) (by omega)
  have hQ1 := samuelsQ_const_eq (l := 3) (t := 1) (by omega) (3 / 10 : ℝ) (by norm_num)
  rw [hQ1] at hle
  linarith [hle, (by norm_num : (((1 : ℝ) - (1 + 1) * (3 / 10)) /
    (1 - 1 * (3 / 10))) ^ (3 - 1) < (1 - (3 / 10 : ℝ)) ^ 3)]

/-- Extended equal-mean threshold for $l = 4$: $\min_{0 \le t < 4} Q_t(x, x, x, x) = (1 - x)^4$
holds for all $0 \le x \le 217 / 1000$. -/
theorem samuelsMinQ_const_four_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 217 / 1000) :
    samuelsMinQ (fun _ : Fin 4 ↦ x) = (1 - x) ^ 4 := by
  have hQ0 : samuelsQ (fun _ : Fin 4 ↦ x) 0 = (1 - x) ^ 4 := by
    simp [samuelsQ_def, card_univ, Fintype.card_fin]
  let u : ℝ := 217 / 1000 - x
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  apply le_antisymm
  · rw [← hQ0]; exact samuelsMinQ_le_samuelsQ _ (by omega)
  · rw [le_samuelsMinQ_iff (by omega)]
    intro t ht
    interval_cases t
    · rw [hQ0]
    · have hden : 0 < 1 - (1 : ℝ) * x := by linarith
      rw [samuelsQ_const_eq (by omega) x (by push_cast; exact hden.ne')]
      push_cast
      rw [div_pow, le_div_iff₀ (pow_pos hden 3)]
      have hid : (1 - ((1 : ℝ) + 1) * x) ^ 3 - (1 - x) ^ 4 * (1 - (1 : ℝ) * x) ^ 3 =
          x * ((4063120275566969 / 1000000000000000000 : ℝ) +
            (721363887194929 / 500000000000000 : ℝ) * u +
            (1893238539763 / 200000000000 : ℝ) * u ^ 2 +
            (993193187 / 50000000 : ℝ) * u ^ 3 +
            (2822267 / 200000 : ℝ) * u ^ 4 +
            (2849 / 500 : ℝ) * u ^ 5 + u ^ 6) := by
        dsimp only [u]; ring
      have hpos : 0 ≤ x * ((4063120275566969 / 1000000000000000000 : ℝ) +
          (721363887194929 / 500000000000000 : ℝ) * u +
          (1893238539763 / 200000000000 : ℝ) * u ^ 2 +
          (993193187 / 50000000 : ℝ) * u ^ 3 +
          (2822267 / 200000 : ℝ) * u ^ 4 +
          (2849 / 500 : ℝ) * u ^ 5 + u ^ 6) := by positivity
      linarith
    · have hden : 0 < 1 - (2 : ℝ) * x := by linarith
      rw [samuelsQ_const_eq (by omega) x (by push_cast; exact hden.ne')]
      push_cast
      rw [div_pow, le_div_iff₀ (pow_pos hden 2)]
      have hid : (1 - ((2 : ℝ) + 1) * x) ^ 2 - (1 - x) ^ 4 * (1 - (2 : ℝ) * x) ^ 2 =
          x * ((1596991214143 / 250000000000000 : ℝ) +
            (146141471921 / 50000000000 : ℝ) * u +
            (563773687 / 25000000 : ℝ) * u ^ 2 +
            (638089 / 25000 : ℝ) * u ^ 3 +
            (783 / 50 : ℝ) * u ^ 4 + 4 * u ^ 5) := by
        dsimp only [u]; ring
      have hpos : 0 ≤ x * ((1596991214143 / 250000000000000 : ℝ) +
          (146141471921 / 50000000000 : ℝ) * u +
          (563773687 / 25000000 : ℝ) * u ^ 2 +
          (638089 / 25000 : ℝ) * u ^ 3 +
          (783 / 50 : ℝ) * u ^ 4 + 4 * u ^ 5) := by positivity
      linarith
    · have hden : 0 < 1 - (3 : ℝ) * x := by linarith
      rw [samuelsQ_const_eq (by omega) x (by push_cast; exact hden.ne')]
      push_cast
      rw [pow_one, le_div_iff₀ hden]
      have hid : (1 - ((3 : ℝ) + 1) * x) - (1 - x) ^ 4 * (1 - (3 : ℝ) * x) =
          x * ((3772052763 / 1000000000000 : ℝ) +
            (2541462811 / 250000000 : ℝ) * u +
            (7192301 / 500000 : ℝ) * u ^ 2 +
            (2599 / 250 : ℝ) * u ^ 3 + 3 * u ^ 4) := by
        dsimp only [u]; ring
      have hpos : 0 ≤ x * ((3772052763 / 1000000000000 : ℝ) +
          (2541462811 / 250000000 : ℝ) * u +
          (7192301 / 500000 : ℝ) * u ^ 2 +
          (2599 / 250 : ℝ) * u ^ 3 + 3 * u ^ 4) := by positivity
      linarith

end EqualMeanThreeFour

/-- With zero numerators, `invPowTerm 0 0 0 α β x` vanishes identically. -/
@[simp]
theorem invPowTerm_zero (α β x : ℝ) :
    invPowTerm 0 0 0 α β x = 0 := by
  simp [invPowTerm]

end ProbabilityTheory
