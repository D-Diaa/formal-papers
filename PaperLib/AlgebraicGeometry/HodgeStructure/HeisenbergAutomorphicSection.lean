/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn

/-!
# Continuous Automorphic Section of Degree `d` on the Square Torus

This module constructs an explicit continuous, globally defined automorphic section `psiSec d`
on `ℝ²` satisfying the degree-`d` Heisenberg automorphy law
`psiSec d (u + m) (v + n) = exp (-2 π i d n u) * psiSec d u v` for all `m, n : ℤ`, vanishing
precisely on the shifted square lattice `(ℤ + 1/2) × (ℤ + 1/2)` with local leading behavior
`(-1)^d * exp (i d * phaseTerm ξ η) * (ξ + i η)^d` near each lattice point. The construction
glues a continuous piecewise `arctan` phase along the boundary of the fundamental square
`[-1/2, 1/2]²` radially inward to the center, avoiding any branch cuts or theta-function machinery.

## Main declarations

* `PaperLib.HeisenbergRealization.phaseTerm`: continuous radial extension on `ℝ²` of the piecewise
  `arctan` boundary phase on `∂([-1/2, 1/2]²)`, vanishing at `(0, 0)`.
* `PaperLib.HeisenbergRealization.psiSec`: continuous automorphic section `ℝ → ℝ → ℂ` of degree
  `d` on the square torus.
* `PaperLib.HeisenbergRealization.continuous_phaseTerm`,
  `PaperLib.HeisenbergRealization.continuous_psiSec`,
  `PaperLib.HeisenbergRealization.psiSec_add_int`,
  `PaperLib.HeisenbergRealization.psiSec_eq_formula`: continuity, automorphy, and local expansion.

*
  (`\label{subsec:ag-hodge-heisenberg-automorphic-section}`):
  - `\label{prop:ag-hodge-heisenberg-automorphic-section}`:
    `PaperLib.HeisenbergRealization.phaseTerm`,
    `PaperLib.HeisenbergRealization.continuous_phaseTerm`,
    `PaperLib.HeisenbergRealization.psiSec`,
    `PaperLib.HeisenbergRealization.continuous_psiSec`,
    `PaperLib.HeisenbergRealization.psiSec_add_int`.

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, Publ. Math. IHÉS **48**
  (1978), 137–204, §10, DOI: `10.1007/BF02684316`.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley-Interscience, New York,
  1978, Chapter 2, §6, ISBN: `978-0-471-05059-9`.
-/

public section

open Filter Topology
open scoped Topology

namespace PaperLib.HeisenbergRealization

section AutomorphicSection

private noncomputable def boundaryPhase (ξ η : ℝ) : ℝ :=
  if ξ = -1 / 2 then Real.arctan (2 * η)
  else if η = -1 / 2 then -Real.pi / 2 - Real.arctan (2 * ξ)
  else if ξ = 1 / 2 then -Real.pi - Real.arctan (2 * η)
  else -2 * Real.pi * ξ - Real.pi / 2 + Real.arctan (2 * ξ)

private lemma boundaryPhase_left {ξ η : ℝ} (hξ : ξ = -1 / 2) :
    boundaryPhase ξ η = Real.arctan (2 * η) := by
  simp [boundaryPhase, hξ]

private lemma boundaryPhase_bottom {ξ η : ℝ} (hη : η = -1 / 2) :
    boundaryPhase ξ η = -Real.pi / 2 - Real.arctan (2 * ξ) := by
  by_cases hξ : ξ = -1 / 2
  · rw [boundaryPhase_left hξ, hξ, hη]
    have h1 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    rw [h1, Real.arctan_neg, Real.arctan_one]
    ring
  · simp [boundaryPhase, hξ, hη]

private lemma boundaryPhase_right {ξ η : ℝ} (hξ : ξ = 1 / 2) :
    boundaryPhase ξ η = -Real.pi - Real.arctan (2 * η) := by
  have hne : ξ ≠ -1 / 2 := by linarith
  by_cases hη : η = -1 / 2
  · rw [boundaryPhase_bottom hη, hξ, hη]
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    rw [h1, h2, Real.arctan_neg, Real.arctan_one]
    ring
  · simp only [boundaryPhase, hne, hη, ↓reduceIte]
    simp only [hξ, ↓reduceIte]

private lemma boundaryPhase_top {ξ η : ℝ} (hη : η = 1 / 2) :
    boundaryPhase ξ η = -2 * Real.pi * ξ - Real.pi / 2 + Real.arctan (2 * ξ) := by
  by_cases hξl : ξ = -1 / 2
  · rw [boundaryPhase_left hξl, hξl, hη]
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2 : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
    rw [h1, h2, Real.arctan_neg, Real.arctan_one]
    ring
  · have hηn : η ≠ -1 / 2 := by linarith
    by_cases hξr : ξ = 1 / 2
    · rw [boundaryPhase_right hξr, hξr, hη]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1, Real.arctan_one]
      ring
    · simp only [boundaryPhase, hξl, hηn, hξr, ↓reduceIte]

private def squareBdry : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | max |p.1| |p.2| = 1 / 2}

private lemma max_div_eq_of_nonneg (a b c : ℝ) (hc : 0 ≤ c) :
    max (a / c) (b / c) = max a b / c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private lemma abs_boundaryPhase_le {p : ℝ × ℝ} (hp : p ∈ squareBdry) :
    |boundaryPhase p.1 p.2| ≤ 2 * Real.pi := by
  have hmax : max |p.1| |p.2| = 1 / 2 := hp
  have hp1 : |p.1| ≤ 1 / 2 := le_trans (le_max_left _ _) hmax.le
  have hp2 : |p.2| ≤ 1 / 2 := le_trans (le_max_right _ _) hmax.le
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc : ∀ t : ℝ, |Real.arctan t| ≤ Real.pi / 2 := fun t ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
  have hcase : p.1 = -1 / 2 ∨ p.1 = 1 / 2 ∨ p.2 = -1 / 2 ∨ p.2 = 1 / 2 := by
    rcases max_choice |p.1| |p.2| with h | h
    · rw [h] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inl (by linarith)
    · rw [h] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h2 | h2
      · exact Or.inr (Or.inr (Or.inr h2))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
  rcases hcase with h | h | h | h
  · rw [boundaryPhase_left h]
    linarith [harc (2 * p.2)]
  · rw [boundaryPhase_right h]
    have h1 := abs_le.mp (harc (2 * p.2))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [boundaryPhase_bottom h]
    have h1 := abs_le.mp (harc (2 * p.1))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [boundaryPhase_top h]
    have h1 := abs_le.mp (harc (2 * p.1))
    have h2 := abs_le.mp hp1
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma continuousOn_boundaryPhase :
    ContinuousOn (fun p : ℝ × ℝ ↦ boundaryPhase p.1 p.2) squareBdry := by
  let E₁ : Set (ℝ × ℝ) := {p | p.1 = -1 / 2 ∧ |p.2| ≤ 1 / 2}
  let E₂ : Set (ℝ × ℝ) := {p | p.2 = -1 / 2 ∧ |p.1| ≤ 1 / 2}
  let E₃ : Set (ℝ × ℝ) := {p | p.1 = 1 / 2 ∧ |p.2| ≤ 1 / 2}
  let E₄ : Set (ℝ × ℝ) := {p | p.2 = 1 / 2 ∧ |p.1| ≤ 1 / 2}
  have hsub : squareBdry = (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) := by
    ext p
    simp only [squareBdry, Set.mem_ofPred_eq, Set.mem_union, E₁, E₂, E₃, E₄]
    constructor
    · intro hmax
      have hp1 : |p.1| ≤ 1 / 2 := le_trans (le_max_left _ _) hmax.le
      have hp2 : |p.2| ≤ 1 / 2 := le_trans (le_max_right _ _) hmax.le
      rcases max_choice |p.1| |p.2| with h | h
      · rw [h] at hmax
        rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
        · exact Or.inr (Or.inl ⟨h1, hp2⟩)
        · exact Or.inl (Or.inl ⟨by linarith, hp2⟩)
      · rw [h] at hmax
        rcases eq_or_eq_neg_of_abs_eq hmax with h2 | h2
        · exact Or.inr (Or.inr ⟨h2, hp1⟩)
        · exact Or.inl (Or.inr ⟨by linarith, hp1⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h2, h1⟩) | (⟨h1, h2⟩ | ⟨h2, h1⟩))
      · rw [h1, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_left h2
      · rw [h2, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_right h1
      · rw [h1, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_left h2
      · rw [h2, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_right h1
  have hC₁ : IsClosed E₁ :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  have hC₂ : IsClosed E₂ :=
    (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_fst) continuous_const)
  have hC₃ : IsClosed E₃ :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  have hC₄ : IsClosed E₄ :=
    (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_fst) continuous_const)
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ boundaryPhase p.1 p.2) E₁ := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.arctan (2 * p.2)) :=
      Real.continuous_arctan.comp (continuous_const.mul continuous_snd)
    exact hc.continuousOn.congr fun p hp ↦ boundaryPhase_left hp.1
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ boundaryPhase p.1 p.2) E₂ := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ -Real.pi / 2 - Real.arctan (2 * p.1)) :=
      continuous_const.sub (Real.continuous_arctan.comp (continuous_const.mul continuous_fst))
    exact hc.continuousOn.congr fun p hp ↦ boundaryPhase_bottom hp.1
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ boundaryPhase p.1 p.2) E₃ := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ -Real.pi - Real.arctan (2 * p.2)) :=
      continuous_const.sub (Real.continuous_arctan.comp (continuous_const.mul continuous_snd))
    exact hc.continuousOn.congr fun p hp ↦ boundaryPhase_right hp.1
  have h4 : ContinuousOn (fun p : ℝ × ℝ ↦ boundaryPhase p.1 p.2) E₄ := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        -2 * Real.pi * p.1 - Real.pi / 2 + Real.arctan (2 * p.1)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).add
        (Real.continuous_arctan.comp (continuous_const.mul continuous_fst))
    exact hc.continuousOn.congr fun p hp ↦ boundaryPhase_top hp.1
  rw [hsub]
  exact (h1.union_of_isClosed h2 hC₁ hC₂).union_of_isClosed
    (h3.union_of_isClosed h4 hC₃ hC₄) (hC₁.union hC₂) (hC₃.union hC₄)

/-- Continuous radial extension on `ℝ²` of the piecewise `arctan` phase on `∂([-1/2, 1/2]²)`,
vanishing at `(0, 0)`. -/
noncomputable def phaseTerm (ξ η : ℝ) : ℝ :=
  let r := max |ξ| |η|
  if r = 0 then 0 else 2 * r * boundaryPhase (ξ / (2 * r)) (η / (2 * r))

private lemma phaseTerm_of_max_eq_half {ξ η : ℝ} (h : max |ξ| |η| = 1 / 2) :
    phaseTerm ξ η = boundaryPhase ξ η := by
  simp [phaseTerm, h]

/-- The radial phase term vanishes at the origin. -/
@[simp] theorem phaseTerm_zero : phaseTerm 0 0 = 0 := by
  simp [phaseTerm]

private lemma abs_phaseTerm_le (ξ η : ℝ) :
    |phaseTerm ξ η| ≤ 4 * Real.pi * max |ξ| |η| := by
  dsimp only [phaseTerm]
  set r := max |ξ| |η|
  have hr0 : 0 ≤ r := le_trans (abs_nonneg ξ) (le_max_left _ _)
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have h2r : 0 < 2 * r := by linarith
    have hmem : (ξ / (2 * r), η / (2 * r)) ∈ squareBdry := by
      simp only [squareBdry, Set.mem_ofPred_eq, abs_div, abs_of_pos h2r]
      rw [max_div_eq_of_nonneg _ _ _ h2r.le]
      change r / (2 * r) = 1 / 2
      field_simp
    have hbd := abs_boundaryPhase_le hmem
    rw [abs_mul, abs_of_pos h2r]
    nlinarith

/-- The radial phase term `phaseTerm` is continuous everywhere on `ℝ²`. -/
theorem continuous_phaseTerm : Continuous (fun p : ℝ × ℝ ↦ phaseTerm p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hp₀ : p₀ = (0, 0)
  · subst hp₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (4 * Real.pi + 1), by positivity, fun p hp ↦ ?_⟩
    rw [Real.dist_eq, phaseTerm_zero, sub_zero]
    have hp1 : |p.1| < ε / (4 * Real.pi + 1) := by
      have hle : dist p.1 0 ≤ dist p (0, 0) := le_max_left _ _
      simpa [Real.dist_eq] using lt_of_le_of_lt hle hp
    have hp2 : |p.2| < ε / (4 * Real.pi + 1) := by
      have hle : dist p.2 0 ≤ dist p (0, 0) := le_max_right _ _
      simpa [Real.dist_eq] using lt_of_le_of_lt hle hp
    have hmax : max |p.1| |p.2| < ε / (4 * Real.pi + 1) := max_lt hp1 hp2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul : 4 * Real.pi * max |p.1| |p.2| <
        4 * Real.pi * (ε / (4 * Real.pi + 1)) := by
      nlinarith
    have hlt : 4 * Real.pi * (ε / (4 * Real.pi + 1)) < ε := by
      have hden : 0 < 4 * Real.pi + 1 := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    exact lt_of_le_of_lt (abs_phaseTerm_le p.1 p.2) (lt_trans hmul hlt)
  · have hrpos : 0 < max |p₀.1| |p₀.2| := by
      by_cases h1 : p₀.1 = 0
      · have h2 : p₀.2 ≠ 0 := fun h2 ↦ hp₀ (Prod.ext h1 h2)
        exact lt_of_lt_of_le (abs_pos.mpr h2) (le_max_right _ _)
      · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
    let rFun : ℝ × ℝ → ℝ := fun p ↦ max |p.1| |p.2|
    have hrCont : Continuous rFun :=
      (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)
    let qFun : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / (2 * rFun p), p.2 / (2 * rFun p))
    have h2r0 : 2 * rFun p₀ ≠ 0 := by linarith
    have hqCont : ContinuousAt qFun p₀ :=
      (continuous_fst.continuousAt.div (continuousAt_const.mul hrCont.continuousAt) h2r0).prodMk
        (continuous_snd.continuousAt.div (continuousAt_const.mul hrCont.continuousAt) h2r0)
    have hmem : ∀ᶠ p in 𝓝 p₀, qFun p ∈ squareBdry := by
      filter_upwards [(isOpen_lt continuous_const hrCont).mem_nhds hrpos] with p hp
      have h2p : 0 < 2 * rFun p := by linarith
      simp only [qFun, squareBdry, Set.mem_ofPred_eq, abs_div, abs_of_pos h2p]
      rw [max_div_eq_of_nonneg _ _ _ h2p.le]
      change rFun p / (2 * rFun p) = 1 / 2
      field_simp
    have hbdCont : ContinuousAt (fun p ↦ boundaryPhase (qFun p).1 (qFun p).2) p₀ :=
      Filter.Tendsto.comp (continuousOn_boundaryPhase _ hmem.self_of_nhds)
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within qFun hqCont hmem)
    have hprodCont : ContinuousAt (fun p ↦ 2 * rFun p * boundaryPhase (qFun p).1 (qFun p).2) p₀ :=
      (continuousAt_const.mul hrCont.continuousAt).mul hbdCont
    refine hprodCont.congr ?_
    filter_upwards [(isOpen_lt continuous_const hrCont).mem_nhds hrpos] with p hp
    simp only [phaseTerm, rFun, qFun, ne_of_gt hp, ↓reduceIte]

private lemma cexp_I_mul_arctan (τ : ℝ) :
    Complex.exp (Complex.I * (Real.arctan τ : ℂ)) =
      ((1 : ℂ) + (τ : ℂ) * Complex.I) / ((Real.sqrt (1 + τ ^ 2) : ℝ) : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  push_cast
  have hsq : (Real.sqrt (1 + τ ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]

private lemma cexp_boundaryPhase_left {η : ℝ} :
    Complex.exp (Complex.I * (boundaryPhase (-1 / 2) η : ℂ)) *
        ((-1 / 2 : ℂ) + (η : ℂ) * Complex.I) =
      -((Real.sqrt (1 / 4 + η ^ 2) : ℝ) : ℂ) := by
  rw [boundaryPhase_left rfl, cexp_I_mul_arctan]
  have hsq_pos : 0 < 1 + (2 * η) ^ 2 := by positivity
  have hsq_ne : (Real.sqrt (1 + (2 * η) ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq_mul : ((Real.sqrt (1 + (2 * η) ^ 2) : ℝ) : ℂ) *
      ((Real.sqrt (1 + (2 * η) ^ 2) : ℝ) : ℂ) = 1 + 4 * (η : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsq_pos.le]
    push_cast; ring
  have hhalf : Real.sqrt (1 / 4 + η ^ 2) = Real.sqrt (1 + (2 * η) ^ 2) / 2 := by
    rw [show (1 / 4 + η ^ 2 : ℝ) = (1 + (2 * η) ^ 2) / 4 by ring,
      Real.sqrt_div hsq_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hhalf]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hsq_ne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((1 : ℂ) + 2 * (η : ℂ) * Complex.I) * (-1 / 2 + (η : ℂ) * Complex.I)
      = -(1 + 4 * (η : ℂ) ^ 2) / 2 := by
        linear_combination (2 * (η : ℂ) ^ 2) * hI
    _ = -(((Real.sqrt (1 + (2 * η) ^ 2) : ℝ) : ℂ) / 2) *
          ((Real.sqrt (1 + (2 * η) ^ 2) : ℝ) : ℂ) := by
        linear_combination (1 / 2 : ℂ) * hsq_mul

private lemma cexp_boundaryPhase_right {η : ℝ} :
    Complex.exp (Complex.I * (boundaryPhase (1 / 2) η : ℂ)) *
        ((1 / 2 : ℂ) + (η : ℂ) * Complex.I) =
      -((Real.sqrt (1 / 4 + η ^ 2) : ℝ) : ℂ) := by
  rw [boundaryPhase_right rfl]
  have hexp : Complex.exp (Complex.I * ((-Real.pi - Real.arctan (2 * η) : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (Real.arctan (-(2 * η)) : ℂ)) := by
    rw [Real.arctan_neg]
    push_cast
    rw [show Complex.I * (-(Real.pi : ℂ) - (Real.arctan (2 * η) : ℂ)) =
      -(Real.pi * Complex.I) + Complex.I * -(Real.arctan (2 * η) : ℂ) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [hexp, cexp_I_mul_arctan]
  have hsq_pos : 0 < 1 + (-(2 * η)) ^ 2 := by positivity
  have hsq_ne : (Real.sqrt (1 + (-(2 * η)) ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq_mul : ((Real.sqrt (1 + (-(2 * η)) ^ 2) : ℝ) : ℂ) *
      ((Real.sqrt (1 + (-(2 * η)) ^ 2) : ℝ) : ℂ) = 1 + 4 * (η : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsq_pos.le]
    push_cast; ring
  have hhalf : Real.sqrt (1 / 4 + η ^ 2) = Real.sqrt (1 + (-(2 * η)) ^ 2) / 2 := by
    rw [show (1 / 4 + η ^ 2 : ℝ) = (1 + (-(2 * η)) ^ 2) / 4 by ring,
      Real.sqrt_div hsq_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hhalf]
  push_cast
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_eq_iff hsq_ne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc -(((1 : ℂ) + -(2 * (η : ℂ)) * Complex.I) * (1 / 2 + (η : ℂ) * Complex.I))
      = -(1 + 4 * (η : ℂ) ^ 2) / 2 := by
        linear_combination (2 * (η : ℂ) ^ 2) * hI
    _ = -(((Real.sqrt (1 + (-(2 * η)) ^ 2) : ℝ) : ℂ) / 2) *
          ((Real.sqrt (1 + (-(2 * η)) ^ 2) : ℝ) : ℂ) := by
        linear_combination (1 / 2 : ℂ) * hsq_mul

private lemma cexp_boundaryPhase_bottom {ξ : ℝ} :
    Complex.exp (Complex.I * (boundaryPhase ξ (-1 / 2) : ℂ)) *
        ((ξ : ℂ) + (-1 / 2 : ℂ) * Complex.I) =
      -((Real.sqrt (ξ ^ 2 + 1 / 4) : ℝ) : ℂ) := by
  rw [boundaryPhase_bottom rfl]
  have hexp : Complex.exp (Complex.I * ((-Real.pi / 2 - Real.arctan (2 * ξ) : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (Real.arctan (-(2 * ξ)) : ℂ)) := by
    rw [Real.arctan_neg]
    push_cast
    rw [show Complex.I * (-(Real.pi : ℂ) / 2 - (Real.arctan (2 * ξ) : ℂ)) =
      -(Real.pi / 2 * Complex.I) + Complex.I * -(Real.arctan (2 * ξ) : ℂ) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp, cexp_I_mul_arctan]
  have hsq_pos : 0 < 1 + (-(2 * ξ)) ^ 2 := by positivity
  have hsq_ne : (Real.sqrt (1 + (-(2 * ξ)) ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq_mul : ((Real.sqrt (1 + (-(2 * ξ)) ^ 2) : ℝ) : ℂ) *
      ((Real.sqrt (1 + (-(2 * ξ)) ^ 2) : ℝ) : ℂ) = 1 + 4 * (ξ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsq_pos.le]
    push_cast; ring
  have hhalf : Real.sqrt (ξ ^ 2 + 1 / 4) = Real.sqrt (1 + (-(2 * ξ)) ^ 2) / 2 := by
    rw [show (ξ ^ 2 + 1 / 4 : ℝ) = (1 + (-(2 * ξ)) ^ 2) / 4 by ring,
      Real.sqrt_div hsq_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hhalf]
  push_cast
  rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hsq_ne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc -Complex.I * ((1 : ℂ) + -(2 * (ξ : ℂ)) * Complex.I) *
        ((ξ : ℂ) + -1 / 2 * Complex.I)
      = -(1 + 4 * (ξ : ℂ) ^ 2) / 2 := by
        linear_combination (2 * (ξ : ℂ) ^ 2 + 1 / 2 - (ξ : ℂ) * Complex.I) * hI
    _ = -(((Real.sqrt (1 + (-(2 * ξ)) ^ 2) : ℝ) : ℂ) / 2) *
          ((Real.sqrt (1 + (-(2 * ξ)) ^ 2) : ℝ) : ℂ) := by
        linear_combination (1 / 2 : ℂ) * hsq_mul

private lemma cexp_boundaryPhase_top {ξ : ℝ} :
    Complex.exp (Complex.I * (boundaryPhase ξ (1 / 2) : ℂ)) *
        ((ξ : ℂ) + (1 / 2 : ℂ) * Complex.I) =
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ + 1 / 2 : ℝ) : ℂ)) *
        (-((Real.sqrt (ξ ^ 2 + 1 / 4) : ℝ) : ℂ)) := by
  rw [boundaryPhase_top rfl]
  have hexp : Complex.exp (Complex.I *
        ((-2 * Real.pi * ξ - Real.pi / 2 + Real.arctan (2 * ξ) : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (-Complex.I) *
        Complex.exp (Complex.I * (Real.arctan (2 * ξ) : ℂ)) := by
    push_cast
    rw [show Complex.I * (-2 * Real.pi * (ξ : ℂ) - Real.pi / 2 + (Real.arctan (2 * ξ) : ℂ)) =
      (-2 * Real.pi * Complex.I * (ξ : ℂ) + -(Real.pi / 2 * Complex.I)) +
        Complex.I * (Real.arctan (2 * ξ) : ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  have hshift : Complex.exp (-2 * Real.pi * Complex.I * ((ξ + 1 / 2 : ℝ) : ℂ)) =
      -Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) := by
    push_cast
    rw [show -2 * Real.pi * Complex.I * ((ξ : ℂ) + 1 / 2) =
      -2 * Real.pi * Complex.I * (ξ : ℂ) + -(Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [hexp, hshift, cexp_I_mul_arctan]
  have hsq_pos : 0 < 1 + (2 * ξ) ^ 2 := by positivity
  have hsq_ne : (Real.sqrt (1 + (2 * ξ) ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq_mul : ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) *
      ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) = 1 + 4 * (ξ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hsq_pos.le]
    push_cast; ring
  have hhalf : Real.sqrt (ξ ^ 2 + 1 / 4) = Real.sqrt (1 + (2 * ξ) ^ 2) / 2 := by
    rw [show (ξ ^ 2 + 1 / 4 : ℝ) = (1 + (2 * ξ) ^ 2) / 4 by ring,
      Real.sqrt_div hsq_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hhalf]
  push_cast
  have hinner : (-Complex.I) * (((1 : ℂ) + 2 * (ξ : ℂ) * Complex.I) /
        ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ)) * ((ξ : ℂ) + 1 / 2 * Complex.I) =
      ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) / 2 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff hsq_ne]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (-Complex.I) * ((1 : ℂ) + 2 * (ξ : ℂ) * Complex.I) *
          ((ξ : ℂ) + 1 / 2 * Complex.I)
        = (1 + 4 * (ξ : ℂ) ^ 2) / 2 := by
          linear_combination (-2 * (ξ : ℂ) ^ 2 - 1 / 2 - (ξ : ℂ) * Complex.I) * hI
      _ = ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) / 2 *
            ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) := by
          linear_combination -(1 / 2 : ℂ) * hsq_mul
  calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (-Complex.I) *
        (((1 : ℂ) + 2 * (ξ : ℂ) * Complex.I) / ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ)) *
        ((ξ : ℂ) + 1 / 2 * Complex.I)
      = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          ((-Complex.I) * (((1 : ℂ) + 2 * (ξ : ℂ) * Complex.I) /
            ((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ)) * ((ξ : ℂ) + 1 / 2 * Complex.I)) := by ring
    _ = Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          (((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) / 2) := by rw [hinner]
    _ = -Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) *
          -(((Real.sqrt (1 + (2 * ξ) ^ 2) : ℝ) : ℂ) / 2) := by ring

private noncomputable def phiCell (d : ℕ) (ξ η : ℝ) : ℂ :=
  (-1 : ℂ) ^ d * Complex.exp (Complex.I * (d : ℂ) * (phaseTerm ξ η : ℂ)) *
    ((ξ : ℂ) + (η : ℂ) * Complex.I) ^ d

private lemma phiCell_eq_pow (d : ℕ) (ξ η : ℝ) :
    phiCell d ξ η =
      ((-1 : ℂ) * Complex.exp (Complex.I * (phaseTerm ξ η : ℂ)) *
        ((ξ : ℂ) + (η : ℂ) * Complex.I)) ^ d := by
  dsimp only [phiCell]
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  rw [show Complex.I * (d : ℂ) * (phaseTerm ξ η : ℂ) =
    (d : ℂ) * (Complex.I * (phaseTerm ξ η : ℂ)) by ring]

private lemma phiCell_left_eq_right (d : ℕ) {η : ℝ} (hη : |η| ≤ 1 / 2) :
    phiCell d (-1 / 2) η = phiCell d (1 / 2) η := by
  have hl : max |(-1 / 2 : ℝ)| |η| = 1 / 2 := by
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_left hη
  have hr : max |(1 / 2 : ℝ)| |η| = 1 / 2 := by
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_left hη
  rw [phiCell_eq_pow, phiCell_eq_pow, phaseTerm_of_max_eq_half hl, phaseTerm_of_max_eq_half hr]
  push_cast
  rw [mul_assoc (-1 : ℂ), mul_assoc (-1 : ℂ), cexp_boundaryPhase_left, cexp_boundaryPhase_right]

private lemma phiCell_top_eq_bottom (d : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) :
    phiCell d ξ (1 / 2) =
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * ((ξ + 1 / 2 : ℝ) : ℂ)) *
        phiCell d ξ (-1 / 2) := by
  have ht : max |ξ| |(1 / 2 : ℝ)| = 1 / 2 := by
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_right hξ
  have hb : max |ξ| |(-1 / 2 : ℝ)| = 1 / 2 := by
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; exact max_eq_right hξ
  rw [phiCell_eq_pow, phiCell_eq_pow, phaseTerm_of_max_eq_half ht, phaseTerm_of_max_eq_half hb]
  push_cast
  rw [mul_assoc (-1 : ℂ), mul_assoc (-1 : ℂ), cexp_boundaryPhase_top, cexp_boundaryPhase_bottom]
  push_cast
  rw [show (-1 : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) + 1 / 2)) *
      -((Real.sqrt (ξ ^ 2 + 1 / 4) : ℝ) : ℂ)) =
    Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) + 1 / 2)) *
      ((-1 : ℂ) * -((Real.sqrt (ξ ^ 2 + 1 / 4) : ℝ) : ℂ)) by ring,
    mul_pow, ← Complex.exp_nat_mul]
  congr 1
  congr 1
  ring

private noncomputable def psiCell (d : ℕ) (m n : ℤ) (u v : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n : ℂ) * (u : ℂ)) *
    phiCell d (u - m - 1 / 2) (v - n - 1 / 2)

private lemma continuous_psiCell (d : ℕ) (m n : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ psiCell d m n p.1 p.2) := by
  dsimp only [psiCell, phiCell]
  have hξ : Continuous (fun p : ℝ × ℝ ↦ p.1 - (m : ℝ) - 1 / 2) :=
    (continuous_fst.sub continuous_const).sub continuous_const
  have hη : Continuous (fun p : ℝ × ℝ ↦ p.2 - (n : ℝ) - 1 / 2) :=
    (continuous_snd.sub continuous_const).sub continuous_const
  have hph : Continuous (fun p : ℝ × ℝ ↦
      phaseTerm (p.1 - (m : ℝ) - 1 / 2) (p.2 - (n : ℝ) - 1 / 2)) :=
    continuous_phaseTerm.comp (hξ.prodMk hη)
  refine (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul ?_
  refine (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hph)))).mul ?_
  exact ((Complex.continuous_ofReal.comp hξ).add
    ((Complex.continuous_ofReal.comp hη).mul continuous_const)).pow d

/-- For every integer `k`, `exp (2 π i k) = 1`. -/
theorem cexp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [mul_comm (2 * Real.pi * Complex.I)]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma psiCell_right_edge (d : ℕ) (m n : ℤ) {v : ℝ} (hv : v ∈ Set.Icc (n : ℝ) (n + 1)) :
    psiCell d m n (m + 1 : ℤ) v = psiCell d (m + 1) n (m + 1 : ℤ) v := by
  dsimp only [psiCell]
  have hη : |v - (n : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h1 : ((m + 1 : ℤ) : ℝ) - (m : ℝ) - 1 / 2 = 1 / 2 := by push_cast; ring
  have h2 : ((m + 1 : ℤ) : ℝ) - ((m + 1 : ℤ) : ℝ) - 1 / 2 = -1 / 2 := by ring
  rw [h1, h2, phiCell_left_eq_right d hη]

private lemma psiCell_top_edge (d : ℕ) (m n : ℤ) {u : ℝ} (hu : u ∈ Set.Icc (m : ℝ) (m + 1)) :
    psiCell d m n u (n + 1 : ℤ) = psiCell d m (n + 1) u (n + 1 : ℤ) := by
  dsimp only [psiCell]
  have hξ : |u - (m : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h1 : ((n + 1 : ℤ) : ℝ) - (n : ℝ) - 1 / 2 = 1 / 2 := by push_cast; ring
  have h2 : ((n + 1 : ℤ) : ℝ) - ((n + 1 : ℤ) : ℝ) - 1 / 2 = -1 / 2 := by ring
  rw [h1, h2, phiCell_top_eq_bottom d hξ, ← mul_assoc, ← Complex.exp_add]
  congr 1
  have harg : -2 * Real.pi * Complex.I * (d : ℂ) * (n : ℂ) * (u : ℂ) +
        -2 * Real.pi * Complex.I * (d : ℂ) * ((u - (m : ℝ) - 1 / 2 + 1 / 2 : ℝ) : ℂ) =
      -2 * Real.pi * Complex.I * (d : ℂ) * ((n + 1 : ℤ) : ℂ) * (u : ℂ) +
        2 * Real.pi * Complex.I * ((d * m : ℤ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.exp_add, cexp_two_pi_I_int, mul_one]

/-- Continuous global automorphic section `Ψ_d : ℝ² → ℂ` of degree `d` on the square torus,
satisfying `Ψ_d(u + m, v + n) = exp (-2 π i d n u) Ψ_d(u, v)` for all `m, n : ℤ`. -/
noncomputable def psiSec (d : ℕ) (u v : ℝ) : ℂ :=
  psiCell d ⌊u⌋ ⌊v⌋ u v

/-- Explicit local formula for `psiSec d u v` in terms of `⌊u⌋`, `⌊v⌋`, and `phaseTerm`. -/
theorem psiSec_eq_formula (d : ℕ) (u v : ℝ) :
    psiSec d u v =
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (⌊v⌋ : ℂ) * (u : ℂ)) *
        ((-1 : ℂ) ^ d *
          Complex.exp (Complex.I * (d : ℂ) *
            (phaseTerm (u - (⌊u⌋ : ℝ) - 1 / 2) (v - (⌊v⌋ : ℝ) - 1 / 2) : ℂ)) *
          (((u - (⌊u⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) +
            ((v - (⌊v⌋ : ℝ) - 1 / 2 : ℝ) : ℂ) * Complex.I) ^ d) := by
  rfl

private lemma psiSec_eq_psiCell_on_square (d : ℕ) (m n : ℤ) {u v : ℝ}
    (hu : u ∈ Set.Icc (m : ℝ) (m + 1)) (hv : v ∈ Set.Icc (n : ℝ) (n + 1)) :
    psiSec d u v = psiCell d m n u v := by
  dsimp only [psiSec]
  have hm : ⌊u⌋ = m ∨ (u = (m + 1 : ℤ) ∧ ⌊u⌋ = m + 1) := by
    rcases eq_or_lt_of_le hu.2 with huEq | huLt
    · right
      have huEq' : u = ((m + 1 : ℤ) : ℝ) := by push_cast; exact huEq
      refine ⟨huEq', ?_⟩
      rw [huEq', Int.floor_intCast]
    · left
      exact Int.floor_eq_iff.mpr ⟨hu.1, huLt⟩
  have hn : ⌊v⌋ = n ∨ (v = (n + 1 : ℤ) ∧ ⌊v⌋ = n + 1) := by
    rcases eq_or_lt_of_le hv.2 with hvEq | hvLt
    · right
      have hvEq' : v = ((n + 1 : ℤ) : ℝ) := by push_cast; exact hvEq
      refine ⟨hvEq', ?_⟩
      rw [hvEq', Int.floor_intCast]
    · left
      exact Int.floor_eq_iff.mpr ⟨hv.1, hvLt⟩
  rcases hm with hmEq | ⟨huEq, hmEq⟩
  · rcases hn with hnEq | ⟨hvEq, hnEq⟩
    · rw [hmEq, hnEq]
    · rw [hmEq, hnEq, hvEq]
      exact (psiCell_top_edge d m n hu).symm
  · rcases hn with hnEq | ⟨hvEq, hnEq⟩
    · rw [hmEq, hnEq, huEq]
      exact (psiCell_right_edge d m n hv).symm
    · rw [hmEq, hnEq, huEq, hvEq]
      have hv' : ((n + 1 : ℤ) : ℝ) ∈ Set.Icc ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1) := by
        constructor <;> linarith
      rw [← psiCell_right_edge d m (n + 1) hv']
      exact (psiCell_top_edge d m n (by rw [← huEq]; exact hu)).symm

/-- The automorphic section `psiSec d` is continuous everywhere on `ℝ²`. -/
theorem continuous_psiSec (d : ℕ) : Continuous (fun p : ℝ × ℝ ↦ psiSec d p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set m₀ := ⌊p₀.1⌋
  set n₀ := ⌊p₀.2⌋
  let S : ℤ → ℤ → Set (ℝ × ℝ) := fun m n ↦ Set.Icc (m : ℝ) (m + 1) ×ˢ Set.Icc (n : ℝ) (n + 1)
  have hClosed : ∀ m n : ℤ, IsClosed (S m n) := fun m n ↦ isClosed_Icc.prod isClosed_Icc
  have hContS : ∀ m n : ℤ, ContinuousOn (fun p : ℝ × ℝ ↦ psiSec d p.1 p.2) (S m n) := by
    intro m n
    exact (continuous_psiCell d m n).continuousOn.congr fun p hp ↦
      psiSec_eq_psiCell_on_square d m n hp.1 hp.2
  have hContUnion : ContinuousOn (fun p : ℝ × ℝ ↦ psiSec d p.1 p.2)
      ((S (m₀ - 1) (n₀ - 1) ∪ S (m₀ - 1) n₀) ∪ (S m₀ (n₀ - 1) ∪ S m₀ n₀)) :=
    ((hContS _ _).union_of_isClosed (hContS _ _) (hClosed _ _) (hClosed _ _)).union_of_isClosed
      ((hContS _ _).union_of_isClosed (hContS _ _) (hClosed _ _) (hClosed _ _))
      ((hClosed _ _).union (hClosed _ _)) ((hClosed _ _).union (hClosed _ _))
  refine hContUnion.continuousAt ?_
  let U : Set (ℝ × ℝ) := Set.Ioo ((m₀ - 1 : ℤ) : ℝ) ((m₀ + 1 : ℤ) : ℝ) ×ˢ
    Set.Ioo ((n₀ - 1 : ℤ) : ℝ) ((n₀ + 1 : ℤ) : ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_mem : p₀ ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · push_cast; linarith [Int.floor_le p₀.1]
    · push_cast; linarith [Int.lt_floor_add_one p₀.1]
    · push_cast; linarith [Int.floor_le p₀.2]
    · push_cast; linarith [Int.lt_floor_add_one p₀.2]
  have hU_sub : U ⊆ (S (m₀ - 1) (n₀ - 1) ∪ S (m₀ - 1) n₀) ∪ (S m₀ (n₀ - 1) ∪ S m₀ n₀) := by
    intro p hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    push_cast at hu1 hu2 hv1 hv2
    rcases le_or_gt p.1 (m₀ : ℝ) with hu | hu
    · rcases le_or_gt p.2 (n₀ : ℝ) with hv | hv
      · exact Or.inl (Or.inl ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
          ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
      · exact Or.inl (Or.inr ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hv.le, hv2.le⟩⟩)
    · rcases le_or_gt p.2 (n₀ : ℝ) with hv | hv
      · exact Or.inr (Or.inl ⟨⟨hu.le, hu2.le⟩,
          ⟨by push_cast; linarith, by push_cast; linarith⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨hu.le, hu2.le⟩, ⟨hv.le, hv2.le⟩⟩)
  exact Filter.mem_of_superset (hU_open.mem_nhds hU_mem) hU_sub

/-- Automorphy transformation law of `psiSec d` under integer translations `(m, n) ∈ ℤ²`. -/
theorem psiSec_add_int (d : ℕ) (u v : ℝ) (m n : ℤ) :
    psiSec d (u + m) (v + n) =
      Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (n : ℂ) * (u : ℂ)) * psiSec d u v := by
  dsimp only [psiSec, psiCell]
  rw [Int.floor_add_intCast, Int.floor_add_intCast]
  have hξ : u + (m : ℝ) - ((⌊u⌋ + m : ℤ) : ℝ) - 1 / 2 = u - (⌊u⌋ : ℝ) - 1 / 2 := by
    push_cast; ring
  have hη : v + (n : ℝ) - ((⌊v⌋ + n : ℤ) : ℝ) - 1 / 2 = v - (⌊v⌋ : ℝ) - 1 / 2 := by
    push_cast; ring
  rw [hξ, hη, ← mul_assoc, ← Complex.exp_add]
  congr 1
  have harg : -2 * Real.pi * Complex.I * (d : ℂ) * ((⌊v⌋ + n : ℤ) : ℂ) * ((u + (m : ℝ) : ℝ) : ℂ) =
      (-2 * Real.pi * Complex.I * (d : ℂ) * (n : ℂ) * (u : ℂ) +
        -2 * Real.pi * Complex.I * (d : ℂ) * (⌊v⌋ : ℂ) * (u : ℂ)) +
        2 * Real.pi * Complex.I * ((-(d * (⌊v⌋ + n) * m) : ℤ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.exp_add, cexp_two_pi_I_int, mul_one]

end AutomorphicSection

end PaperLib.HeisenbergRealization
