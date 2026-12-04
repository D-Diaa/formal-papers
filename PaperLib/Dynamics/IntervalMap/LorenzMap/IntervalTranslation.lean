/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Three-Branch Interval Translation Mappings and Self-Similar Cantor Attractors

This module develops the theory of three-branch interval translation mappings on `[0, 1)` and
constructs the canonical self-similar cubic example of Boshernitzan–Kornfeld (1995) and
Bruin–Troubetzkoy (2003) whose forward ω-limit sets are nonempty, nowhere dense, and free of
periodic points:

1. **General three-branch interval translation mappings**: `PaperLib.Dynamics.threeBranchITM` on
   `[0, 1)` with discontinuity thresholds `0 < a < b < 1`, branch evaluation lemmas, forward
   invariance of `[0, 1)` (`PaperLib.Dynamics.mapsTo_threeBranchITM_Ico`,
   `PaperLib.Dynamics.mapsTo_iterate_threeBranchITM_Ico`), absence of fixed points
   (`PaperLib.Dynamics.threeBranchITM_ne_self`), and the one-step image gap inclusion into
   `[0, b - a) ∪ [1 - a, 1)` when `1 - b < b - a`
   (`PaperLib.Dynamics.threeBranchITM_mem_Ico_union_Ico`).
2. **Canonical self-similar cubic parameters**: existence and uniqueness of the root
   `PaperLib.Dynamics.cantorITMB` of `b ^ 3 + 2 * b ^ 2 - b - 1 = 0` in `(0, 1)`
   (`PaperLib.Dynamics.existsUnique_cantorITMB`), the companion threshold
   `PaperLib.Dynamics.cantorITMA = b ^ 2 / (1 + b)`, scaling factor
   `PaperLib.Dynamics.cantorITMScale = b - a`, specialized map `PaperLib.Dynamics.cantorITM`,
   sharp rational enclosures, and the two exact renormalization identities
   `b * (b - a) = a` (`PaperLib.Dynamics.cantorITMB_mul_cantorITMScale`) and
   `a * (b - a) = a + b - 1` (`PaperLib.Dynamics.cantorITMA_mul_cantorITMScale`).
3. **First-return renormalization, aperiodicity, and nowhere-dense ω-limits**: one-step entry into
   `[0, b - a)` (`PaperLib.Dynamics.mem_Ico_cantorITMScale_or_cantorITM_mem`), exact first-return
   conjugacy with return-time cocycle `PaperLib.Dynamics.cantorITMReturnStep` and cumulative step
   count `PaperLib.Dynamics.cantorITMCumSteps`
   (`PaperLib.Dynamics.cantorITM_iterate_cantorITMCumSteps`,
   `PaperLib.Dynamics.cantorITM_iterate_mem_Ico_cantorITMScale_iff`), complete absence of periodic
   points on `[0, 1)` (`PaperLib.Dynamics.not_isPeriodicPt_cantorITM`), and for every initial point
   `y₀ ∈ [0, 1)`, nonemptiness (`PaperLib.Dynamics.nonempty_omegaLimit_cantorITM`), two-piece
   compact trapping (`PaperLib.Dynamics.omegaLimit_cantorITM_subset_Icc_union_Icc`), interval
   exclusion (`PaperLib.Dynamics.not_Ioo_subset_omegaLimit_cantorITM`), and empty interior / nowhere
   density (`PaperLib.Dynamics.interior_omegaLimit_cantorITM_eq_empty`,
   `PaperLib.Dynamics.interior_closure_omegaLimit_cantorITM_eq_empty`) of its ω-limit set.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.threeBranchITM`: general three-branch interval translation mapping on `[0, 1)`.
- `PaperLib.Dynamics.cantorITMB`, `PaperLib.Dynamics.cantorITMA`,
  `PaperLib.Dynamics.cantorITMScale`: canonical cubic parameters `b`, `a = b ^ 2 / (1 + b)`, and
  scaling factor `λ = b - a`.
- `PaperLib.Dynamics.cantorITM`: canonical self-similar three-branch Cantor interval translation
  mapping `threeBranchITM cantorITMA cantorITMB`.
- `PaperLib.Dynamics.cantorITMReturnStep`, `PaperLib.Dynamics.cantorITMCumSteps`: first-return
  step count and cumulative step cocycle on `[0, b - a)`.

## Main results

- `PaperLib.Dynamics.mapsTo_threeBranchITM_Ico`,
  `PaperLib.Dynamics.threeBranchITM_ne_self`,
  `PaperLib.Dynamics.threeBranchITM_mem_Ico_union_Ico`: forward invariance, fixed-point freeness,
  and one-step gap exclusion for general three-branch interval translation mappings.
- `PaperLib.Dynamics.existsUnique_cantorITMB`,
  `PaperLib.Dynamics.cantorITMB_bounds`, `PaperLib.Dynamics.cantorITMA_bounds`,
  `PaperLib.Dynamics.cantorITMScale_bounds`,
  `PaperLib.Dynamics.cantorITMB_mul_cantorITMScale`,
  `PaperLib.Dynamics.cantorITMA_mul_cantorITMScale`: cubic parameter existence, enclosures, and
  exact renormalization identities.
- `PaperLib.Dynamics.mem_Ico_cantorITMScale_or_cantorITM_mem`,
  `PaperLib.Dynamics.cantorITM_iterate_cantorITMCumSteps`,
  `PaperLib.Dynamics.cantorITM_iterate_mem_Ico_cantorITMScale_iff`,
  `PaperLib.Dynamics.not_isPeriodicPt_cantorITM`: first-return renormalization and absence of
  periodic points of any period `n ≥ 1` on `[0, 1)`.
- `PaperLib.Dynamics.nonempty_omegaLimit_cantorITM`,
  `PaperLib.Dynamics.omegaLimit_cantorITM_subset_Icc_union_Icc`,
  `PaperLib.Dynamics.not_Ioo_subset_omegaLimit_cantorITM`,
  `PaperLib.Dynamics.interior_omegaLimit_cantorITM_eq_empty`,
  `PaperLib.Dynamics.interior_closure_omegaLimit_cantorITM_eq_empty`: nonemptiness, two-piece
  trapping, interval exclusion, and nowhere density of forward ω-limit sets.

## References

* M. Boshernitzan and I. Kornfeld, *Interval translation mappings* (1995), Ergodic Theory and
  Dynamical Systems 15(5), 821-832, Section 3 (three-branch self-similar cubic example),
  doi:10.1017/s0143385700009652.
* H. Bruin and S. Troubetzkoy, *The Gauss map on a class of interval translation mappings* (2003),
  Israel Journal of Mathematics 137, 125-148, Sections 2-3 (first-return renormalization on
  three-branch interval translation mappings), doi:10.1007/bf02785958.

## Tags

interval translation mapping, Cantor attractor, renormalization, omega-limit set, nowhere dense
-/

public section

namespace PaperLib.Dynamics

open Filter Function Set
open scoped Topology

/-! ### General three-branch interval translation mappings on `[0, 1)` -/

section ThreeBranchITM

/-- Three-branch interval translation mapping on $[0, 1)$ with thresholds $a$ and $b$, translating
$(-\infty, a)$ by $1 - a$, $[a, b)$ by $-a$, and $[b, \infty)$ by $-b$. -/
noncomputable def threeBranchITM (a b y : ℝ) : ℝ :=
  if y < a then y + (1 - a) else if y < b then y - a else y - b

/-- Definitional unfolding of `threeBranchITM`. -/
theorem threeBranchITM_def (a b y : ℝ) :
    threeBranchITM a b y = if y < a then y + (1 - a) else if y < b then y - a else y - b := by
  rfl

/-- Left-branch evaluation of `threeBranchITM` for $y < a$. -/
@[simp, grind =]
theorem threeBranchITM_of_lt_left {a b y : ℝ} (hy : y < a) :
    threeBranchITM a b y = y + (1 - a) := by
  simp [threeBranchITM, hy]

/-- Middle-branch evaluation of `threeBranchITM` on $[a, b)$. -/
@[simp, grind =]
theorem threeBranchITM_of_mem_Ico {a b y : ℝ} (hy : y ∈ Ico a b) :
    threeBranchITM a b y = y - a := by
  have hna : ¬ y < a := not_lt.mpr hy.1
  simp [threeBranchITM, hna, hy.2]

/-- Right-branch evaluation of `threeBranchITM` for $a \le b \le y$. -/
@[simp, grind =]
theorem threeBranchITM_of_ge_right {a b y : ℝ} (hab : a ≤ b) (hy : b ≤ y) :
    threeBranchITM a b y = y - b := by
  have hna : ¬ y < a := not_lt.mpr (hab.trans hy)
  have hnb : ¬ y < b := not_lt.mpr hy
  simp [threeBranchITM, hna, hnb]

/-- When $0 < a \le b$ and $a < 1$, all three translation vectors of `threeBranchITM a b` are
nonzero, so `threeBranchITM a b` has no fixed points on $\mathbb{R}$. -/
theorem threeBranchITM_ne_self {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ha1 : a < 1) (y : ℝ) :
    threeBranchITM a b y ≠ y := by
  by_cases hya : y < a
  · rw [threeBranchITM_of_lt_left hya]
    linarith
  · by_cases hyb : y < b
    · rw [threeBranchITM_of_mem_Ico ⟨not_lt.mp hya, hyb⟩]
      linarith
    · rw [threeBranchITM_of_ge_right hab (not_lt.mp hyb)]
      linarith

/-- Forward invariance of $[0, 1)$ under `threeBranchITM a b` for $0 < a < b < 1$. -/
theorem mapsTo_threeBranchITM_Ico {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    MapsTo (threeBranchITM a b) (Ico 0 1) (Ico 0 1) := by
  intro y hy
  rcases hy with ⟨hy0, hy1⟩
  by_cases hya : y < a
  · rw [threeBranchITM_of_lt_left hya]
    exact ⟨by linarith, by linarith⟩
  · by_cases hyb : y < b
    · rw [threeBranchITM_of_mem_Ico ⟨not_lt.mp hya, hyb⟩]
      exact ⟨by linarith [not_lt.mp hya], by linarith⟩
    · rw [threeBranchITM_of_ge_right hab.le (not_lt.mp hyb)]
      exact ⟨by linarith [not_lt.mp hyb], by linarith⟩

/-- Forward invariance of $[0, 1)$ under all iterates of `threeBranchITM a b` for
$0 < a < b < 1$. -/
theorem mapsTo_iterate_threeBranchITM_Ico {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (n : ℕ) : MapsTo (threeBranchITM a b)^[n] (Ico 0 1) (Ico 0 1) :=
  (mapsTo_threeBranchITM_Ico ha hab hb).iterate n

/-- When $a \le b$ and $1 - b < b - a$, every point of $[a, 1)$ lands in $[0, b - a)$ under
`threeBranchITM a b`. -/
theorem threeBranchITM_mem_Ico_of_mem_Ico_right {a b : ℝ} (hab : a ≤ b) (hgap : 1 - b < b - a)
    {y : ℝ} (hy : y ∈ Ico a 1) : threeBranchITM a b y ∈ Ico 0 (b - a) := by
  rcases hy with ⟨hya, hy1⟩
  by_cases hyb : y < b
  · rw [threeBranchITM_of_mem_Ico ⟨hya, hyb⟩]
    exact ⟨by linarith, by linarith⟩
  · rw [threeBranchITM_of_ge_right hab (not_lt.mp hyb)]
    exact ⟨by linarith [not_lt.mp hyb], by linarith⟩

/-- One-step image gap inclusion: when $0 < a < b < 1$ and $1 - b < b - a$, the image of $[0, 1)$
under `threeBranchITM a b` is contained in $[0, b - a) \cup [1 - a, 1)$, omitting the open/half-open
gap $[b - a, 1 - a)$. -/
theorem threeBranchITM_mem_Ico_union_Ico {a b : ℝ} (hab : a ≤ b) (hgap : 1 - b < b - a)
    {y : ℝ} (hy : y ∈ Ico 0 1) :
    threeBranchITM a b y ∈ Ico 0 (b - a) ∪ Ico (1 - a) 1 := by
  by_cases hya : y < a
  · right
    rw [threeBranchITM_of_lt_left hya]
    exact ⟨by linarith [hy.1], by linarith⟩
  · left
    exact threeBranchITM_mem_Ico_of_mem_Ico_right hab hgap ⟨not_lt.mp hya, hy.2⟩

end ThreeBranchITM

/-! ### Canonical self-similar cubic parameters -/

section CubicParameters

/-- Auxiliary cubic polynomial $P(b) = b^3 + 2 b^2 - b - 1$. -/
private def cantorCubicPoly (b : ℝ) : ℝ := b ^ 3 + 2 * b ^ 2 - b - 1

private theorem cantorCubicPoly_lt_zero_of_le_half {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 2) :
    cantorCubicPoly b < 0 := by
  have hid : cantorCubicPoly b = (b - 1 / 2) * (b ^ 2 + 5 / 2 * b + 1 / 4) - 7 / 8 := by
    unfold cantorCubicPoly
    ring
  rw [hid]
  have hpos : 0 < b ^ 2 + 5 / 2 * b + 1 / 4 := by nlinarith [sq_nonneg b]
  nlinarith

private theorem cantorCubicPoly_strictMonoOn : StrictMonoOn cantorCubicPoly (Ioi (1 / 2)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  rw [mem_Ioi] at hb₁ hb₂
  have hid : cantorCubicPoly b₂ - cantorCubicPoly b₁ =
      (b₂ - b₁) * (b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2 + 2 * (b₂ + b₁) - 1) := by
    unfold cantorCubicPoly
    ring
  have hfac : 0 < b₂ ^ 2 + b₂ * b₁ + b₁ ^ 2 + 2 * (b₂ + b₁) - 1 := by
    nlinarith [sq_nonneg b₁, sq_nonneg b₂, mul_pos (by linarith : 0 < b₁) (by linarith : 0 < b₂)]
  linarith [mul_pos (sub_pos.mpr hlt) hfac]

private theorem cantorCubicPoly_four_fifths : cantorCubicPoly (4 / 5) = -1 / 125 := by
  unfold cantorCubicPoly
  norm_num

private theorem cantorCubicPoly_eighty_one_hundredths :
    cantorCubicPoly (81 / 100) = 33641 / 1000000 := by
  unfold cantorCubicPoly
  norm_num

/-- There exists a unique real number $b \in (0, 1)$ satisfying $b^3 + 2 b^2 - b - 1 = 0$. -/
theorem existsUnique_cantorITMB :
    ∃! b : ℝ, b ∈ Ioo 0 1 ∧ b ^ 3 + 2 * b ^ 2 - b - 1 = 0 := by
  have hcont : ContinuousOn cantorCubicPoly (Icc (4 / 5) (81 / 100)) := by
    unfold cantorCubicPoly
    fun_prop
  have h0mem : (0 : ℝ) ∈ Icc (cantorCubicPoly (4 / 5)) (cantorCubicPoly (81 / 100)) := by
    rw [cantorCubicPoly_four_fifths, cantorCubicPoly_eighty_one_hundredths]
    constructor <;> norm_num
  obtain ⟨b, hbIcc, hb0⟩ :=
    intermediate_value_Icc (by norm_num : (4 / 5 : ℝ) ≤ 81 / 100) hcont h0mem
  refine ⟨b, ⟨⟨by linarith [hbIcc.1], by linarith [hbIcc.2]⟩, hb0⟩, ?_⟩
  rintro b' ⟨hb'Ioo, hb'0⟩
  have hb_half : 1 / 2 < b := by linarith [hbIcc.1]
  have hb'_half : 1 / 2 < b' := by
    by_contra hle
    exact absurd hb'0 (ne_of_lt (cantorCubicPoly_lt_zero_of_le_half hb'Ioo.1 (not_lt.mp hle)))
  exact cantorCubicPoly_strictMonoOn.injOn hb'_half hb_half (hb'0.trans hb0.symm)

/-- The canonical right discontinuity threshold $b \in (0, 1)$ of the self-similar Cantor interval
translation mapping, defined as the unique root of $b^3 + 2 b^2 - b - 1 = 0$ in $(0, 1)$. -/
noncomputable def cantorITMB : ℝ := existsUnique_cantorITMB.choose

/-- Defining specification of `cantorITMB`: membership in $(0, 1)$ and the cubic relation
$b^3 + 2 b^2 - b - 1 = 0$. -/
theorem cantorITMB_spec :
    cantorITMB ∈ Ioo 0 1 ∧ cantorITMB ^ 3 + 2 * cantorITMB ^ 2 - cantorITMB - 1 = 0 :=
  existsUnique_cantorITMB.choose_spec.1

/-- `cantorITMB` lies strictly between $0$ and $1$. -/
theorem cantorITMB_mem_Ioo : cantorITMB ∈ Ioo 0 1 := cantorITMB_spec.1

/-- `cantorITMB` satisfies the cubic equation $b^3 + 2 b^2 - b - 1 = 0$. -/
theorem cantorITMB_cubic : cantorITMB ^ 3 + 2 * cantorITMB ^ 2 - cantorITMB - 1 = 0 :=
  cantorITMB_spec.2

/-- Uniqueness characterization of `cantorITMB` among roots of $b^3 + 2 b^2 - b - 1 = 0$ in
$(0, 1)$. -/
theorem eq_cantorITMB_of_cubic {b : ℝ} (hb : b ∈ Ioo 0 1)
    (hcub : b ^ 3 + 2 * b ^ 2 - b - 1 = 0) : b = cantorITMB :=
  existsUnique_cantorITMB.choose_spec.2 b ⟨hb, hcub⟩

/-- The canonical left discontinuity threshold $a = b^2 / (1 + b)$ of the self-similar Cantor
interval translation mapping. -/
noncomputable def cantorITMA : ℝ := cantorITMB ^ 2 / (1 + cantorITMB)

/-- Definitional unfolding of `cantorITMA`. -/
theorem cantorITMA_def : cantorITMA = cantorITMB ^ 2 / (1 + cantorITMB) := by rfl

/-- Self-similar renormalization scaling factor $\lambda = b - a$ of `cantorITM`. -/
noncomputable def cantorITMScale : ℝ := cantorITMB - cantorITMA

/-- Definitional unfolding of `cantorITMScale`. -/
theorem cantorITMScale_def : cantorITMScale = cantorITMB - cantorITMA := by rfl

/-- The canonical self-similar three-branch Cantor interval translation mapping on $[0, 1)$. -/
noncomputable abbrev cantorITM : ℝ → ℝ := threeBranchITM cantorITMA cantorITMB

/-- Positivity of `cantorITMB`. -/
theorem cantorITMB_pos : 0 < cantorITMB := cantorITMB_mem_Ioo.1

/-- Upper bound `cantorITMB < 1`. -/
theorem cantorITMB_lt_one : cantorITMB < 1 := cantorITMB_mem_Ioo.2

/-- Sharp rational enclosure $4 / 5 < b < 81 / 100$ for `cantorITMB`. -/
theorem cantorITMB_bounds : 4 / 5 < cantorITMB ∧ cantorITMB < 81 / 100 := by
  have h0 : cantorCubicPoly cantorITMB = 0 := cantorITMB_cubic
  have hb_half : 1 / 2 < cantorITMB := by
    by_contra hle
    exact absurd h0 (ne_of_lt (cantorCubicPoly_lt_zero_of_le_half cantorITMB_pos (not_lt.mp hle)))
  constructor
  · by_contra hle
    have hle' : cantorITMB ≤ 4 / 5 := not_lt.mp hle
    rcases eq_or_lt_of_le hle' with h_eq | hlt
    · rw [h_eq] at h0
      linarith [cantorCubicPoly_four_fifths]
    · have := cantorCubicPoly_strictMonoOn hb_half (by norm_num : (1 / 2 : ℝ) < 4 / 5) hlt
      linarith [cantorCubicPoly_four_fifths]
  · by_contra hge
    have hge' : 81 / 100 ≤ cantorITMB := not_lt.mp hge
    rcases eq_or_lt_of_le hge' with h_eq | hlt
    · rw [← h_eq] at h0
      linarith [cantorCubicPoly_eighty_one_hundredths]
    · have := cantorCubicPoly_strictMonoOn (by norm_num : (1 / 2 : ℝ) < 81 / 100) hb_half hlt
      linarith [cantorCubicPoly_eighty_one_hundredths]

/-- Rational enclosure $7 / 20 < a < 37 / 100$ for `cantorITMA`. -/
theorem cantorITMA_bounds : 7 / 20 < cantorITMA ∧ cantorITMA < 37 / 100 := by
  obtain ⟨hb_lo, hb_hi⟩ := cantorITMB_bounds
  have hden : 0 < 1 + cantorITMB := by linarith
  rw [cantorITMA_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor
  · have hid : cantorITMB ^ 2 - 7 / 20 * (1 + cantorITMB) =
        (cantorITMB - 4 / 5) * (cantorITMB + 9 / 20) + 1 / 100 := by ring
    nlinarith
  · have hid : 37 / 100 * (1 + cantorITMB) - cantorITMB ^ 2 =
        (81 / 100 - cantorITMB) * (cantorITMB + 11 / 25) + 17 / 1250 := by ring
    nlinarith

/-- Positivity of `cantorITMA`. -/
theorem cantorITMA_pos : 0 < cantorITMA := by linarith [cantorITMA_bounds.1]

/-- Strict ordering `cantorITMA < cantorITMB` of the two discontinuity thresholds. -/
theorem cantorITMA_lt_cantorITMB : cantorITMA < cantorITMB := by
  linarith [cantorITMA_bounds.2, cantorITMB_bounds.1]

/-- Sum inequality $1 < a + b$ for the canonical cubic thresholds. -/
theorem one_lt_cantorITMA_add_cantorITMB : 1 < cantorITMA + cantorITMB := by
  linarith [cantorITMA_bounds.1, cantorITMB_bounds.1]

/-- Doubling inequality $2 a < b$ for the canonical cubic thresholds. -/
theorem two_mul_cantorITMA_lt_cantorITMB : 2 * cantorITMA < cantorITMB := by
  linarith [cantorITMA_bounds.2, cantorITMB_bounds.1]

/-- Strict inequality $a < b - a$ between the left threshold and scaling factor. -/
theorem cantorITMA_lt_cantorITMScale : cantorITMA < cantorITMScale := by
  rw [cantorITMScale_def]
  linarith [two_mul_cantorITMA_lt_cantorITMB]

/-- Gap condition $1 - b < b - a$ ensuring a nonempty omitted interval in $[0, 1)$. -/
theorem one_sub_cantorITMB_lt_cantorITMScale : 1 - cantorITMB < cantorITMScale := by
  rw [cantorITMScale_def]
  linarith [cantorITMA_bounds.2, cantorITMB_bounds.1]

/-- Positivity and strict half-width bound $0 < b - a < 1 / 2$ for `cantorITMScale`. -/
theorem cantorITMScale_bounds : 0 < cantorITMScale ∧ cantorITMScale < 1 / 2 := by
  rw [cantorITMScale_def]
  constructor
  · linarith [cantorITMA_lt_cantorITMB]
  · linarith [cantorITMA_bounds.1, cantorITMB_bounds.2]

/-- Positivity of `cantorITMScale`. -/
theorem cantorITMScale_pos : 0 < cantorITMScale := cantorITMScale_bounds.1

/-- Strict bound `cantorITMScale < 1 / 2`. -/
theorem cantorITMScale_lt_half : cantorITMScale < 1 / 2 := cantorITMScale_bounds.2

/-- Strict separation `cantorITMScale < 1 - cantorITMA` between the two pieces $[0, b - a]$ and
$[1 - a, 1]$. -/
theorem cantorITMScale_lt_one_sub_cantorITMA : cantorITMScale < 1 - cantorITMA := by
  linarith [cantorITMScale_lt_half, cantorITMA_bounds.2]

/-- First exact renormalization identity: $b (b - a) = a$. -/
theorem cantorITMB_mul_cantorITMScale : cantorITMB * cantorITMScale = cantorITMA := by
  have hden : 1 + cantorITMB ≠ 0 := by linarith [cantorITMB_pos]
  rw [cantorITMScale_def, cantorITMA_def]
  field_simp
  ring

/-- Second exact renormalization identity: $a (b - a) = a + b - 1$. -/
theorem cantorITMA_mul_cantorITMScale :
    cantorITMA * cantorITMScale = cantorITMA + cantorITMB - 1 := by
  have hden : 1 + cantorITMB ≠ 0 := by linarith [cantorITMB_pos]
  rw [cantorITMScale_def, cantorITMA_def]
  field_simp
  linear_combination -cantorITMB_cubic

/-- Forward invariance of $[0, 1)$ under `cantorITM`. -/
theorem mapsTo_cantorITM_Ico : MapsTo cantorITM (Ico 0 1) (Ico 0 1) :=
  mapsTo_threeBranchITM_Ico cantorITMA_pos cantorITMA_lt_cantorITMB cantorITMB_lt_one

/-- Forward invariance of $[0, 1)$ under all iterates of `cantorITM`. -/
theorem mapsTo_iterate_cantorITM_Ico (n : ℕ) : MapsTo cantorITM^[n] (Ico 0 1) (Ico 0 1) :=
  mapsTo_iterate_threeBranchITM_Ico cantorITMA_pos cantorITMA_lt_cantorITMB cantorITMB_lt_one n

/-- `cantorITM` has no fixed points on $\mathbb{R}$. -/
theorem cantorITM_ne_self (y : ℝ) : cantorITM y ≠ y :=
  threeBranchITM_ne_self cantorITMA_pos cantorITMA_lt_cantorITMB.le
    (cantorITMA_lt_cantorITMB.trans cantorITMB_lt_one) y

/-- Left-branch evaluation of `cantorITM` for $y < a$. -/
theorem cantorITM_of_lt_left {y : ℝ} (hy : y < cantorITMA) :
    cantorITM y = y + (1 - cantorITMA) :=
  threeBranchITM_of_lt_left hy

/-- Middle-branch evaluation of `cantorITM` on $[a, b)$. -/
theorem cantorITM_of_mem_Ico {y : ℝ} (hy : y ∈ Ico cantorITMA cantorITMB) :
    cantorITM y = y - cantorITMA :=
  threeBranchITM_of_mem_Ico hy

/-- Right-branch evaluation of `cantorITM` for $b \le y$. -/
theorem cantorITM_of_ge_right {y : ℝ} (hy : cantorITMB ≤ y) :
    cantorITM y = y - cantorITMB :=
  threeBranchITM_of_ge_right cantorITMA_lt_cantorITMB.le hy

private theorem cantorITM_mem_Ico_of_mem_Ico_right {y : ℝ} (hy : y ∈ Ico cantorITMA 1) :
    cantorITM y ∈ Ico 0 cantorITMScale := by
  rw [cantorITMScale_def]
  exact threeBranchITM_mem_Ico_of_mem_Ico_right cantorITMA_lt_cantorITMB.le
    (by rw [← cantorITMScale_def]; exact one_sub_cantorITMB_lt_cantorITMScale) hy

private theorem div_cantorITMScale_mem_Ico {z : ℝ} (hz : z ∈ Ico 0 cantorITMScale) :
    z / cantorITMScale ∈ Ico 0 1 :=
  ⟨div_nonneg hz.1 cantorITMScale_pos.le, (div_lt_one cantorITMScale_pos).mpr hz.2⟩

/-- One-step image inclusion for `cantorITM` on $[0, 1)$. -/
theorem cantorITM_mem_Ico_union_Ico {y : ℝ} (hy : y ∈ Ico 0 1) :
    cantorITM y ∈ Ico 0 cantorITMScale ∪ Ico (1 - cantorITMA) 1 := by
  rw [cantorITMScale_def]
  exact threeBranchITM_mem_Ico_union_Ico cantorITMA_lt_cantorITMB.le
    (by rw [← cantorITMScale_def]; exact one_sub_cantorITMB_lt_cantorITMScale) hy

end CubicParameters

/-! ### Self-similar renormalization and absence of periodic points -/

section Renormalization

/-- One-step entry into $J_1 = [0, b - a)$: every $y \in [0, 1)$ either already lies in
$[0, b - a)$ or maps into $[0, b - a)$ in one step under `cantorITM`. -/
theorem mem_Ico_cantorITMScale_or_cantorITM_mem {y : ℝ} (hy : y ∈ Ico 0 1) :
    y ∈ Ico 0 cantorITMScale ∨ cantorITM y ∈ Ico 0 cantorITMScale := by
  by_cases hyJ : y < cantorITMScale
  · exact Or.inl ⟨hy.1, hyJ⟩
  · right
    have hya : cantorITMA ≤ y :=
      cantorITMA_lt_cantorITMScale.le.trans (not_lt.mp hyJ)
    exact cantorITM_mem_Ico_of_mem_Ico_right ⟨hya, hy.2⟩

/-- First-return step count on $[0, b - a)$ in rescaled coordinate $u \in [0, 1)$: $2$ steps when
$u < b$, and $1$ step when $b \le u$. -/
noncomputable def cantorITMReturnStep (u : ℝ) : ℕ :=
  if u < cantorITMB then 2 else 1

/-- Definitional unfolding of `cantorITMReturnStep`. -/
theorem cantorITMReturnStep_def (u : ℝ) :
    cantorITMReturnStep u = if u < cantorITMB then 2 else 1 := by rfl

/-- Evaluation of `cantorITMReturnStep` when $u < b$. -/
@[simp, grind =]
theorem cantorITMReturnStep_of_lt {u : ℝ} (hu : u < cantorITMB) :
    cantorITMReturnStep u = 2 := by
  simp [cantorITMReturnStep, hu]

/-- Evaluation of `cantorITMReturnStep` when $b \le u$. -/
@[simp, grind =]
theorem cantorITMReturnStep_of_ge {u : ℝ} (hu : cantorITMB ≤ u) :
    cantorITMReturnStep u = 1 := by
  simp [cantorITMReturnStep, not_lt.mpr hu]

/-- Every return step is at least $1$. -/
theorem one_le_cantorITMReturnStep (u : ℝ) : 1 ≤ cantorITMReturnStep u := by
  rw [cantorITMReturnStep_def]
  split_ifs <;> omega

/-- Every return step is at most $2$. -/
theorem cantorITMReturnStep_le_two (u : ℝ) : cantorITMReturnStep u ≤ 2 := by
  rw [cantorITMReturnStep_def]
  split_ifs <;> omega

private theorem cantorITMScale_mul_lt_cantorITMA {u : ℝ} (hub : u < cantorITMB) :
    cantorITMScale * u < cantorITMA := by
  calc cantorITMScale * u < cantorITMScale * cantorITMB :=
        mul_lt_mul_of_pos_left hub cantorITMScale_pos
    _ = cantorITMA := by rw [mul_comm, cantorITMB_mul_cantorITMScale]

/-- For $0 \le u < b$, the first iterate `cantorITM (cantorITMScale * u)` lands in the upper piece
$[1 - a, 1)$. -/
theorem cantorITM_mul_mem_Ico_of_lt {u : ℝ} (hu0 : 0 ≤ u) (hub : u < cantorITMB) :
    cantorITM (cantorITMScale * u) ∈ Ico (1 - cantorITMA) 1 := by
  have hlt_a := cantorITMScale_mul_lt_cantorITMA hub
  have hnonneg : 0 ≤ cantorITMScale * u := mul_nonneg cantorITMScale_pos.le hu0
  rw [cantorITM_of_lt_left hlt_a]
  exact ⟨by linarith, by linarith⟩

/-- For $0 \le u < b$, the first iterate `cantorITM (cantorITMScale * u)` lies outside the base
rescaling interval $[0, b - a)$. -/
theorem cantorITM_mul_notMem_Ico_of_lt {u : ℝ} (hu0 : 0 ≤ u) (hub : u < cantorITMB) :
    cantorITM (cantorITMScale * u) ∉ Ico 0 cantorITMScale := by
  intro hmem
  have hup := cantorITM_mul_mem_Ico_of_lt hu0 hub
  linarith [hmem.2, hup.1, cantorITMScale_lt_one_sub_cantorITMA]

/-- For $u \in [0, 1)$ with $u < b$, the second iterate of `cantorITM` at $\lambda u$ equals
$\lambda \cdot \mathrm{cantorITM}(u)$. -/
theorem cantorITM_iterate_two_mul_of_lt {u : ℝ} (hu : u ∈ Ico 0 1) (hub : u < cantorITMB) :
    cantorITM^[2] (cantorITMScale * u) = cantorITMScale * cantorITM u := by
  have hstep1 : cantorITM (cantorITMScale * u) = cantorITMScale * u + (1 - cantorITMA) :=
    cantorITM_of_lt_left (cantorITMScale_mul_lt_cantorITMA hub)
  change cantorITM (cantorITM (cantorITMScale * u)) = cantorITMScale * cantorITM u
  rw [hstep1]
  have hidA : cantorITMScale * cantorITMA = cantorITMA + cantorITMB - 1 := by
    rw [mul_comm, cantorITMA_mul_cantorITMScale]
  by_cases hua : u < cantorITMA
  · have hlt_b : cantorITMScale * u + (1 - cantorITMA) < cantorITMB := by
      have : cantorITMScale * u < cantorITMScale * cantorITMA :=
        mul_lt_mul_of_pos_left hua cantorITMScale_pos
      linarith
    have hge_a : cantorITMA ≤ cantorITMScale * u + (1 - cantorITMA) := by
      have : 0 ≤ cantorITMScale * u := mul_nonneg cantorITMScale_pos.le hu.1
      linarith [two_mul_cantorITMA_lt_cantorITMB, cantorITMB_lt_one]
    rw [cantorITM_of_mem_Ico ⟨hge_a, hlt_b⟩, cantorITM_of_lt_left hua]
    calc cantorITMScale * u + (1 - cantorITMA) - cantorITMA
        = cantorITMScale * u + cantorITMScale - cantorITMScale * cantorITMA := by
            rw [hidA, cantorITMScale_def]; ring
      _ = cantorITMScale * (u + (1 - cantorITMA)) := by ring
  · have hge_b : cantorITMB ≤ cantorITMScale * u + (1 - cantorITMA) := by
      have : cantorITMScale * cantorITMA ≤ cantorITMScale * u :=
        mul_le_mul_of_nonneg_left (not_lt.mp hua) cantorITMScale_pos.le
      linarith
    rw [cantorITM_of_ge_right hge_b, cantorITM_of_mem_Ico ⟨not_lt.mp hua, hub⟩]
    calc cantorITMScale * u + (1 - cantorITMA) - cantorITMB
        = cantorITMScale * u - cantorITMScale * cantorITMA := by linarith
      _ = cantorITMScale * (u - cantorITMA) := by ring

/-- For $u \in [0, 1)$ with $b \le u$, the first iterate of `cantorITM` at $\lambda u$ equals
$\lambda \cdot \mathrm{cantorITM}(u)$. -/
theorem cantorITM_mul_of_ge {u : ℝ} (hu : u ∈ Ico 0 1) (hub : cantorITMB ≤ u) :
    cantorITM (cantorITMScale * u) = cantorITMScale * cantorITM u := by
  have hge_a : cantorITMA ≤ cantorITMScale * u := by
    calc cantorITMA = cantorITMScale * cantorITMB := by
          rw [mul_comm, cantorITMB_mul_cantorITMScale]
      _ ≤ cantorITMScale * u := mul_le_mul_of_nonneg_left hub cantorITMScale_pos.le
  have hlt_b : cantorITMScale * u < cantorITMB := by
    calc cantorITMScale * u < cantorITMScale * 1 :=
          mul_lt_mul_of_pos_left hu.2 cantorITMScale_pos
      _ = cantorITMB - cantorITMA := by rw [mul_one, cantorITMScale_def]
      _ < cantorITMB := by linarith [cantorITMA_pos]
  rw [cantorITM_of_mem_Ico ⟨hge_a, hlt_b⟩, cantorITM_of_ge_right hub]
  calc cantorITMScale * u - cantorITMA
      = cantorITMScale * u - cantorITMScale * cantorITMB := by
          rw [mul_comm cantorITMScale cantorITMB, cantorITMB_mul_cantorITMScale]
    _ = cantorITMScale * (u - cantorITMB) := by ring

/-- Unified first-return renormalization identity on $[0, 1)$: iterating `cantorITM` at
$\lambda u$ for `cantorITMReturnStep u` steps yields $\lambda \cdot \mathrm{cantorITM}(u)$. -/
theorem cantorITM_iterate_returnStep_mul {u : ℝ} (hu : u ∈ Ico 0 1) :
    cantorITM^[cantorITMReturnStep u] (cantorITMScale * u) = cantorITMScale * cantorITM u := by
  by_cases hub : u < cantorITMB
  · rw [cantorITMReturnStep_of_lt hub]
    exact cantorITM_iterate_two_mul_of_lt hu hub
  · rw [cantorITMReturnStep_of_ge (not_lt.mp hub)]
    exact cantorITM_mul_of_ge hu (not_lt.mp hub)

/-- Cumulative return-step cocycle $\sum_{j=0}^{k-1} \mathrm{cantorITMReturnStep}(T^j u)$ counting
the number of iterates of `cantorITM` corresponding to $k$ first returns to $[0, b - a)$. -/
noncomputable def cantorITMCumSteps : ℕ → ℝ → ℕ
  | 0, _ => 0
  | k + 1, u => cantorITMCumSteps k u + cantorITMReturnStep (cantorITM^[k] u)

/-- Base value of `cantorITMCumSteps` at `0` returns. -/
@[simp, grind =]
theorem cantorITMCumSteps_zero (u : ℝ) : cantorITMCumSteps 0 u = 0 := by rfl

/-- Step recursion for `cantorITMCumSteps` at `k + 1` returns. -/
@[simp, grind =]
theorem cantorITMCumSteps_succ (k : ℕ) (u : ℝ) :
    cantorITMCumSteps (k + 1) u =
      cantorITMCumSteps k u + cantorITMReturnStep (cantorITM^[k] u) := by rfl

/-- Cocycle additivity for `cantorITMCumSteps`. -/
theorem cantorITMCumSteps_add (m k : ℕ) (u : ℝ) :
    cantorITMCumSteps (m + k) u =
      cantorITMCumSteps m u + cantorITMCumSteps k (cantorITM^[m] u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, cantorITMCumSteps_succ, ih, cantorITMCumSteps_succ, Nat.add_assoc,
      Nat.add_comm m k, iterate_add_apply]

/-- Shift-first recursion `cantorITMCumSteps (k + 1) u = r(u) + cantorITMCumSteps k (T u)`. -/
theorem cantorITMCumSteps_succ' (k : ℕ) (u : ℝ) :
    cantorITMCumSteps (k + 1) u =
      cantorITMReturnStep u + cantorITMCumSteps k (cantorITM u) := by
  simpa [Nat.add_comm] using cantorITMCumSteps_add 1 k u

/-- Strict monotonicity of `k ↦ cantorITMCumSteps k u` for every $u \in \mathbb{R}$. -/
theorem strictMono_cantorITMCumSteps (u : ℝ) : StrictMono (fun k ↦ cantorITMCumSteps k u) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [cantorITMCumSteps_succ]
  have := one_le_cantorITMReturnStep (cantorITM^[k] u)
  omega

/-- Lower bound `k ≤ cantorITMCumSteps k u`. -/
theorem le_cantorITMCumSteps (k : ℕ) (u : ℝ) : k ≤ cantorITMCumSteps k u :=
  (strictMono_cantorITMCumSteps u).id_le k

/-- Every block of $2$ return steps on $[0, 1)$ takes at least $3$ original iterates, because
points in $[b, 1)$ immediately map to $[0, 1 - b) \subseteq [0, b)$. -/
theorem three_le_cantorITMCumSteps_two {u : ℝ} (hu : u ∈ Ico 0 1) :
    3 ≤ cantorITMCumSteps 2 u := by
  have hsum : cantorITMCumSteps 2 u =
      cantorITMReturnStep u + cantorITMReturnStep (cantorITM u) := by
    simp [cantorITMCumSteps_succ]
  rw [hsum]
  by_cases hub : u < cantorITMB
  · rw [cantorITMReturnStep_of_lt hub]
    have := one_le_cantorITMReturnStep (cantorITM u)
    omega
  · have hub' : cantorITMB ≤ u := not_lt.mp hub
    rw [cantorITMReturnStep_of_ge hub']
    have hTu_lt : cantorITM u < cantorITMB := by
      rw [cantorITM_of_ge_right hub']
      linarith [hu.2, cantorITMB_bounds.1]
    rw [cantorITMReturnStep_of_lt hTu_lt]

/-- For every $u \in [0, 1)$ and $k \ge 2$, the cumulative step count strictly exceeds $k$. -/
theorem lt_cantorITMCumSteps_of_two_le {u : ℝ} (hu : u ∈ Ico 0 1) {k : ℕ} (hk : 2 ≤ k) :
    k < cantorITMCumSteps k u := by
  have hk_eq : k = 2 + (k - 2) := by omega
  rw [hk_eq, cantorITMCumSteps_add]
  have h2 := three_le_cantorITMCumSteps_two hu
  have hrem := le_cantorITMCumSteps (k - 2) (cantorITM^[2] u)
  omega

/-- Exact multi-step renormalization correspondence: for every $u \in [0, 1)$ and
$k \in \mathbb{N}$, the `cantorITMCumSteps k u`-th iterate of `cantorITM` at $\lambda u$ equals
$\lambda \cdot \mathrm{cantorITM}^{[k]}(u)$. -/
theorem cantorITM_iterate_cantorITMCumSteps {u : ℝ} (hu : u ∈ Ico 0 1) (k : ℕ) :
    cantorITM^[cantorITMCumSteps k u] (cantorITMScale * u) =
      cantorITMScale * cantorITM^[k] u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cantorITMCumSteps_succ, Nat.add_comm, iterate_add_apply, ih,
      cantorITM_iterate_returnStep_mul (mapsTo_iterate_cantorITM_Ico k hu), iterate_succ_apply']

/-- Exact characterization of return times to $J_1 = [0, b - a)$: for $u \in [0, 1)$, the $n$-th
iterate of $\lambda u$ lies in $[0, b - a)$ if and only if $n = \mathrm{cantorITMCumSteps}(k, u)$
for some $k \in \mathbb{N}$. -/
theorem cantorITM_iterate_mem_Ico_cantorITMScale_iff {u : ℝ} (hu : u ∈ Ico 0 1) (n : ℕ) :
    cantorITM^[n] (cantorITMScale * u) ∈ Ico 0 cantorITMScale ↔
      ∃ k : ℕ, n = cantorITMCumSteps k u := by
  constructor
  · revert u
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu hmem
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨0, rfl⟩
      · by_cases hub : u < cantorITMB
        · rcases eq_or_ne n 1 with rfl | hn1
          · exact absurd hmem (cantorITM_mul_notMem_Ico_of_lt hu.1 hub)
          · have hn2 : 2 ≤ n := by omega
            have hrewrite : cantorITM^[n] (cantorITMScale * u) =
                cantorITM^[n - 2] (cantorITMScale * cantorITM u) := by
              conv_lhs => rw [show n = (n - 2) + 2 by omega]
              rw [iterate_add_apply, cantorITM_iterate_two_mul_of_lt hu hub]
            rw [hrewrite] at hmem
            obtain ⟨k', hk'⟩ := ih (n - 2) (by omega) (mapsTo_cantorITM_Ico hu) hmem
            refine ⟨k' + 1, ?_⟩
            rw [cantorITMCumSteps_succ', cantorITMReturnStep_of_lt hub]
            omega
        · have hub' : cantorITMB ≤ u := not_lt.mp hub
          have hrewrite : cantorITM^[n] (cantorITMScale * u) =
              cantorITM^[n - 1] (cantorITMScale * cantorITM u) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [iterate_add_apply]
            change cantorITM^[n - 1] (cantorITM (cantorITMScale * u)) = _
            rw [cantorITM_mul_of_ge hu hub']
          rw [hrewrite] at hmem
          obtain ⟨k', hk'⟩ := ih (n - 1) (by omega) (mapsTo_cantorITM_Ico hu) hmem
          refine ⟨k' + 1, ?_⟩
          rw [cantorITMCumSteps_succ', cantorITMReturnStep_of_ge hub']
          omega
  · rintro ⟨k, rfl⟩
    rw [cantorITM_iterate_cantorITMCumSteps hu k]
    have hTk := mapsTo_iterate_cantorITM_Ico k hu
    exact ⟨mul_nonneg cantorITMScale_pos.le hTk.1,
      by simpa using mul_lt_mul_of_pos_left hTk.2 cantorITMScale_pos⟩

/-- The self-similar Cantor interval translation mapping `cantorITM` has no periodic points of any
period $n \ge 1$ on $[0, 1)$. -/
theorem not_isPeriodicPt_cantorITM {y : ℝ} (hy : y ∈ Ico 0 1) {n : ℕ} (hn : 1 ≤ n) :
    cantorITM^[n] y ≠ y := by
  revert y
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hper
    have hexJ : ∃ z ∈ Ico 0 cantorITMScale, cantorITM^[n] z = z := by
      rcases mem_Ico_cantorITMScale_or_cantorITM_mem hy with hyJ | hTyJ
      · exact ⟨y, hyJ, hper⟩
      · refine ⟨cantorITM y, hTyJ, ?_⟩
        rw [← iterate_succ_apply, iterate_succ_apply', hper]
    obtain ⟨z, hzJ, hzper⟩ := hexJ
    let u : ℝ := z / cantorITMScale
    have hu : u ∈ Ico 0 1 := div_cantorITMScale_mem_Ico hzJ
    have hzu : cantorITMScale * u = z := mul_div_cancel₀ z cantorITMScale_pos.ne'
    have hmem : cantorITM^[n] (cantorITMScale * u) ∈ Ico 0 cantorITMScale := by
      rwa [hzu, hzper]
    obtain ⟨k, rfl⟩ := (cantorITM_iterate_mem_Ico_cantorITMScale_iff hu n).mp hmem
    have hu_per : cantorITM^[k] u = u := by
      have hmul : cantorITMScale * cantorITM^[k] u = cantorITMScale * u := by
        rw [← cantorITM_iterate_cantorITMCumSteps hu k, hzu, hzper]
      exact mul_left_cancel₀ cantorITMScale_pos.ne' hmul
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hn
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact cantorITM_ne_self u hu_per
      · have hk2 : 2 ≤ k := by omega
        have hlt : k < cantorITMCumSteps k u := lt_cantorITMCumSteps_of_two_le hu hk2
        exact ih k hlt (by omega) hu hu_per

end Renormalization

/-! ### Nowhere-dense $\omega$-limit sets of `cantorITM` -/

section OmegaLimit

/-- Shifting an initial point by one iterate of `cantorITM` leaves its forward $\omega$-limit set
unchanged. -/
theorem omegaLimit_cantorITM_singleton_apply (y₀ : ℝ) :
    omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {cantorITM y₀} =
      omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀} := by
  apply Subset.antisymm
  · have hsub :
        omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {cantorITM y₀} =
          omegaLimit atTop (fun n (y : ℝ) ↦ cantorITM^[n + 1] y) {y₀} := by
      have : {cantorITM y₀} = cantorITM '' {y₀} := (image_singleton).symm
      rw [this, omegaLimit_image_eq]
      simp_rw [← iterate_succ_apply]
    rw [hsub]
    exact omegaLimit_subset_of_tendsto (fun n y ↦ cantorITM^[n] y) {y₀}
      (tendsto_add_atTop_nat 1)
  · have hev : ∀ᶠ n in (atTop : Filter ℕ),
        EqOn (id ∘ fun y ↦ cantorITM^[n] y)
          ((fun y ↦ cantorITM^[n - 1] (cantorITM y)) ∘ id) {y₀} := by
      filter_upwards [Ici_mem_atTop 1] with n hn y _
      rw [mem_Ici] at hn
      simp only [comp_apply, id_eq]
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [iterate_succ_apply]
    have h1 : MapsTo id
        (omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀})
        (omegaLimit atTop (fun n y ↦ cantorITM^[n - 1] (cantorITM y)) {y₀}) :=
      mapsTo_omegaLimit' {y₀} (mapsTo_id _) hev continuous_id
    have htend : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun n hn ↦ by omega⟩
    have h2 : omegaLimit atTop (fun n y ↦ cantorITM^[n - 1] (cantorITM y)) {y₀} ⊆
        omegaLimit atTop (fun n y ↦ cantorITM^[n] (cantorITM y)) {y₀} :=
      omegaLimit_subset_of_tendsto (fun n y ↦ cantorITM^[n] (cantorITM y)) {y₀} htend
    have h3 : omegaLimit atTop (fun n y ↦ cantorITM^[n] (cantorITM y)) {y₀} =
        omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {cantorITM y₀} := by
      rw [← omegaLimit_image_eq, image_singleton]
    intro x hx
    exact h3 ▸ h2 (h1 hx)

/-- For every $y_0 \in [0, 1)$, the forward $\omega$-limit set of $y_0$ under `cantorITM` is
nonempty. -/
theorem nonempty_omegaLimit_cantorITM {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 1) :
    (omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀}).Nonempty := by
  refine nonempty_omegaLimit_of_isCompact_absorbing (c := Icc (0 : ℝ) 1) atTop
    (fun n y ↦ cantorITM^[n] y) {y₀} isCompact_Icc
    ⟨univ, univ_mem, closure_minimal ?_ isClosed_Icc⟩ (singleton_nonempty y₀)
  rintro _ ⟨n, -, y, hy_eq, rfl⟩
  rw [mem_singleton_iff.mp hy_eq]
  exact Ico_subset_Icc_self (mapsTo_iterate_cantorITM_Ico n hy₀)

/-- For every $y_0 \in [0, 1)$, the forward $\omega$-limit set of $y_0$ under `cantorITM` is
contained in the disjoint union $[0, b - a] \cup [1 - a, 1]$. -/
theorem omegaLimit_cantorITM_subset_Icc_union_Icc {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 1) :
    omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀} ⊆
      Icc 0 cantorITMScale ∪ Icc (1 - cantorITMA) 1 := by
  refine (omegaLimit_subset_closure_image2 atTop (fun n y ↦ cantorITM^[n] y) {y₀}
    (Ici_mem_atTop 1)).trans (closure_minimal ?_ (isClosed_Icc.union isClosed_Icc))
  rintro _ ⟨n, hn, y, hy_eq, rfl⟩
  rw [mem_singleton_iff.mp hy_eq]
  rw [mem_Ici] at hn
  have hstep : cantorITM^[n] y₀ = cantorITM (cantorITM^[n - 1] y₀) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [iterate_succ_apply']
  dsimp only
  rw [hstep]
  rcases cantorITM_mem_Ico_union_Ico (mapsTo_iterate_cantorITM_Ico (n - 1) hy₀) with hL | hR
  · exact Or.inl (Ico_subset_Icc_self hL)
  · exact Or.inr (Ico_subset_Icc_self hR)

/-- Rescaling property of $\omega$-limits on the lower piece: if $u_0 \in [0, 1)$ and $z < \lambda$
belongs to $\omega(\lambda u_0)$, then $z / \lambda$ belongs to $\omega(u_0)$. -/
theorem div_cantorITMScale_mem_omegaLimit_cantorITM {u₀ z : ℝ} (hu₀ : u₀ ∈ Ico 0 1)
    (hz : z ∈ omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {cantorITMScale * u₀})
    (hz_lt : z < cantorITMScale) :
    z / cantorITMScale ∈ omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {u₀} := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hz ⊢
  simp_rw [frequently_atTop] at hz ⊢
  intro V hV K
  have hcont : Continuous (fun x : ℝ ↦ x / cantorITMScale) := continuous_id.div_const _
  have hW : {x : ℝ | x / cantorITMScale ∈ V} ∩ Iio cantorITMScale ∈ 𝓝 z :=
    inter_mem (hcont.continuousAt.preimage_mem_nhds hV) (Iio_mem_nhds hz_lt)
  obtain ⟨n, hn_ge, hnV, hn_lt⟩ := hz _ hW (cantorITMCumSteps K u₀)
  have hu₀_sc : cantorITMScale * u₀ ∈ Ico 0 1 :=
    ⟨mul_nonneg cantorITMScale_pos.le hu₀.1,
      (mul_lt_mul_of_pos_left hu₀.2 cantorITMScale_pos).trans
        (by linarith [cantorITMScale_lt_half])⟩
  have hn_nonneg : 0 ≤ cantorITM^[n] (cantorITMScale * u₀) :=
    (mapsTo_iterate_cantorITM_Ico n hu₀_sc).1
  obtain ⟨k, rfl⟩ := (cantorITM_iterate_mem_Ico_cantorITMScale_iff hu₀ n).mp ⟨hn_nonneg, hn_lt⟩
  have hk_ge : K ≤ k := (strictMono_cantorITMCumSteps u₀).le_iff_le.mp hn_ge
  refine ⟨k, hk_ge, ?_⟩
  rw [mem_ofPred_eq, cantorITM_iterate_cantorITMCumSteps hu₀ k,
    mul_div_cancel_left₀ _ cantorITMScale_pos.ne'] at hnV
  exact hnV

/-- Pullback property of $\omega$-limits on the upper piece: if $y_0 \in [0, 1)$ and $z > \lambda$
belongs to $\omega(y_0)$, then $z - (1 - a)$ also belongs to $\omega(y_0)$. -/
theorem sub_one_sub_cantorITMA_mem_omegaLimit_cantorITM {y₀ z : ℝ} (hy₀ : y₀ ∈ Ico 0 1)
    (hz : z ∈ omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀}) (hz_gt : cantorITMScale < z) :
    z - (1 - cantorITMA) ∈ omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀} := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hz ⊢
  simp_rw [frequently_atTop] at hz ⊢
  intro V hV M
  have hcont : Continuous (fun x : ℝ ↦ x - (1 - cantorITMA)) := continuous_id.sub continuous_const
  have hW : {x : ℝ | x - (1 - cantorITMA) ∈ V} ∩ Ioi cantorITMScale ∈ 𝓝 z :=
    inter_mem (hcont.continuousAt.preimage_mem_nhds hV) (Ioi_mem_nhds hz_gt)
  obtain ⟨n, hn_ge, hnV, hn_gt⟩ := hz _ hW (M + 1)
  have hstep : cantorITM^[n] y₀ = cantorITM (cantorITM^[n - 1] y₀) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [iterate_succ_apply']
  have hprev_mem : cantorITM^[n - 1] y₀ ∈ Ico 0 1 := mapsTo_iterate_cantorITM_Ico (n - 1) hy₀
  have hlt_a : cantorITM^[n - 1] y₀ < cantorITMA := by
    by_contra hge_a
    have hin : cantorITM (cantorITM^[n - 1] y₀) ∈ Ico 0 cantorITMScale :=
      cantorITM_mem_Ico_of_mem_Ico_right ⟨not_lt.mp hge_a, hprev_mem.2⟩
    rw [← hstep] at hin
    exact not_lt.mpr hin.2.le hn_gt
  rw [mem_ofPred_eq, hstep, cantorITM_of_lt_left hlt_a] at hnV
  refine ⟨n - 1, by omega, ?_⟩
  simpa using hnV

private theorem Ioo_subset_Icc_bounds {u v c d : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ Icc c d) :
    c ≤ u ∧ v ≤ d :=
  (Icc_subset_Icc_iff huv.le).mp
    (by simpa [closure_Ioo huv.ne] using closure_minimal hsub isClosed_Icc)

private theorem Ioo_subset_disjoint_Icc_cases {u v p q : ℝ} (huv : u < v) (hpq : p < q)
    (hsub : Ioo u v ⊆ Icc 0 p ∪ Icc q 1) : v ≤ p ∨ q ≤ u := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hpv, huq⟩
  have hlt : max u p < min v q := max_lt (lt_min huv huq) (lt_min hpv hpq)
  have hxIoo : (max u p + min v q) / 2 ∈ Ioo u v :=
    ⟨by linarith [le_max_left u p], by linarith [min_le_left v q]⟩
  have hpx : p < (max u p + min v q) / 2 := by linarith [le_max_right u p]
  have hxq : (max u p + min v q) / 2 < q := by linarith [min_le_right v q]
  rcases hsub hxIoo with hxL | hxR
  · linarith [hxL.2]
  · linarith [hxR.1]

private theorem exists_Ioo_subset_omegaLimit_cantorITM_le_scale {y a' b' : ℝ} (hy : y ∈ Ico 0 1)
    (ha'b' : a' < b') (hsub : Ioo a' b' ⊆ omegaLimit atTop (fun n x ↦ cantorITM^[n] x) {y}) :
    ∃ u₁ v₁ : ℝ, u₁ < v₁ ∧ v₁ - u₁ = b' - a' ∧ v₁ ≤ cantorITMScale ∧
      Ioo u₁ v₁ ⊆ omegaLimit atTop (fun n x ↦ cantorITM^[n] x) {y} := by
  have hpieces : Ioo a' b' ⊆ Icc 0 cantorITMScale ∪ Icc (1 - cantorITMA) 1 :=
    hsub.trans (omegaLimit_cantorITM_subset_Icc_union_Icc hy)
  rcases Ioo_subset_disjoint_Icc_cases ha'b' cantorITMScale_lt_one_sub_cantorITMA hpieces with
    hb'_le | ha'_ge
  · exact ⟨a', b', ha'b', rfl, hb'_le, hsub⟩
  · refine ⟨a' - (1 - cantorITMA), b' - (1 - cantorITMA), by linarith, by linarith, ?_, ?_⟩
    · have hb'1 : b' ≤ 1 := by
        have hIcc : Ioo a' b' ⊆ Icc (1 - cantorITMA) 1 := fun x hx ↦ by
          rcases hpieces hx with hxL | hxR
          · exfalso
            linarith [hx.1, hxL.2, cantorITMScale_lt_one_sub_cantorITMA]
          · exact hxR
        exact (Ioo_subset_Icc_bounds ha'b' hIcc).2
      linarith [cantorITMA_lt_cantorITMScale]
    · intro x hx
      have hx' : x + (1 - cantorITMA) ∈ Ioo a' b' := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hgt : cantorITMScale < x + (1 - cantorITMA) := by
        linarith [hx'.1, cantorITMScale_lt_one_sub_cantorITMA]
      have hmem := sub_one_sub_cantorITMA_mem_omegaLimit_cantorITM hy (hsub hx') hgt
      simpa using hmem

private theorem exists_omegaLimit_cantorITM_eq_scale {y : ℝ} (hy : y ∈ Ico 0 1) :
    ∃ u₀ ∈ Ico 0 1,
      omegaLimit atTop (fun n x ↦ cantorITM^[n] x) {y} =
        omegaLimit atTop (fun n x ↦ cantorITM^[n] x) {cantorITMScale * u₀} := by
  rcases mem_Ico_cantorITMScale_or_cantorITM_mem hy with hyJ | hTyJ
  · refine ⟨y / cantorITMScale, div_cantorITMScale_mem_Ico hyJ, ?_⟩
    rw [mul_div_cancel₀ _ cantorITMScale_pos.ne']
  · refine ⟨cantorITM y / cantorITMScale, div_cantorITMScale_mem_Ico hTyJ, ?_⟩
    rw [mul_div_cancel₀ _ cantorITMScale_pos.ne', omegaLimit_cantorITM_singleton_apply]

/-- For every $y_0 \in [0, 1)$, the forward $\omega$-limit set of $y_0$ under `cantorITM` contains
no nonempty open interval $(u, v)$. -/
theorem not_Ioo_subset_omegaLimit_cantorITM {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 1) {u v : ℝ}
    (huv : u < v) :
    ¬ Ioo u v ⊆ omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀} := by
  intro hsub₀
  -- Step 1: Take the supremum `S > 0` of widths of open intervals contained in some `ω(y)`.
  let W : Set ℝ := {d : ℝ | ∃ y ∈ Ico 0 1, ∃ a' b' : ℝ, a' < b' ∧ d = b' - a' ∧
    Ioo a' b' ⊆ omegaLimit atTop (fun n x ↦ cantorITM^[n] x) {y}}
  have hW_nonempty : W.Nonempty := ⟨v - u, y₀, hy₀, u, v, huv, rfl, hsub₀⟩
  have hW_bdd : BddAbove W := by
    refine ⟨1, ?_⟩
    rintro d ⟨y, hy, a', b', ha'b', rfl, hsub⟩
    have hIcc : Ioo a' b' ⊆ Icc 0 1 := by
      intro x hx
      rcases omegaLimit_cantorITM_subset_Icc_union_Icc hy (hsub hx) with hxL | hxR
      · exact ⟨hxL.1, hxL.2.trans (by linarith [cantorITMScale_lt_half])⟩
      · exact ⟨(by linarith [cantorITMA_bounds.2] : (0 : ℝ) ≤ 1 - cantorITMA).trans hxR.1, hxR.2⟩
    have hbds := Ioo_subset_Icc_bounds ha'b' hIcc
    linarith
  let S : ℝ := sSup W
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (sub_pos.mpr huv) (le_csSup hW_bdd ⟨y₀, hy₀, u, v, huv, rfl, hsub₀⟩)
  have hscale_lt : cantorITMScale * S < S := by nlinarith [cantorITMScale_lt_half]
  -- Step 2: Pick an interval of width `d > λ * S` and pull it back below `λ`.
  obtain ⟨d, ⟨y, hy, a', b', ha'b', hd_eq, hsub⟩, hd_gt⟩ :=
    (lt_csSup_iff hW_bdd hW_nonempty).mp hscale_lt
  obtain ⟨u₁, v₁, hu₁v₁, hwidth₁, hv₁_le, hsub₁⟩ :=
    exists_Ioo_subset_omegaLimit_cantorITM_le_scale hy ha'b' hsub
  -- Step 3: Align the base orbit to `λ * u₀` and rescale `(u₁, v₁)` by `1 / λ`.
  obtain ⟨u₀, hu₀, hω_eq⟩ := exists_omegaLimit_cantorITM_eq_scale hy
  rw [hω_eq] at hsub₁
  let u₂ := u₁ / cantorITMScale
  let v₂ := v₁ / cantorITMScale
  have hu₂v₂ : u₂ < v₂ := div_lt_div_of_pos_right hu₁v₁ cantorITMScale_pos
  have hsub₂ : Ioo u₂ v₂ ⊆ omegaLimit atTop (fun n x ↦ cantorITM^[n] x) {u₀} := by
    intro w hw
    have hzw : cantorITMScale * w ∈ Ioo u₁ v₁ := by
      constructor
      · have := mul_lt_mul_of_pos_left hw.1 cantorITMScale_pos
        rwa [mul_div_cancel₀ _ cantorITMScale_pos.ne'] at this
      · have := mul_lt_mul_of_pos_left hw.2 cantorITMScale_pos
        rwa [mul_div_cancel₀ _ cantorITMScale_pos.ne'] at this
    have hz_lt : cantorITMScale * w < cantorITMScale := hzw.2.trans_le hv₁_le
    have hmem := div_cantorITMScale_mem_omegaLimit_cantorITM hu₀ (hsub₁ hzw) hz_lt
    rwa [mul_div_cancel_left₀ _ cantorITMScale_pos.ne'] at hmem
  -- Step 4: The rescaled width `d / λ ∈ W` contradicts `d > λ * S`.
  have hv₂u₂_le : v₂ - u₂ ≤ S := le_csSup hW_bdd ⟨u₀, hu₀, u₂, v₂, hu₂v₂, rfl, hsub₂⟩
  have hd_le : d ≤ cantorITMScale * S := by
    have hmul := mul_le_mul_of_nonneg_left hv₂u₂_le cantorITMScale_pos.le
    have hcalc : cantorITMScale * (v₂ - u₂) = d := by
      calc cantorITMScale * (v₁ / cantorITMScale - u₁ / cantorITMScale)
          = cantorITMScale * (v₁ / cantorITMScale) - cantorITMScale * (u₁ / cantorITMScale) := by
              ring
        _ = v₁ - u₁ := by
              rw [mul_div_cancel₀ _ cantorITMScale_pos.ne',
                mul_div_cancel₀ _ cantorITMScale_pos.ne']
        _ = d := hwidth₁.trans hd_eq.symm
    rwa [hcalc] at hmul
  linarith

/-- For every $y_0 \in [0, 1)$, the forward $\omega$-limit set of $y_0$ under `cantorITM` has empty
interior. -/
theorem interior_omegaLimit_cantorITM_eq_empty {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 1) :
    interior (omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀}) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  rw [Real.ball_eq_Ioo] at hball
  exact not_Ioo_subset_omegaLimit_cantorITM hy₀ (by linarith : x - ε < x + ε)
    (hball.trans interior_subset)

/-- For every $y_0 \in [0, 1)$, the closure of the forward $\omega$-limit set of $y_0$ under
`cantorITM` has empty interior, establishing nowhere density in $\mathbb{R}$. -/
theorem interior_closure_omegaLimit_cantorITM_eq_empty {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 1) :
    interior (closure (omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀})) = ∅ := by
  rw [(isClosed_omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {y₀}).closure_eq]
  exact interior_omegaLimit_cantorITM_eq_empty hy₀

end OmegaLimit

-- Sanity check verifying `cantorITM` at `0 ∈ [0, 1)` has a nonempty, nowhere-dense ω-limit set
-- and no periodic orbit.
example :
    (omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {(0 : ℝ)}).Nonempty ∧
      interior (closure (omegaLimit atTop (fun n y ↦ cantorITM^[n] y) {(0 : ℝ)})) = ∅ ∧
      ∀ n : ℕ, 1 ≤ n → cantorITM^[n] 0 ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  exact ⟨nonempty_omegaLimit_cantorITM h0, interior_closure_omegaLimit_cantorITM_eq_empty h0,
    fun _ hn ↦ not_isPeriodicPt_cantorITM h0 hn⟩

end PaperLib.Dynamics
