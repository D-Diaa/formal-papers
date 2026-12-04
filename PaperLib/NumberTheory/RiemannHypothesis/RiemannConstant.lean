module

public import PaperLib.NumberTheory.RiemannHypothesis.Quasi

import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Riemann Constant and the Anti-Riemann Hypothesis

This module defines the supremum of real parts of nontrivial zeros of the Riemann zeta function,
$\Theta := \sup \{ \mathrm{Re}(s) : 0 < \mathrm{Re}(s) < 1,\ \zeta(s) = 0 \}$
(`RiemannZeta.riemannConstant`), together with the extreme boundary predicate
`RiemannZeta.AntiRiemannHypothesis` asserting $\Theta = 1$.

Every theorem in this module is proved unconditionally under standard Lean axioms. In particular,
Hardy's theorem on critical-line zeros (`exists_gt_riemannZeta_criticalLine_zero`) and the
de la Vallée Poussin–Hadamard nonvanishing on $\mathrm{Re}(s) \ge 1$
(`riemannZeta_ne_zero_of_one_le_re`) localize $\Theta \in [1/2, 1]$ and show that $\Theta$ also
equals the supremum of $\mathrm{Re}(s)$ over all zeros of $\zeta(s)$ (trivial and nontrivial alike)
as well as the infimum of all abscissae $\beta$ satisfying `QuasiRiemannHypothesis β`.

## Main declarations

- `RiemannZeta.criticalStripZeroReSet`, `RiemannZeta.criticalStripZeroReSet_def`,
  `RiemannZeta.mem_criticalStripZeroReSet_iff`: set of real parts of critical-strip zeros of
  $\zeta(s)$ and its membership API.
- `RiemannZeta.riemannConstant`, `RiemannZeta.riemannConstant_def`: the Riemann constant
  $\Theta = \sup \mathrm{criticalStripZeroReSet}$.
- `RiemannZeta.AntiRiemannHypothesis`, `RiemannZeta.antiRiemannHypothesis_def`,
  `RiemannZeta.antiRiemannHypothesis_iff`: the extreme-abscissa predicate $\Theta = 1$.
- `RiemannZeta.half_mem_criticalStripZeroReSet`, `RiemannZeta.criticalStripZeroReSet_nonempty`,
  `RiemannZeta.bddAbove_criticalStripZeroReSet`, `RiemannZeta.half_le_riemannConstant`,
  `RiemannZeta.riemannConstant_le_one`, `RiemannZeta.riemannConstant_mem_Icc`,
  `RiemannZeta.re_le_riemannConstant_of_zero`, `RiemannZeta.riemannConstant_eq_sSup_all_zeros`:
  unconditional localization $\Theta \in [1/2, 1]$, universal upper bound on $\mathrm{Re}(s)$ for
  all zeros of $\zeta$, and equality with the supremum over all zeros.
- `RiemannZeta.riemannConstant_le_iff_quasiRiemannHypothesis`,
  `RiemannZeta.riemannConstant_eq_half_iff_riemannHypothesis`,
  `RiemannZeta.riemannConstant_eq_sInf_quasiRiemannHypothesis`: characterizations of
  `QuasiRiemannHypothesis β`, `RiemannHypothesis`, and $\Theta$ as the infimum of admissible
  quasi-Riemann abscissae.
- `RiemannZeta.antiRiemannHypothesis_iff_forall_lt_one`,
  `RiemannZeta.antiRiemannHypothesis_iff_not_quasiRiemannHypothesis`,
  `RiemannZeta.riemannHypothesis_not_antiRiemannHypothesis`,
  `RiemannZeta.antiRiemannHypothesis_not_riemannHypothesis`: zero-density characterization of
  `AntiRiemannHypothesis` and mutual exclusion with `RiemannHypothesis`.
-/

public section

namespace RiemannZeta

open Complex

/-! ### 1. Definitions and Unfolding API -/

/-- The set of real parts of zeros of the Riemann zeta function $\zeta(s)$ lying in the open
critical strip $0 < \mathrm{Re}(s) < 1$. -/
def criticalStripZeroReSet : Set ℝ :=
  {x : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 ∧ s.re = x}

/-- Definitional equality for `RiemannZeta.criticalStripZeroReSet`. -/
lemma criticalStripZeroReSet_def :
    criticalStripZeroReSet =
      {x : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 ∧ s.re = x} := by
  rfl

/-- Membership characterization for `RiemannZeta.criticalStripZeroReSet`. -/
@[simp, grind =]
lemma mem_criticalStripZeroReSet_iff {x : ℝ} :
    x ∈ criticalStripZeroReSet ↔
      ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 ∧ s.re = x :=
  Iff.rfl

/-- The **Riemann constant** $\Theta := \sup \{ \mathrm{Re}(s) : 0 < \mathrm{Re}(s) < 1,\
\zeta(s) = 0 \}$, measuring the supremum of real parts of nontrivial zeros of the Riemann zeta
function. -/
noncomputable def riemannConstant : ℝ :=
  sSup criticalStripZeroReSet

/-- Definitional equality for `RiemannZeta.riemannConstant`. -/
lemma riemannConstant_def : riemannConstant = sSup criticalStripZeroReSet := by
  rfl

/-- The **Anti-Riemann Hypothesis**: the extreme boundary assertion $\Theta = 1$ that nontrivial
zeros of $\zeta(s)$ approach the line $\mathrm{Re}(s) = 1$ arbitrarily closely. -/
def AntiRiemannHypothesis : Prop :=
  riemannConstant = 1

/-- Definitional equality for `RiemannZeta.AntiRiemannHypothesis`. -/
lemma antiRiemannHypothesis_def : AntiRiemannHypothesis = (riemannConstant = 1) := by
  rfl

/-- Unfolding equivalence for `RiemannZeta.AntiRiemannHypothesis`. -/
theorem antiRiemannHypothesis_iff : AntiRiemannHypothesis ↔ riemannConstant = 1 :=
  Iff.rfl

/-! ### 2. Unconditional Bounds and All-Zeros Supremum -/

/-- By Hardy's theorem, the critical-line abscissa $1 / 2$ belongs to
`RiemannZeta.criticalStripZeroReSet`. -/
theorem half_mem_criticalStripZeroReSet : (1 / 2 : ℝ) ∈ criticalStripZeroReSet := by
  obtain ⟨t, -, ht⟩ := exists_gt_riemannZeta_criticalLine_zero 0
  refine ⟨1 / 2 + (t : ℂ) * I, ?_, ?_, ht, ?_⟩
  · simp
  · simp; norm_num
  · simp

/-- The set `RiemannZeta.criticalStripZeroReSet` of real parts of critical-strip zeros is
nonempty. -/
theorem criticalStripZeroReSet_nonempty : criticalStripZeroReSet.Nonempty :=
  ⟨1 / 2, half_mem_criticalStripZeroReSet⟩

/-- The set `RiemannZeta.criticalStripZeroReSet` is bounded above (by $1$). -/
theorem bddAbove_criticalStripZeroReSet : BddAbove criticalStripZeroReSet :=
  ⟨1, fun _ hx ↦ by
    obtain ⟨_, _, hs₁, _, rfl⟩ := hx
    exact hs₁.le⟩

/-- Unconditional lower bound $1 / 2 \le \Theta$ on the Riemann constant. -/
theorem half_le_riemannConstant : (1 / 2 : ℝ) ≤ riemannConstant :=
  le_csSup bddAbove_criticalStripZeroReSet half_mem_criticalStripZeroReSet

/-- Unconditional upper bound $\Theta \le 1$ on the Riemann constant. -/
theorem riemannConstant_le_one : riemannConstant ≤ 1 :=
  csSup_le criticalStripZeroReSet_nonempty fun _ hx ↦ by
    obtain ⟨_, _, hs₁, _, rfl⟩ := hx
    exact hs₁.le

/-- Unconditional localization $\Theta \in [1 / 2, 1]$ of the Riemann constant. -/
theorem riemannConstant_mem_Icc : riemannConstant ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨half_le_riemannConstant, riemannConstant_le_one⟩

/-- Every zero $s \in \mathbb{C}$ of $\zeta(s)$ (trivial or nontrivial) satisfies
$\mathrm{Re}(s) \le \Theta$. -/
theorem re_le_riemannConstant_of_zero {s : ℂ} (hs : riemannZeta s = 0) :
    s.re ≤ riemannConstant := by
  by_cases hs₀ : 0 < s.re
  · have hs₁ : s.re < 1 := by
      by_contra hle
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hle) hs
    exact le_csSup bddAbove_criticalStripZeroReSet ⟨s, hs₀, hs₁, hs, rfl⟩
  · have hle₀ : s.re ≤ 0 := not_lt.mp hs₀
    linarith [half_le_riemannConstant]

/-- The Riemann constant $\Theta$ equals the supremum of real parts over all zeros of $\zeta(s)$
(including trivial zeros). -/
theorem riemannConstant_eq_sSup_all_zeros :
    riemannConstant = sSup {x : ℝ | ∃ s : ℂ, riemannZeta s = 0 ∧ s.re = x} := by
  let S : Set ℝ := {x : ℝ | ∃ s : ℂ, riemannZeta s = 0 ∧ s.re = x}
  have hsub : criticalStripZeroReSet ⊆ S := fun _ ⟨s, _, _, hζ, hre⟩ ↦ ⟨s, hζ, hre⟩
  have hS_ne : S.Nonempty := criticalStripZeroReSet_nonempty.mono hsub
  have hS_bdd : BddAbove S := ⟨riemannConstant, fun _ ⟨s, hζ, hre⟩ ↦
    hre ▸ re_le_riemannConstant_of_zero hζ⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup hS_bdd criticalStripZeroReSet_nonempty hsub
  · exact csSup_le hS_ne fun _ ⟨s, hζ, hre⟩ ↦ hre ▸ re_le_riemannConstant_of_zero hζ

/-! ### 3. Characterizations via Quasi-Riemann and Riemann Hypotheses -/

/-- For every real abscissa $\beta$, $\Theta \le \beta$ holds if and only if
`QuasiRiemannHypothesis β` holds. -/
theorem riemannConstant_le_iff_quasiRiemannHypothesis {β : ℝ} :
    riemannConstant ≤ β ↔ QuasiRiemannHypothesis β := by
  refine ⟨fun h s hs₀ hs₁ hζ ↦ (re_le_riemannConstant_of_zero hζ).trans h, fun h ↦ ?_⟩
  exact csSup_le criticalStripZeroReSet_nonempty fun _ ⟨s, hs₀, hs₁, hζ, hre⟩ ↦
    hre ▸ h.re_le hs₀ hs₁ hζ

/-- The equality $\Theta = 1 / 2$ is equivalent to Mathlib's `RiemannHypothesis`. -/
theorem riemannConstant_eq_half_iff_riemannHypothesis :
    riemannConstant = 1 / 2 ↔ RiemannHypothesis := by
  rw [← quasiRiemannHypothesis_half_iff, ← riemannConstant_le_iff_quasiRiemannHypothesis]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h half_le_riemannConstant⟩

/-- The Riemann constant $\Theta$ equals the infimum of all real abscissae $\beta$ satisfying
`QuasiRiemannHypothesis β`. -/
theorem riemannConstant_eq_sInf_quasiRiemannHypothesis :
    riemannConstant = sInf {β : ℝ | QuasiRiemannHypothesis β} := by
  let Q : Set ℝ := {β : ℝ | QuasiRiemannHypothesis β}
  have hQ_ne : Q.Nonempty := ⟨1, quasiRiemannHypothesis_one⟩
  have hQ_bdd : BddBelow Q := ⟨riemannConstant, fun _ hβ ↦
    riemannConstant_le_iff_quasiRiemannHypothesis.mpr hβ⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf hQ_ne fun _ hβ ↦ riemannConstant_le_iff_quasiRiemannHypothesis.mpr hβ
  · exact csInf_le hQ_bdd (riemannConstant_le_iff_quasiRiemannHypothesis.mp le_rfl)

/-! ### 4. Characterizations of the Anti-Riemann Hypothesis -/

/-- `AntiRiemannHypothesis` holds if and only if for every $\beta < 1$ there exists a zero $s$ of
$\zeta(s)$ with $\beta < \mathrm{Re}(s) < 1$. -/
theorem antiRiemannHypothesis_iff_forall_lt_one :
    AntiRiemannHypothesis ↔
      ∀ β : ℝ, β < 1 → ∃ s : ℂ, β < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  rw [antiRiemannHypothesis_iff]
  refine ⟨fun h β hβ ↦ ?_, fun h ↦ ?_⟩
  · have hlt : β < sSup criticalStripZeroReSet := by
      rw [← riemannConstant_def, h]
      exact hβ
    obtain ⟨x, ⟨s, _, hs₁, hζ, rfl⟩, hβs⟩ :=
      exists_lt_of_lt_csSup criticalStripZeroReSet_nonempty hlt
    exact ⟨s, hβs, hs₁, hζ⟩
  · refine le_antisymm riemannConstant_le_one ?_
    by_contra hlt
    obtain ⟨s, hgt, _, hζ⟩ := h riemannConstant (not_le.mp hlt)
    exact not_le_of_gt hgt (re_le_riemannConstant_of_zero hζ)

/-- `AntiRiemannHypothesis` holds if and only if `QuasiRiemannHypothesis β` fails for every
$\beta < 1$. -/
theorem antiRiemannHypothesis_iff_not_quasiRiemannHypothesis :
    AntiRiemannHypothesis ↔ ∀ β : ℝ, β < 1 → ¬ QuasiRiemannHypothesis β := by
  rw [antiRiemannHypothesis_iff]
  refine ⟨fun h β hβ hQ ↦ ?_, fun h ↦ ?_⟩
  · have hle : riemannConstant ≤ β := riemannConstant_le_iff_quasiRiemannHypothesis.mpr hQ
    linarith
  · refine le_antisymm riemannConstant_le_one ?_
    by_contra hlt
    exact h riemannConstant (not_le.mp hlt)
      (riemannConstant_le_iff_quasiRiemannHypothesis.mp le_rfl)

/-- The Riemann Hypothesis contradicts the Anti-Riemann Hypothesis. -/
theorem riemannHypothesis_not_antiRiemannHypothesis :
    RiemannHypothesis → ¬ AntiRiemannHypothesis := by
  intro hRH hAnti
  rw [← riemannConstant_eq_half_iff_riemannHypothesis] at hRH
  rw [antiRiemannHypothesis_iff] at hAnti
  linarith

/-- The Anti-Riemann Hypothesis contradicts the Riemann Hypothesis. -/
theorem antiRiemannHypothesis_not_riemannHypothesis :
    AntiRiemannHypothesis → ¬ RiemannHypothesis :=
  fun hAnti hRH ↦ riemannHypothesis_not_antiRiemannHypothesis hRH hAnti

end RiemannZeta
