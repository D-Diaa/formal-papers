/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Fractional.NewtonDinkelbach.SuperdiffBregman

/-!
# Classical and Look-Ahead Newton–Dinkelbach Convergence

Analytical convergence theory for the Classical and Look-Ahead Newton–Dinkelbach root-finding
algorithms on globally concave scalar functions `f : ℝ → ℝ`, using the scalar concave
superdifferential and non-differentiable concave Bregman divergence from
`PaperLib.Optimization.Fractional.NewtonDinkelbach.SuperdiffBregman`.

## Main definitions

* `PaperLib.Optimization.IsClassicalNDStep`: one step `(δ, g) ↦ (δ', g')` of the classical
  Newton–Dinkelbach method.
* `PaperLib.Optimization.IsLookAheadNDStep`: one step `(δ, g) ↦ (δ', g')` of the Look-Ahead
  Newton–Dinkelbach method with look-ahead success flag `laSuccess`.
* `PaperLib.Optimization.IsLookAheadNDTrace`: finite execution trace `(δ, g, succ)` of length `k`
  of the Look-Ahead Newton–Dinkelbach method.

## Main results

* Step and trace characterizations (`PaperLib.Optimization`):
  `isClassicalNDStep_def`, `isClassicalNDStep_iff`,
  `isLookAheadNDStep_def`, `isLookAheadNDStep_iff`,
  `IsLookAheadNDStep.isClassicalNDStep_of_false`,
  `isLookAheadNDTrace_def`, `isLookAheadNDTrace_iff`,
  `lt_iff_pos_of_strictAnti_zero`, `le_iff_nonpos_of_strictAnti_zero`,
  `neg_of_mem_scalarConcaveSuperdiff_of_le`.
* Classical Newton–Dinkelbach single-step progress and sharp Bregman monotonicity
  (`PaperLib.Optimization`):
  `IsClassicalNDStep.le_next`, `IsClassicalNDStep.next_lt`,
  `IsClassicalNDStep.apply_next_nonpos`, `IsClassicalNDStep.apply_lt_apply_next`,
  `IsClassicalNDStep.le_next_slope`, `IsClassicalNDStep.next_slope_neg_of_apply_neg`,
  `IsClassicalNDStep.ratio_add_le_one`, `IsClassicalNDStep.next_slope_eq_iff`,
  `IsClassicalNDStep.concaveBregmanDiv_le`, `IsClassicalNDStep.concaveBregmanDiv_eq_iff`,
  `twoLineMinWitness_classicalNDStep_sSup_ne`.
* Look-Ahead Newton–Dinkelbach single-step, two-step halving, and trace convergence
  (`PaperLib.Optimization`):
  `IsLookAheadNDStep.le_next`, `IsLookAheadNDStep.next_lt`,
  `IsLookAheadNDStep.apply_next_nonpos`, `IsLookAheadNDStep.apply_lt_apply_next`,
  `IsLookAheadNDStep.le_next_slope`, `IsLookAheadNDStep.next_slope_neg`,
  `IsLookAheadNDStep.ratio_add_le_one`,
  `IsLookAheadNDStep.concaveBregmanDiv_lt_half_of_true`,
  `IsLookAheadNDStep.concaveBregmanDiv_le`, `IsLookAheadNDStep.concaveBregmanDiv_eq_iff`,
  `two_step_concaveBregmanDiv_lt_half`, `IsLookAheadNDTrace.root_le`,
  `IsLookAheadNDTrace.strictAnti`, `IsLookAheadNDTrace.concaveBregmanDiv_pos`,
  `IsLookAheadNDTrace.concaveBregmanDiv_step_two`,
  `IsLookAheadNDTrace.concaveBregmanDiv_le_pow`,
  `IsLookAheadNDTrace.concaveBregmanDiv_lt_pow`.

## References

* W. Dinkelbach, *On Nonlinear Fractional Programming*, Management Science (1967),
  doi:10.1287/mnsc.13.7.492.
* T. Radzik, *Newton's method for fractional combinatorial optimization*, Proceedings of the 33rd
  Annual Symposium on Foundations of Computer Science, IEEE (1992),
  doi:10.1109/sfcs.1992.267785.
* T. Radzik, *Fractional Combinatorial Optimization*, in *Handbook of Combinatorial Optimization*,
  Springer (1998), doi:10.1007/978-1-4613-0303-9_6.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  doi:10.1017/cbo9780511804441.
* O. L. Mangasarian, *Nonlinear Programming*, Society for Industrial and Applied Mathematics
  (1994), doi:10.1137/1.9781611971255.
-/

public section

namespace PaperLib.Optimization

/-! ### Step and trace predicates -/

section Predicates

/-- One step `(δ, g) ↦ (δ', g')` of the classical Newton–Dinkelbach method for `f : ℝ → ℝ`:
`f δ < 0`, `g ∈ ∂f(δ)` with `g < 0`, `δ' = δ - f δ / g`, and `g' ∈ ∂f(δ')`. -/
@[expose] def IsClassicalNDStep (f : ℝ → ℝ) (δ g δ' g' : ℝ) : Prop :=
  f δ < 0 ∧ g ∈ scalarConcaveSuperdiff f δ ∧ g < 0 ∧
    δ' = δ - f δ / g ∧ g' ∈ scalarConcaveSuperdiff f δ'

/-- Definitional formula for `PaperLib.Optimization.IsClassicalNDStep`. -/
theorem isClassicalNDStep_def (f : ℝ → ℝ) (δ g δ' g' : ℝ) :
    IsClassicalNDStep f δ g δ' g' =
      (f δ < 0 ∧ g ∈ scalarConcaveSuperdiff f δ ∧ g < 0 ∧
        δ' = δ - f δ / g ∧ g' ∈ scalarConcaveSuperdiff f δ') := rfl

/-- Characterization of `PaperLib.Optimization.IsClassicalNDStep`. -/
@[grind =]
theorem isClassicalNDStep_iff {f : ℝ → ℝ} {δ g δ' g' : ℝ} :
    IsClassicalNDStep f δ g δ' g' ↔
      f δ < 0 ∧ g ∈ scalarConcaveSuperdiff f δ ∧ g < 0 ∧
        δ' = δ - f δ / g ∧ g' ∈ scalarConcaveSuperdiff f δ' := Iff.rfl

/-- One step `(δ, g) ↦ (δ', g')` of the Look-Ahead Newton–Dinkelbach method for `f : ℝ → ℝ`,
with flag `laSuccess` recording whether the trial `δ_LA = δ - 2 * f δ / g` satisfies
`f δ_LA ≤ 0` (`laSuccess = true`, updating `δ' = δ_LA`) or `0 < f δ_LA` (`laSuccess = false`,
falling back to the classical iterate `δ' = δ - f δ / g`). -/
@[expose] def IsLookAheadNDStep (f : ℝ → ℝ) (δ g δ' g' : ℝ) (laSuccess : Bool) : Prop :=
  f δ < 0 ∧ g ∈ scalarConcaveSuperdiff f δ ∧ g < 0 ∧
    g' ∈ scalarConcaveSuperdiff f δ' ∧
    (if laSuccess then
      δ' = δ - 2 * f δ / g ∧ f δ' ≤ 0
    else
      0 < f (δ - 2 * f δ / g) ∧ δ' = δ - f δ / g)

/-- Definitional formula for `PaperLib.Optimization.IsLookAheadNDStep`. -/
theorem isLookAheadNDStep_def (f : ℝ → ℝ) (δ g δ' g' : ℝ) (laSuccess : Bool) :
    IsLookAheadNDStep f δ g δ' g' laSuccess =
      (f δ < 0 ∧ g ∈ scalarConcaveSuperdiff f δ ∧ g < 0 ∧
        g' ∈ scalarConcaveSuperdiff f δ' ∧
        (if laSuccess then
          δ' = δ - 2 * f δ / g ∧ f δ' ≤ 0
        else
          0 < f (δ - 2 * f δ / g) ∧ δ' = δ - f δ / g)) := rfl

/-- Characterization of `PaperLib.Optimization.IsLookAheadNDStep`. -/
@[grind =]
theorem isLookAheadNDStep_iff {f : ℝ → ℝ} {δ g δ' g' : ℝ} {laSuccess : Bool} :
    IsLookAheadNDStep f δ g δ' g' laSuccess ↔
      f δ < 0 ∧ g ∈ scalarConcaveSuperdiff f δ ∧ g < 0 ∧
        g' ∈ scalarConcaveSuperdiff f δ' ∧
        (if laSuccess then
          δ' = δ - 2 * f δ / g ∧ f δ' ≤ 0
        else
          0 < f (δ - 2 * f δ / g) ∧ δ' = δ - f δ / g) := Iff.rfl

/-- When look-ahead fails (`laSuccess = false`), a Look-Ahead Newton–Dinkelbach step reduces to a
classical Newton–Dinkelbach step. -/
theorem IsLookAheadNDStep.isClassicalNDStep_of_false {f : ℝ → ℝ} {δ g δ' g' : ℝ}
    (h : IsLookAheadNDStep f δ g δ' g' false) :
    IsClassicalNDStep f δ g δ' g' := by
  rcases h with ⟨hfδ, hg, hg_neg, hg', _, hδ'⟩
  exact ⟨hfδ, hg, hg_neg, hδ', hg'⟩

/-- Finite execution trace `(δ, g, succ)` of length `k` of the Look-Ahead Newton–Dinkelbach
method for `f : ℝ → ℝ`, starting with `f (δ 0) ≤ 0`, `g 0 ∈ ∂f (δ 0)` with `g 0 < 0`, and
taking Look-Ahead steps along indices `0 ≤ i < k`. -/
@[expose] def IsLookAheadNDTrace (f : ℝ → ℝ) (δ g : ℕ → ℝ) (succ : ℕ → Bool) (k : ℕ) : Prop :=
  f (δ 0) ≤ 0 ∧ g 0 ∈ scalarConcaveSuperdiff f (δ 0) ∧ g 0 < 0 ∧
    ∀ i < k, IsLookAheadNDStep f (δ i) (g i) (δ (i + 1)) (g (i + 1)) (succ i)

/-- Definitional formula for `PaperLib.Optimization.IsLookAheadNDTrace`. -/
theorem isLookAheadNDTrace_def (f : ℝ → ℝ) (δ g : ℕ → ℝ) (succ : ℕ → Bool) (k : ℕ) :
    IsLookAheadNDTrace f δ g succ k =
      (f (δ 0) ≤ 0 ∧ g 0 ∈ scalarConcaveSuperdiff f (δ 0) ∧ g 0 < 0 ∧
        ∀ i < k, IsLookAheadNDStep f (δ i) (g i) (δ (i + 1)) (g (i + 1)) (succ i)) := rfl

/-- Characterization of `PaperLib.Optimization.IsLookAheadNDTrace`. -/
@[grind =]
theorem isLookAheadNDTrace_iff {f : ℝ → ℝ} {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ} :
    IsLookAheadNDTrace f δ g succ k ↔
      f (δ 0) ≤ 0 ∧ g 0 ∈ scalarConcaveSuperdiff f (δ 0) ∧ g 0 < 0 ∧
        ∀ i < k, IsLookAheadNDStep f (δ i) (g i) (δ (i + 1)) (g (i + 1)) (succ i) := Iff.rfl

/-- Strict antitonicity at a root `f δ_star = 0` yields the sign-crossing characterization
`x < δ_star ↔ 0 < f x`. -/
theorem lt_iff_pos_of_strictAnti_zero {f : ℝ → ℝ} (hf : StrictAnti f)
    {δ_star : ℝ} (hroot : f δ_star = 0) (x : ℝ) :
    x < δ_star ↔ 0 < f x := by
  rw [← hroot]
  exact (hf.lt_iff_gt).symm

/-- Strict antitonicity at a root `f δ_star = 0` yields `δ_star ≤ x ↔ f x ≤ 0`. -/
theorem le_iff_nonpos_of_strictAnti_zero {f : ℝ → ℝ} (hf : StrictAnti f)
    {δ_star : ℝ} (hroot : f δ_star = 0) (x : ℝ) :
    δ_star ≤ x ↔ f x ≤ 0 := by
  rw [← hroot]
  exact (hf.le_iff_ge).symm

/-- Under the root-crossing condition `∀ x, x < δ_star ↔ 0 < f x`, every supergradient at any
point `δ ≥ δ_star` is strictly negative. -/
theorem neg_of_mem_scalarConcaveSuperdiff_of_le {f : ℝ → ℝ} {δ_star δ g : ℝ}
    (hcross : ∀ x, x < δ_star ↔ 0 < f x) (hδ : δ_star ≤ δ)
    (hg : g ∈ scalarConcaveSuperdiff f δ) :
    g < 0 := by
  have hfδ : f δ ≤ 0 := not_lt.mp fun hpos ↦ not_le_of_gt ((hcross δ).mpr hpos) hδ
  have hpos : 0 < f (δ_star - 1) := (hcross (δ_star - 1)).mp (by linarith)
  have hsup := le_add_of_mem_scalarConcaveSuperdiff hg (δ_star - 1)
  have hlt : δ_star - 1 - δ < 0 := by linarith only [hδ]
  have hmul : 0 < g * (δ_star - 1 - δ) := by linarith only [hfδ, hpos, hsup]
  exact neg_of_mul_pos_left hmul hlt.le

end Predicates

/-! ### Classical Newton–Dinkelbach step theory -/

section ClassicalND

private lemma concave_strict_lt_of_between {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ' δ : ℝ} (hroot : f δ_star = 0) (hfδ : f δ < 0)
    (hle : δ_star ≤ δ') (hlt : δ' < δ) :
    f δ < f δ' := by
  rcases eq_or_lt_of_le hle with rfl | hst
  · linarith
  · have hslope := hf.slope_anti_adjacent (Set.mem_univ δ_star) (Set.mem_univ δ) hst hlt
    have h1 : 0 < δ' - δ_star := sub_pos.mpr hst
    have h2 : 0 < δ - δ' := sub_pos.mpr hlt
    by_contra hle_f
    push Not at hle_f
    have hrhs : (f δ' - f δ_star) / (δ' - δ_star) < 0 := by
      rw [hroot, sub_zero]
      exact div_neg_of_neg_of_pos (hle_f.trans_lt hfδ) h1
    have hlhs : 0 ≤ (f δ - f δ') / (δ - δ') := div_nonneg (sub_nonneg.mpr hle_f) h2.le
    linarith

/-- For a classical Newton–Dinkelbach step at a root `f δ_star = 0`, `δ_star ≤ δ'`. -/
theorem IsClassicalNDStep.le_next {f : ℝ → ℝ} {δ_star δ g δ' g' : ℝ}
    (hroot : f δ_star = 0) (hstep : IsClassicalNDStep f δ g δ' g') :
    δ_star ≤ δ' := by
  rcases hstep with ⟨_, hg, hg_neg, rfl, _⟩
  have hsup := le_add_of_mem_scalarConcaveSuperdiff hg δ_star
  rw [hroot] at hsup
  have hdiv : f δ / g ≤ δ - δ_star := by
    have hneg_g : 0 < -g := neg_pos.mpr hg_neg
    have h2 : (-f δ) / (-g) ≤ δ - δ_star := (div_le_iff₀ hneg_g).mpr (by linarith)
    rwa [neg_div_neg_eq] at h2
  linarith

/-- Every classical Newton–Dinkelbach step strictly decreases the parameter: `δ' < δ`. -/
theorem IsClassicalNDStep.next_lt {f : ℝ → ℝ} {δ g δ' g' : ℝ}
    (hstep : IsClassicalNDStep f δ g δ' g') :
    δ' < δ := by
  rcases hstep with ⟨hfδ, _, hg_neg, rfl, _⟩
  have hpos : 0 < f δ / g := div_pos_of_neg_of_neg hfδ hg_neg
  linarith

/-- Every classical Newton–Dinkelbach step lands at a nonpositive value: `f δ' ≤ 0`. -/
theorem IsClassicalNDStep.apply_next_nonpos {f : ℝ → ℝ} {δ g δ' g' : ℝ}
    (hstep : IsClassicalNDStep f δ g δ' g') :
    f δ' ≤ 0 := by
  rcases hstep with ⟨_, hg, hg_neg, rfl, _⟩
  have hsup := le_add_of_mem_scalarConcaveSuperdiff hg (δ - f δ / g)
  have hcancel : g * (δ - f δ / g - δ) = -f δ := by
    have hne : g ≠ 0 := hg_neg.ne
    field_simp
    ring
  linarith

/-- Under `ConcaveOn ℝ Set.univ f` and `f δ_star = 0`, every classical Newton–Dinkelbach step
strictly increases the objective value: `f δ < f δ'`. -/
theorem IsClassicalNDStep.apply_lt_apply_next {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ g δ' g' : ℝ} (hroot : f δ_star = 0) (hstep : IsClassicalNDStep f δ g δ' g') :
    f δ < f δ' :=
  concave_strict_lt_of_between hf hroot hstep.1 (hstep.le_next hroot) hstep.next_lt

/-- Every classical Newton–Dinkelbach step increases the supergradient slope: `g ≤ g'`. -/
theorem IsClassicalNDStep.le_next_slope {f : ℝ → ℝ} {δ g δ' g' : ℝ}
    (hstep : IsClassicalNDStep f δ g δ' g') :
    g ≤ g' := by
  have hlt := hstep.next_lt
  rcases hstep with ⟨_, hg, _, _, hg'⟩
  exact antitone_of_mem_scalarConcaveSuperdiff hlt hg' hg

/-- When the classical iterate `δ'` still has `f δ' < 0`, the new slope `g'` is strictly
negative. -/
theorem IsClassicalNDStep.next_slope_neg_of_apply_neg {f : ℝ → ℝ} {δ_star δ g δ' g' : ℝ}
    (hroot : f δ_star = 0) (hstep : IsClassicalNDStep f δ g δ' g') (hf' : f δ' < 0) :
    g' < 0 := by
  have hle : δ_star ≤ δ' := hstep.le_next hroot
  have hlt : δ_star < δ' := lt_of_le_of_ne hle fun heq ↦ by linarith only [heq ▸ hroot, hf']
  have hsup := le_add_of_mem_scalarConcaveSuperdiff hstep.2.2.2.2 δ_star
  rw [hroot] at hsup
  have hmul : 0 < g' * (δ_star - δ') := by linarith only [hsup, hf']
  exact neg_of_mul_pos_left hmul (sub_neg.mpr hlt).le

/-- Dual slope-ratio inequality for any classical Newton–Dinkelbach step:
`f δ' / f δ + g' / g ≤ 1`. -/
theorem IsClassicalNDStep.ratio_add_le_one {f : ℝ → ℝ} {δ g δ' g' : ℝ}
    (hstep : IsClassicalNDStep f δ g δ' g') :
    f δ' / f δ + g' / g ≤ 1 := by
  rcases hstep with ⟨hfδ, _, hg_neg, hδ', hg'⟩
  have hsup := le_add_of_mem_scalarConcaveSuperdiff hg' δ
  have hdiff : δ - δ' = f δ / g := by linarith
  rw [hdiff] at hsup
  have hfδ_pos : 0 < -f δ := neg_pos.mpr hfδ
  have hmul : f δ' + g' * (f δ / g) - f δ ≥ 0 := by linarith
  have hdiv : (f δ' + g' * (f δ / g) - f δ) / (-f δ) ≥ 0 := div_nonneg hmul hfδ_pos.le
  have hne : f δ ≠ 0 := hfδ.ne
  have hgne : g ≠ 0 := hg_neg.ne
  have heq : (f δ' + g' * (f δ / g) - f δ) / (-f δ) = 1 - (f δ' / f δ + g' / g) := by
    field_simp; ring
  linarith

/-- Exact characterization of when the supergradient slope stays constant (`g' = g`) in a
classical Newton–Dinkelbach step. -/
theorem IsClassicalNDStep.next_slope_eq_iff {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ g δ' g' : ℝ} (hstep : IsClassicalNDStep f δ g δ' g') :
    g' = g ↔
      g' = sInf (scalarConcaveSuperdiff f δ') ∧
        g = sSup (scalarConcaveSuperdiff f δ) ∧
        f δ' = 0 := by
  have hlt := hstep.next_lt
  have hnonpos := hstep.apply_next_nonpos
  have hratio := hstep.ratio_add_le_one
  rcases hstep with ⟨hfδ, hg, hg_neg, hδ', _⟩
  have hgne : g ≠ 0 := hg_neg.ne
  constructor
  · intro heq
    have hnonneg : 0 ≤ f δ' / f δ := div_nonneg_of_nonpos hnonpos hfδ.le
    have hdiv_one : g' / g = 1 := by rw [heq, div_self hgne]
    have hf'_zero : f δ' = 0 := by
      have hdiv_le : f δ' / f δ ≤ 0 := by linarith only [hratio, hdiv_one]
      exact (div_eq_zero_iff.mp (le_antisymm hdiv_le hnonneg)).resolve_right hfδ.ne
    have heq_chord : f δ' = f δ + g * (δ' - δ) := by
      rw [hf'_zero, hδ']; field_simp; ring
    have hrig := sInf_eq_sSup_of_mem_scalarConcaveSuperdiff_eq hf hlt hg heq_chord
    exact ⟨by rw [heq, hrig.1], hrig.2.symm, hf'_zero⟩
  · rintro ⟨hg', _, hf'_zero⟩
    have hrig := sInf_eq_sSup_of_mem_scalarConcaveSuperdiff_eq hf hlt hg (by
      rw [hf'_zero, hδ']; field_simp; ring)
    exact hg'.trans hrig.1

/-- **Sharp Bregman monotonicity** for classical Newton–Dinkelbach steps:
`concaveBregmanDiv f δ_star δ' ≤ concaveBregmanDiv f δ_star δ`, with exact equality iff
`g = sInf (scalarConcaveSuperdiff f δ) ∧ f δ' = 0`. -/
theorem IsClassicalNDStep.concaveBregmanDiv_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ g δ' g' : ℝ} (hroot : f δ_star = 0) (hstep : IsClassicalNDStep f δ g δ' g') :
    concaveBregmanDiv f δ_star δ' ≤ concaveBregmanDiv f δ_star δ := by
  have hle_next := hstep.le_next hroot
  have hlt_step := hstep.next_lt
  have hnonpos := hstep.apply_next_nonpos
  rcases hstep with ⟨_, hg, hg_neg, hδ', _⟩
  have hgne : g ≠ 0 := hg_neg.ne
  have hline : f δ + g * (δ' - δ) = 0 := by rw [hδ']; field_simp; ring
  have hlt_root : δ_star < δ := hle_next.trans_lt hlt_step
  rw [concaveBregmanDiv_eq_of_lt hf hlt_root, hroot, sub_zero]
  rcases eq_or_lt_of_le hle_next with hroot_eq | hlt_next
  · rw [← hroot_eq, concaveBregmanDiv_self]
    have hlin : f δ + g * (δ_star - δ) = 0 := by rw [hroot_eq]; exact hline
    have hinf_le : sInf (scalarConcaveSuperdiff f δ) ≤ g :=
      csInf_le (bddBelow_scalarConcaveSuperdiff f δ) hg
    nlinarith only [hlin, hinf_le, hlt_root]
  · rw [concaveBregmanDiv_eq_of_lt hf hlt_next, hroot, sub_zero]
    have hinf_le : sInf (scalarConcaveSuperdiff f δ) ≤ g :=
      csInf_le (bddBelow_scalarConcaveSuperdiff f δ) hg
    have h_anti : g ≤ sInf (scalarConcaveSuperdiff f δ') :=
      antitone_of_mem_scalarConcaveSuperdiff hlt_step (sInf_mem_scalarConcaveSuperdiff hf δ') hg
    have hdiff_eq :
        (f δ + sInf (scalarConcaveSuperdiff f δ) * (δ_star - δ)) -
          (f δ' + sInf (scalarConcaveSuperdiff f δ') * (δ_star - δ')) =
          (g - sInf (scalarConcaveSuperdiff f δ)) * (δ - δ_star) +
            (-f δ') +
            (g - sInf (scalarConcaveSuperdiff f δ')) * (δ_star - δ') := by
      linear_combination hline
    have ht1 : 0 ≤ (g - sInf (scalarConcaveSuperdiff f δ)) * (δ - δ_star) :=
      mul_nonneg (sub_nonneg.mpr hinf_le) (sub_pos.mpr hlt_root).le
    have ht2 : 0 ≤ -f δ' := neg_nonneg.mpr hnonpos
    have ht3 : 0 ≤ (g - sInf (scalarConcaveSuperdiff f δ')) * (δ_star - δ') :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h_anti) (sub_neg.mpr hlt_next).le
    linarith only [hdiff_eq, ht1, ht2, ht3]

/-- **Exact Bregman equality characterization for classical Newton–Dinkelbach**:
`concaveBregmanDiv f δ_star δ' = concaveBregmanDiv f δ_star δ` holds if and only if
`g = sInf (scalarConcaveSuperdiff f δ) ∧ f δ' = 0`. -/
theorem IsClassicalNDStep.concaveBregmanDiv_eq_iff {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ g δ' g' : ℝ} (hroot : f δ_star = 0) (hstep : IsClassicalNDStep f δ g δ' g') :
    concaveBregmanDiv f δ_star δ' = concaveBregmanDiv f δ_star δ ↔
      g = sInf (scalarConcaveSuperdiff f δ) ∧ f δ' = 0 := by
  have hle_next := hstep.le_next hroot
  have hlt_step := hstep.next_lt
  have hnonpos := hstep.apply_next_nonpos
  rcases hstep with ⟨_, hg, hg_neg, hδ', _⟩
  have hgne : g ≠ 0 := hg_neg.ne
  have hline : f δ + g * (δ' - δ) = 0 := by rw [hδ']; field_simp; ring
  have hlt_root : δ_star < δ := hle_next.trans_lt hlt_step
  have hinf_le : sInf (scalarConcaveSuperdiff f δ) ≤ g :=
    csInf_le (bddBelow_scalarConcaveSuperdiff f δ) hg
  constructor
  · intro heq
    rw [concaveBregmanDiv_eq_of_lt hf hlt_root, hroot, sub_zero] at heq
    rcases eq_or_lt_of_le hle_next with hroot_eq | hlt_next
    · rw [← hroot_eq, concaveBregmanDiv_self] at heq
      have hf'_zero : f δ' = 0 := by rw [← hroot_eq, hroot]
      have heq0 : (g - sInf (scalarConcaveSuperdiff f δ)) * (δ - δ') = 0 := by
        rw [hroot_eq] at heq
        linear_combination -heq - hline
      have hne0 : δ - δ' ≠ 0 := (sub_pos.mpr hlt_step).ne'
      have hgs : g = sInf (scalarConcaveSuperdiff f δ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right hne0)
      exact ⟨hgs, hf'_zero⟩
    · rw [concaveBregmanDiv_eq_of_lt hf hlt_next, hroot, sub_zero] at heq
      have h_anti : g ≤ sInf (scalarConcaveSuperdiff f δ') :=
        antitone_of_mem_scalarConcaveSuperdiff hlt_step (sInf_mem_scalarConcaveSuperdiff hf δ') hg
      have hdiff_eq :
          (g - sInf (scalarConcaveSuperdiff f δ)) * (δ - δ_star) + (-f δ') +
            (g - sInf (scalarConcaveSuperdiff f δ')) * (δ_star - δ') = 0 := by
        linear_combination -heq - hline
      have ht1 : 0 ≤ (g - sInf (scalarConcaveSuperdiff f δ)) * (δ - δ_star) :=
        mul_nonneg (sub_nonneg.mpr hinf_le) (sub_pos.mpr hlt_root).le
      have ht2 : 0 ≤ -f δ' := neg_nonneg.mpr hnonpos
      have ht3 : 0 ≤ (g - sInf (scalarConcaveSuperdiff f δ')) * (δ_star - δ') :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h_anti) (sub_neg.mpr hlt_next).le
      have ht1_zero : (g - sInf (scalarConcaveSuperdiff f δ)) * (δ - δ_star) = 0 := by
        linarith only [hdiff_eq, ht1, ht2, ht3]
      have ht2_zero : -f δ' = 0 := by linarith only [hdiff_eq, ht1, ht2, ht3]
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ht1_zero).resolve_right (sub_pos.mpr hlt_root).ne'),
        neg_eq_zero.mp ht2_zero⟩
  · rintro ⟨rfl, hf'_zero⟩
    rw [concaveBregmanDiv_eq_of_lt hf hlt_root, hroot, sub_zero]
    rcases eq_or_lt_of_le hle_next with hroot_eq | hlt_next
    · rw [← hroot_eq, concaveBregmanDiv_self, hroot_eq, hline]
    · rw [concaveBregmanDiv_eq_of_lt hf hlt_next, hroot, sub_zero]
      have hrig := sInf_eq_sSup_of_mem_scalarConcaveSuperdiff_eq hf hlt_step hg (by linarith)
      rw [hrig.1, hf'_zero]
      linear_combination -hline

/-- Sharpness witness showing that choosing `g = sSup (scalarConcaveSuperdiff f δ)` with
`f δ' = 0` does not force Bregman equality (`0 ≠ 2`) on `twoLineMinWitness`. -/
theorem twoLineMinWitness_classicalNDStep_sSup_ne :
    IsClassicalNDStep twoLineMinWitness 2 (-3) 1 (-3) ∧
      (-3 : ℝ) = sSup (scalarConcaveSuperdiff twoLineMinWitness 2) ∧
      twoLineMinWitness 1 = 0 ∧
      concaveBregmanDiv twoLineMinWitness 1 1 ≠ concaveBregmanDiv twoLineMinWitness 1 2 := by
  refine ⟨?_, ?_, twoLineMinWitness_root_one, ?_⟩
  · refine ⟨(by rw [twoLineMinWitness_apply]; norm_num), ?_, by norm_num,
      (by rw [twoLineMinWitness_apply]; norm_num), ?_⟩
    · rw [scalarConcaveSuperdiff_twoLineMinWitness_two]; norm_num
    · rw [scalarConcaveSuperdiff_twoLineMinWitness_one]; exact Set.mem_singleton _
  · rw [scalarConcaveSuperdiff_twoLineMinWitness_two, csSup_Icc (by norm_num)]
  · rw [concaveBregmanDiv_self, concaveBregmanDiv_twoLineMinWitness_one_two]
    norm_num

end ClassicalND

/-! ### Look-Ahead Newton–Dinkelbach step and two-step halving theory -/

section LookAheadND

/-- Lower bound `δ_star ≤ δ'` for a Look-Ahead Newton–Dinkelbach step under root crossing. -/
theorem IsLookAheadNDStep.le_next {f : ℝ → ℝ} {δ_star δ g δ' g' : ℝ}
    {laSuccess : Bool} (hroot : f δ_star = 0)
    (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    δ_star ≤ δ' := by
  cases laSuccess
  · exact hstep.isClassicalNDStep_of_false.le_next hroot
  · rcases hstep with ⟨_, _, _, _, _, hf'⟩
    exact not_lt.mp fun hlt ↦ not_le_of_gt ((hcross δ').mp hlt) hf'

/-- Strict parameter decrease `δ' < δ` for every Look-Ahead Newton–Dinkelbach step. -/
theorem IsLookAheadNDStep.next_lt {f : ℝ → ℝ} {δ g δ' g' : ℝ} {laSuccess : Bool}
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    δ' < δ := by
  cases laSuccess
  · exact hstep.isClassicalNDStep_of_false.next_lt
  · rcases hstep with ⟨hfδ, _, hg_neg, _, hδ', _⟩
    have hpos : 0 < 2 * f δ / g :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos hfδ) hg_neg
    linarith

/-- Every Look-Ahead Newton–Dinkelbach step lands at `f δ' ≤ 0`. -/
theorem IsLookAheadNDStep.apply_next_nonpos {f : ℝ → ℝ} {δ g δ' g' : ℝ} {laSuccess : Bool}
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    f δ' ≤ 0 := by
  cases laSuccess
  · exact hstep.isClassicalNDStep_of_false.apply_next_nonpos
  · exact hstep.2.2.2.2.2

/-- Objective value strictly improves along every Look-Ahead Newton–Dinkelbach step:
`f δ < f δ'`. -/
theorem IsLookAheadNDStep.apply_lt_apply_next {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ g δ' g' : ℝ} {laSuccess : Bool} (hroot : f δ_star = 0)
    (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    f δ < f δ' :=
  concave_strict_lt_of_between hf hroot hstep.1 (hstep.le_next hroot hcross) hstep.next_lt

/-- Slope monotonicity along every Look-Ahead Newton–Dinkelbach step: `g ≤ g'`. -/
theorem IsLookAheadNDStep.le_next_slope {f : ℝ → ℝ} {δ g δ' g' : ℝ} {laSuccess : Bool}
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    g ≤ g' :=
  antitone_of_mem_scalarConcaveSuperdiff hstep.next_lt hstep.2.2.2.1 hstep.2.1

/-- Under root crossing, the new slope `g'` of a Look-Ahead Newton–Dinkelbach step is strictly
negative (`g' < 0`). -/
theorem IsLookAheadNDStep.next_slope_neg {f : ℝ → ℝ} {δ_star δ g δ' g' : ℝ} {laSuccess : Bool}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    g' < 0 :=
  neg_of_mem_scalarConcaveSuperdiff_of_le hcross (hstep.le_next hroot hcross) hstep.2.2.2.1

/-- Dual slope-ratio inequality `f δ' / f δ + g' / g ≤ 1` for every Look-Ahead Newton–Dinkelbach
step under root crossing. -/
theorem IsLookAheadNDStep.ratio_add_le_one {f : ℝ → ℝ} {δ_star δ g δ' g' : ℝ}
    {laSuccess : Bool} (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    f δ' / f δ + g' / g ≤ 1 := by
  cases laSuccess
  · exact hstep.isClassicalNDStep_of_false.ratio_add_le_one
  · have hg'_neg : g' < 0 := hstep.next_slope_neg hroot hcross
    rcases hstep with ⟨hfδ, _, hg_neg, hg', hδ', _⟩
    have hsup := le_add_of_mem_scalarConcaveSuperdiff hg' δ
    have hdiff : δ - δ' = 2 * f δ / g := by linarith only [hδ']
    rw [hdiff] at hsup
    have hfδ_pos : 0 < -f δ := neg_pos.mpr hfδ
    have hdiv : (f δ' + g' * (2 * f δ / g) - f δ) / (-f δ) ≥ 0 :=
      div_nonneg (by linarith only [hsup]) hfδ_pos.le
    have hne : f δ ≠ 0 := hfδ.ne
    have hgne : g ≠ 0 := hg_neg.ne
    have heq : (f δ' + g' * (2 * f δ / g) - f δ) / (-f δ) = 1 - (f δ' / f δ + 2 * (g' / g)) := by
      field_simp; ring
    have h2 : f δ' / f δ + 2 * (g' / g) ≤ 1 := by linarith only [hdiv, heq]
    have hpos_ratio : 0 < g' / g := div_pos_of_neg_of_neg hg'_neg hg_neg
    linarith only [h2, hpos_ratio]

/-- One-step strict Bregman halving whenever look-ahead succeeds (`laSuccess = true`):
`concaveBregmanDiv f δ_star δ' < (1 / 2 : ℝ) * concaveBregmanDiv f δ_star δ`. -/
theorem IsLookAheadNDStep.concaveBregmanDiv_lt_half_of_true {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ Set.univ f) {δ_star δ g δ' g' : ℝ}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' true) :
    concaveBregmanDiv f δ_star δ' < (1 / 2 : ℝ) * concaveBregmanDiv f δ_star δ := by
  have hle_next := hstep.le_next hroot hcross
  rcases hstep with ⟨hfδ, hg, hg_neg, _, hδ', hf'⟩
  have hgne : g ≠ 0 := hg_neg.ne
  have hline : f δ + g * (δ' - δ) = -f δ := by rw [hδ']; field_simp; ring
  have h_left : f δ + g * (δ_star - δ) ≤ concaveBregmanDiv f δ_star δ := by
    simpa [hroot] using add_mul_sub_le_concaveBregmanDiv hg δ_star
  rcases eq_or_lt_of_le hle_next with rfl | hlt_next
  · simp only [concaveBregmanDiv_self]
    have hpos_div : 0 < concaveBregmanDiv f δ_star δ := by linarith only [h_left, hline, hfδ]
    linarith only [hpos_div]
  · rw [concaveBregmanDiv_eq_of_lt hf hlt_next, hroot, sub_zero]
    set h' := sInf (scalarConcaveSuperdiff f δ')
    have hh'_mem : h' ∈ scalarConcaveSuperdiff f δ' := sInf_mem_scalarConcaveSuperdiff hf δ'
    have hsup := le_add_of_mem_scalarConcaveSuperdiff hh'_mem δ
    have hdiff : δ - δ' = 2 * f δ / g := by linarith only [hδ']
    rw [hdiff] at hsup
    have hq_pos : 0 < f δ / g := div_pos_of_neg_of_neg hfδ hg_neg
    have hg_le_2h' : g ≤ 2 * h' := by
      have h1 : f δ / g * (g - 2 * h') ≤ f δ' := by
        have hid : f δ / g * (g - 2 * h') = f δ - h' * (2 * f δ / g) := by field_simp
        linarith only [hid, hsup]
      have h2 : f δ / g * (g - 2 * h') ≤ 0 := h1.trans hf'
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h2 hq_pos)
    have hcomb :
        concaveBregmanDiv f δ_star δ - 2 * (f δ' + h' * (δ_star - δ')) ≥
          (g - 2 * h') * (δ_star - δ') - f δ - 2 * f δ' := by
      have hid : (f δ + g * (δ_star - δ)) - 2 * (f δ' + h' * (δ_star - δ')) =
          (g - 2 * h') * (δ_star - δ') - f δ - 2 * f δ' := by
        linear_combination hline
      linarith only [h_left, hid]
    have ht1 : 0 ≤ (g - 2 * h') * (δ_star - δ') :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hg_le_2h') (sub_neg.mpr hlt_next).le
    have ht2 : 0 ≤ -2 * f δ' := by linarith only [hf']
    linarith only [hcomb, ht1, ht2, hfδ]

/-- Single-step Bregman monotonicity for Look-Ahead Newton–Dinkelbach steps. -/
theorem IsLookAheadNDStep.concaveBregmanDiv_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ g δ' g' : ℝ} {laSuccess : Bool}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    concaveBregmanDiv f δ_star δ' ≤ concaveBregmanDiv f δ_star δ := by
  cases laSuccess
  · exact hstep.isClassicalNDStep_of_false.concaveBregmanDiv_le hf hroot
  · have hlt := hstep.concaveBregmanDiv_lt_half_of_true hf hroot hcross
    have hnonneg := concaveBregmanDiv_nonneg_of_concaveOn hf δ_star δ'
    linarith

/-- Exact Bregman equality characterization for Look-Ahead Newton–Dinkelbach steps. -/
theorem IsLookAheadNDStep.concaveBregmanDiv_eq_iff {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ g δ' g' : ℝ} {laSuccess : Bool}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (hstep : IsLookAheadNDStep f δ g δ' g' laSuccess) :
    concaveBregmanDiv f δ_star δ' = concaveBregmanDiv f δ_star δ ↔
      laSuccess = false ∧ g = sInf (scalarConcaveSuperdiff f δ) ∧ f δ' = 0 := by
  cases laSuccess
  · simp only [true_and]
    exact hstep.isClassicalNDStep_of_false.concaveBregmanDiv_eq_iff hf hroot
  · have hlt := hstep.concaveBregmanDiv_lt_half_of_true hf hroot hcross
    have hnonneg := concaveBregmanDiv_nonneg_of_concaveOn hf δ_star δ'
    constructor
    · intro heq; linarith
    · rintro ⟨hfalse, _⟩; simp at hfalse

/-- **Two-step Look-Ahead Bregman halving**: across any two consecutive Look-Ahead steps
`(δ₀, g₀) ↦ (δ₁, g₁) ↦ (δ₂, g₂)`, the Bregman divergence to the root strictly halves:
`concaveBregmanDiv f δ_star δ₂ < (1 / 2 : ℝ) * concaveBregmanDiv f δ_star δ₀`. -/
theorem two_step_concaveBregmanDiv_lt_half {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ_star δ₀ g₀ δ₁ g₁ δ₂ g₂ : ℝ} {s₀ s₁ : Bool}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (h0 : IsLookAheadNDStep f δ₀ g₀ δ₁ g₁ s₀)
    (h1 : IsLookAheadNDStep f δ₁ g₁ δ₂ g₂ s₁) :
    concaveBregmanDiv f δ_star δ₂ < (1 / 2 : ℝ) * concaveBregmanDiv f δ_star δ₀ := by
  cases s₁
  · cases s₀
    · have h0c := h0.isClassicalNDStep_of_false
      have h1c := h1.isClassicalNDStep_of_false
      have hlt_01 : δ₁ < δ₀ := h0c.next_lt
      have hlt_12 : δ₂ < δ₁ := h1c.next_lt
      have hle_2 : δ_star ≤ δ₂ := h1c.le_next hroot
      have hpos0 : 0 < concaveBregmanDiv f δ_star δ₀ := by
        by_contra hnot
        have hzero : concaveBregmanDiv f δ_star δ₀ = 0 :=
          le_antisymm (not_lt.mp hnot) (concaveBregmanDiv_nonneg_of_concaveOn hf δ_star δ₀)
        have hlow : f δ₀ + g₀ * (δ_star - δ₀) - f δ_star ≤ 0 := by
          simpa [hzero] using add_mul_sub_le_concaveBregmanDiv h0c.2.1 δ_star
        have hge : 0 ≤ f δ₀ + g₀ * (δ_star - δ₀) - f δ_star :=
          sub_nonneg.mpr (le_add_of_mem_scalarConcaveSuperdiff h0c.2.1 δ_star)
        have heq0 : f δ₀ + g₀ * (δ_star - δ₀) = 0 := by linarith only [hlow, hge, hroot]
        have hδ₁_eq : δ₁ = δ_star := by
          have hgne : g₀ ≠ 0 := h0c.2.2.1.ne
          rw [h0c.2.2.2.1]
          have : g₀ * (δ₀ - δ_star) = f δ₀ := by linarith only [heq0]
          calc δ₀ - f δ₀ / g₀ = δ₀ - (g₀ * (δ₀ - δ_star)) / g₀ := by rw [this]
            _ = δ_star := by field_simp; ring
        have hf₁_zero : f δ₁ = 0 := by rw [hδ₁_eq, hroot]
        linarith only [h1c.1, hf₁_zero]
      rcases eq_or_lt_of_le hle_2 with h2_eq | hlt_root2
      · rw [← h2_eq, concaveBregmanDiv_self]; linarith
      · rw [concaveBregmanDiv_eq_of_lt hf hlt_root2, hroot, sub_zero]
        set h₂ := sInf (scalarConcaveSuperdiff f δ₂)
        have hh₂_mem : h₂ ∈ scalarConcaveSuperdiff f δ₂ := sInf_mem_scalarConcaveSuperdiff hf δ₂
        have hh₂_le0 : h₂ ≤ 0 := by
          have hsup := le_add_of_mem_scalarConcaveSuperdiff hh₂_mem δ_star
          have hf₂_nonpos : f δ₂ ≤ 0 := h1c.apply_next_nonpos
          have hmul : h₂ * (δ₂ - δ_star) ≤ 0 := by linarith
          have hpos_d : 0 < δ₂ - δ_star := sub_pos.mpr hlt_root2
          exact nonpos_of_mul_nonpos_left hmul hpos_d
        rcases eq_or_lt_of_le hh₂_le0 with hh₂_zero | hh₂_neg
        · have hf₂_zero : f δ₂ = 0 := by
            have hsup := le_add_of_mem_scalarConcaveSuperdiff hh₂_mem δ_star
            rw [hh₂_zero, zero_mul, add_zero, hroot] at hsup
            exact le_antisymm h1c.apply_next_nonpos hsup
          rw [hh₂_zero, zero_mul, add_zero, hf₂_zero]
          linarith
        · rcases h1 with ⟨_, _, _, _, hLA_pos, hδ₂_eq⟩
          have hLA_lt : δ₁ - 2 * f δ₁ / g₁ < δ_star := (hcross _).mpr hLA_pos
          have h2_eq : 2 * δ₂ - δ₁ = δ₁ - 2 * f δ₁ / g₁ := by rw [hδ₂_eq]; ring
          have h2_lin : 2 * δ₂ - δ₁ < δ_star := h2_eq.symm ▸ hLA_lt
          have hdist : δ_star - δ₁ < 2 * (δ_star - δ₂) := by linarith only [h2_lin]
          have hm1 : 2 * (f δ₂ + h₂ * (δ_star - δ₂)) ≤ 2 * (h₂ * (δ_star - δ₂)) := by
            linarith [h1c.apply_next_nonpos]
          have hm2 : 2 * (h₂ * (δ_star - δ₂)) < h₂ * (δ_star - δ₁) := by
            have : h₂ * (2 * (δ_star - δ₂)) < h₂ * (δ_star - δ₁) :=
              mul_lt_mul_of_neg_left hdist hh₂_neg
            linarith
          have h_anti : g₀ ≤ h₂ :=
            antitone_of_mem_scalarConcaveSuperdiff (hlt_12.trans hlt_01) hh₂_mem h0c.2.1
          have hm3 : h₂ * (δ_star - δ₁) ≤ g₀ * (δ_star - δ₁) :=
            mul_le_mul_of_nonpos_right h_anti (sub_neg.mpr (hlt_root2.trans hlt_12)).le
          have hgne : g₀ ≠ 0 := h0c.2.2.1.ne
          have hline0 : f δ₀ + g₀ * (δ₁ - δ₀) = 0 := by rw [h0c.2.2.2.1]; field_simp; ring
          have hm4 : g₀ * (δ_star - δ₁) = f δ₀ + g₀ * (δ_star - δ₀) := by
            linear_combination -hline0
          have hm5 : f δ₀ + g₀ * (δ_star - δ₀) ≤ concaveBregmanDiv f δ_star δ₀ := by
            simpa [hroot] using add_mul_sub_le_concaveBregmanDiv h0c.2.1 δ_star
          linarith only [hm1, hm2, hm3, hm4, hm5]
    · have h1_le := h1.concaveBregmanDiv_le hf hroot hcross
      have h0_half := h0.concaveBregmanDiv_lt_half_of_true hf hroot hcross
      linarith
  · have h1_half := h1.concaveBregmanDiv_lt_half_of_true hf hroot hcross
    have h0_le := h0.concaveBregmanDiv_le hf hroot hcross
    linarith

/-- Every iterate in a Look-Ahead Newton–Dinkelbach trace lies at or above `δ_star`. -/
theorem IsLookAheadNDTrace.root_le {f : ℝ → ℝ} {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ}
    {δ_star : ℝ} (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (htrace : IsLookAheadNDTrace f δ g succ k) :
    ∀ i ≤ k, δ_star ≤ δ i := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact not_lt.mp fun hlt ↦ not_le_of_gt ((hcross (δ 0)).mp hlt) htrace.1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hstep := htrace.2.2.2 m (Nat.lt_of_succ_le hi)
    have hf' : f (δ (m + 1)) ≤ 0 := hstep.apply_next_nonpos
    exact not_lt.mp fun hlt ↦ not_le_of_gt ((hcross (δ (m + 1))).mp hlt) hf'

/-- The parameters in a Look-Ahead Newton–Dinkelbach trace are strictly decreasing. -/
theorem IsLookAheadNDTrace.strictAnti {f : ℝ → ℝ} {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ}
    (htrace : IsLookAheadNDTrace f δ g succ k) :
    ∀ {i j}, i < j → j ≤ k → δ j < δ i := by
  intro i j hij hjk
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ m ih =>
    have hstep := htrace.2.2.2 m (Nat.lt_of_succ_le hjk)
    have hlt_step : δ (m + 1) < δ m := hstep.next_lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with him | rfl
    · exact hlt_step.trans (ih him (Nat.le_of_succ_le hjk))
    · exact hlt_step

/-- At every pre-final index `i + 1 < k` of a Look-Ahead Newton–Dinkelbach trace, the Bregman
divergence to `δ_star` is strictly positive. -/
theorem IsLookAheadNDTrace.concaveBregmanDiv_pos {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ} {δ_star : ℝ}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (htrace : IsLookAheadNDTrace f δ g succ k) {i : ℕ} (hi : i + 1 < k) :
    0 < concaveBregmanDiv f δ_star (δ i) := by
  have hstep_i := htrace.2.2.2 i (Nat.lt_of_succ_lt hi)
  have hstep_next := htrace.2.2.2 (i + 1) hi
  have hf_next : f (δ (i + 1)) < 0 := hstep_next.1
  have hle_next : δ_star ≤ δ (i + 1) := hstep_i.le_next hroot hcross
  have hlt_root : δ_star < δ i := hle_next.trans_lt hstep_i.next_lt
  by_contra hnot
  have hzero : concaveBregmanDiv f δ_star (δ i) = 0 :=
    le_antisymm (not_lt.mp hnot) (concaveBregmanDiv_nonneg_of_concaveOn hf δ_star (δ i))
  have hlow : f (δ i) + g i * (δ_star - δ i) - f δ_star ≤ 0 := by
    simpa [hzero] using add_mul_sub_le_concaveBregmanDiv hstep_i.2.1 δ_star
  have hge : 0 ≤ f (δ i) + g i * (δ_star - δ i) - f δ_star :=
    sub_nonneg.mpr (le_add_of_mem_scalarConcaveSuperdiff hstep_i.2.1 δ_star)
  have heq0 : f (δ i) + g i * (δ_star - δ i) = 0 := by linarith
  have hgne : g i ≠ 0 := hstep_i.2.2.1.ne
  have hq : f (δ i) / g i = δ i - δ_star := by
    have : g i * (δ i - δ_star) = f (δ i) := by linarith
    rw [← this]; field_simp
  cases hflag : succ i
  · have hδ_eq : δ (i + 1) = δ i - f (δ i) / g i := by
      have hspec := hstep_i.2.2.2.2
      rw [hflag] at hspec
      exact hspec.2
    rw [hq] at hδ_eq
    have : δ (i + 1) = δ_star := by linarith
    rw [this, hroot] at hf_next
    exact lt_irrefl 0 hf_next
  · have hδ_eq : δ (i + 1) = δ i - 2 * f (δ i) / g i := by
      have hspec := hstep_i.2.2.2.2
      rw [hflag] at hspec
      exact hspec.1
    have hlt_d : δ (i + 1) < δ_star := by
      have h2 : 2 * f (δ i) / g i = 2 * (f (δ i) / g i) := by ring
      rw [hδ_eq, h2, hq]
      linarith
    exact not_le_of_gt hlt_d hle_next

/-- Two-step strict Bregman halving along a Look-Ahead Newton–Dinkelbach trace. -/
theorem IsLookAheadNDTrace.concaveBregmanDiv_step_two {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ} {δ_star : ℝ}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (htrace : IsLookAheadNDTrace f δ g succ k) {i : ℕ} (hi : i + 2 ≤ k) :
    concaveBregmanDiv f δ_star (δ (i + 2)) <
      (1 / 2 : ℝ) * concaveBregmanDiv f δ_star (δ i) :=
  two_step_concaveBregmanDiv_lt_half hf hroot hcross
    (htrace.2.2.2 i (by omega)) (htrace.2.2.2 (i + 1) (by omega))

/-- Non-strict geometric decay bound along a Look-Ahead Newton–Dinkelbach trace: for every `i ≤ k`,
`concaveBregmanDiv f δ_star (δ i) ≤ (1 / 2 : ℝ) ^ (i / 2) * concaveBregmanDiv f δ_star (δ 0)`. -/
theorem IsLookAheadNDTrace.concaveBregmanDiv_le_pow {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ} {δ_star : ℝ}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (htrace : IsLookAheadNDTrace f δ g succ k) :
    ∀ i ≤ k, concaveBregmanDiv f δ_star (δ i) ≤
      (1 / 2 : ℝ) ^ (i / 2) * concaveBregmanDiv f δ_star (δ 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hik
    rcases lt_trichotomy i 1 with hi0 | hi1 | hi2
    · obtain rfl : i = 0 := by omega
      simp
    · subst hi1
      have hle := (htrace.2.2.2 0 hik).concaveBregmanDiv_le hf hroot hcross
      simpa using hle
    · have hi2_le : i - 2 + 2 ≤ k := by omega
      have htwo := htrace.concaveBregmanDiv_step_two hf hroot hcross hi2_le
      have hih := ih (i - 2) (by omega) (by omega)
      have hpow : (i / 2 : ℕ) = (i - 2) / 2 + 1 := by omega
      have hsplit : i - 2 + 2 = i := by omega
      rw [hsplit] at htwo
      rw [hpow, pow_succ']
      linarith

/-- Strict geometric decay bound along a Look-Ahead Newton–Dinkelbach trace for every `2 ≤ i ≤ k`:
`concaveBregmanDiv f δ_star (δ i) < (1 / 2 : ℝ) ^ (i / 2) * concaveBregmanDiv f δ_star (δ 0)`. -/
theorem IsLookAheadNDTrace.concaveBregmanDiv_lt_pow {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {δ g : ℕ → ℝ} {succ : ℕ → Bool} {k : ℕ} {δ_star : ℝ}
    (hroot : f δ_star = 0) (hcross : ∀ x, x < δ_star ↔ 0 < f x)
    (htrace : IsLookAheadNDTrace f δ g succ k) {i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    concaveBregmanDiv f δ_star (δ i) <
      (1 / 2 : ℝ) ^ (i / 2) * concaveBregmanDiv f δ_star (δ 0) := by
  have hi_eq : (i - 2) + 2 = i := by omega
  have htwo := htrace.concaveBregmanDiv_step_two hf hroot hcross (hi_eq ▸ hik)
  rw [hi_eq] at htwo
  have hih := htrace.concaveBregmanDiv_le_pow hf hroot hcross (i - 2) (by omega)
  have hpow : (i / 2 : ℕ) = (i - 2) / 2 + 1 := by omega
  rw [hpow, pow_succ']
  linarith

end LookAheadND

end PaperLib.Optimization
