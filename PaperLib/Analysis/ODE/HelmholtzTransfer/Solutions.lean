/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# One-Dimensional Piecewise-Continuous Helmholtz Equations: Admissibility and Well-Posedness

Wave-speed admissibility, finite unit-cell tilings, spatial reflections, weak (Volterra integral)
and classical $C^2$ solutions, and global Carathéodory well-posedness for the one-dimensional
Helmholtz equation $u''(x) + \frac{\omega^2}{c(x)^2} u(x) = 0$.

## Main definitions

* `PaperLib.Analysis.Helmholtz.IsAdmissibleWaveSpeedOn`,
  `PaperLib.Analysis.Helmholtz.IsAdmissibleWaveSpeed`: local and global wave-speed admissibility.
* `PaperLib.Analysis.Helmholtz.tiledWaveSpeed`,
  `PaperLib.Analysis.Helmholtz.reflectedWaveSpeed`: finite unit-cell tilings and even spatial
  reflections of wave speeds.
* `PaperLib.Analysis.Helmholtz.IsHelmholtzSolOn`,
  `PaperLib.Analysis.Helmholtz.IsHelmholtzSol`: local and global weak (Volterra integral) 1D
  Helmholtz solutions.
* `PaperLib.Analysis.Helmholtz.helmholtzRHS`, `PaperLib.Analysis.Helmholtz.ivpSolOn`,
  `PaperLib.Analysis.Helmholtz.globalSol`: first-order planar vector field and local/global
  Carathéodory IVP solutions.

## Main results

* `PaperLib.Analysis.Helmholtz.isAdmissibleWaveSpeed_tiledWaveSpeed`,
  `PaperLib.Analysis.Helmholtz.isAdmissibleWaveSpeed_reflectedWaveSpeed`: global admissibility of
  finite tilings and spatial reflections.
* `PaperLib.Analysis.Helmholtz.IsHelmholtzSol.on`,
  `PaperLib.Analysis.Helmholtz.hasDerivAt_deriv_of_isHelmholtzSolOn_of_continuousOn`,
  `PaperLib.Analysis.Helmholtz.hasDerivAt_deriv_of_isHelmholtzSol_of_continuousOn`,
  `PaperLib.Analysis.Helmholtz.isHelmholtzSol_iff_classical_of_continuous`: local $C^2$ regularity
  and classical equivalence.
* `PaperLib.Analysis.Helmholtz.isCaratheodoryLipschitzOn_helmholtzRHS`,
  `PaperLib.Analysis.Helmholtz.isHelmholtzSolOn_ivpSolOn`,
  `PaperLib.Analysis.Helmholtz.eqOn_ivpSolOn_of_integral`,
  `PaperLib.Analysis.Helmholtz.isHelmholtzSol_globalSol`,
  `PaperLib.Analysis.Helmholtz.eq_globalSol_of_isHelmholtzSol`,
  `PaperLib.Analysis.Helmholtz.eq_zero_of_isHelmholtzSol_of_zero_initial`: local and global
  Carathéodory well-posedness and uniqueness.

## References

* A. Kirsch and F. Hettlich, *The Mathematical Theory of Time-Harmonic Maxwell's Equations*,
  Applied Mathematical Sciences, Springer, 2014, doi:10.1007/978-3-319-11086-8.
* M. Ainsworth, P. Davies, D. Duncan, B. Rynne, and P. Martin, *Topics in Computational Wave
  Propagation*, LNCSE, Springer, 2003, doi:10.1007/978-3-642-55483-4.
* J. M. Melenk and S. Sauter, "Convergence analysis for finite element discretizations of the
  Helmholtz equation with Dirichlet-to-Neumann boundary conditions", *Math. Comp.* 79 (2010),
  1871–1914, doi:10.1090/s0025-5718-10-02362-8.
* J. M. Melenk and S. Sauter, "Wavenumber explicit convergence analysis for Galerkin
  discretizations of the Helmholtz equation", *SIAM J. Numer. Anal.* 49 (2011), 1210–1243,
  doi:10.1137/090776202.
* C. M. Linton, "The Green's function for the two-dimensional Helmholtz equation in periodic
  domains", *J. Eng. Math.* 33 (1998), 377–401, doi:10.1023/a:1004377501747.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.Analysis.Helmholtz

/-! ### 1. Piecewise-Continuous Wave Speeds and 1D Helmholtz Solutions -/

section WaveSpeeds

/-- A wave speed `c : ℝ → ℝ` is **admissible on `[a, b]`** if `c` is measurable and bounded
above and strictly away from zero on `[a, b]`. -/
@[expose] def IsAdmissibleWaveSpeedOn (c : ℝ → ℝ) (a b : ℝ) : Prop :=
  Measurable c ∧ ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t ∧ c t ≤ cMax

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.IsAdmissibleWaveSpeedOn`. -/
theorem isAdmissibleWaveSpeedOn_def (c : ℝ → ℝ) (a b : ℝ) :
    IsAdmissibleWaveSpeedOn c a b =
      (Measurable c ∧ ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t ∧ c t ≤ cMax) := rfl

/-- Equivalence unfolding `PaperLib.Analysis.Helmholtz.IsAdmissibleWaveSpeedOn`. -/
@[grind =]
theorem isAdmissibleWaveSpeedOn_iff (c : ℝ → ℝ) (a b : ℝ) :
    IsAdmissibleWaveSpeedOn c a b ↔
      Measurable c ∧ ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t ∧ c t ≤ cMax :=
  Iff.rfl

/-- Measurability of a wave speed profile admissible on `[a, b]`. -/
theorem IsAdmissibleWaveSpeedOn.measurable {c : ℝ → ℝ} {a b : ℝ}
    (hc : IsAdmissibleWaveSpeedOn c a b) : Measurable c := hc.1

/-- Restriction of an admissible wave speed profile to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsAdmissibleWaveSpeedOn.mono {c : ℝ → ℝ} {a b a' b' : ℝ}
    (hc : IsAdmissibleWaveSpeedOn c a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsAdmissibleWaveSpeedOn c a' b' := by
  obtain ⟨hm, cMin, cMax, hcMin, hbd⟩ := hc
  exact ⟨hm, cMin, cMax, hcMin, fun t ht ↦ hbd t ⟨ha.trans ht.1, ht.2.trans hb⟩⟩

/-- Strict positivity on `[a, b]` of an admissible wave speed profile. -/
theorem IsAdmissibleWaveSpeedOn.pos {c : ℝ → ℝ} {a b t : ℝ}
    (hc : IsAdmissibleWaveSpeedOn c a b) (ht : t ∈ Set.Icc a b) : 0 < c t := by
  obtain ⟨_, cMin, _, hcMin, hbd⟩ := hc; exact hcMin.trans_le (hbd t ht).1

/-- Nonvanishing on `[a, b]` of an admissible wave speed profile. -/
theorem IsAdmissibleWaveSpeedOn.ne_zero {c : ℝ → ℝ} {a b t : ℝ}
    (hc : IsAdmissibleWaveSpeedOn c a b) (ht : t ∈ Set.Icc a b) : c t ≠ 0 := (hc.pos ht).ne'

/-- Translation invariance of `IsAdmissibleWaveSpeedOn`. -/
theorem isAdmissibleWaveSpeedOn_translate_iff (c : ℝ → ℝ) (a b s : ℝ) :
    IsAdmissibleWaveSpeedOn (fun t ↦ c (t + s)) a b ↔
      IsAdmissibleWaveSpeedOn c (a + s) (b + s) := by
  constructor
  · rintro ⟨hm, cMin, cMax, hcMin, hbd⟩
    have hm' : Measurable c := by
      have heq : c = (fun t ↦ c (t + s)) ∘ (fun y ↦ y - s) := by ext y; simp [sub_add_cancel]
      exact heq ▸ hm.comp (measurable_id.sub_const s)
    exact ⟨hm', cMin, cMax, hcMin, fun y hy ↦ by
      simpa [sub_add_cancel] using hbd (y - s) ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  · rintro ⟨hm, cMin, cMax, hcMin, hbd⟩
    exact ⟨hm.comp (measurable_id.add_const s), cMin, cMax, hcMin,
      fun t ht ↦ hbd (t + s) ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- A wave speed `c : ℝ → ℝ` is **globally admissible** if `c` is measurable and bounded above
and strictly away from zero on every compact interval `[a, b]`. -/
@[expose] def IsAdmissibleWaveSpeed (c : ℝ → ℝ) : Prop :=
  Measurable c ∧ ∀ a b : ℝ, a ≤ b →
    ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t ∧ c t ≤ cMax

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.IsAdmissibleWaveSpeed`. -/
theorem isAdmissibleWaveSpeed_def (c : ℝ → ℝ) :
    IsAdmissibleWaveSpeed c =
      (Measurable c ∧ ∀ a b : ℝ, a ≤ b →
        ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t ∧ c t ≤ cMax) := rfl

/-- Equivalence unfolding `PaperLib.Analysis.Helmholtz.IsAdmissibleWaveSpeed`. -/
@[grind =]
theorem isAdmissibleWaveSpeed_iff (c : ℝ → ℝ) :
    IsAdmissibleWaveSpeed c ↔
      Measurable c ∧ ∀ a b : ℝ, a ≤ b →
        ∃ cMin cMax : ℝ, 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t ∧ c t ≤ cMax := Iff.rfl

/-- Measurability of a globally admissible wave speed profile. -/
theorem IsAdmissibleWaveSpeed.measurable {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) :
    Measurable c := hc.1

/-- Restriction of a globally admissible wave speed profile to any compact interval `[a, b]`. -/
theorem IsAdmissibleWaveSpeed.on {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) {a b : ℝ}
    (_hab : a ≤ b) : IsAdmissibleWaveSpeedOn c a b := ⟨hc.1, hc.2 a b _hab⟩

/-- Strict positivity everywhere on `ℝ` of a globally admissible wave speed profile. -/
theorem IsAdmissibleWaveSpeed.pos {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (t : ℝ) : 0 < c t :=
  (hc.on (le_refl t)).pos (Set.left_mem_Icc.mpr (le_refl t))

/-- Nonvanishing everywhere on `ℝ` of a globally admissible wave speed profile. -/
theorem IsAdmissibleWaveSpeed.ne_zero {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (t : ℝ) :
    c t ≠ 0 := (hc.pos t).ne'

/-- Translation invariance of global wave speed admissibility. -/
theorem IsAdmissibleWaveSpeed.translate {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (s : ℝ) :
    IsAdmissibleWaveSpeed (fun t ↦ c (t + s)) :=
  ⟨hc.1.comp (measurable_id.add_const s), fun a b hab ↦
    ((isAdmissibleWaveSpeedOn_translate_iff c a b s).mpr (hc.on (add_le_add_left hab s))).2⟩

/-- Spatial reversal invariance of global wave speed admissibility. -/
theorem IsAdmissibleWaveSpeed.neg {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) :
    IsAdmissibleWaveSpeed (fun t ↦ c (-t)) := by
  refine ⟨hc.1.comp measurable_neg, fun a b hab ↦ ?_⟩
  obtain ⟨_, cMin, cMax, hcMin, hbd⟩ := hc.on (neg_le_neg hab)
  exact ⟨cMin, cMax, hcMin, fun t ht ↦ hbd (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩

/-- Finite unit-cell tiling of two unit-interval profiles `cA` (`true`) and `cB` (`false`) along
a binary word `w : List Bool`, equal to `1` outside `[0, w.length)`. -/
@[expose] noncomputable def tiledWaveSpeed (cA cB : ℝ → ℝ) (w : List Bool) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    match w[⌊x⌋₊]? with
    | some true => cA (x - ⌊x⌋₊)
    | some false => cB (x - ⌊x⌋₊)
    | none => 1
  else 1

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.tiledWaveSpeed`. -/
theorem tiledWaveSpeed_def (cA cB : ℝ → ℝ) (w : List Bool) (x : ℝ) :
    tiledWaveSpeed cA cB w x =
      if 0 ≤ x then
        match w[⌊x⌋₊]? with
        | some true => cA (x - ⌊x⌋₊)
        | some false => cB (x - ⌊x⌋₊)
        | none => 1
      else 1 := rfl

/-- Evaluation of `tiledWaveSpeed` on the `k`-th unit cell `[k, k + 1)` for `k < w.length`. -/
theorem tiledWaveSpeed_apply_of_mem_Ico (cA cB : ℝ → ℝ) (w : List Bool) {k : ℕ}
    (hk : k < w.length) {x : ℝ} (hx : x ∈ Set.Ico (k : ℝ) (k + 1)) :
    tiledWaveSpeed cA cB w x = (if w[k] then cA else cB) (x - k) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hx.1
  have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff hx0).mpr ⟨hx.1, hx.2⟩
  simp only [tiledWaveSpeed_def, hx0, ↓reduceIte, hfl, List.getElem?_eq_getElem hk]
  cases w[k] <;> rfl

/-- Outside `[0, ∞)`, `tiledWaveSpeed` equals `1`. -/
theorem tiledWaveSpeed_eq_one_of_neg (cA cB : ℝ → ℝ) (w : List Bool) {x : ℝ} (hx : x < 0) :
    tiledWaveSpeed cA cB w x = 1 := by simp [tiledWaveSpeed_def, not_le_of_gt hx]

/-- Beyond `[0, w.length)`, `tiledWaveSpeed` equals `1`. -/
theorem tiledWaveSpeed_eq_one_of_length_le (cA cB : ℝ → ℝ) (w : List Bool) {x : ℝ}
    (hx : (w.length : ℝ) ≤ x) : tiledWaveSpeed cA cB w x = 1 := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg w.length).trans hx
  simp [tiledWaveSpeed_def, hx0, List.getElem?_eq_none (Nat.le_floor hx)]

private lemma tiledWaveSpeed_eq_sum_indicator (cA cB : ℝ → ℝ) (w : List Bool) :
    tiledWaveSpeed cA cB w = fun x ↦
      1 + ∑ k ∈ Finset.range w.length,
        Set.indicator (Set.Ico (k : ℝ) (k + 1))
          (fun t : ℝ ↦ (if w[k]? = some true then cA (t - k) else cB (t - k)) - 1) x := by
  ext x
  let f : ℕ → ℝ → ℝ := fun k t ↦ (if w[k]? = some true then cA (t - k) else cB (t - k)) - 1
  have hzero : (∀ k ∈ Finset.range w.length, x ∉ Set.Ico (k : ℝ) (k + 1)) →
      (∑ k ∈ Finset.range w.length, Set.indicator (Set.Ico (k : ℝ) (k + 1)) (f k) x) = 0 :=
    fun h ↦ Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (h k hk) (f k)
  by_cases hx0 : 0 ≤ x
  · by_cases hxlen : x < w.length
    · set m : ℕ := ⌊x⌋₊
      have hm_lt : m < w.length := (Nat.floor_lt hx0).mpr hxlen
      have hx_mem : x ∈ Set.Ico (m : ℝ) (m + 1) := ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
      have hsum : (∑ k ∈ Finset.range w.length, Set.indicator (Set.Ico (k : ℝ) (k + 1)) (f k) x) =
          f m x := by
        rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm_lt) fun k _ hk ↦
          Set.indicator_of_notMem (fun hm ↦ hk ((Nat.floor_eq_iff hx0).mpr hm).symm) (f k),
          Set.indicator_of_mem hx_mem]
      rw [hsum, tiledWaveSpeed_apply_of_mem_Ico cA cB w hm_lt hx_mem]
      dsimp only [f]; rw [List.getElem?_eq_getElem hm_lt]; cases w[m] <;> simp
    · rw [tiledWaveSpeed_eq_one_of_length_le cA cB w (le_of_not_gt hxlen), hzero, add_zero]
      intro k hk hmem
      have hk1 : (k : ℝ) + 1 ≤ w.length := by exact_mod_cast Finset.mem_range.mp hk
      linarith [hmem.2]
  · rw [tiledWaveSpeed_eq_one_of_neg cA cB w (lt_of_not_ge hx0), hzero, add_zero]
    intro k _ hmem; linarith [Nat.cast_nonneg (α := ℝ) k, hmem.1]

/-- Finite unit-cell tilings of unit-interval admissible wave speeds are globally admissible. -/
theorem isAdmissibleWaveSpeed_tiledWaveSpeed {cA cB : ℝ → ℝ}
    (hcA : IsAdmissibleWaveSpeedOn cA 0 1) (hcB : IsAdmissibleWaveSpeedOn cB 0 1)
    (w : List Bool) : IsAdmissibleWaveSpeed (tiledWaveSpeed cA cB w) := by
  obtain ⟨hmA, cMinA, cMaxA, hcMinA, hbdA⟩ := hcA
  obtain ⟨hmB, cMinB, cMaxB, hcMinB, hbdB⟩ := hcB
  have hm : Measurable (tiledWaveSpeed cA cB w) := by
    rw [tiledWaveSpeed_eq_sum_indicator]
    refine measurable_const.add (Finset.measurable_sum _ fun k _ ↦
      Measurable.indicator ?_ measurableSet_Ico)
    by_cases hw : w[k]? = some true
    · simp only [hw, ↓reduceIte]; exact (hmA.comp (measurable_id.sub_const (k : ℝ))).sub_const 1
    · simp only [hw, ↓reduceIte]; exact (hmB.comp (measurable_id.sub_const (k : ℝ))).sub_const 1
  refine ⟨hm, fun _ _ _ ↦ ⟨min 1 (min cMinA cMinB), max 1 (max cMaxA cMaxB),
    lt_min zero_lt_one (lt_min hcMinA hcMinB), fun x _ ↦ ?_⟩⟩
  by_cases hx0 : 0 ≤ x
  · by_cases hxlen : x < w.length
    · set k : ℕ := ⌊x⌋₊
      have hk : k < w.length := (Nat.floor_lt hx0).mpr hxlen
      have hx_mem : x ∈ Set.Ico (k : ℝ) (k + 1) := ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
      have hunit : x - k ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx_mem.1, by linarith [hx_mem.2]⟩
      rw [tiledWaveSpeed_apply_of_mem_Ico cA cB w hk hx_mem]
      cases w[k]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (hbdB _ hunit).1),
          (hbdB _ hunit).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
      · simp only [↓reduceIte]
        exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans (hbdA _ hunit).1),
          (hbdA _ hunit).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · rw [tiledWaveSpeed_eq_one_of_length_le cA cB w (le_of_not_gt hxlen)]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · rw [tiledWaveSpeed_eq_one_of_neg cA cB w (lt_of_not_ge hx0)]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- Even spatial reflection of a half-line wave speed profile `cPos : ℝ → ℝ` across `x = 0`. -/
@[expose] noncomputable def reflectedWaveSpeed (cPos : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then cPos x else cPos (-x)

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.reflectedWaveSpeed`. -/
theorem reflectedWaveSpeed_def (cPos : ℝ → ℝ) (x : ℝ) :
    reflectedWaveSpeed cPos x = if 0 ≤ x then cPos x else cPos (-x) := rfl

/-- Evaluation of `reflectedWaveSpeed cPos` on `[0, ∞)`. -/
@[simp, grind =]
theorem reflectedWaveSpeed_of_nonneg (cPos : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    reflectedWaveSpeed cPos x = cPos x := by simp [reflectedWaveSpeed_def, hx]

/-- Evaluation of `reflectedWaveSpeed cPos` on `(-∞, 0)`. -/
@[simp, grind =]
theorem reflectedWaveSpeed_of_neg (cPos : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    reflectedWaveSpeed cPos x = cPos (-x) := by simp [reflectedWaveSpeed_def, not_le_of_gt hx]

/-- Even symmetry `reflectedWaveSpeed cPos (-x) = reflectedWaveSpeed cPos x` for all `x : ℝ`. -/
@[simp, grind =]
theorem reflectedWaveSpeed_neg (cPos : ℝ → ℝ) (x : ℝ) :
    reflectedWaveSpeed cPos (-x) = reflectedWaveSpeed cPos x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [reflectedWaveSpeed_of_neg cPos hx, reflectedWaveSpeed_of_nonneg cPos (neg_pos.mpr hx).le]
  · simp
  · rw [reflectedWaveSpeed_of_nonneg cPos hx.le,
      reflectedWaveSpeed_of_neg cPos (neg_lt_zero.mpr hx), neg_neg]

/-- Even reflection preserves global wave speed admissibility. -/
theorem isAdmissibleWaveSpeed_reflectedWaveSpeed {cPos : ℝ → ℝ}
    (hc : IsAdmissibleWaveSpeed cPos) : IsAdmissibleWaveSpeed (reflectedWaveSpeed cPos) := by
  refine ⟨Measurable.ite measurableSet_Ici hc.1 (hc.1.comp measurable_neg), fun a b _ ↦ ?_⟩
  set M : ℝ := max (max |a| |b|) 0
  obtain ⟨_, cMin, cMax, hcMin, hbd⟩ := hc.on (le_max_right (max |a| |b|) 0)
  refine ⟨cMin, cMax, hcMin, fun x hx ↦ ?_⟩
  have habs : |x| ≤ M :=
    (abs_le.mpr ⟨by linarith [hx.1, neg_le_abs a, le_max_left |a| |b|],
      by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩).trans (le_max_left _ _)
  rcases le_total 0 x with hx0 | hx0
  · rw [reflectedWaveSpeed_of_nonneg cPos hx0]
    exact hbd x ⟨hx0, (le_abs_self x).trans habs⟩
  · rw [reflectedWaveSpeed_def]
    split_ifs with h
    · exact hbd x ⟨h, (le_abs_self x).trans habs⟩
    · exact hbd (-x) ⟨neg_nonneg.mpr hx0, (neg_le_abs x).trans habs⟩

end WaveSpeeds

section Solutions

/-- A function `u : ℝ → ℝ` is a **1D Helmholtz solution on `[a, b]`** at frequency `ω` for wave
speed `c` if `u` is differentiable within `[a, b]` on `[a, b]` and `u'` satisfies the Volterra
integral identity `u' t - u' s = ∫ τ in s..t, -(ω ^ 2 / c τ ^ 2) * u τ` for all `s, t ∈ [a, b]`. -/
@[expose] def IsHelmholtzSolOn (c : ℝ → ℝ) (ω a b : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (deriv u t) (Set.Icc a b) t) ∧
    (∀ s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) MeasureTheory.volume s t ∧
        deriv u t - deriv u s = ∫ τ in s..t, -(ω ^ 2 / c τ ^ 2) * u τ)

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.IsHelmholtzSolOn`. -/
theorem isHelmholtzSolOn_def (c : ℝ → ℝ) (ω a b : ℝ) (u : ℝ → ℝ) :
    IsHelmholtzSolOn c ω a b u =
      ((∀ t ∈ Set.Icc a b, HasDerivWithinAt u (deriv u t) (Set.Icc a b) t) ∧
        (∀ s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
          IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) MeasureTheory.volume s t ∧
            deriv u t - deriv u s = ∫ τ in s..t, -(ω ^ 2 / c τ ^ 2) * u τ)) := rfl

/-- Equivalence unfolding `PaperLib.Analysis.Helmholtz.IsHelmholtzSolOn`. -/
@[grind =]
theorem isHelmholtzSolOn_iff (c : ℝ → ℝ) (ω a b : ℝ) (u : ℝ → ℝ) :
    IsHelmholtzSolOn c ω a b u ↔
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt u (deriv u t) (Set.Icc a b) t) ∧
        (∀ s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
          IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) MeasureTheory.volume s t ∧
            deriv u t - deriv u s = ∫ τ in s..t, -(ω ^ 2 / c τ ^ 2) * u τ) := Iff.rfl

/-- Restriction of a 1D Helmholtz solution on `[a, b]` to a subinterval `[a', b'] ⊆ [a, b]`. -/
theorem IsHelmholtzSolOn.mono {c : ℝ → ℝ} {ω a b a' b' : ℝ} {u : ℝ → ℝ}
    (hu : IsHelmholtzSolOn c ω a b u) (ha : a ≤ a') (hb : b' ≤ b) :
    IsHelmholtzSolOn c ω a' b' u :=
  ⟨fun t ht ↦ (hu.1 t (Set.Icc_subset_Icc ha hb ht)).mono (Set.Icc_subset_Icc ha hb),
    fun s t hs ht ↦ hu.2 s t (Set.Icc_subset_Icc ha hb hs) (Set.Icc_subset_Icc ha hb ht)⟩

/-- Continuity on `[a, b]` of a 1D Helmholtz solution on `[a, b]`. -/
theorem IsHelmholtzSolOn.continuousOn {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hu : IsHelmholtzSolOn c ω a b u) : ContinuousOn u (Set.Icc a b) :=
  fun t ht ↦ (hu.1 t ht).continuousWithinAt

/-- Continuity of `deriv u` on `[a, b]` for a 1D Helmholtz solution on `[a, b]`. -/
theorem IsHelmholtzSolOn.continuousOn_deriv {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hu : IsHelmholtzSolOn c ω a b u) : ContinuousOn (deriv u) (Set.Icc a b) := by
  have hi : IntegrableOn (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) (uIcc a b) volume := by
    rw [uIcc_of_le hab, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hu.2 a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)).1
  have hprim : ContinuousOn (fun t ↦ deriv u a + ∫ τ in a..t, -(ω ^ 2 / c τ ^ 2) * u τ)
      (Set.Icc a b) :=
    continuousOn_const.add (uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval hi)
  exact hprim.congr fun t ht ↦ by linarith [(hu.2 a t (left_mem_Icc.mpr hab) ht).2]

/-- Volterra integral representation `u t = u a + ∫ s in a..t, deriv u s` on `[a, b]`. -/
theorem IsHelmholtzSolOn.eq_add_intervalIntegral {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hu : IsHelmholtzSolOn c ω a b u) :
    ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, deriv u s := by
  intro t ht
  have hint : IntervalIntegrable (deriv u) volume a t :=
    ((hu.continuousOn_deriv hab).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hu.1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) hint
  linarith

/-- Invariance of `IsHelmholtzSolOn` under modifying `c` on a Lebesgue null subset of `[a, b]`. -/
theorem IsHelmholtzSolOn.congr_ae {c₁ c₂ : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hc : c₁ =ᵐ[volume.restrict (Set.Icc a b)] c₂)
    (hu : IsHelmholtzSolOn c₁ ω a b u) : IsHelmholtzSolOn c₂ ω a b u := by
  refine ⟨hu.1, fun s t hs ht ↦ ?_⟩
  obtain ⟨hi, heq⟩ := hu.2 s t hs ht
  have hae : ∀ᵐ τ, τ ∈ uIoc s t →
      -(ω ^ 2 / c₁ τ ^ 2) * u τ = -(ω ^ 2 / c₂ τ ^ 2) * u τ := by
    have hs' : s ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have ht' : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hsub : uIoc s t ⊆ Icc a b :=
      Ioc_subset_Icc_self.trans ((uIcc_of_le hab).symm ▸ uIcc_subset_uIcc hs' ht')
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hc] with τ hτ hmem
    rw [hτ (hsub hmem)]
  exact ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae),
    heq.trans (intervalIntegral.integral_congr_ae hae)⟩

/-- Invariance of `IsHelmholtzSolOn` under modifying `c` outside the open interval `(a, b)`. -/
theorem IsHelmholtzSolOn.congr_Ioo {c₁ c₂ : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hc : ∀ x ∈ Set.Ioo a b, c₁ x = c₂ x)
    (hu : IsHelmholtzSolOn c₁ ω a b u) : IsHelmholtzSolOn c₂ ω a b u := by
  refine hu.congr_ae hab ?_
  change ∀ᵐ x ∂volume.restrict (Set.Icc a b), c₁ x = c₂ x
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnea : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hneb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hnea, hneb] with x hxa hxb hx
  exact hc x ⟨hx.1.lt_of_ne' hxa, hx.2.lt_of_ne hxb⟩

/-- Linear combination of two 1D Helmholtz solutions on `[a, b]`. -/
theorem IsHelmholtzSolOn.linear_comb {c : ℝ → ℝ} {ω a b : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁_diff : Differentiable ℝ u₁) (hu₂_diff : Differentiable ℝ u₂)
    (hu₁ : IsHelmholtzSolOn c ω a b u₁) (hu₂ : IsHelmholtzSolOn c ω a b u₂) (α β : ℝ) :
    IsHelmholtzSolOn c ω a b (fun t ↦ α * u₁ t + β * u₂ t) := by
  have hderiv : ∀ t, deriv (fun s ↦ α * u₁ s + β * u₂ s) t = α * deriv u₁ t + β * deriv u₂ t :=
    fun t ↦ ((hu₁_diff t).hasDerivAt.const_mul α |>.add
      ((hu₂_diff t).hasDerivAt.const_mul β)).deriv
  refine ⟨fun t _ ↦ (hderiv t ▸ ((hu₁_diff t).hasDerivAt.const_mul α |>.add
    ((hu₂_diff t).hasDerivAt.const_mul β))).hasDerivWithinAt, fun s t hs ht ↦ ?_⟩
  obtain ⟨hi₁, heq₁⟩ := hu₁.2 s t hs ht
  obtain ⟨hi₂, heq₂⟩ := hu₂.2 s t hs ht
  have hfn : (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * (α * u₁ τ + β * u₂ τ)) =
      fun τ ↦ α * (-(ω ^ 2 / c τ ^ 2) * u₁ τ) + β * (-(ω ^ 2 / c τ ^ 2) * u₂ τ) := by
    ext τ; ring
  rw [hfn, hderiv t, hderiv s,
    intervalIntegral.integral_add (IntervalIntegrable.const_mul hi₁ α)
      (IntervalIntegrable.const_mul hi₂ β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← heq₁, ← heq₂]
  refine ⟨IntervalIntegrable.add (IntervalIntegrable.const_mul hi₁ α)
    (IntervalIntegrable.const_mul hi₂ β), by ring⟩

/-- A function `u : ℝ → ℝ` is a **global 1D Helmholtz solution** at frequency `ω` for wave speed `c`
if `u` is everywhere differentiable on `ℝ` and `u'` satisfies the Volterra integral identity on
every compact interval `[a, b]`. -/
@[expose] def IsHelmholtzSol (c : ℝ → ℝ) (ω : ℝ) (u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ ∀ a b : ℝ, a ≤ b →
    IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) MeasureTheory.volume a b ∧
      deriv u b - deriv u a = ∫ τ in a..b, -(ω ^ 2 / c τ ^ 2) * u τ

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.IsHelmholtzSol`. -/
theorem isHelmholtzSol_def (c : ℝ → ℝ) (ω : ℝ) (u : ℝ → ℝ) :
    IsHelmholtzSol c ω u =
      (Differentiable ℝ u ∧ ∀ a b : ℝ, a ≤ b →
        IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) MeasureTheory.volume a b ∧
          deriv u b - deriv u a = ∫ τ in a..b, -(ω ^ 2 / c τ ^ 2) * u τ) := rfl

/-- Equivalence unfolding `PaperLib.Analysis.Helmholtz.IsHelmholtzSol`. -/
@[grind =]
theorem isHelmholtzSol_iff (c : ℝ → ℝ) (ω : ℝ) (u : ℝ → ℝ) :
    IsHelmholtzSol c ω u ↔
      Differentiable ℝ u ∧ ∀ a b : ℝ, a ≤ b →
        IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) MeasureTheory.volume a b ∧
          deriv u b - deriv u a = ∫ τ in a..b, -(ω ^ 2 / c τ ^ 2) * u τ := Iff.rfl

/-- Restriction of a global 1D Helmholtz solution to any compact interval `[a, b]`. -/
theorem IsHelmholtzSol.on {c : ℝ → ℝ} {ω : ℝ} {u : ℝ → ℝ}
    (hu : IsHelmholtzSol c ω u) {a b : ℝ} (_hab : a ≤ b) :
    IsHelmholtzSolOn c ω a b u := by
  refine ⟨fun t _ ↦ (hu.1 t).hasDerivAt.hasDerivWithinAt, fun s t _ _ ↦ ?_⟩
  rcases le_total s t with hst | hts
  · exact hu.2 s t hst
  · obtain ⟨hi, heq⟩ := hu.2 t s hts
    exact ⟨hi.symm, by rw [intervalIntegral.integral_symm, ← heq]; ring⟩

/-- Local $C^2$ regularity and classical ODE satisfaction on any open interval `(a, b)` where `c` is
continuous and nonvanishing. -/
theorem hasDerivAt_deriv_of_isHelmholtzSolOn_of_continuousOn {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hu : IsHelmholtzSolOn c ω a b u) (hab : a < b)
    (hc : ContinuousOn c (Set.Ioo a b)) (hc0 : ∀ t ∈ Set.Ioo a b, c t ≠ 0) :
    ∀ t ∈ Set.Ioo a b, HasDerivAt (deriv u) (-(ω ^ 2 / c t ^ 2) * u t) t := by
  intro t ht
  let g : ℝ → ℝ := fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ
  have hg_cont : ContinuousOn g (Set.Ioo a b) :=
    ((continuousOn_const.div (hc.pow 2) (fun τ hτ ↦ pow_ne_zero 2 (hc0 τ hτ))).neg).mul
      (hu.continuousOn.mono Ioo_subset_Icc_self)
  have hderivF : HasDerivAt (fun r ↦ deriv u a + ∫ τ in a..r, g τ) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (hu.2 a t (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self ht)).1
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hg_cont t ht)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add (deriv u a)
  refine hderivF.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  linarith [(hu.2 a r (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hr)).2]

/-- Local $C^2$ regularity and classical ODE satisfaction for a global Helmholtz solution on any
open interval `(a, b)` where `c` is continuous and nonvanishing. -/
theorem hasDerivAt_deriv_of_isHelmholtzSol_of_continuousOn {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hu : IsHelmholtzSol c ω u) (hab : a < b)
    (hc : ContinuousOn c (Set.Ioo a b)) (hc0 : ∀ t ∈ Set.Ioo a b, c t ≠ 0) :
    ∀ t ∈ Set.Ioo a b, HasDerivAt (deriv u) (-(ω ^ 2 / c t ^ 2) * u t) t :=
  hasDerivAt_deriv_of_isHelmholtzSolOn_of_continuousOn (hu.on hab.le) hab hc hc0

/-- **Classical $C^2$ Equivalence Theorem**: when `c : ℝ → ℝ` is continuous and nowhere zero on
`ℝ`, `IsHelmholtzSol c ω u` holds if and only if `u` is twice differentiable on `ℝ` and solves
`u''(t) + (ω ^ 2 / c(t) ^ 2) u(t) = 0` everywhere on `ℝ`. -/
theorem isHelmholtzSol_iff_classical_of_continuous {c : ℝ → ℝ} {ω : ℝ} {u : ℝ → ℝ}
    (hc : Continuous c) (hc0 : ∀ t, c t ≠ 0) :
    IsHelmholtzSol c ω u ↔
      Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
        ∀ t, deriv (deriv u) t + (ω ^ 2 / c t ^ 2) * u t = 0 := by
  constructor
  · intro hu
    have hd2 : ∀ t : ℝ, HasDerivAt (deriv u) (-(ω ^ 2 / c t ^ 2) * u t) t := fun t ↦
      hasDerivAt_deriv_of_isHelmholtzSol_of_continuousOn hu
        ((sub_lt_self t zero_lt_one).trans (lt_add_of_pos_right t zero_lt_one))
        hc.continuousOn (fun τ _ ↦ hc0 τ) t
        ⟨sub_lt_self t zero_lt_one, lt_add_of_pos_right t zero_lt_one⟩
    exact ⟨hu.1, fun t ↦ (hd2 t).differentiableAt, fun t ↦ by rw [(hd2 t).deriv]; ring⟩
  · rintro ⟨hu1, hu2, heq⟩
    refine ⟨hu1, fun a b _ ↦ ?_⟩
    have hg_cont : Continuous (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * u τ) :=
      ((continuous_const.div (hc.pow 2) (fun τ ↦ pow_ne_zero 2 (hc0 τ))).neg).mul hu1.continuous
    exact ⟨hg_cont.intervalIntegrable a b, (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ (hu2 τ).hasDerivAt.congr_deriv (by linarith [heq τ]))
      (hg_cont.intervalIntegrable a b)).symm⟩

end Solutions

/-! ### 2. Global Carathéodory Well-Posedness -/

section WellPosedness

/-- First-order planar vector field `(t, (u, v)) ↦ (v, -(ω ^ 2 / c(t) ^ 2) u)` associated with
the 1D Helmholtz equation. -/
@[expose] noncomputable def helmholtzRHS (c : ℝ → ℝ) (ω : ℝ) (t : ℝ) (y : Fin 2 → ℝ) :
    Fin 2 → ℝ := ![y 1, -(ω ^ 2 / c t ^ 2) * y 0]

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.helmholtzRHS`. -/
theorem helmholtzRHS_def (c : ℝ → ℝ) (ω : ℝ) (t : ℝ) (y : Fin 2 → ℝ) :
    helmholtzRHS c ω t y = ![y 1, -(ω ^ 2 / c t ^ 2) * y 0] := rfl

/-- Zeroth coordinate of `helmholtzRHS`. -/
@[simp, grind =]
theorem helmholtzRHS_zero (c : ℝ → ℝ) (ω : ℝ) (t : ℝ) (y : Fin 2 → ℝ) :
    helmholtzRHS c ω t y 0 = y 1 := rfl

/-- First coordinate of `helmholtzRHS`. -/
@[simp, grind =]
theorem helmholtzRHS_one (c : ℝ → ℝ) (ω : ℝ) (t : ℝ) (y : Fin 2 → ℝ) :
    helmholtzRHS c ω t y 1 = -(ω ^ 2 / c t ^ 2) * y 0 := rfl

private lemma fin_two_norm_le {y : Fin 2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h0 : |y 0| ≤ M) (h1 : |y 1| ≤ M) : ‖y‖ ≤ M := by
  rw [pi_norm_le_iff_of_nonneg hM]; intro i; fin_cases i <;> simpa [Real.norm_eq_abs]

private lemma abs_fin_two_zero_le (y : Fin 2 → ℝ) : |y 0| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0

private lemma abs_fin_two_one_le (y : Fin 2 → ℝ) : |y 1| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1

/-- When `c` is measurable and bounded below by `cMin > 0` on `[a, b]` (`a ≤ b`), `helmholtzRHS c ω`
is $L^1$-Carathéodory-Lipschitz on `[a, b]` with constant weight `max 1 (ω ^ 2 / cMin ^ 2)`. -/
theorem isCaratheodoryLipschitzOn_helmholtzRHS {c : ℝ → ℝ} {ω a b cMin : ℝ}
    (hab : a ≤ b) (hc : Measurable c) (hcMin : 0 < cMin)
    (hlow : ∀ t ∈ Set.Icc a b, cMin ≤ c t) :
    ODE.IsCaratheodoryLipschitzOn (helmholtzRHS c ω) a b
      (fun _ ↦ max 1 (ω ^ 2 / cMin ^ 2)) := by
  set K : ℝ := max 1 (ω ^ 2 / cMin ^ 2)
  have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hK_nn, fun y ↦ ?_, ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact measurable_const
    · exact ((measurable_const.div (hc.pow_const 2)).neg).mul_const (y 0)
  · have hzero : (fun t ↦ helmholtzRHS c ω t 0) = 0 := by ext t i; fin_cases i <;> simp
    rw [hzero]; exact integrableOn_zero
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht y z ↦ ?_
    have hct : cMin ≤ c t := hlow t ht
    have hsq : cMin ^ 2 ≤ c t ^ 2 := sq_le_sq' (by linarith [hcMin.trans_le hct]) hct
    have hcoeff : ω ^ 2 / c t ^ 2 ≤ K :=
      (div_le_div_of_nonneg_left (sq_nonneg ω) (sq_pos_of_pos hcMin) hsq).trans (le_max_right 1 _)
    refine fin_two_norm_le (mul_nonneg hK_nn (norm_nonneg _)) ?_ ?_
    · exact (abs_fin_two_one_le (y - z)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · change |-(ω ^ 2 / c t ^ 2) * y 0 - -(ω ^ 2 / c t ^ 2) * z 0| ≤ K * ‖y - z‖
      have heq : -(ω ^ 2 / c t ^ 2) * y 0 - -(ω ^ 2 / c t ^ 2) * z 0 =
          -(ω ^ 2 / c t ^ 2) * (y 0 - z 0) := by ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg ω) (sq_nonneg (c t)))]
      exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (abs_fin_two_zero_le (y - z)) hK_nn)

private noncomputable def ivpSpec {c : ℝ → ℝ} {a b : ℝ}
    (h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b) :
    { cMin : ℝ // 0 < cMin ∧ ∀ t ∈ Set.Icc a b, cMin ≤ c t } :=
  ⟨Classical.choose h.2.2, (Classical.choose_spec (Classical.choose_spec h.2.2)).1,
    fun t ht ↦ ((Classical.choose_spec (Classical.choose_spec h.2.2)).2 t ht).1⟩

private lemma ivpCaratheodory (c : ℝ → ℝ) (ω a b : ℝ)
    (h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b) :
    ODE.IsCaratheodoryLipschitzOn (helmholtzRHS c ω) a b
      (fun _ ↦ max 1 (ω ^ 2 / (ivpSpec h).1 ^ 2)) :=
  isCaratheodoryLipschitzOn_helmholtzRHS (ω := ω) h.1 h.2.1 (ivpSpec h).2.1 (ivpSpec h).2.2

private noncomputable def ivpState (c : ℝ → ℝ) (ω a b u₀ v₀ : ℝ)
    (h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b) : ℝ → (Fin 2 → ℝ) :=
  (ivpCaratheodory c ω a b h).forwardSol ![u₀, v₀]

private noncomputable def ivpDerivExt (c : ℝ → ℝ) (ω a b u₀ v₀ : ℝ)
    (h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b) : ℝ → ℝ :=
  Set.IccExtend h.1 (fun t : Set.Icc a b ↦ ivpState c ω a b u₀ v₀ h t 1)

private lemma continuous_ivpDerivExt (c : ℝ → ℝ) (ω a b u₀ v₀ : ℝ)
    (h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b) : Continuous (ivpDerivExt c ω a b u₀ v₀ h) :=
  ((continuous_apply 1).comp (continuousOn_iff_continuous_domRestrict.mp
    ((ivpCaratheodory c ω a b h).continuousOn_forwardSol ![u₀, v₀]))).Icc_extend'

private lemma ivpState_eq_integral (c : ℝ → ℝ) (ω a b u₀ v₀ : ℝ)
    (h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b) :
    ∀ t ∈ Set.Icc a b,
      ivpState c ω a b u₀ v₀ h t 0 = u₀ + ∫ s in a..t, ivpState c ω a b u₀ v₀ h s 1 ∧
      ivpState c ω a b u₀ v₀ h t 1 =
        v₀ + ∫ s in a..t, -(ω ^ 2 / c s ^ 2) * ivpState c ω a b u₀ v₀ h s 0 := by
  intro t ht
  have hsol : ivpState c ω a b u₀ v₀ h t =
      ![u₀, v₀] + ∫ s in a..t, helmholtzRHS c ω s (ivpState c ω a b u₀ v₀ h s) :=
    (ivpCaratheodory c ω a b h).forwardSol_eq_add_intervalIntegral ![u₀, v₀] t ht
  have hint : IntervalIntegrable (fun s ↦ helmholtzRHS c ω s (ivpState c ω a b u₀ v₀ h s))
      volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (((ivpCaratheodory c ω a b h).integrableOn_comp
        ((ivpCaratheodory c ω a b h).continuousOn_forwardSol ![u₀, v₀])).mono_set
        (Icc_subset_Icc_right ht.2))
  have hp0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).intervalIntegral_comp_comm hint
  have hp1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply, helmholtzRHS_zero, helmholtzRHS_one] at hp0 hp1
  have h0 := congrArg (fun y : Fin 2 → ℝ ↦ y 0) hsol
  have h1 := congrArg (fun y : Fin 2 → ℝ ↦ y 1) hsol
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← hp0, ← hp1] at h0 h1
  exact ⟨h0, h1⟩

/-- Unique local Carathéodory IVP solution on `[a, b]` (`a ≤ b`) with `u a = u₀` and `u' a = v₀`,
extended smoothly outside `[a, b]` via constant derivative tails so that `u` is globally `C¹`. -/
noncomputable def ivpSolOn (c : ℝ → ℝ) (ω a b u₀ v₀ : ℝ) : ℝ → ℝ :=
  by
    classical
    exact if h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b then
      fun x ↦ u₀ + ∫ s in a..x, ivpDerivExt c ω a b u₀ v₀ h s
    else 0

private lemma ivpSolOn_eq_integral_ext {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) :
    ivpSolOn c ω a b u₀ v₀ =
      fun x ↦ u₀ + ∫ s in a..x, ivpDerivExt c ω a b u₀ v₀ ⟨hab, hc⟩ s := by
  classical
  exact dite_eq_left ⟨hab, hc⟩

/-- Global differentiability of `ivpSolOn c ω a b u₀ v₀`. -/
theorem differentiable_ivpSolOn (c : ℝ → ℝ) (ω a b u₀ v₀ : ℝ) :
    Differentiable ℝ (ivpSolOn c ω a b u₀ v₀) := by
  classical
  by_cases h : a ≤ b ∧ IsAdmissibleWaveSpeedOn c a b
  · rw [ivpSolOn_eq_integral_ext u₀ v₀ h.1 h.2]
    intro x
    exact ((continuous_ivpDerivExt c ω a b u₀ v₀ h).integral_hasStrictDerivAt
      a x).hasDerivAt.const_add u₀ |>.differentiableAt
  · rw [show ivpSolOn c ω a b u₀ v₀ = 0 from dite_eq_right h]
    exact differentiable_const 0

private lemma deriv_ivpSolOn_eq_ivpDerivExt {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) (x : ℝ) :
    deriv (ivpSolOn c ω a b u₀ v₀) x = ivpDerivExt c ω a b u₀ v₀ ⟨hab, hc⟩ x := by
  rw [ivpSolOn_eq_integral_ext u₀ v₀ hab hc]
  exact ((continuous_ivpDerivExt c ω a b u₀ v₀ ⟨hab, hc⟩).integral_hasStrictDerivAt
    a x).hasDerivAt.const_add u₀ |>.deriv

private lemma ivpSolOn_eq_state_zero {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ivpSolOn c ω a b u₀ v₀ t = ivpState c ω a b u₀ v₀ ⟨hab, hc⟩ t 0 := by
  rw [ivpSolOn_eq_integral_ext u₀ v₀ hab hc]
  have hcongr : ∀ s ∈ uIcc a t,
      ivpDerivExt c ω a b u₀ v₀ ⟨hab, hc⟩ s = ivpState c ω a b u₀ v₀ ⟨hab, hc⟩ s 1 := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; exact Set.IccExtend_of_mem hab _ ⟨hs.1, hs.2.trans ht.2⟩
  dsimp only; rw [intervalIntegral.integral_congr hcongr]
  exact (ivpState_eq_integral c ω a b u₀ v₀ ⟨hab, hc⟩ t ht).1.symm

private lemma deriv_ivpSolOn_eq_state_one {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    deriv (ivpSolOn c ω a b u₀ v₀) t = ivpState c ω a b u₀ v₀ ⟨hab, hc⟩ t 1 := by
  rw [deriv_ivpSolOn_eq_ivpDerivExt u₀ v₀ hab hc t]; exact Set.IccExtend_of_mem hab _ ht

/-- Initial value `ivpSolOn c ω a b u₀ v₀ a = u₀` for `a ≤ b` and admissible `c`. -/
@[grind =]
theorem ivpSolOn_initial {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) : ivpSolOn c ω a b u₀ v₀ a = u₀ := by
  rw [ivpSolOn_eq_integral_ext u₀ v₀ hab hc]; simp

/-- Initial derivative `deriv (ivpSolOn c ω a b u₀ v₀) a = v₀` for `a ≤ b` and admissible `c`. -/
@[grind =]
theorem deriv_ivpSolOn_initial {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) :
    deriv (ivpSolOn c ω a b u₀ v₀) a = v₀ := by
  rw [deriv_ivpSolOn_eq_state_one u₀ v₀ hab hc (left_mem_Icc.mpr hab)]
  exact congrArg (fun y : Fin 2 → ℝ ↦ y 1)
    ((ivpCaratheodory c ω a b ⟨hab, hc⟩).forwardSol_initial ![u₀, v₀])

/-- `ivpSolOn c ω a b u₀ v₀` is a 1D Helmholtz solution on `[a, b]`. -/
theorem isHelmholtzSolOn_ivpSolOn {c : ℝ → ℝ} {ω a b : ℝ} (u₀ v₀ : ℝ)
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) :
    IsHelmholtzSolOn c ω a b (ivpSolOn c ω a b u₀ v₀) := by
  refine ⟨fun t _ ↦ (differentiable_ivpSolOn c ω a b u₀ v₀ t).hasDerivAt.hasDerivWithinAt, ?_⟩
  have hint_ab : IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * ivpSolOn c ω a b u₀ v₀ τ)
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 : IntegrableOn (fun τ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        (helmholtzRHS c ω τ (ivpState c ω a b u₀ v₀ ⟨hab, hc⟩ τ))) (Set.Icc a b) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).integrable_comp
        ((ivpCaratheodory c ω a b ⟨hab, hc⟩).integrableOn_comp
          ((ivpCaratheodory c ω a b ⟨hab, hc⟩).continuousOn_forwardSol ![u₀, v₀]))
    refine h1.congr_fun (fun τ hτ ↦ ?_) measurableSet_Icc
    simp [ContinuousLinearMap.proj_apply, helmholtzRHS_one, ivpSolOn_eq_state_zero u₀ v₀ hab hc hτ]
  intro s t hs ht
  refine ⟨hint_ab.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ ht)), ?_⟩
  have hcongr_a : ∀ r ∈ Set.Icc a b,
      deriv (ivpSolOn c ω a b u₀ v₀) r - v₀ =
        ∫ τ in a..r, -(ω ^ 2 / c τ ^ 2) * ivpSolOn c ω a b u₀ v₀ τ := by
    intro r hr
    rw [deriv_ivpSolOn_eq_state_one u₀ v₀ hab hc hr,
      (ivpState_eq_integral c ω a b u₀ v₀ ⟨hab, hc⟩ r hr).2]
    have hsub : ∀ τ ∈ uIcc a r,
        -(ω ^ 2 / c τ ^ 2) * ivpState c ω a b u₀ v₀ ⟨hab, hc⟩ τ 0 =
          -(ω ^ 2 / c τ ^ 2) * ivpSolOn c ω a b u₀ v₀ τ := fun τ hτ ↦ by
      rw [uIcc_of_le hr.1] at hτ
      rw [ivpSolOn_eq_state_zero u₀ v₀ hab hc ⟨hτ.1, hτ.2.trans hr.2⟩]
    rw [intervalIntegral.integral_congr hsub]; ring
  have has := hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hs))
  have hat := hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht))
  have ht_eq := hcongr_a t ht
  have hs_eq := hcongr_a s hs
  have hsub := intervalIntegral.integral_interval_sub_left hat has
  linarith

/-- Uniqueness of integral solutions on `[a, b]`: any continuous pair `(u, v)` solving the coupled
Volterra system on `[a, b]` agrees with `(ivpSolOn c ω a b (u a) (v a), deriv (ivpSolOn ...))` on
`[a, b]`. -/
theorem eqOn_ivpSolOn_of_integral {c : ℝ → ℝ} {ω a b : ℝ} {u v : ℝ → ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b)
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (huv : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, v s)
    (hvu : ∀ t ∈ Set.Icc a b, v t = v a + ∫ s in a..t, -(ω ^ 2 / c s ^ 2) * u s) :
    Set.EqOn u (ivpSolOn c ω a b (u a) (v a)) (Set.Icc a b) ∧
      Set.EqOn v (deriv (ivpSolOn c ω a b (u a) (v a))) (Set.Icc a b) := by
  let Y : ℝ → (Fin 2 → ℝ) := fun t ↦ ![u t, v t]
  have hY_cont : ContinuousOn Y (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hY_sol : ∀ t ∈ Set.Icc a b,
      Y t = ![u a, v a] + ∫ s in a..t, helmholtzRHS c ω s (Y s) := by
    intro t ht
    have hint : IntervalIntegrable (fun s ↦ helmholtzRHS c ω s (Y s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((ivpCaratheodory c ω a b ⟨hab, hc⟩).integrableOn_comp hY_cont).mono_set
          (Icc_subset_Icc_right ht.2))
    have hp0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).intervalIntegral_comp_comm hint
    have hp1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply, helmholtzRHS_zero, helmholtzRHS_one] at hp0 hp1
    ext i; fin_cases i
    · change u t = u a + (∫ s in a..t, helmholtzRHS c ω s (Y s)) 0
      rw [← hp0]; exact huv t ht
    · change v t = v a + (∫ s in a..t, helmholtzRHS c ω s (Y s)) 1
      rw [← hp1]; exact hvu t ht
  have heq : Set.EqOn Y (ivpState c ω a b (u a) (v a) ⟨hab, hc⟩) (Set.Icc a b) :=
    (ivpCaratheodory c ω a b ⟨hab, hc⟩).eqOn_forwardSol_of_eq_add_intervalIntegral hY_cont hY_sol
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [ivpSolOn_eq_state_zero (u a) (v a) hab hc ht]
    exact congrArg (fun y : Fin 2 → ℝ ↦ y 0) (heq ht)
  · rw [deriv_ivpSolOn_eq_state_one (u a) (v a) hab hc ht]
    exact congrArg (fun y : Fin 2 → ℝ ↦ y 1) (heq ht)

/-- Uniqueness of `IsHelmholtzSolOn` solutions on `[a, b]`. -/
theorem IsHelmholtzSolOn.eqOn_ivpSolOn {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) (hu : IsHelmholtzSolOn c ω a b u) :
    Set.EqOn u (ivpSolOn c ω a b (u a) (deriv u a)) (Set.Icc a b) :=
  (eqOn_ivpSolOn_of_integral hab hc hu.continuousOn (hu.continuousOn_deriv hab)
    (hu.eq_add_intervalIntegral hab)
    (fun t ht ↦ by linarith [(hu.2 a t (left_mem_Icc.mpr hab) ht).2])).1

/-- Uniqueness of derivatives of `IsHelmholtzSolOn` solutions on `[a, b]`. -/
theorem IsHelmholtzSolOn.deriv_eqOn_ivpSolOn {c : ℝ → ℝ} {ω a b : ℝ} {u : ℝ → ℝ}
    (hab : a ≤ b) (hc : IsAdmissibleWaveSpeedOn c a b) (hu : IsHelmholtzSolOn c ω a b u) :
    Set.EqOn (deriv u) (deriv (ivpSolOn c ω a b (u a) (deriv u a))) (Set.Icc a b) :=
  (eqOn_ivpSolOn_of_integral hab hc hu.continuousOn (hu.continuousOn_deriv hab)
    (hu.eq_add_intervalIntegral hab)
    (fun t ht ↦ by linarith [(hu.2 a t (left_mem_Icc.mpr hab) ht).2])).2

/-- Global Carathéodory IVP solution on `ℝ` with `u 0 = u₀` and `u' 0 = v₀`, constructed by
gluing forward solutions on `[0, ⌈x⌉₊ + 1]` and time-reversed forward solutions on
`[-(⌈-x⌉₊ + 1), 0]`. -/
@[expose] noncomputable def globalSol (c : ℝ → ℝ) (ω u₀ v₀ : ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ivpSolOn c ω 0 ((⌈x⌉₊ : ℝ) + 1) u₀ v₀ x
  else
    ivpSolOn (fun t ↦ c (-t)) ω 0 ((⌈-x⌉₊ : ℝ) + 1) u₀ (-v₀) (-x)

/-- Definitional unfolding of `PaperLib.Analysis.Helmholtz.globalSol`. -/
theorem globalSol_def (c : ℝ → ℝ) (ω u₀ v₀ x : ℝ) :
    globalSol c ω u₀ v₀ x =
      if 0 ≤ x then
        ivpSolOn c ω 0 ((⌈x⌉₊ : ℝ) + 1) u₀ v₀ x
      else
        ivpSolOn (fun t ↦ c (-t)) ω 0 ((⌈-x⌉₊ : ℝ) + 1) u₀ (-v₀) (-x) := rfl

/-- Derivative of a right-translated function `fun r ↦ f (r + s)`. -/
theorem deriv_comp_add_right (f : ℝ → ℝ) (x s : ℝ) (hf : DifferentiableAt ℝ f (x + s)) :
    deriv (fun r ↦ f (r + s)) x = deriv f (x + s) := by
  have hd := hf.hasDerivAt.comp x ((hasDerivAt_id x).add_const s)
  change deriv (f ∘ fun r ↦ r + s) x = deriv f (x + s) at *
  simpa [Function.comp_def] using hd.deriv

/-- Derivative of a reflected function `fun r ↦ f (a - r)`. -/
theorem deriv_comp_sub_left (f : ℝ → ℝ) (x a : ℝ) (hf : DifferentiableAt ℝ f (a - x)) :
    deriv (fun r ↦ f (a - r)) x = -deriv f (a - x) := by
  have hd := hf.hasDerivAt.comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))
  change deriv (f ∘ fun r ↦ a - r) x = -deriv f (a - x) at *
  simpa [Function.comp_def] using hd.deriv

/-- Reflection invariance of `IsHelmholtzSolOn` across `s₀ / 2`. -/
theorem isHelmholtzSolOn_comp_sub_left {c : ℝ → ℝ} {ω a b s₀ : ℝ} {u : ℝ → ℝ}
    (hu_diff : Differentiable ℝ u) (hu : IsHelmholtzSolOn c ω (s₀ - b) (s₀ - a) u) :
    IsHelmholtzSolOn (fun t ↦ c (s₀ - t)) ω a b (fun t ↦ u (s₀ - t)) := by
  have hcomp_diff : Differentiable ℝ (fun t ↦ u (s₀ - t)) :=
    hu_diff.comp ((differentiable_const s₀).sub differentiable_id)
  refine ⟨fun t _ ↦ (hcomp_diff t).hasDerivAt.hasDerivWithinAt,
    fun s t hs ht ↦ ?_⟩
  obtain ⟨hi, heq⟩ := hu.2 (s₀ - t) (s₀ - s)
    ⟨sub_le_sub_left ht.2 s₀, sub_le_sub_left ht.1 s₀⟩
    ⟨sub_le_sub_left hs.2 s₀, sub_le_sub_left hs.1 s₀⟩
  refine ⟨IntervalIntegrable.symm
    (by simpa only [sub_sub_cancel] using IntervalIntegrable.comp_sub_left hi s₀), ?_⟩
  rw [deriv_comp_sub_left u t s₀ (hu_diff (s₀ - t)),
    deriv_comp_sub_left u s s₀ (hu_diff (s₀ - s)),
    intervalIntegral.integral_comp_sub_left (fun σ ↦ -(ω ^ 2 / c σ ^ 2) * u σ) s₀, ← heq]
  ring

private noncomputable def gluedLocalSol (c : ℝ → ℝ) (ω u₀ v₀ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ivpSolOn c ω 0 N u₀ v₀ x
  else
    ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀) (-x)

private lemma hasDerivAt_gluedLocalSol_zero {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c)
    (ω u₀ v₀ : ℝ) (N : ℕ) : HasDerivAt (gluedLocalSol c ω u₀ v₀ N) v₀ 0 := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  let uR : ℝ → ℝ := ivpSolOn c ω 0 N u₀ v₀
  let uL : ℝ → ℝ := fun x ↦ ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀) (-x)
  have huR0 : uR 0 = u₀ := ivpSolOn_initial u₀ v₀ hN (hc.on hN)
  have huL0 : uL 0 = u₀ := by simp [uL, ivpSolOn_initial u₀ (-v₀) hN (hc.neg.on hN)]
  have hdR : HasDerivAt uR v₀ 0 := by
    have hd := (differentiable_ivpSolOn c ω 0 N u₀ v₀ 0).hasDerivAt
    rwa [deriv_ivpSolOn_initial u₀ v₀ hN (hc.on hN)] at hd
  have hdL : HasDerivAt uL v₀ 0 := by
    have hd : HasDerivAt (ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀)) (-v₀) (-(0 : ℝ)) := by
      have h0 := (differentiable_ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀) 0).hasDerivAt
      rw [deriv_ivpSolOn_initial u₀ (-v₀) hN (hc.neg.on hN)] at h0
      simpa using h0
    exact (hd.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
  have hg0 : gluedLocalSol c ω u₀ v₀ N 0 = u₀ := by
    dsimp only [gluedLocalSol]; rw [ite_eq_left le_rfl]; exact huR0
  have hIci : HasDerivWithinAt (gluedLocalSol c ω u₀ v₀ N) v₀ (Set.Ici 0) 0 :=
    hdR.hasDerivWithinAt.congr
      (fun x hx ↦ by dsimp only [gluedLocalSol, uR]; exact ite_eq_left hx) (hg0.trans huR0.symm)
  have hIic : HasDerivWithinAt (gluedLocalSol c ω u₀ v₀ N) v₀ (Set.Iic 0) 0 := by
    refine hdL.hasDerivWithinAt.congr (fun x hx ↦ ?_) (hg0.trans huL0.symm)
    rcases eq_or_lt_of_le hx with rfl | hxlt
    · exact hg0.trans huL0.symm
    · dsimp only [gluedLocalSol, uL]; exact ite_eq_right (not_le_of_gt hxlt)
  exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := (0 : ℝ)) ▸ hIic.union hIci)

private lemma differentiable_gluedLocalSol {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c)
    (ω u₀ v₀ : ℝ) (N : ℕ) : Differentiable ℝ (gluedLocalSol c ω u₀ v₀ N) := by
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (((differentiable_ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀) (-x)).hasDerivAt.comp x
      (hasDerivAt_neg x)).differentiableAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy ↦
        ite_eq_right (not_le_of_gt hy))
  · exact (hasDerivAt_gluedLocalSol_zero hc ω u₀ v₀ N).differentiableAt
  · exact (differentiable_ivpSolOn c ω 0 N u₀ v₀ x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ite_eq_left hy.le)

private lemma isHelmholtzSolOn_gluedLocalSol {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c)
    (ω u₀ v₀ : ℝ) (N : ℕ) :
    IsHelmholtzSolOn c ω (-(N : ℝ)) (N : ℝ) (gluedLocalSol c ω u₀ v₀ N) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hdiff := differentiable_gluedLocalSol hc ω u₀ v₀ N
  have hd0 := hasDerivAt_gluedLocalSol_zero hc ω u₀ v₀ N
  let uR : ℝ → ℝ := ivpSolOn c ω 0 N u₀ v₀
  let uB : ℝ → ℝ := ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀)
  have huR_sol := isHelmholtzSolOn_ivpSolOn (c := c) (ω := ω) u₀ v₀ hN (hc.on hN)
  have huB_sol :=
    isHelmholtzSolOn_ivpSolOn (c := fun t ↦ c (-t)) (ω := ω) u₀ (-v₀) hN (hc.neg.on hN)
  have huL_sol : IsHelmholtzSolOn c ω (-(N : ℝ)) 0 (fun t ↦ uB (0 - t)) := by
    have h := isHelmholtzSolOn_comp_sub_left (s₀ := 0) (a := -(N : ℝ)) (b := 0)
      (differentiable_ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀)) (by simpa using huB_sol)
    simpa only [sub_zero, zero_sub, neg_neg] using h
  have hzero_int : ∀ t ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
      IntervalIntegrable (fun τ ↦ -(ω ^ 2 / c τ ^ 2) * gluedLocalSol c ω u₀ v₀ N τ) volume 0 t ∧
        deriv (gluedLocalSol c ω u₀ v₀ N) t - v₀ =
          ∫ τ in 0..t, -(ω ^ 2 / c τ ^ 2) * gluedLocalSol c ω u₀ v₀ N τ := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · obtain ⟨hi, heq⟩ := huR_sol.2 0 t (left_mem_Icc.mpr hN) ⟨ht0, ht.2⟩
      have hae : ∀ᵐ τ, τ ∈ uIoc 0 t →
          -(ω ^ 2 / c τ ^ 2) * uR τ = -(ω ^ 2 / c τ ^ 2) * gluedLocalSol c ω u₀ v₀ N τ :=
        Eventually.of_forall fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := (le_min le_rfl ht0).trans (uIoc_subset_uIcc hτ).1
          dsimp only [gluedLocalSol, uR]; rw [ite_eq_left hτ0]
      have hdt : deriv (gluedLocalSol c ω u₀ v₀ N) t = deriv uR t := by
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · rw [hd0.deriv]; dsimp only [uR]; rw [deriv_ivpSolOn_initial u₀ v₀ hN (hc.on hN)]
        · exact (Filter.eventuallyEq_of_mem (Ioi_mem_nhds htpos) fun y hy ↦
            ite_eq_left hy.le).deriv_eq
      refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae), ?_⟩
      rw [hdt, ← intervalIntegral.integral_congr_ae hae, ← heq]
      dsimp only [uR]; rw [deriv_ivpSolOn_initial u₀ v₀ hN (hc.on hN)]
    · obtain ⟨hi, heq⟩ := huL_sol.2 t 0 ⟨ht.1, ht0⟩ (right_mem_Icc.mpr (neg_nonpos.mpr hN))
      have hae : ∀ᵐ τ, τ ∈ uIoc t 0 →
          -(ω ^ 2 / c τ ^ 2) * uB (0 - τ) =
            -(ω ^ 2 / c τ ^ 2) * gluedLocalSol c ω u₀ v₀ N τ := by
        have hne0 : ∀ᵐ τ : ℝ, τ ≠ 0 := by simp [ae_iff, measure_singleton]
        filter_upwards [hne0] with τ hτ0 hτ
        have hτneg : τ < 0 :=
          ((uIoc_subset_uIcc hτ).2.trans (max_le ht0 le_rfl)).lt_of_ne hτ0
        dsimp only [gluedLocalSol, uB]; rw [ite_eq_right (not_le_of_gt hτneg), zero_sub]
      have hdL0 : deriv (fun y ↦ uB (0 - y)) 0 = v₀ := by
        rw [deriv_comp_sub_left uB 0 0
          (by simpa using differentiable_ivpSolOn (fun t ↦ c (-t)) ω 0 N u₀ (-v₀) 0),
          sub_zero, deriv_ivpSolOn_initial u₀ (-v₀) hN (hc.neg.on hN), neg_neg]
      have hdt : deriv (gluedLocalSol c ω u₀ v₀ N) t = deriv (fun y ↦ uB (0 - y)) t := by
        rcases eq_or_lt_of_le ht0 with rfl | htneg
        · rw [hd0.deriv, hdL0]
        · exact (Filter.eventuallyEq_of_mem (Iio_mem_nhds htneg) fun y hy ↦ by
            dsimp only [gluedLocalSol, uB]; rw [ite_eq_right (not_le_of_gt hy), zero_sub]).deriv_eq
      refine ⟨(hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)).symm, ?_⟩
      rw [hdt, intervalIntegral.integral_symm t 0, ← intervalIntegral.integral_congr_ae hae,
        ← heq, hdL0]
      ring
  refine ⟨fun t _ ↦ (hdiff t).hasDerivAt.hasDerivWithinAt, fun s t hs ht ↦ ?_⟩
  obtain ⟨his, heqs⟩ := hzero_int s hs
  obtain ⟨hit, heqt⟩ := hzero_int t ht
  refine ⟨(IntervalIntegrable.symm his).trans hit, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (IntervalIntegrable.symm his) hit,
    intervalIntegral.integral_symm 0 s, ← heqs, ← heqt]
  ring

private lemma ivpSolOn_eqOn_prefix {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c)
    (ω u₀ v₀ M N : ℝ) (hM0 : 0 ≤ M) (hMN : M ≤ N) :
    Set.EqOn (ivpSolOn c ω 0 N u₀ v₀) (ivpSolOn c ω 0 M u₀ v₀) (Set.Icc 0 M) := by
  have hN0 : 0 ≤ N := hM0.trans hMN
  have heq := ((isHelmholtzSolOn_ivpSolOn (c := c) (ω := ω) u₀ v₀ hN0 (hc.on hN0)).mono
    le_rfl hMN).eqOn_ivpSolOn hM0 (hc.on hM0)
  rwa [ivpSolOn_initial u₀ v₀ hN0 (hc.on hN0),
    deriv_ivpSolOn_initial u₀ v₀ hN0 (hc.on hN0)] at heq

private lemma globalSol_eqOn_gluedLocalSol {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c)
    (ω u₀ v₀ : ℝ) (N : ℕ) :
    Set.EqOn (globalSol c ω u₀ v₀) (gluedLocalSol c ω u₀ v₀ (N + 1))
      (Set.Ioo (-(N : ℝ)) (N : ℝ)) := by
  intro x hx
  rcases le_total 0 x with hx0 | hx0
  · rw [globalSol_def, ite_eq_left hx0, gluedLocalSol, ite_eq_left hx0]
    have hle : ⌈x⌉₊ ≤ N := Nat.ceil_le.mpr hx.2.le
    have hMN : (⌈x⌉₊ : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
    exact (ivpSolOn_eqOn_prefix hc ω u₀ v₀ ((⌈x⌉₊ : ℝ) + 1) ((N + 1 : ℕ) : ℝ) (by positivity) hMN
      ⟨hx0, by linarith [Nat.le_ceil x]⟩).symm
  · rcases eq_or_lt_of_le hx0 with rfl | hxneg
    · rw [globalSol_def, ite_eq_left le_rfl, gluedLocalSol, ite_eq_left le_rfl,
        Nat.ceil_zero, Nat.cast_zero, zero_add,
        ivpSolOn_initial u₀ v₀ zero_le_one (hc.on zero_le_one),
        ivpSolOn_initial u₀ v₀ (Nat.cast_nonneg (N + 1)) (hc.on (Nat.cast_nonneg (N + 1)))]
    · rw [globalSol_def, ite_eq_right (not_le_of_gt hxneg),
        gluedLocalSol, ite_eq_right (not_le_of_gt hxneg)]
      have hmx0 : 0 ≤ -x := neg_nonneg.mpr hx0
      have hle : ⌈-x⌉₊ ≤ N := Nat.ceil_le.mpr (by linarith [hx.1])
      have hMN : (⌈-x⌉₊ : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
      exact (ivpSolOn_eqOn_prefix hc.neg ω u₀ (-v₀) ((⌈-x⌉₊ : ℝ) + 1) ((N + 1 : ℕ) : ℝ)
        (by positivity) hMN ⟨hmx0, by linarith [Nat.le_ceil (-x)]⟩).symm

/-- Initial value `globalSol c ω u₀ v₀ 0 = u₀`. -/
@[grind =]
theorem globalSol_zero {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (ω u₀ v₀ : ℝ) :
    globalSol c ω u₀ v₀ 0 = u₀ := by
  rw [globalSol_def, ite_eq_left le_rfl, Nat.ceil_zero, Nat.cast_zero, zero_add]
  exact ivpSolOn_initial u₀ v₀ zero_le_one (hc.on zero_le_one)

/-- Initial derivative `deriv (globalSol c ω u₀ v₀) 0 = v₀`. -/
@[grind =]
theorem deriv_globalSol_zero {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (ω u₀ v₀ : ℝ) :
    deriv (globalSol c ω u₀ v₀) 0 = v₀ := by
  have hev : globalSol c ω u₀ v₀ =ᶠ[𝓝 0] gluedLocalSol c ω u₀ v₀ 2 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
      (globalSol_eqOn_gluedLocalSol hc ω u₀ v₀ 1)
  rw [hev.deriv_eq, (hasDerivAt_gluedLocalSol_zero hc ω u₀ v₀ 2).deriv]

/-- Global differentiability of `globalSol c ω u₀ v₀` on `ℝ` for any globally admissible wave
speed `c`. -/
theorem differentiable_globalSol {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (ω u₀ v₀ : ℝ) :
    Differentiable ℝ (globalSol c ω u₀ v₀) := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  have hxN : x ∈ Set.Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp hN
  have hxN1 : x ∈ Set.Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact ⟨by linarith [hxN.1], by linarith [hxN.2]⟩
  have hev : globalSol c ω u₀ v₀ =ᶠ[𝓝 x] gluedLocalSol c ω u₀ v₀ (N + 1) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxN) (globalSol_eqOn_gluedLocalSol hc ω u₀ v₀ N)
  exact (((isHelmholtzSolOn_gluedLocalSol hc ω u₀ v₀ (N + 1)).1 x
    (Ioo_subset_Icc_self hxN1)).hasDerivAt
      (Icc_mem_nhds hxN1.1 hxN1.2)).differentiableAt.congr_of_eventuallyEq hev

/-- Global existence: for any globally admissible wave speed `c` and `(u₀, v₀) ∈ ℝ²`,
`globalSol c ω u₀ v₀` is a global 1D Helmholtz solution on `ℝ`. -/
theorem isHelmholtzSol_globalSol {c : ℝ → ℝ} (hc : IsAdmissibleWaveSpeed c) (ω u₀ v₀ : ℝ) :
    IsHelmholtzSol c ω (globalSol c ω u₀ v₀) := by
  refine ⟨differentiable_globalSol hc ω u₀ v₀, fun a b hab ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b| + 1)
  have haN : a ∈ Set.Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp (by linarith [le_max_left |a| |b|])
  have hbN : b ∈ Set.Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp (by linarith [le_max_right |a| |b|])
  have haN1 : a ∈ Set.Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact ⟨by linarith [haN.1], by linarith [haN.2]⟩
  have hbN1 : b ∈ Set.Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact ⟨by linarith [hbN.1], by linarith [hbN.2]⟩
  have hsub : Set.Icc a b ⊆ Set.Ioo (-(N : ℝ)) (N : ℝ) :=
    fun x hx ↦ ⟨haN.1.trans_le hx.1, hx.2.trans_lt hbN.2⟩
  have hsolN := (isHelmholtzSolOn_gluedLocalSol hc ω u₀ v₀ (N + 1)).2 a b
    (Ioo_subset_Icc_self haN1) (Ioo_subset_Icc_self hbN1)
  have heq_on := globalSol_eqOn_gluedLocalSol hc ω u₀ v₀ N
  have hae : ∀ᵐ τ, τ ∈ uIoc a b →
      -(ω ^ 2 / c τ ^ 2) * gluedLocalSol c ω u₀ v₀ (N + 1) τ =
        -(ω ^ 2 / c τ ^ 2) * globalSol c ω u₀ v₀ τ :=
    Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hab] at hτ
      rw [heq_on (hsub ⟨hτ.1.le, hτ.2⟩)]
  have hda : deriv (globalSol c ω u₀ v₀) a = deriv (gluedLocalSol c ω u₀ v₀ (N + 1)) a :=
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds haN) heq_on).deriv_eq
  have hdb : deriv (globalSol c ω u₀ v₀) b = deriv (gluedLocalSol c ω u₀ v₀ (N + 1)) b :=
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hbN) heq_on).deriv_eq
  refine ⟨hsolN.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae), ?_⟩
  exact (congrArg₂ (· - ·) hdb hda).trans (hsolN.2.trans (intervalIntegral.integral_congr_ae hae))

/-- Global uniqueness: every global 1D Helmholtz solution `u` for a globally admissible wave speed
`c` agrees everywhere on `ℝ` with `globalSol c ω (u 0) (deriv u 0)`. -/
theorem eq_globalSol_of_isHelmholtzSol {c : ℝ → ℝ} {ω : ℝ} {u : ℝ → ℝ}
    (hc : IsAdmissibleWaveSpeed c) (hu : IsHelmholtzSol c ω u) :
    ∀ x, u x = globalSol c ω (u 0) (deriv u 0) x := by
  intro x
  have hg := isHelmholtzSol_globalSol hc ω (u 0) (deriv u 0)
  rcases le_total 0 x with hx0 | hx0
  · have h1 := (hu.on hx0).eqOn_ivpSolOn hx0 (hc.on hx0)
    have h2 := (hg.on hx0).eqOn_ivpSolOn hx0 (hc.on hx0)
    rw [globalSol_zero hc, deriv_globalSol_zero hc] at h2
    exact (h1 ⟨hx0, le_rfl⟩).trans (h2 ⟨hx0, le_rfl⟩).symm
  · have hmx0 : 0 ≤ -x := neg_nonneg.mpr hx0
    have hu_on : IsHelmholtzSolOn c ω (0 - (-x)) (0 - 0) u := by
      rw [zero_sub, sub_zero]; exact hu.on (neg_nonpos.mpr hmx0)
    have hg_on : IsHelmholtzSolOn c ω (0 - (-x)) (0 - 0) (globalSol c ω (u 0) (deriv u 0)) := by
      rw [zero_sub, sub_zero]; exact hg.on (neg_nonpos.mpr hmx0)
    have hu_refl : IsHelmholtzSolOn (fun t ↦ c (-t)) ω 0 (-x) (fun t ↦ u (0 - t)) := by
      simpa only [zero_sub] using isHelmholtzSolOn_comp_sub_left hu.1 hu_on
    have hg_refl : IsHelmholtzSolOn (fun t ↦ c (-t)) ω 0 (-x)
        (fun t ↦ globalSol c ω (u 0) (deriv u 0) (0 - t)) := by
      simpa only [zero_sub] using isHelmholtzSolOn_comp_sub_left hg.1 hg_on
    have h1 := hu_refl.eqOn_ivpSolOn hmx0 (hc.neg.on hmx0)
    have h2 := hg_refl.eqOn_ivpSolOn hmx0 (hc.neg.on hmx0)
    have hd1 : deriv (fun t ↦ u (0 - t)) 0 = -deriv u 0 := by
      have h0 : DifferentiableAt ℝ u (0 - 0) := by rw [sub_zero]; exact hu.1 0
      rw [deriv_comp_sub_left u 0 0 h0, sub_zero]
    have hd2 : deriv (fun t ↦ globalSol c ω (u 0) (deriv u 0) (0 - t)) 0 = -deriv u 0 := by
      have h0 : DifferentiableAt ℝ (globalSol c ω (u 0) (deriv u 0)) (0 - 0) := by
        rw [sub_zero]; exact hg.1 0
      rw [deriv_comp_sub_left _ 0 0 h0, sub_zero, deriv_globalSol_zero hc]
    simp only [sub_zero, globalSol_zero hc, hd1, hd2] at h1 h2
    simpa only [sub_neg_eq_add, zero_add] using (h1 ⟨hmx0, le_rfl⟩).trans (h2 ⟨hmx0, le_rfl⟩).symm

/-- Homogeneous global uniqueness: if `u` solves the 1D Helmholtz equation for a globally
admissible wave speed `c` with `u 0 = 0` and `deriv u 0 = 0`, then `u = 0` everywhere on `ℝ`. -/
theorem eq_zero_of_isHelmholtzSol_of_zero_initial {c : ℝ → ℝ} {ω : ℝ} {u : ℝ → ℝ}
    (hc : IsAdmissibleWaveSpeed c) (hu : IsHelmholtzSol c ω u)
    (hu0 : u 0 = 0) (hdu0 : deriv u 0 = 0) :
    ∀ x, u x = 0 := by
  intro x
  have hzero : IsHelmholtzSol c ω (fun _ ↦ 0) := ⟨differentiable_const 0, fun _ _ _ ↦ by simp⟩
  have h0 : globalSol c ω 0 0 x = 0 := by
    have hz := (eq_globalSol_of_isHelmholtzSol hc hzero x).symm
    simpa [deriv_const'] using hz
  rw [eq_globalSol_of_isHelmholtzSol hc hu x, hu0, hdu0, h0]

end WellPosedness

end PaperLib.Analysis.Helmholtz
