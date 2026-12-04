module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sugeno Fuzzy Integral and Fuzzy Hardy Inequalities

This module develops the Sugeno fuzzy integral with respect to a general measure, its basic
order and level-set characterization API, the area of the unit-square sublevel region under
`x * y ≤ a`, an elementary logarithmic upper bound, and the one-dimensional and two-dimensional
Sugeno fuzzy Hardy inequalities on the unit interval and unit square.

## Main definitions

- `PaperLib.MeasureTheory.sugenoIntegral`, `PaperLib.MeasureTheory.sugenoIntegralReal`:
  extended-nonnegative and real-valued Sugeno fuzzy integrals on a measurable space.

## Main results

- `PaperLib.MeasureTheory.sugenoIntegral_empty`, `PaperLib.MeasureTheory.sugenoIntegral_zero`,
  `PaperLib.MeasureTheory.sugenoIntegral_const_le_measure`,
  `PaperLib.MeasureTheory.sugenoIntegral_const`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_empty`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_zero`,
  `PaperLib.MeasureTheory.sugenoIntegral_le_measure`, `PaperLib.MeasureTheory.sugenoIntegral_mono`,
  `PaperLib.MeasureTheory.sugenoIntegral_mono_set`, `PaperLib.MeasureTheory.sugenoIntegral_le_iff`,
  `PaperLib.MeasureTheory.le_sugenoIntegral_of_le_measure`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_nonneg`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_le_measure_real`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_mono`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_mono_set`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_le_of_forall_measure_le`,
  `PaperLib.MeasureTheory.measure_inter_rpow_ge_le_sugenoIntegral`: basic evaluation, monotonicity,
  level-set characterizations, and power sublevel bounds.
- `PaperLib.MeasureTheory.volume_Icc_unit_prod_mul_le_eq`: Lebesgue area `a * (1 - Real.log a)` of
  the unit-square hyperbola sublevel set `{(x, y) ∈ [0, 1]^2 | x * y ≤ a}`.
- `PaperLib.MeasureTheory.mul_one_sub_log_le_rpow_half`: elementary bound
  `a * (1 - Real.log a) ≤ (5 / 4) ^ (8 / 9) * a ^ (1 / 2)` for `0 < a ≤ 1`.
- `PaperLib.MeasureTheory.sugenoIntegralReal_unit_hardy_le`,
  `PaperLib.MeasureTheory.sugenoIntegral_unit_hardy_le`: one-dimensional real-valued and
  extended-nonnegative Sugeno Hardy inequalities on `[0, 1]`.
- `PaperLib.MeasureTheory.sugenoIntegralReal_prod_unit_hardy_le`,
  `PaperLib.MeasureTheory.sugenoIntegral_prod_unit_hardy_le`: two-dimensional real-valued and
  extended-nonnegative Sugeno Hardy inequalities on `[0, 1]^2` (Román-Flores, Flores-Franulič,
  Chalco-Cano, and Ralescu, 2013).
- `PaperLib.MeasureTheory.sugenoIntegralReal_const_Icc`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_const_Icc_prod`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_unit_hardy_const_half`,
  `PaperLib.MeasureTheory.sugenoIntegralReal_prod_unit_hardy_const_half`: constant-function
  evaluations and the sharp `p = 1` constant `1 / 2` check.

## References

- M. Sugeno, *Theory of fuzzy integrals and its applications*, Ph.D. thesis, Tokyo Inst. Tech.,
  1974.
- H. Román-Flores, A. Flores-Franulič, and Y. Chalco-Cano, *A Hardy-type inequality for fuzzy
  integrals*, Appl. Math. Comput. 204 (2008), 178–183.
- H. Román-Flores, A. Flores-Franulič, Y. Chalco-Cano, and D. A. Ralescu, *A two-dimensional Hardy
  type inequality for fuzzy integrals*, Int. J. Uncertain. Fuzziness Knowl. Based Syst. 21 (2013),
  165–174.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-! ### Sugeno Fuzzy Integral Definitions and Basic API -/

/-- The extended-nonnegative Sugeno fuzzy integral of `f : α → ℝ≥0∞` on `s : Set α` with
respect to `μ : Measure α`, defined by `⨆ t : ℝ≥0∞, min t (μ (s ∩ {x | t ≤ f x}))`. -/
noncomputable def sugenoIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (s : Set α) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0∞, min t (μ (s ∩ {x | t ≤ f x}))

/-- The real-valued Sugeno fuzzy integral of `f : α → ℝ` on `s : Set α` with respect to
`μ : Measure α`, obtained via `ENNReal.toReal` from `sugenoIntegral`. -/
noncomputable def sugenoIntegralReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (s : Set α) : ℝ :=
  (sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x)) s).toReal

/-- Definitional unfolding of `sugenoIntegral` as a supremum over level thresholds. -/
theorem sugenoIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (s : Set α) :
    sugenoIntegral μ f s = ⨆ t : ℝ≥0∞, min t (μ (s ∩ {x | t ≤ f x})) := by
  rfl

/-- Definitional unfolding of `sugenoIntegralReal` in terms of `sugenoIntegral`. -/
theorem sugenoIntegralReal_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (s : Set α) :
    sugenoIntegralReal μ f s =
      (sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x)) s).toReal := by
  rfl

section SugenoAPI

variable {α : Type*} [MeasurableSpace α]

@[simp]
theorem sugenoIntegral_empty (μ : Measure α) (f : α → ℝ≥0∞) : sugenoIntegral μ f ∅ = 0 := by
  simp [sugenoIntegral_def]

@[simp]
theorem sugenoIntegral_zero (μ : Measure α) (s : Set α) : sugenoIntegral μ 0 s = 0 := by
  rw [sugenoIntegral_def]
  refine le_antisymm (iSup_le fun t ↦ ?_) bot_le
  by_cases ht : t = 0
  · subst ht; simp
  · have hemp : s ∩ {x | t ≤ (0 : α → ℝ≥0∞) x} = ∅ := by
      ext x
      simp [ht]
    rw [hemp]
    simp

@[simp]
theorem sugenoIntegral_const (μ : Measure α) (c : ℝ≥0∞) (s : Set α) :
    sugenoIntegral μ (fun _ ↦ c) s = min c (μ s) := by
  rw [sugenoIntegral_def]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · by_cases htc : t ≤ c
    · exact min_le_min htc (measure_mono inter_subset_left)
    · have hemp : s ∩ {_x | t ≤ c} = ∅ := by
        ext x
        simp [htc]
      rw [hemp]
      simp
  · refine le_iSup_of_le c ?_
    have huniv : s ∩ {_x | c ≤ c} = s := by
      ext x
      simp
    rw [huniv]

/-- Constant-function evaluation when the constant does not exceed `μ s`. -/
theorem sugenoIntegral_const_le_measure {μ : Measure α} {c : ℝ≥0∞} {s : Set α}
    (hc : c ≤ μ s) : sugenoIntegral μ (fun _ ↦ c) s = c := by
  simp [hc]

@[simp]
theorem sugenoIntegralReal_empty (μ : Measure α) (f : α → ℝ) : sugenoIntegralReal μ f ∅ = 0 := by
  simp [sugenoIntegralReal_def]

@[simp]
theorem sugenoIntegralReal_zero (μ : Measure α) (s : Set α) : sugenoIntegralReal μ 0 s = 0 := by
  simp [sugenoIntegralReal_def]

/-- The extended-nonnegative Sugeno integral on `s` is bounded above by `μ s`. -/
theorem sugenoIntegral_le_measure (μ : Measure α) (f : α → ℝ≥0∞) (s : Set α) :
    sugenoIntegral μ f s ≤ μ s := by
  rw [sugenoIntegral_def]
  exact iSup_le fun t ↦ (min_le_right _ _).trans (measure_mono inter_subset_left)

/-- Monotonicity of `sugenoIntegral` with respect to pointwise inequalities on `s`. -/
theorem sugenoIntegral_mono {μ : Measure α} {f g : α → ℝ≥0∞} {s : Set α}
    (hfg : ∀ x ∈ s, f x ≤ g x) : sugenoIntegral μ f s ≤ sugenoIntegral μ g s := by
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_le fun t ↦ le_iSup_of_le t (min_le_min_left t ?_)
  exact measure_mono fun x ⟨hx, htf⟩ ↦ ⟨hx, htf.trans (hfg x hx)⟩

/-- Monotonicity of `sugenoIntegral` with respect to set inclusion. -/
theorem sugenoIntegral_mono_set {μ : Measure α} {f : α → ℝ≥0∞} {s t : Set α} (hst : s ⊆ t) :
    sugenoIntegral μ f s ≤ sugenoIntegral μ f t := by
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_le fun u ↦ le_iSup_of_le u (min_le_min_left u ?_)
  exact measure_mono (inter_subset_inter_left _ hst)

/-- Level-set characterization of upper bounds on the extended-nonnegative Sugeno integral. -/
theorem sugenoIntegral_le_iff {μ : Measure α} {f : α → ℝ≥0∞} {s : Set α} {c : ℝ≥0∞} :
    sugenoIntegral μ f s ≤ c ↔ ∀ t : ℝ≥0∞, c < t → μ (s ∩ {x | t ≤ f x}) ≤ c := by
  constructor
  · intro hc t hct
    have hmin : min t (μ (s ∩ {x | t ≤ f x})) ≤ c := by
      rw [sugenoIntegral_def] at hc
      exact (le_iSup (fun u ↦ min u (μ (s ∩ {x | u ≤ f x}))) t).trans hc
    rcases le_total t (μ (s ∩ {x | t ≤ f x})) with hle | hge
    · rw [min_eq_left hle] at hmin
      exact absurd hmin hct.not_ge
    · rwa [min_eq_right hge] at hmin
  · intro h
    rw [sugenoIntegral_def]
    refine iSup_le fun t ↦ ?_
    rcases le_or_gt t c with htc | hct
    · exact (min_le_left _ _).trans htc
    · exact (min_le_right _ _).trans (h t hct)

/-- Lower bound on the extended-nonnegative Sugeno integral from a single superlevel measure
bound `t ≤ μ (s ∩ {x | t ≤ f x})`. -/
theorem le_sugenoIntegral_of_le_measure {μ : Measure α} {f : α → ℝ≥0∞} {s : Set α} {t : ℝ≥0∞}
    (ht : t ≤ μ (s ∩ {x | t ≤ f x})) : t ≤ sugenoIntegral μ f s := by
  rw [sugenoIntegral_def]
  exact (min_eq_left ht).symm.trans_le (le_iSup (fun u ↦ min u (μ (s ∩ {x | u ≤ f x}))) t)

/-- Nonnegativity of the real-valued Sugeno integral. -/
theorem sugenoIntegralReal_nonneg (μ : Measure α) (f : α → ℝ) (s : Set α) :
    0 ≤ sugenoIntegralReal μ f s := by
  rw [sugenoIntegralReal_def]
  exact ENNReal.toReal_nonneg

/-- On a finite-measure set `s`, `sugenoIntegralReal μ f s ≤ μ.real s`. -/
theorem sugenoIntegralReal_le_measure_real {μ : Measure α} {f : α → ℝ} {s : Set α}
    (hs : μ s ≠ ⊤) : sugenoIntegralReal μ f s ≤ μ.real s := by
  rw [sugenoIntegralReal_def, measureReal_def]
  exact ENNReal.toReal_mono hs (sugenoIntegral_le_measure μ _ s)

/-- Monotonicity of `sugenoIntegralReal` on a finite-measure set `s`. -/
theorem sugenoIntegralReal_mono {μ : Measure α} {f g : α → ℝ} {s : Set α}
    (hs : μ s ≠ ⊤) (hfg : ∀ x ∈ s, f x ≤ g x) :
    sugenoIntegralReal μ f s ≤ sugenoIntegralReal μ g s := by
  rw [sugenoIntegralReal_def, sugenoIntegralReal_def]
  have htop : sugenoIntegral μ (fun x ↦ ENNReal.ofReal (g x)) s ≠ ⊤ :=
    ((sugenoIntegral_le_measure μ _ s).trans_lt hs.lt_top).ne
  exact ENNReal.toReal_mono htop
    (sugenoIntegral_mono fun x hx ↦ ENNReal.ofReal_le_ofReal (hfg x hx))

/-- Monotonicity of `sugenoIntegralReal` with respect to set inclusion into a finite-measure
set `t`. -/
theorem sugenoIntegralReal_mono_set {μ : Measure α} {f : α → ℝ} {s t : Set α}
    (ht : μ t ≠ ⊤) (hst : s ⊆ t) :
    sugenoIntegralReal μ f s ≤ sugenoIntegralReal μ f t := by
  rw [sugenoIntegralReal_def, sugenoIntegralReal_def]
  have htop : sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x)) t ≠ ⊤ :=
    ((sugenoIntegral_le_measure μ _ t).trans_lt ht.lt_top).ne
  exact ENNReal.toReal_mono htop (sugenoIntegral_mono_set hst)

/-- Upper bound `sugenoIntegralReal μ f s ≤ c` from uniform measure bounds `μ (s ∩ {x | t ≤ f x})
≤ ENNReal.ofReal c` for all `t > c`. -/
theorem sugenoIntegralReal_le_of_forall_measure_le {μ : Measure α} {f : α → ℝ} {s : Set α}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, c < t → μ (s ∩ {x | t ≤ f x}) ≤ ENNReal.ofReal c) :
    sugenoIntegralReal μ f s ≤ c := by
  have hsu : sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x)) s ≤ ENNReal.ofReal c := by
    rw [sugenoIntegral_le_iff]
    intro u hcu
    by_cases hu : u = ⊤
    · subst hu
      have hemp : s ∩ {x | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (f x)} = ∅ := by
        ext x
        simp [ENNReal.ofReal_ne_top]
      rw [hemp]
      simp
    · have hc_lt : c < u.toReal := by
        have h1 := ENNReal.toReal_strict_mono hu hcu
        rwa [ENNReal.toReal_ofReal hc] at h1
      have hpos : 0 < u.toReal := hc.trans_lt hc_lt
      have hset : s ∩ {x | u ≤ ENNReal.ofReal (f x)} = s ∩ {x | u.toReal ≤ f x} := by
        ext x
        have hu_eq : ENNReal.ofReal u.toReal = u := ENNReal.ofReal_toReal hu
        simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
        intro _
        rw [← hu_eq]
        simp [ENNReal.ofReal_le_ofReal_iff', hpos.not_ge]
      rw [hset]
      exact h u.toReal hc_lt
  rw [sugenoIntegralReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hc hsu

/-- Power sublevel measure bound: if `0 < p` and `sugenoIntegral μ (fun x ↦ f x ^ p) s < t ^ p`,
then `μ (s ∩ {x | t ≤ f x}) ≤ sugenoIntegral μ (fun x ↦ f x ^ p) s`. -/
theorem measure_inter_rpow_ge_le_sugenoIntegral {μ : Measure α} {f : α → ℝ≥0∞} {s : Set α}
    {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} (ht : sugenoIntegral μ (fun x ↦ f x ^ p) s < t ^ p) :
    μ (s ∩ {x | t ≤ f x}) ≤ sugenoIntegral μ (fun x ↦ f x ^ p) s := by
  have hsub : s ∩ {x | t ≤ f x} ⊆ s ∩ {x | t ^ p ≤ f x ^ p} := by
    intro x ⟨hx, htx⟩
    exact ⟨hx, ENNReal.rpow_le_rpow htx hp.le⟩
  exact (measure_mono hsub).trans (sugenoIntegral_le_iff.mp le_rfl (t ^ p) ht)

end SugenoAPI

/-! ### Unit-Square Hyperbola Area and Elementary Logarithmic Bound -/

/-- The Lebesgue measure of `{(x, y) ∈ [0, 1] × [0, 1] | x * y ≤ a}` for `0 < a ≤ 1` equals
`ENNReal.ofReal (a * (1 - Real.log a))`. -/
theorem volume_Icc_unit_prod_mul_le_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    volume ({p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ p.1 * p.2 ≤ a}) =
      ENNReal.ofReal (a * (1 - Real.log a)) := by
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ p.1 * p.2 ≤ a}
  have hAm : MeasurableSet A :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const)
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' A) =
      (Icc 0 a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
        (Ioc a 1).indicator (fun x ↦ ENNReal.ofReal (a / x)) x := by
    intro x
    by_cases hx0 : 0 ≤ x
    · by_cases hxa : x ≤ a
      · have hx1 : x ≤ 1 := hxa.trans ha1
        have hpre : Prod.mk x ⁻¹' A = Icc 0 1 := by
          ext y
          simp only [mem_preimage, A, mem_ofPred_eq, mem_prod, mem_Icc]
          refine ⟨fun h ↦ h.1.2, fun hy ↦ ⟨⟨⟨hx0, hx1⟩, hy⟩, ?_⟩⟩
          calc x * y ≤ a * 1 := mul_le_mul hxa hy.2 hy.1 ha0.le
            _ = a := mul_one a
        have hx_in : x ∈ Icc 0 a := ⟨hx0, hxa⟩
        have hx_nin : x ∉ Ioc a 1 := fun h ↦ h.1.not_ge hxa
        rw [hpre, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          indicator_of_mem hx_in, indicator_of_notMem hx_nin, add_zero]
      · have hax : a < x := lt_of_not_ge hxa
        by_cases hx1 : x ≤ 1
        · have hx_pos : 0 < x := ha0.trans hax
          have hpre : Prod.mk x ⁻¹' A = Icc 0 (a / x) := by
            ext y
            simp only [mem_preimage, A, mem_ofPred_eq, mem_prod, mem_Icc]
            constructor
            · rintro ⟨⟨_, hy⟩, hmul⟩
              exact ⟨hy.1, (le_div_iff₀' hx_pos).2 hmul⟩
            · rintro ⟨hy0, hya⟩
              have hay1 : a / x ≤ 1 := (div_le_one hx_pos).2 hax.le
              exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hya.trans hay1⟩⟩, (le_div_iff₀' hx_pos).1 hya⟩
          have hx_nin : x ∉ Icc 0 a := fun h ↦ hax.not_ge h.2
          have hx_in : x ∈ Ioc a 1 := ⟨hax, hx1⟩
          rw [hpre, Real.volume_Icc, sub_zero, indicator_of_notMem hx_nin,
            indicator_of_mem hx_in, zero_add]
        · have hpre : Prod.mk x ⁻¹' A = ∅ := by
            ext y
            simp only [mem_preimage, A, mem_ofPred_eq, mem_prod, mem_Icc, mem_empty_iff_false,
              iff_false]
            intro h
            exact hx1 h.1.1.2
          have hx_nin1 : x ∉ Icc 0 a := fun h ↦ hax.not_ge h.2
          have hx_nin2 : x ∉ Ioc a 1 := fun h ↦ hx1 h.2
          rw [hpre, measure_empty, indicator_of_notMem hx_nin1,
            indicator_of_notMem hx_nin2, add_zero]
    · have hpre : Prod.mk x ⁻¹' A = ∅ := by
        ext y
        simp only [mem_preimage, A, mem_ofPred_eq, mem_prod, mem_Icc, mem_empty_iff_false,
          iff_false]
        intro h
        exact hx0 h.1.1.1
      have hx_nin1 : x ∉ Icc 0 a := fun h ↦ hx0 h.1
      have hx_nin2 : x ∉ Ioc a 1 := fun h ↦ hx0 (ha0.le.trans h.1.le)
      rw [hpre, measure_empty, indicator_of_notMem hx_nin1,
        indicator_of_notMem hx_nin2, add_zero]
  have hmeas_ind : Measurable ((Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator measurableSet_Icc
  have hint_inv : ∫⁻ x in Ioc a 1, ENNReal.ofReal (a / x) = ENNReal.ofReal (-(a * Real.log a)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ a * x⁻¹) (Icc a 1) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦ (ha0.trans_le hx.1).ne')
    have hint_on : IntegrableOn (fun x : ℝ ↦ a * x⁻¹) (Ioc a 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).1 (hcont.intervalIntegrable_of_Icc ha1)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a 1)] (fun x : ℝ ↦ a * x⁻¹) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        mul_nonneg ha0.le (inv_nonneg.2 (ha0.trans hx.1).le)
    have h_eq : (∫⁻ x in Ioc a 1, ENNReal.ofReal (a / x)) =
        ∫⁻ x in Ioc a 1, ENNReal.ofReal (a * x⁻¹) := by
      simp only [div_eq_mul_inv]
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le ha1, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha0 zero_lt_one, one_div, Real.log_inv]
    ring_nf
  have hlog_neg : 0 ≤ -(a * Real.log a) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha0.le (Real.log_nonpos ha0.le ha1))
  calc volume A
      = (volume.prod volume) A := by rw [hvol]
    _ = ∫⁻ x, volume (Prod.mk x ⁻¹' A) := Measure.prod_apply hAm
    _ = ∫⁻ x, ((Icc 0 a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
          (Ioc a 1).indicator (fun x ↦ ENNReal.ofReal (a / x)) x) := lintegral_congr hslice
    _ = (∫⁻ x, (Icc 0 a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) +
          (∫⁻ x, (Ioc a 1).indicator (fun x ↦ ENNReal.ofReal (a / x)) x) :=
        lintegral_add_left hmeas_ind _
    _ = ENNReal.ofReal a + ∫⁻ x in Ioc a 1, ENNReal.ofReal (a / x) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
          Real.volume_Icc, sub_zero, one_mul, lintegral_indicator measurableSet_Ioc]
    _ = ENNReal.ofReal a + ENNReal.ofReal (-(a * Real.log a)) := by rw [hint_inv]
    _ = ENNReal.ofReal (a + -(a * Real.log a)) := (ENNReal.ofReal_add ha0.le hlog_neg).symm
    _ = ENNReal.ofReal (a * (1 - Real.log a)) := by ring_nf

/-- Elementary logarithmic-to-power bound: for `0 < a ≤ 1`,
`a * (1 - Real.log a) ≤ (5 / 4) ^ (8 / 9) * a ^ (1 / 2)`. -/
theorem mul_one_sub_log_le_rpow_half (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a * (1 - Real.log a) ≤ (5 / 4 : ℝ) ^ (8 / 9 : ℝ) * a ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le ha1 with rfl | _
  · simp only [Real.log_one, sub_zero, mul_one, Real.one_rpow]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have h_log_step : 1 - Real.log a ≤ 2 * Real.exp (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) := by
    have he_pos : 0 < Real.exp 1 * a := mul_pos (Real.exp_pos 1) ha0
    have hu_pos : 0 < (Real.exp 1 * a) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos he_pos _
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    rw [Real.log_rpow he_pos, Real.log_mul (Real.exp_pos 1).ne' ha0.ne', Real.log_exp] at hlog
    have hu_eq : (Real.exp 1 * a) ^ (-(1 / 2 : ℝ)) =
        Real.exp (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (Real.exp_pos 1).le ha0.le, ← Real.exp_mul, one_mul]
    rw [hu_eq] at hlog
    linarith
  have h_const : 2 * Real.exp (-(1 / 2 : ℝ)) ≤ (5 / 4 : ℝ) ^ (8 / 9 : ℝ) := by
    have hpow_le : (2 * Real.exp (-(1 / 2 : ℝ))) ^ (18 : ℕ) ≤
        ((5 / 4 : ℝ) ^ (8 / 9 : ℝ)) ^ (18 : ℕ) := by
      have hlhs :
          (2 * Real.exp (-(1 / 2 : ℝ))) ^ (18 : ℕ) = 2 ^ (18 : ℕ) / (Real.exp 1) ^ (9 : ℕ) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have h9 : ((18 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -(((9 : ℕ) : ℝ) * 1) := by norm_num
        rw [h9, Real.exp_neg, Real.exp_nat_mul, div_eq_mul_inv]
      have hrhs : ((5 / 4 : ℝ) ^ (8 / 9 : ℝ)) ^ (18 : ℕ) = (5 / 4 : ℝ) ^ (16 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h16 : (8 / 9 : ℝ) * ((18 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) := by norm_num
        rw [h16, Real.rpow_natCast]
      rw [hlhs, hrhs, div_le_iff₀ (pow_pos (Real.exp_pos 1) 9)]
      have hexp9 : (2.7 : ℝ) ^ (9 : ℕ) ≤ (Real.exp 1) ^ (9 : ℕ) := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      have hnum : (2 : ℝ) ^ (18 : ℕ) ≤ (5 / 4 : ℝ) ^ (16 : ℕ) * (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
      exact hnum.trans (mul_le_mul_of_nonneg_left hexp9 (by positivity))
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (18 : ℕ) ≠ 0)).1
      hpow_le
  have h_mul : a * (1 - Real.log a) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := by
    have har : a * a ^ (-(1 / 2 : ℝ)) = a ^ (1 / 2 : ℝ) := by
      calc a * a ^ (-(1 / 2 : ℝ))
          = a ^ (1 : ℝ) * a ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = a ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add ha0 _ _).symm
        _ = a ^ (1 / 2 : ℝ) := by norm_num
    calc a * (1 - Real.log a)
        ≤ a * (2 * Real.exp (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_log_step ha0.le
      _ = 2 * Real.exp (-(1 / 2 : ℝ)) * (a * a ^ (-(1 / 2 : ℝ))) := by ring
      _ = 2 * Real.exp (-(1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ) := by rw [har]
  exact h_mul.trans (mul_le_mul_of_nonneg_right h_const (Real.rpow_nonneg ha0.le _))

/-! ### One-Dimensional and Two-Dimensional Sugeno Hardy Inequalities -/

private lemma sugenoIntegralReal_subset_le_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {s S : Set α} {p : ℝ}
    (hp : 1 ≤ p) (hsS : s ⊆ S) (hμS : μ S ≤ 1) (hf0 : ∀ x, 0 ≤ f x) :
    sugenoIntegralReal μ f s ≤ (sugenoIntegralReal μ (fun x ↦ f x ^ p) S) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM_eq : sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x ^ p)) S =
      sugenoIntegral μ (fun x ↦ (ENNReal.ofReal (f x)) ^ p) S := by
    congr 1
    ext x
    exact (ENNReal.ofReal_rpow_of_nonneg (hf0 x) hp0.le).symm
  set M : ℝ≥0∞ := sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x ^ p)) S
  have hM1 : M ≤ 1 := (sugenoIntegral_le_measure μ _ S).trans hμS
  have hM_le_rpow : M ≤ M ^ (1 / p) := by
    have hexp : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp0.le
    calc M = M ^ (1 : ℝ) := (ENNReal.rpow_one M).symm
      _ ≤ M ^ (1 / p) := ENNReal.rpow_le_rpow_of_exponent_ge hM1 hexp
  have hsu : sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x)) s ≤ M ^ (1 / p) := by
    rw [sugenoIntegral_le_iff]
    intro t hlt
    have ht_lt : M < t ^ p := by
      have hpow : (M ^ (1 / p)) ^ p < t ^ p := ENNReal.rpow_lt_rpow hlt hp0
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    have ht_lt' : sugenoIntegral μ (fun x ↦ (ENNReal.ofReal (f x)) ^ p) S < t ^ p :=
      hM_eq ▸ ht_lt
    have hmeas : μ (S ∩ {x | t ≤ ENNReal.ofReal (f x)}) ≤
        sugenoIntegral μ (fun x ↦ (ENNReal.ofReal (f x)) ^ p) S :=
      measure_inter_rpow_ge_le_sugenoIntegral hp0 ht_lt'
    exact ((measure_mono (inter_subset_inter_left _ hsS)).trans (hM_eq ▸ hmeas)).trans hM_le_rpow
  have hMpow_ne_top : M ^ (1 / p) ≠ ⊤ := by
    have h1 : M ^ (1 / p) ≤ 1 :=
      (ENNReal.rpow_le_rpow hM1 (by positivity)).trans_eq (ENNReal.one_rpow (1 / p))
    exact (h1.trans_lt ENNReal.one_lt_top).ne
  calc sugenoIntegralReal μ f s
      = (sugenoIntegral μ (fun x ↦ ENNReal.ofReal (f x)) s).toReal := rfl
    _ ≤ (M ^ (1 / p)).toReal := ENNReal.toReal_mono hMpow_ne_top hsu
    _ = M.toReal ^ (1 / p) := (ENNReal.toReal_rpow M (1 / p)).symm

private lemma div_pos_and_le_rpow_of_rpow_ge {a b F t p : ℝ}
    (hp0 : 0 < p) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hF0 : 0 ≤ F) (ht0 : 0 < t)
    (htle : t ≤ (F / a) ^ p) (hF_le : F ≤ b ^ (1 / p)) :
    0 < a ∧ a ≤ (b / t) ^ (1 / p) := by
  have ha_pos : 0 < a := by
    by_contra! ha_nonpos
    have ha_eq : a = 0 := le_antisymm ha_nonpos ha0
    rw [ha_eq, div_zero, Real.zero_rpow hp0.ne'] at htle
    exact ht0.not_ge htle
  have hdiv : t ^ (1 / p) ≤ F / a := by
    calc t ^ (1 / p) ≤ ((F / a) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow ht0.le htle (by positivity)
      _ = F / a := by
          rw [← Real.rpow_mul (div_nonneg hF0 ha_pos.le), mul_one_div_cancel hp0.ne',
            Real.rpow_one]
  have hxa : a * t ^ (1 / p) ≤ F := by
    have hmul : t ^ (1 / p) * a ≤ F := (le_div_iff₀ ha_pos).1 hdiv
    rwa [mul_comm] at hmul
  have hle : a ≤ (b / t) ^ (1 / p) := by
    rw [Real.div_rpow hb0 ht0.le, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    exact hxa.trans hF_le
  exact ⟨ha_pos, hle⟩

/-- **1D Sugeno Hardy inequality** on `[0, 1]` (Román-Flores, Flores-Franulič, and Chalco-Cano,
2008): for `1 ≤ p` and any nonnegative function `f : ℝ → ℝ` (with no measurability hypothesis
needed because `MeasureTheory.Measure` is an outer measure),
`sugenoIntegralReal volume (fun x ↦ (sugenoIntegralReal volume f (Icc 0 x) / x) ^ p) (Icc 0 1) ≤
(sugenoIntegralReal volume (fun x ↦ f x ^ p) (Icc 0 1)) ^ (1 / (p + 1))`. -/
theorem sugenoIntegralReal_unit_hardy_le {f : ℝ → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf0 : ∀ x, 0 ≤ f x) :
    sugenoIntegralReal volume
      (fun x ↦ (sugenoIntegralReal volume f (Icc 0 x) / x) ^ p) (Icc 0 1) ≤
      (sugenoIntegralReal volume (fun x ↦ f x ^ p) (Icc 0 1)) ^ (1 / (p + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set I : ℝ := sugenoIntegralReal volume (fun x ↦ f x ^ p) (Icc 0 1)
  have hI0 : 0 ≤ I := sugenoIntegralReal_nonneg _ _ _
  set c : ℝ := I ^ (1 / (p + 1))
  have hc0 : 0 ≤ c := Real.rpow_nonneg hI0 _
  have hvol1 : volume (Icc (0 : ℝ) 1) ≤ 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  refine sugenoIntegralReal_le_of_forall_measure_le hc0 fun t hct ↦ ?_
  have ht0 : 0 < t := hc0.trans_lt hct
  have hsub : Icc (0 : ℝ) 1 ∩ {x | t ≤ (sugenoIntegralReal volume f (Icc 0 x) / x) ^ p} ⊆
      Icc 0 c := by
    intro x ⟨hx, htx⟩
    have hF_le : sugenoIntegralReal volume f (Icc 0 x) ≤ I ^ (1 / p) :=
      sugenoIntegralReal_subset_le_rpow hp (Icc_subset_Icc_right hx.2) hvol1 hf0
    have hxa : x ≤ (I / t) ^ (1 / p) :=
      (div_pos_and_le_rpow_of_rpow_ge hp0 hx.1 hI0 (sugenoIntegralReal_nonneg _ _ _) ht0
        htx hF_le).2
    have hit_le : (I / t) ^ (1 / p) ≤ c := by
      rcases eq_or_lt_of_le hI0 with hI_eq | hI_pos
      · rw [← hI_eq, zero_div, Real.zero_rpow (by positivity)]
        exact hc0
      · have hc_pos : 0 < c := Real.rpow_pos_of_pos hI_pos _
        have h_lt : I / t < I / c := div_lt_div_of_pos_left hI_pos hc_pos hct
        have h_pow : (I / t) ^ (1 / p) ≤ (I / c) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) h_lt.le (by positivity)
        have hic : (I / c) ^ (1 / p) = c := by
          have hsub_exp : I / c = I ^ (1 - 1 / (p + 1)) := by
            conv_lhs => lhs; rw [← Real.rpow_one I]
            exact (Real.rpow_sub hI_pos _ _).symm
          rw [hsub_exp, ← Real.rpow_mul hI_pos.le]
          have hexp : (1 - 1 / (p + 1)) * (1 / p) = 1 / (p + 1) := by
            have hp1 : p + 1 ≠ 0 := by linarith
            field_simp [hp0.ne', hp1]
            ring
          rw [hexp]
        exact h_pow.trans_eq hic
    exact ⟨hx.1, hxa.trans hit_le⟩
  calc volume (Icc (0 : ℝ) 1 ∩ {x | t ≤ (sugenoIntegralReal volume f (Icc 0 x) / x) ^ p})
      ≤ volume (Icc 0 c) := measure_mono hsub
    _ = ENNReal.ofReal c := by rw [Real.volume_Icc, sub_zero]

private lemma prod_pos_and_le_of_rpow_ge {f : ℝ × ℝ → ℝ} {p t : ℝ}
    (hp : 1 ≤ p) (ht0 : 0 < t)
    (hμ₂S : (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ≤ 1)
    (hf0 : ∀ z, 0 ≤ f z) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (htz : t ≤ (sugenoIntegralReal (volume.prod volume) f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
      (z.1 * z.2)) ^ p) :
    0 < z.1 * z.2 ∧
      z.1 * z.2 ≤ (sugenoIntegralReal (volume.prod volume) (fun w ↦ f w ^ p)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) / t) ^ (1 / p) := by
  have hzS : Icc 0 z.1 ×ˢ Icc 0 z.2 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc_right hz.1.2) (Icc_subset_Icc_right hz.2.2)
  have hF_le := sugenoIntegralReal_subset_le_rpow hp hzS hμ₂S hf0
  exact div_pos_and_le_rpow_of_rpow_ge (zero_lt_one.trans_le hp) (mul_nonneg hz.1.1 hz.2.1)
    (sugenoIntegralReal_nonneg _ _ _) (sugenoIntegralReal_nonneg _ _ _) ht0 htz hF_le

/-- **2D Sugeno Hardy inequality** on `[0, 1]^2` (Román-Flores, Flores-Franulič, Chalco-Cano,
and Ralescu, 2013): for `1 ≤ p` and any nonnegative function `f : ℝ × ℝ → ℝ` (with no
measurability hypothesis needed because `MeasureTheory.Measure` is an outer measure),
`(4 / 5) ^ (16 * p / (9 * (2 * p + 1))) *
sugenoIntegralReal (volume.prod volume)
  (fun z ↦ (sugenoIntegralReal (volume.prod volume) f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
    (z.1 * z.2)) ^ p) (Icc 0 1 ×ˢ Icc 0 1) ≤
(sugenoIntegralReal (volume.prod volume) (fun z ↦ f z ^ p) (Icc 0 1 ×ˢ Icc 0 1)) ^
  (1 / (2 * p + 1))`. -/
theorem sugenoIntegralReal_prod_unit_hardy_le {f : ℝ × ℝ → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf0 : ∀ z, 0 ≤ f z) :
    (4 / 5 : ℝ) ^ (16 * p / (9 * (2 * p + 1))) *
        sugenoIntegralReal (volume.prod volume)
          (fun z ↦ (sugenoIntegralReal (volume.prod volume) f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
            (z.1 * z.2)) ^ p) (Icc 0 1 ×ˢ Icc 0 1) ≤
      (sugenoIntegralReal (volume.prod volume)
        (fun z ↦ f z ^ p) (Icc 0 1 ×ˢ Icc 0 1)) ^ (1 / (2 * p + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set μ₂ : Measure (ℝ × ℝ) := volume.prod volume
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set I : ℝ := sugenoIntegralReal μ₂ (fun z ↦ f z ^ p) S
  set r : ℝ := 16 * p / (9 * (2 * p + 1))
  set q : ℝ := 1 / (2 * p + 1)
  set c : ℝ := (5 / 4 : ℝ) ^ r * I ^ q
  have hμ₂S : μ₂ S = 1 := by
    rw [show μ₂ S = volume (Icc (0 : ℝ) 1) * volume (Icc (0 : ℝ) 1) from Measure.prod_prod _ _]
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
  have hI0 : 0 ≤ I := sugenoIntegralReal_nonneg _ _ _
  have hI1 : I ≤ 1 := by
    have hle := sugenoIntegralReal_le_measure_real (f := fun z ↦ f z ^ p)
      (by rw [hμ₂S]; exact ENNReal.one_ne_top)
    rwa [measureReal_def, hμ₂S, ENNReal.toReal_one] at hle
  have hr_pos : 0 < r := by positivity
  have hq_le1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hc0 : 0 ≤ c := by positivity
  have hbound : sugenoIntegralReal μ₂
      (fun z ↦ (sugenoIntegralReal μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) / (z.1 * z.2)) ^ p) S ≤ c := by
    refine sugenoIntegralReal_le_of_forall_measure_le hc0 fun t hct ↦ ?_
    have ht0 : 0 < t := hc0.trans_lt hct
    rcases eq_or_lt_of_le hI0 with hI_eq | hI_pos
    · have hemp : S ∩ {z | t ≤ (sugenoIntegralReal μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
          (z.1 * z.2)) ^ p} = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hz htz
        have hprod := prod_pos_and_le_of_rpow_ge hp ht0 hμ₂S.le hf0 hz htz
        change 0 < z.1 * z.2 ∧ z.1 * z.2 ≤ (I / t) ^ (1 / p) at hprod
        rw [← hI_eq, zero_div, Real.zero_rpow (by positivity)] at hprod
        exact hprod.1.not_ge hprod.2
      rw [hemp, measure_empty]
      exact bot_le
    · have hc_pos : 0 < c := by positivity
      have hI_le_Iq : I ≤ I ^ q := by
        calc I = I ^ (1 : ℝ) := (Real.rpow_one I).symm
          _ ≤ I ^ q := Real.rpow_le_rpow_of_exponent_ge hI_pos hI1 hq_le1
      have hK_gt1 : (1 : ℝ) < (5 / 4 : ℝ) ^ r := Real.one_lt_rpow (by norm_num) hr_pos
      have hI_lt_c : I < c := by
        calc I ≤ I ^ q := hI_le_Iq
          _ = 1 * I ^ q := (one_mul _).symm
          _ < (5 / 4 : ℝ) ^ r * I ^ q :=
              mul_lt_mul_of_pos_right hK_gt1 (Real.rpow_pos_of_pos hI_pos _)
      have hI_lt_t : I < t := hI_lt_c.trans hct
      set a : ℝ := (I / t) ^ (1 / p)
      have ha0 : 0 < a := Real.rpow_pos_of_pos (div_pos hI_pos ht0) _
      have ha1 : a < 1 := Real.rpow_lt_one (div_pos hI_pos ht0).le ((div_lt_one ht0).2 hI_lt_t)
        (by positivity)
      have hsub : S ∩ {z | t ≤ (sugenoIntegralReal μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
            (z.1 * z.2)) ^ p} ⊆
          {z : ℝ × ℝ | z ∈ S ∧ z.1 * z.2 ≤ a} :=
        fun _ ⟨hz, htz⟩ ↦ ⟨hz, (prod_pos_and_le_of_rpow_ge hp ht0 hμ₂S.le hf0 hz htz).2⟩
      have harea : μ₂ {z : ℝ × ℝ | z ∈ S ∧ z.1 * z.2 ≤ a} =
          ENNReal.ofReal (a * (1 - Real.log a)) := by
        have hvol : (volume : Measure (ℝ × ℝ)) = μ₂ := Measure.volume_eq_prod ℝ ℝ
        simpa only [hvol, S] using volume_Icc_unit_prod_mul_le_eq a ha0 ha1.le
      have h_est : (5 / 4 : ℝ) ^ (8 / 9 : ℝ) * a ^ (1 / 2 : ℝ) ≤ c := by
        have ha_half : a ^ (1 / 2 : ℝ) = (I / t) ^ (1 / (2 * p)) := by
          dsimp only [a]
          rw [← Real.rpow_mul (div_pos hI_pos ht0).le]
          have h12 : 1 / p * (1 / 2 : ℝ) = 1 / (2 * p) := by ring
          rw [h12]
        have h_lt : I / t ≤ I / c := (div_lt_div_of_pos_left hI_pos hc_pos hct).le
        have h_rpow : (I / t) ^ (1 / (2 * p)) ≤ (I / c) ^ (1 / (2 * p)) :=
          Real.rpow_le_rpow (by positivity) h_lt (by positivity)
        have hic : (5 / 4 : ℝ) ^ (8 / 9 : ℝ) * (I / c) ^ (1 / (2 * p)) = c := by
          have hic_eq : I / c = (5 / 4 : ℝ) ^ (-r) * I ^ (1 - q) := by
            have hI_eq : I = I ^ (1 : ℝ) := (Real.rpow_one I).symm
            rw [div_eq_mul_inv, show c = (5 / 4 : ℝ) ^ r * I ^ q from rfl, mul_inv,
              ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hI_pos.le]
            calc I * ((5 / 4 : ℝ) ^ (-r) * I ^ (-q))
                = (5 / 4 : ℝ) ^ (-r) * (I ^ (1 : ℝ) * I ^ (-q)) := by rw [← hI_eq]; ring
              _ = (5 / 4 : ℝ) ^ (-r) * I ^ (1 - q) := by
                  rw [← Real.rpow_add hI_pos, sub_eq_add_neg]
          rw [hic_eq, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hI_pos.le]
          have hmul_assoc : (5 / 4 : ℝ) ^ (8 / 9 : ℝ) *
              ((5 / 4 : ℝ) ^ (-r * (1 / (2 * p))) * I ^ ((1 - q) * (1 / (2 * p)))) =
              ((5 / 4 : ℝ) ^ (8 / 9 : ℝ) * (5 / 4 : ℝ) ^ (-r * (1 / (2 * p)))) *
                I ^ ((1 - q) * (1 / (2 * p))) := by ring
          rw [hmul_assoc, ← Real.rpow_add (by norm_num)]
          have hp21 : 2 * p + 1 ≠ 0 := by linarith
          have hexp1 : (8 / 9 : ℝ) + -r * (1 / (2 * p)) = r := by
            dsimp only [r]
            field_simp [hp0.ne', hp21]
            ring
          have hexp2 : (1 - q) * (1 / (2 * p)) = q := by
            dsimp only [q]
            field_simp [hp0.ne', hp21]
            ring
          rw [hexp1, hexp2]
        rw [ha_half]
        exact (mul_le_mul_of_nonneg_left h_rpow (by positivity)).trans_eq hic
      calc μ₂ (S ∩ {z | t ≤ (sugenoIntegralReal μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
              (z.1 * z.2)) ^ p})
          ≤ μ₂ {z : ℝ × ℝ | z ∈ S ∧ z.1 * z.2 ≤ a} := measure_mono hsub
        _ = ENNReal.ofReal (a * (1 - Real.log a)) := harea
        _ ≤ ENNReal.ofReal ((5 / 4 : ℝ) ^ (8 / 9 : ℝ) * a ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_le_ofReal (mul_one_sub_log_le_rpow_half a ha0 ha1.le)
        _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal h_est
  calc (4 / 5 : ℝ) ^ r * sugenoIntegralReal μ₂
          (fun z ↦ (sugenoIntegralReal μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) / (z.1 * z.2)) ^ p) S
      ≤ (4 / 5 : ℝ) ^ r * c := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((4 / 5 : ℝ) ^ r * (5 / 4 : ℝ) ^ r) * I ^ q := by dsimp only [c]; ring
    _ = ((4 / 5 * (5 / 4) : ℝ) ^ r) * I ^ q := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    _ = I ^ q := by norm_num

private lemma sugenoIntegral_eq_min_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} {A : Set α} (hμA : μ A ≤ 1) :
    sugenoIntegral μ g A = sugenoIntegral μ (fun x ↦ min (g x) 1) A := by
  refine le_antisymm ?_ (sugenoIntegral_mono fun x _ ↦ min_le_left _ _)
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_le fun t ↦ ?_
  rcases le_or_gt t 1 with ht1 | ht1
  · refine le_iSup_of_le t (min_le_min_left t (measure_mono ?_))
    intro x ⟨hx, htx⟩
    exact ⟨hx, le_min htx ht1⟩
  · refine le_iSup_of_le (1 : ℝ≥0∞) ?_
    have hm1 : μ (A ∩ {x | t ≤ g x}) ≤ 1 := (measure_mono inter_subset_left).trans hμA
    calc min t (μ (A ∩ {x | t ≤ g x}))
        ≤ μ (A ∩ {x | t ≤ g x}) := min_le_right _ _
      _ = min 1 (μ (A ∩ {x | t ≤ g x})) := (min_eq_right hm1).symm
      _ ≤ min 1 (μ (A ∩ {x | 1 ≤ min (g x) 1})) := by
          refine min_le_min_left 1 (measure_mono fun x ⟨hx, htx⟩ ↦ ?_)
          exact ⟨hx, le_min (ht1.le.trans htx) le_rfl⟩

private lemma sugenoIntegral_ofReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {A : Set α} (hμA : μ A ≤ 1) :
    sugenoIntegral μ (fun x ↦ ENNReal.ofReal (h x)) A =
      ENNReal.ofReal (sugenoIntegralReal μ h A) := by
  have hne : sugenoIntegral μ (fun x ↦ ENNReal.ofReal (h x)) A ≠ ⊤ :=
    ((sugenoIntegral_le_measure μ _ A).trans_lt (hμA.trans_lt ENNReal.one_lt_top)).ne
  rw [sugenoIntegralReal_def, ENNReal.ofReal_toReal hne]

private lemma sugenoIntegral_eq_ofReal_real {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} {A : Set α} (hμA : μ A ≤ 1) :
    sugenoIntegral μ g A =
      ENNReal.ofReal (sugenoIntegralReal μ (fun x ↦ (min (g x) 1).toReal) A) := by
  rw [sugenoIntegral_eq_min_one hμA, ← sugenoIntegral_ofReal_eq hμA]
  congr 1
  ext x
  exact (ENNReal.ofReal_toReal ((min_le_right (g x) 1).trans_lt ENNReal.one_lt_top).ne).symm

private lemma toReal_min_rpow_one {a : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (min (a ^ p) 1).toReal = (min a 1).toReal ^ p := by
  have hmin : min (a ^ p) 1 = (min a 1) ^ p := by
    rcases le_total a 1 with ha | ha
    · rw [min_eq_left ((ENNReal.rpow_le_rpow ha hp.le).trans_eq (ENNReal.one_rpow p)),
        min_eq_left ha]
    · rw [min_eq_right ((ENNReal.one_rpow p).symm.trans_le (ENNReal.rpow_le_rpow ha hp.le)),
        min_eq_right ha, ENNReal.one_rpow]
  rw [hmin, ENNReal.toReal_rpow]

private lemma div_ofReal_rpow_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} {A : Set α} {m p : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hμA : μ A = ENNReal.ofReal m) (hp : 0 < p) :
    (sugenoIntegral μ f A / ENNReal.ofReal m) ^ p =
      ENNReal.ofReal ((sugenoIntegralReal μ (fun x ↦ (min (f x) 1).toReal) A / m) ^ p) := by
  rcases eq_or_lt_of_le hm0 with rfl | hm_pos
  · have hμ0 : μ A = 0 := hμA.trans ENNReal.ofReal_zero
    have hsu0 : sugenoIntegral μ f A = 0 :=
      le_antisymm ((sugenoIntegral_le_measure μ f A).trans_eq hμ0) bot_le
    rw [hsu0, ENNReal.ofReal_zero, ENNReal.zero_div, div_zero,
      ENNReal.zero_rpow_of_pos hp, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]
  · have hμ_le : μ A ≤ 1 :=
      hμA.le.trans ((ENNReal.ofReal_le_ofReal hm1).trans_eq ENNReal.ofReal_one)
    rw [sugenoIntegral_eq_ofReal_real hμ_le, ← ENNReal.ofReal_div_of_pos hm_pos,
      ENNReal.ofReal_rpow_of_nonneg
        (div_nonneg (sugenoIntegralReal_nonneg _ _ _) hm_pos.le) hp.le]

/-- **Extended-nonnegative 1D Sugeno Hardy inequality** on `[0, 1]`: for `1 ≤ p` and any
function `f : ℝ → ℝ≥0∞` (with no measurability hypothesis needed because `MeasureTheory.Measure`
is an outer measure),
`sugenoIntegral volume (fun x ↦ (sugenoIntegral volume f (Icc 0 x) / ENNReal.ofReal x) ^ p)
  (Icc 0 1) ≤ (sugenoIntegral volume (fun x ↦ f x ^ p) (Icc 0 1)) ^ (1 / (p + 1))`. -/
theorem sugenoIntegral_unit_hardy_le {f : ℝ → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) :
    sugenoIntegral volume
      (fun x ↦ (sugenoIntegral volume f (Icc 0 x) / ENNReal.ofReal x) ^ p) (Icc 0 1) ≤
      (sugenoIntegral volume (fun x ↦ f x ^ p) (Icc 0 1)) ^ (1 / (p + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set g : ℝ → ℝ := fun x ↦ (min (f x) 1).toReal
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hvol1 : volume (Icc (0 : ℝ) 1) ≤ 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hlhs_le : sugenoIntegral volume
        (fun x ↦ (sugenoIntegral volume f (Icc 0 x) / ENNReal.ofReal x) ^ p) (Icc 0 1) ≤
      ENNReal.ofReal (sugenoIntegralReal volume
        (fun x ↦ (sugenoIntegralReal volume g (Icc 0 x) / x) ^ p) (Icc 0 1)) := by
    rw [← sugenoIntegral_ofReal_eq hvol1]
    refine sugenoIntegral_mono fun x hx ↦ le_of_eq ?_
    have hμx : volume (Icc (0 : ℝ) x) = ENNReal.ofReal x := by
      rw [Real.volume_Icc, sub_zero]
    exact div_ofReal_rpow_eq hx.1 hx.2 hμx hp0
  have hrhs_eq : (sugenoIntegral volume (fun x ↦ f x ^ p) (Icc 0 1)) ^ (1 / (p + 1)) =
      ENNReal.ofReal
        ((sugenoIntegralReal volume (fun x ↦ g x ^ p) (Icc 0 1)) ^ (1 / (p + 1))) := by
    have hfun : (fun x ↦ (min (f x ^ p) 1).toReal) = fun x ↦ g x ^ p :=
      funext fun x ↦ toReal_min_rpow_one hp0
    rw [sugenoIntegral_eq_ofReal_real hvol1, hfun,
      ENNReal.ofReal_rpow_of_nonneg (sugenoIntegralReal_nonneg _ _ _) (by positivity)]
  rw [hrhs_eq]
  exact hlhs_le.trans (ENNReal.ofReal_le_ofReal (sugenoIntegralReal_unit_hardy_le hp hg0))

/-- **Extended-nonnegative 2D Sugeno Hardy inequality** on `[0, 1]^2` (Román-Flores,
Flores-Franulič, Chalco-Cano, and Ralescu, 2013): for `1 ≤ p` and any function
`f : ℝ × ℝ → ℝ≥0∞` (with no measurability hypothesis needed because `MeasureTheory.Measure` is an
outer measure),
`ENNReal.ofReal ((4 / 5) ^ (16 * p / (9 * (2 * p + 1)))) * sugenoIntegral (volume.prod volume)
  (fun z ↦ (sugenoIntegral (volume.prod volume) f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
    ENNReal.ofReal (z.1 * z.2)) ^ p) (Icc 0 1 ×ˢ Icc 0 1) ≤
(sugenoIntegral (volume.prod volume) (fun z ↦ f z ^ p) (Icc 0 1 ×ˢ Icc 0 1)) ^
  (1 / (2 * p + 1))`. -/
theorem sugenoIntegral_prod_unit_hardy_le {f : ℝ × ℝ → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal ((4 / 5 : ℝ) ^ (16 * p / (9 * (2 * p + 1)))) *
        sugenoIntegral (volume.prod volume)
          (fun z ↦ (sugenoIntegral (volume.prod volume) f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
            ENNReal.ofReal (z.1 * z.2)) ^ p) (Icc 0 1 ×ˢ Icc 0 1) ≤
      (sugenoIntegral (volume.prod volume)
        (fun z ↦ f z ^ p) (Icc 0 1 ×ˢ Icc 0 1)) ^ (1 / (2 * p + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set μ₂ : Measure (ℝ × ℝ) := volume.prod volume
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set g : ℝ × ℝ → ℝ := fun z ↦ (min (f z) 1).toReal
  have hg0 : ∀ z, 0 ≤ g z := fun _ ↦ ENNReal.toReal_nonneg
  have hμ₂S : μ₂ S ≤ 1 := by
    rw [show μ₂ S = volume (Icc (0 : ℝ) 1) * volume (Icc (0 : ℝ) 1) from Measure.prod_prod _ _,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
  have hlhs_le : sugenoIntegral μ₂
        (fun z ↦ (sugenoIntegral μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
          ENNReal.ofReal (z.1 * z.2)) ^ p) S ≤
      ENNReal.ofReal (sugenoIntegralReal μ₂
        (fun z ↦ (sugenoIntegralReal μ₂ g (Icc 0 z.1 ×ˢ Icc 0 z.2) /
          (z.1 * z.2)) ^ p) S) := by
    rw [← sugenoIntegral_ofReal_eq hμ₂S]
    refine sugenoIntegral_mono fun z hz ↦ le_of_eq ?_
    have hμz : μ₂ (Icc 0 z.1 ×ˢ Icc 0 z.2) = ENNReal.ofReal (z.1 * z.2) := by
      rw [show μ₂ (Icc 0 z.1 ×ˢ Icc 0 z.2) = volume (Icc 0 z.1) * volume (Icc 0 z.2) from
        Measure.prod_prod _ _, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
        ENNReal.ofReal_mul hz.1.1]
    exact div_ofReal_rpow_eq (mul_nonneg hz.1.1 hz.2.1)
      ((mul_le_mul hz.1.2 hz.2.2 hz.2.1 zero_le_one).trans_eq (one_mul 1)) hμz hp0
  have hrhs_eq : (sugenoIntegral μ₂ (fun z ↦ f z ^ p) S) ^ (1 / (2 * p + 1)) =
      ENNReal.ofReal
        ((sugenoIntegralReal μ₂ (fun z ↦ g z ^ p) S) ^ (1 / (2 * p + 1))) := by
    have hfun : (fun z ↦ (min (f z ^ p) 1).toReal) = fun z ↦ g z ^ p :=
      funext fun z ↦ toReal_min_rpow_one hp0
    rw [sugenoIntegral_eq_ofReal_real hμ₂S, hfun,
      ENNReal.ofReal_rpow_of_nonneg (sugenoIntegralReal_nonneg _ _ _) (by positivity)]
  calc ENNReal.ofReal ((4 / 5 : ℝ) ^ (16 * p / (9 * (2 * p + 1)))) *
          sugenoIntegral μ₂
            (fun z ↦ (sugenoIntegral μ₂ f (Icc 0 z.1 ×ˢ Icc 0 z.2) /
              ENNReal.ofReal (z.1 * z.2)) ^ p) S
      ≤ ENNReal.ofReal ((4 / 5 : ℝ) ^ (16 * p / (9 * (2 * p + 1)))) *
          ENNReal.ofReal (sugenoIntegralReal μ₂
            (fun z ↦ (sugenoIntegralReal μ₂ g (Icc 0 z.1 ×ˢ Icc 0 z.2) /
              (z.1 * z.2)) ^ p) S) :=
        mul_le_mul_of_nonneg_left hlhs_le bot_le
    _ = ENNReal.ofReal ((4 / 5 : ℝ) ^ (16 * p / (9 * (2 * p + 1))) *
          sugenoIntegralReal μ₂
            (fun z ↦ (sugenoIntegralReal μ₂ g (Icc 0 z.1 ×ˢ Icc 0 z.2) /
              (z.1 * z.2)) ^ p) S) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ((sugenoIntegralReal μ₂ (fun z ↦ g z ^ p) S) ^ (1 / (2 * p + 1))) :=
        ENNReal.ofReal_le_ofReal (sugenoIntegralReal_prod_unit_hardy_le hp hg0)
    _ = (sugenoIntegral μ₂ (fun z ↦ f z ^ p) S) ^ (1 / (2 * p + 1)) := hrhs_eq.symm

/-! ### Concrete Witness Evaluations -/

/-- Exact evaluation of `sugenoIntegralReal` for a nonnegative constant function on `Icc a b`. -/
theorem sugenoIntegralReal_const_Icc {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    sugenoIntegralReal volume (fun _ ↦ c) (Icc a b) = min c (b - a) := by
  rw [sugenoIntegralReal_def, sugenoIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_min]
  exact ENNReal.toReal_ofReal (le_min hc (sub_nonneg.mpr hab))

/-- Exact evaluation of `sugenoIntegralReal` for a nonnegative constant function on a product
rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`. -/
theorem sugenoIntegralReal_const_Icc_prod {a₁ b₁ a₂ b₂ c : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hc : 0 ≤ c) :
    sugenoIntegralReal (volume.prod volume) (fun _ ↦ c) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) =
      min c ((b₁ - a₁) * (b₂ - a₂)) := by
  rw [sugenoIntegralReal_def, sugenoIntegral_const, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr h₁), ← ENNReal.ofReal_min]
  exact ENNReal.toReal_ofReal (le_min hc (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)))

/-- Sharpness witness for the 1D Sugeno Hardy inequality at `p = 1` and `f = fun _ ↦ 1 / 2`:
both sides equal `(1 / 2) ^ (1 / 2)`. -/
theorem sugenoIntegralReal_unit_hardy_const_half :
    sugenoIntegralReal volume
        (fun x ↦ (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ))
        (Icc (0 : ℝ) 1) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ∧
      (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ) ^ (1 : ℝ)) (Icc (0 : ℝ) 1)) ^
        (1 / ((1 : ℝ) + 1)) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  have hrhs : (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ) ^ (1 : ℝ)) (Icc (0 : ℝ) 1)) ^
      (1 / ((1 : ℝ) + 1)) = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [sugenoIntegralReal_const_Icc (zero_le_one : (0 : ℝ) ≤ 1) (by positivity)]
    norm_num
  have hlhs_le : sugenoIntegralReal volume
      (fun x ↦ (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ))
      (Icc (0 : ℝ) 1) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    calc sugenoIntegralReal volume
          (fun x ↦ (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ))
          (Icc (0 : ℝ) 1)
        ≤ (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ) ^ (1 : ℝ)) (Icc (0 : ℝ) 1)) ^
            (1 / ((1 : ℝ) + 1)) :=
          sugenoIntegralReal_unit_hardy_le le_rfl fun _ ↦ by norm_num
      _ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := hrhs
  have hlhs_ge : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ sugenoIntegralReal volume
      (fun x ↦ (sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ))
      (Icc (0 : ℝ) 1) := by
    set r : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr_sq : r * r = 1 / 2 := by
      dsimp only [r]
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hsub : Ioc 0 r ⊆ Icc (0 : ℝ) 1 ∩ {x | ENNReal.ofReal r ≤ ENNReal.ofReal
        ((sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ))} := by
      intro x ⟨hx0, hxr⟩
      refine ⟨⟨hx0.le, hxr.trans hr_lt1.le⟩, ENNReal.ofReal_le_ofReal ?_⟩
      rw [Real.rpow_one, sugenoIntegralReal_const_Icc hx0.le (by norm_num), sub_zero]
      rcases le_or_gt x (1 / 2 : ℝ) with hx_half | hx_half
      · rw [min_eq_right hx_half, div_self hx0.ne']
        exact hr_lt1.le
      · rw [min_eq_left hx_half.le, le_div_iff₀ hx0]
        calc r * x ≤ r * r := mul_le_mul_of_nonneg_left hxr hr0
          _ = 1 / 2 := hr_sq
    have hmeas : ENNReal.ofReal r ≤ volume (Icc (0 : ℝ) 1 ∩ {x | ENNReal.ofReal r ≤ ENNReal.ofReal
        ((sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ))}) := by
      calc ENNReal.ofReal r = volume (Ioc 0 r) := by rw [Real.volume_Ioc, sub_zero]
        _ ≤ _ := measure_mono hsub
    have hsu := le_sugenoIntegral_of_le_measure hmeas
    have htop : sugenoIntegral volume (fun x ↦ ENNReal.ofReal
        ((sugenoIntegralReal volume (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 x) / x) ^ (1 : ℝ)))
        (Icc 0 1) ≠ ⊤ := by
      have h1 : volume (Icc (0 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top
      exact ((sugenoIntegral_le_measure _ _ _).trans_lt h1).ne
    calc r = (ENNReal.ofReal r).toReal := (ENNReal.toReal_ofReal hr0).symm
      _ ≤ _ := ENNReal.toReal_mono htop hsu
  exact ⟨le_antisymm hlhs_le hlhs_ge, hrhs⟩

/-- Concrete 2D witness for `p = 1` and `f = fun _ ↦ 1 / 2`, showing the 2D Sugeno Hardy
integral is at least `(1 / 2) ^ (1 / 2)` while the RHS equals `(1 / 2) ^ (1 / 3)`. -/
theorem sugenoIntegralReal_prod_unit_hardy_const_half :
    (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤
        sugenoIntegralReal (volume.prod volume)
          (fun z ↦ (sugenoIntegralReal (volume.prod volume) (fun _ ↦ (1 / 2 : ℝ))
            (Icc 0 z.1 ×ˢ Icc 0 z.2) / (z.1 * z.2)) ^ (1 : ℝ))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (sugenoIntegralReal (volume.prod volume) (fun _ ↦ (1 / 2 : ℝ) ^ (1 : ℝ))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ^ (1 / (2 * (1 : ℝ) + 1)) =
        (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
  have hrhs : (sugenoIntegralReal (volume.prod volume) (fun _ ↦ (1 / 2 : ℝ) ^ (1 : ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ^ (1 / (2 * (1 : ℝ) + 1)) =
      (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [sugenoIntegralReal_const_Icc_prod (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1)
      (by positivity)]
    norm_num
  set μ₂ : Measure (ℝ × ℝ) := volume.prod volume
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_sq : r * r = 1 / 2 := by
    dsimp only [r]
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  set A : Set (ℝ × ℝ) := {z : ℝ × ℝ | z ∈ S ∧ z.1 * z.2 ≤ r}
  set Z : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 * z.2 = 0}
  have hZ_null : μ₂ Z = 0 := by
    have hZ_sub : Z ⊆ ({(0 : ℝ)} ×ˢ univ) ∪ (univ ×ˢ {(0 : ℝ)}) := by
      intro z hz
      simp only [Z, mem_ofPred_eq, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · exact Or.inl ⟨h1, trivial⟩
      · exact Or.inr ⟨trivial, h2⟩
    refine measure_mono_null hZ_sub (measure_union_null ?_ ?_) <;>
      simp [μ₂, Measure.prod_prod]
  have hA_sub : A ⊆ (S ∩ {z | ENNReal.ofReal r ≤ ENNReal.ofReal
      ((sugenoIntegralReal μ₂ (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 z.1 ×ˢ Icc 0 z.2) /
        (z.1 * z.2)) ^ (1 : ℝ))}) ∪ Z := by
    intro z ⟨hzS, hzr⟩
    by_cases hz0 : z.1 * z.2 = 0
    · exact Or.inr hz0
    · refine Or.inl ⟨hzS, ENNReal.ofReal_le_ofReal ?_⟩
      have hpos : 0 < z.1 * z.2 := lt_of_le_of_ne (mul_nonneg hzS.1.1 hzS.2.1) (Ne.symm hz0)
      rw [Real.rpow_one, sugenoIntegralReal_const_Icc_prod hzS.1.1 hzS.2.1 (by norm_num),
        sub_zero, sub_zero]
      rcases le_or_gt (z.1 * z.2) (1 / 2 : ℝ) with hz_half | hz_half
      · rw [min_eq_right hz_half, div_self hpos.ne']
        exact hr_lt1.le
      · rw [min_eq_left hz_half.le, le_div_iff₀ hpos]
        calc r * (z.1 * z.2) ≤ r * r := mul_le_mul_of_nonneg_left hzr hr0.le
          _ = 1 / 2 := hr_sq
  have hvol_eq : (volume : Measure (ℝ × ℝ)) = μ₂ := Measure.volume_eq_prod ℝ ℝ
  have harea : μ₂ A = ENNReal.ofReal (r * (1 - Real.log r)) := by
    simpa only [hvol_eq, A, S] using volume_Icc_unit_prod_mul_le_eq r hr0 hr_lt1.le
  have hlog_ge : r ≤ r * (1 - Real.log r) := by
    have hlog : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr_lt1.le
    nlinarith
  have hmeas : ENNReal.ofReal r ≤ μ₂ (S ∩ {z | ENNReal.ofReal r ≤ ENNReal.ofReal
      ((sugenoIntegralReal μ₂ (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 z.1 ×ˢ Icc 0 z.2) /
        (z.1 * z.2)) ^ (1 : ℝ))}) := by
    calc ENNReal.ofReal r
        ≤ ENNReal.ofReal (r * (1 - Real.log r)) := ENNReal.ofReal_le_ofReal hlog_ge
      _ = μ₂ A := harea.symm
      _ ≤ μ₂ ((S ∩ {z | ENNReal.ofReal r ≤ ENNReal.ofReal
            ((sugenoIntegralReal μ₂ (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 z.1 ×ˢ Icc 0 z.2) /
              (z.1 * z.2)) ^ (1 : ℝ))}) ∪ Z) := measure_mono hA_sub
      _ ≤ _ + μ₂ Z := measure_union_le _ _
      _ = _ := by rw [hZ_null, add_zero]
  have hsu := le_sugenoIntegral_of_le_measure hmeas
  have htop : sugenoIntegral μ₂ (fun z ↦ ENNReal.ofReal
      ((sugenoIntegralReal μ₂ (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 z.1 ×ˢ Icc 0 z.2) /
        (z.1 * z.2)) ^ (1 : ℝ))) S ≠ ⊤ := by
    have h1 : μ₂ S < ⊤ := by
      rw [show μ₂ S = volume (Icc (0 : ℝ) 1) * volume (Icc (0 : ℝ) 1) from Measure.prod_prod _ _,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
      exact ENNReal.one_lt_top
    exact ((sugenoIntegral_le_measure _ _ _).trans_lt h1).ne
  have hlhs : r ≤ sugenoIntegralReal μ₂ (fun z ↦
      (sugenoIntegralReal μ₂ (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 z.1 ×ˢ Icc 0 z.2) /
        (z.1 * z.2)) ^ (1 : ℝ)) S := by
    calc r = (ENNReal.ofReal r).toReal := (ENNReal.toReal_ofReal hr0.le).symm
      _ ≤ _ := ENNReal.toReal_mono htop hsu
  exact ⟨hlhs, hrhs⟩

end PaperLib.MeasureTheory
