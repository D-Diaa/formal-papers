/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Terminal-Value Scalar ODEs with Integrable Endpoint-Singular Forcing and Sublinear Growth

This module develops the existence, comparison, uniqueness, and continuous parameter-dependence
theory for terminal-value scalar ordinary differential equations with endpoint-singular forcing:

`y'(t) = g(t, y(t)) - f(t)` on `(a, b)`, `y(b) = y_b`,

on a compact real interval `[a, b]` with `a < b`, where `f ∈ L¹([a, b])` is continuous on the
interior `(a, b)` (allowing integrable endpoint singularities such as `(1 - t)^(-1/2)`), and
`g : ℝ → ℝ → ℝ` is jointly continuous on `[a, b] × ℝ`, monotone nondecreasing in `y`, and satisfies
a sublinear growth bound `|g(t, y)| ≤ A + B |y|^r` with `0 ≤ r < 1`.

1. **Solution predicate and integral equivalence**: `ODE.HasTerminalSingularSol` and its exact
   equivalence `ODE.hasTerminalSingularSol_iff_eq_add_intervalIntegral` with the terminal integral
   equation `y(t) = y_b + ∫ s in t..b, (f s - g s (y s))`.
2. **Non-Lipschitz comparison and uniqueness**: elementary one-sided derivative comparison
   principles without Lipschitz assumptions (`ODE.le_of_initial_deriv_le`,
   `ODE.le_of_terminal_deriv_ge`), yielding solution uniqueness
   (`ODE.eqOn_of_hasTerminalSingularSol`) and monotone parameter comparison
   (`ODE.le_of_hasTerminalSingularSol_ge`).
3. **Global existence and continuous parameter dependence**: uniform a priori sublinear growth
   bounds, global existence via Schauder's fixed-point theorem and Arzelà–Ascoli compactness on
   `C([a, b], ℝ)` (`ODE.exists_hasTerminalSingularSol`), and uniform continuous dependence on a
   parameter `c ∈ [c₁, c₂]` (`ODE.tendstoUniformlyOn_hasTerminalSingularSol`).
4. **Positive and sharpness witnesses**: singular forcing witness
   `y'(t) = (max (y t) 0)^(1/2) - (1 - t)^(-1/2)` on `[0, 1]`, and non-uniqueness Peano witness
   `y'(t) = -2 √(max (y t) 0)` showing sharpness of the monotonicity hypothesis.

## Main declarations

* `ODE.HasTerminalSingularSol`, `ODE.hasTerminalSingularSol_def`, `ODE.hasTerminalSingularSol_iff`,
  `ODE.HasTerminalSingularSol.{continuousOn,terminal_eq,hasDerivAt,congr_of_eqOn}`.
* `ODE.HasTerminalSingularSol.eq_add_intervalIntegral`,
  `ODE.hasTerminalSingularSol_iff_eq_add_intervalIntegral`.
* `ODE.le_of_initial_deriv_le`, `ODE.le_of_terminal_deriv_ge`.
* `ODE.le_of_hasTerminalSingularSol_ge`, `ODE.eqOn_of_hasTerminalSingularSol`.
* `ODE.exists_hasTerminalSingularSol`, `ODE.tendstoUniformlyOn_hasTerminalSingularSol`.
* `ODE.exists_hasTerminalSingularSol_sqrt_witness`,
  `ODE.exists_nonunique_terminalSingularSol_nonMonotone`.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace ODE

/-! ## Solution Predicate and Terminal Integral Equivalence -/

section Predicate

/-- A function `y : ℝ → ℝ` is a **terminal singular ODE solution** of
`y'(t) = g(t, y(t)) - f(t)` on `[a, b]` with terminal value `y_b` if `y` is continuous on `[a, b]`,
satisfies `y b = y_b`, and satisfies `HasDerivAt y (g t (y t) - f t) t` for every `t ∈ (a, b)`. -/
def HasTerminalSingularSol (a b : ℝ) (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (y_b : ℝ)
    (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ y b = y_b ∧ ∀ t ∈ Ioo a b, HasDerivAt y (g t (y t) - f t) t

/-- Defining equality for `ODE.HasTerminalSingularSol`. -/
theorem hasTerminalSingularSol_def (a b : ℝ) (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (y_b : ℝ)
    (y : ℝ → ℝ) :
    HasTerminalSingularSol a b g f y_b y =
      (ContinuousOn y (Icc a b) ∧ y b = y_b ∧
        ∀ t ∈ Ioo a b, HasDerivAt y (g t (y t) - f t) t) :=
  rfl

/-- Unfolding equivalence for `ODE.HasTerminalSingularSol`. -/
@[simp, grind =]
theorem hasTerminalSingularSol_iff {a b : ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {y_b : ℝ}
    {y : ℝ → ℝ} :
    HasTerminalSingularSol a b g f y_b y ↔
      ContinuousOn y (Icc a b) ∧ y b = y_b ∧
        ∀ t ∈ Ioo a b, HasDerivAt y (g t (y t) - f t) t :=
  Iff.rfl

namespace HasTerminalSingularSol

variable {a b y_b : ℝ} {g : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}

/-- Continuity of a terminal singular ODE solution on `[a, b]`. -/
theorem continuousOn (h : HasTerminalSingularSol a b g f y_b y) : ContinuousOn y (Icc a b) := h.1

/-- Terminal value condition `y b = y_b`. -/
theorem terminal_eq (h : HasTerminalSingularSol a b g f y_b y) : y b = y_b := h.2.1

/-- Interior pointwise derivative condition `HasDerivAt y (g t (y t) - f t) t` on `(a, b)`. -/
theorem hasDerivAt (h : HasTerminalSingularSol a b g f y_b y) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt y (g t (y t) - f t) t :=
  h.2.2 t ht

/-- Agreement on `[a, b]` (`a ≤ b`) preserves `ODE.HasTerminalSingularSol`. -/
theorem congr_of_eqOn {y₂ : ℝ → ℝ} (hab : a ≤ b)
    (h : HasTerminalSingularSol a b g f y_b y) (heq : EqOn y y₂ (Icc a b)) :
    HasTerminalSingularSol a b g f y_b y₂ := by
  refine ⟨h.continuousOn.congr heq.symm, ?_, fun t ht ↦ ?_⟩
  · rw [← heq (right_mem_Icc.mpr hab), h.terminal_eq]
  · have h_ev : y₂ =ᶠ[𝓝 t] y :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun _ hs ↦ (heq hs).symm
    rw [← heq (Ioo_subset_Icc_self ht)]
    exact (h.hasDerivAt ht).congr_of_eventuallyEq h_ev

end HasTerminalSingularSol

end Predicate

section IntegralEquivalence

private lemma continuousOn_comp_Icc {a b : ℝ} {g : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hy_cont : ContinuousOn y (Icc a b)) :
    ContinuousOn (fun s ↦ g s (y s)) (Icc a b) :=
  hg_cont.comp (continuousOn_id.prodMk hy_cont) fun _ hs ↦ ⟨hs, mem_univ _⟩

private lemma integrableOn_sub_comp {a b : ℝ} {g : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hf_int : IntegrableOn f (Icc a b)) (hy_cont : ContinuousOn y (Icc a b)) :
    IntegrableOn (fun s ↦ f s - g s (y s)) (Icc a b) :=
  hf_int.sub (continuousOn_comp_Icc hg_cont hy_cont).integrableOn_Icc

private lemma intervalIntegrable_sub_comp {a b t : ℝ} {g : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hf_int : IntegrableOn f (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ f s - g s (y s)) volume t b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    ((integrableOn_sub_comp hg_cont hf_int hy_cont).mono_set (Icc_subset_Icc_left ht.1))

/-- Every `ODE.HasTerminalSingularSol` satisfies the terminal integral equation
`y t = y_b + ∫ s in t..b, (f s - g s (y s))` for all `t ∈ [a, b]`. -/
theorem HasTerminalSingularSol.eq_add_intervalIntegral {a b y_b : ℝ} {g : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hf_int : IntegrableOn f (Icc a b)) (hy : HasTerminalSingularSol a b g f y_b y) :
    ∀ t ∈ Icc a b, y t = y_b + ∫ s in t..b, (f s - g s (y s)) := by
  intro t ht
  have hint : IntervalIntegrable (fun s ↦ g s (y s) - f s) volume t b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (((continuousOn_comp_Icc hg_cont hy.continuousOn).integrableOn_Icc.sub hf_int).mono_set
        (Icc_subset_Icc_left ht.1))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    (hy.continuousOn.mono (Icc_subset_Icc_left ht.1))
    (fun s hs ↦ hy.hasDerivAt ⟨ht.1.trans_lt hs.1, hs.2⟩) hint
  have hneg : (∫ s in t..b, (g s (y s) - f s)) = -∫ s in t..b, (f s - g s (y s)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext s; ring
  rw [hneg, hy.terminal_eq] at heq
  linarith

/-- **Integral equivalence for terminal singular ODEs**: under joint continuity of `g`,
integrability of `f` on `[a, b]`, interior continuity of `f` on `(a, b)`, and continuity of `y` on
`[a, b]` (with `a < b`), `y` is a terminal singular ODE solution if and only if it satisfies the
terminal integral equation `y t = y_b + ∫ s in t..b, (f s - g s (y s))` for all `t ∈ [a, b]`. -/
theorem hasTerminalSingularSol_iff_eq_add_intervalIntegral {a b y_b : ℝ} {g : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hab : a < b) (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hf_int : IntegrableOn f (Icc a b)) (hf_cont : ContinuousOn f (Ioo a b))
    (hy_cont : ContinuousOn y (Icc a b)) :
    HasTerminalSingularSol a b g f y_b y ↔
      ∀ t ∈ Icc a b, y t = y_b + ∫ s in t..b, (f s - g s (y s)) := by
  refine ⟨fun hy ↦ hy.eq_add_intervalIntegral hg_cont hf_int, fun hint ↦ ?_⟩
  refine ⟨hy_cont, ?_, fun t ht ↦ ?_⟩
  · simpa only [intervalIntegral.integral_same, add_zero] using hint b (right_mem_Icc.mpr hab.le)
  · let φ : ℝ → ℝ := fun s ↦ f s - g s (y s)
    have hφ_int : IntervalIntegrable φ volume t b :=
      intervalIntegrable_sub_comp hg_cont hf_int hy_cont (Ioo_subset_Icc_self ht)
    have hφ_cont : ContinuousOn φ (Ioo a b) :=
      hf_cont.sub ((continuousOn_comp_Icc hg_cont hy_cont).mono Ioo_subset_Icc_self)
    have hφ_meas : StronglyMeasurableAtFilter φ (𝓝 t) :=
      hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hφ_at : ContinuousAt φ t := hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
    have h_deriv_int := (intervalIntegral.integral_hasDerivAt_left hφ_int hφ_meas hφ_at).const_add
      y_b
    have h_ev : y =ᶠ[𝓝 t] fun u ↦ y_b + ∫ s in u..b, φ s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
        hint u (Ioo_subset_Icc_self hu)
    refine (h_deriv_int.congr_of_eventuallyEq h_ev).congr_deriv ?_
    simp only [φ, neg_sub]

end IntegralEquivalence

/-! ## Elementary Scalar ODE Comparison Without Lipschitz Hypotheses -/

section Comparison

/-- **Forward elementary scalar ODE comparison without Lipschitz assumptions**: if `y₁, y₂` are
continuous on `[a, b]`, differentiable on `(a, b)` with `y₁ a ≤ y₂ a`, and `y₁' t ≤ y₂' t`
whenever `y₂ t < y₁ t` for `t ∈ (a, b)`, then `y₁ t ≤ y₂ t` for all `t ∈ [a, b]`. -/
theorem le_of_initial_deriv_le {a b : ℝ} {y₁ y₂ y₁' y₂' : ℝ → ℝ}
    (hy₁_cont : ContinuousOn y₁ (Icc a b)) (hy₂_cont : ContinuousOn y₂ (Icc a b))
    (hy₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt y₁ (y₁' t) t)
    (hy₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt y₂ (y₂' t) t)
    (ha : y₁ a ≤ y₂ a) (hcomp : ∀ t ∈ Ioo a b, y₂ t < y₁ t → y₁' t ≤ y₂' t) :
    ∀ t ∈ Icc a b, y₁ t ≤ y₂ t := by
  intro t₁ ht₁
  by_contra hnot
  push Not at hnot
  let d : ℝ → ℝ := fun s ↦ y₁ s - y₂ s
  have hd_cont : ContinuousOn d (Icc a t₁) :=
    (hy₁_cont.sub hy₂_cont).mono (Icc_subset_Icc_right ht₁.2)
  let S : Set ℝ := Icc a t₁ ∩ d ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨a, left_mem_Icc.mpr ht₁.1, sub_nonpos.mpr ha⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let sstar : ℝ := sSup S
  have hsstar_mem : sstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hsstar_lt : sstar < t₁ := lt_of_le_of_ne hsstar_mem.1.2 fun hEq ↦ by
    have hle : y₁ t₁ - y₂ t₁ ≤ 0 := hEq ▸ hsstar_mem.2
    linarith [hnot, hle]
  have hd_anti : AntitoneOn d (Icc sstar t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ y₁' s - y₂' s)
      (convex_Icc sstar t₁) (hd_cont.mono (Icc_subset_Icc_left hsstar_mem.1.1)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs_Ioo : s ∈ Ioo a b :=
        ⟨hsstar_mem.1.1.trans_lt hs.1, hs.2.trans_le ht₁.2⟩
      exact ((hy₁_deriv s hs_Ioo).sub (hy₂_deriv s hs_Ioo)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_Icc : s ∈ Icc a t₁ := ⟨hsstar_mem.1.1.trans hs.1.le, hs.2.le⟩
      have hs_Ioo : s ∈ Ioo a b := ⟨hsstar_mem.1.1.trans_lt hs.1, hs.2.trans_le ht₁.2⟩
      have hgt : y₂ s < y₁ s := by
        by_contra hle
        push Not at hle
        exact hs.1.not_ge (le_csSup hS_bdd ⟨hs_Icc, sub_nonpos.mpr hle⟩)
      exact sub_nonpos.mpr (hcomp s hs_Ioo hgt)
  have hdt₁ : y₁ t₁ - y₂ t₁ ≤ y₁ sstar - y₂ sstar :=
    hd_anti (left_mem_Icc.mpr hsstar_lt.le) (right_mem_Icc.mpr hsstar_lt.le) hsstar_lt.le
  have hsstar_le : y₁ sstar - y₂ sstar ≤ 0 := hsstar_mem.2
  linarith [hdt₁, hsstar_le, hnot]

/-- **Backward (terminal) elementary scalar ODE comparison without Lipschitz assumptions**: if
`y₁, y₂` are continuous on `[a, b]`, differentiable on `(a, b)` with `y₁ b ≤ y₂ b`, and
`y₂' t ≤ y₁' t` whenever `y₂ t < y₁ t` for `t ∈ (a, b)`, then `y₁ t ≤ y₂ t` for all
`t ∈ [a, b]`. -/
theorem le_of_terminal_deriv_ge {a b : ℝ} {y₁ y₂ y₁' y₂' : ℝ → ℝ}
    (hy₁_cont : ContinuousOn y₁ (Icc a b)) (hy₂_cont : ContinuousOn y₂ (Icc a b))
    (hy₁_deriv : ∀ t ∈ Ioo a b, HasDerivAt y₁ (y₁' t) t)
    (hy₂_deriv : ∀ t ∈ Ioo a b, HasDerivAt y₂ (y₂' t) t)
    (hb : y₁ b ≤ y₂ b) (hcomp : ∀ t ∈ Ioo a b, y₂ t < y₁ t → y₂' t ≤ y₁' t) :
    ∀ t ∈ Icc a b, y₁ t ≤ y₂ t := by
  let rev : ℝ → ℝ := fun s ↦ a + b - s
  have hrev_cont : Continuous rev := continuous_const.sub continuous_id
  have hrev_Icc : MapsTo rev (Icc a b) (Icc a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_Ioo : MapsTo rev (Ioo a b) (Ioo a b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_deriv : ∀ s, HasDerivAt rev (-1) s := fun s ↦
    ((hasDerivAt_const s (a + b)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
  have hfwd := le_of_initial_deriv_le (a := a) (b := b)
    (y₁ := y₁ ∘ rev) (y₂ := y₂ ∘ rev)
    (y₁' := fun s ↦ -(y₁' (rev s))) (y₂' := fun s ↦ -(y₂' (rev s)))
    (hy₁_cont.comp hrev_cont.continuousOn hrev_Icc)
    (hy₂_cont.comp hrev_cont.continuousOn hrev_Icc)
    (fun s hs ↦ ((hy₁_deriv (rev s) (hrev_Ioo hs)).comp s (hrev_deriv s)).congr_deriv (by ring))
    (fun s hs ↦ ((hy₂_deriv (rev s) (hrev_Ioo hs)).comp s (hrev_deriv s)).congr_deriv (by ring))
    (by simpa [rev] using hb)
    (fun s hs hlt ↦ neg_le_neg (hcomp (rev s) (hrev_Ioo hs) hlt))
  intro t ht
  simpa only [Function.comp_apply, rev, sub_sub_cancel] using hfwd (rev t) (hrev_Icc ht)

/-- **Parameter comparison for terminal singular ODEs**: if `g₁ t` is monotone nondecreasing on
`(a, b)`, `g₁ t y ≤ g₂ t y`, `f₂ t ≤ f₁ t` on `(a, b)`, and terminal values satisfy `y_b₂ ≤ y_b₁`,
then any corresponding solutions satisfy `y₂ t ≤ y₁ t` for all `t ∈ [a, b]`. -/
theorem le_of_hasTerminalSingularSol_ge {a b y_b₁ y_b₂ : ℝ} {g₁ g₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ y₁ y₂ : ℝ → ℝ} (hg₁_mono : ∀ t ∈ Ioo a b, Monotone (g₁ t))
    (hg_le : ∀ t ∈ Ioo a b, ∀ y, g₁ t y ≤ g₂ t y)
    (hf_le : ∀ t ∈ Ioo a b, f₂ t ≤ f₁ t) (hyb : y_b₂ ≤ y_b₁)
    (hy₁ : HasTerminalSingularSol a b g₁ f₁ y_b₁ y₁)
    (hy₂ : HasTerminalSingularSol a b g₂ f₂ y_b₂ y₂) :
    ∀ t ∈ Icc a b, y₂ t ≤ y₁ t := by
  refine le_of_terminal_deriv_ge hy₂.continuousOn hy₁.continuousOn
    (fun t ht ↦ hy₂.hasDerivAt ht) (fun t ht ↦ hy₁.hasDerivAt ht) ?_ ?_
  · rw [hy₂.terminal_eq, hy₁.terminal_eq]; exact hyb
  · intro t ht hlt
    have h1 : g₁ t (y₁ t) ≤ g₁ t (y₂ t) := hg₁_mono t ht hlt.le
    have h2 : g₁ t (y₂ t) ≤ g₂ t (y₂ t) := hg_le t ht (y₂ t)
    linarith [hf_le t ht]

/-- **Uniqueness for terminal singular ODEs**: if `g t` is monotone nondecreasing for every
`t ∈ (a, b)`, then any two solutions of `HasTerminalSingularSol a b g f y_b` coincide on
`[a, b]`. -/
theorem eqOn_of_hasTerminalSingularSol {a b y_b : ℝ} {g : ℝ → ℝ → ℝ} {f y₁ y₂ : ℝ → ℝ}
    (hg_mono : ∀ t ∈ Ioo a b, Monotone (g t))
    (hy₁ : HasTerminalSingularSol a b g f y_b y₁)
    (hy₂ : HasTerminalSingularSol a b g f y_b y₂) :
    EqOn y₁ y₂ (Icc a b) := by
  intro t ht
  have h12 : y₂ t ≤ y₁ t :=
    le_of_hasTerminalSingularSol_ge hg_mono (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) le_rfl
      hy₁ hy₂ t ht
  have h21 : y₁ t ≤ y₂ t :=
    le_of_hasTerminalSingularSol_ge hg_mono (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) le_rfl
      hy₂ hy₁ t ht
  exact le_antisymm h21 h12

end Comparison

/-! ## Global Existence and Continuous Parameter Dependence -/

section SublinearBoundAndEquicontinuity

private def terminalBound (a b y_b : ℝ) (f : ℝ → ℝ) (A B r : ℝ) : ℝ :=
  let M₀ : ℝ := |y_b| + (∫ s in a..b, |f s|) + (b - a) * A
  let C : ℝ := (b - a) * B
  max (2 * M₀ + 1) ((max (2 * C) 1) ^ (1 - r)⁻¹)

private lemma one_le_terminalBound {a b y_b : ℝ} {f : ℝ → ℝ} {A B r : ℝ}
    (hab : a < b) (hA : 0 ≤ A) :
    1 ≤ terminalBound a b y_b f A B r := by
  have hint_nonneg : 0 ≤ ∫ s in a..b, |f s| :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _
  have hM₀ : 0 ≤ |y_b| + (∫ s in a..b, |f s|) + (b - a) * A := by
    have hba : 0 ≤ b - a := by linarith
    positivity
  exact (by linarith : (1 : ℝ) ≤ 2 * (|y_b| + (∫ s in a..b, |f s|) + (b - a) * A) + 1).trans
    (le_max_left _ _)

private lemma half_terminalBound_ge_const {a b y_b : ℝ} {f : ℝ → ℝ} {A B r : ℝ} :
    |y_b| + (∫ s in a..b, |f s|) + (b - a) * A ≤ terminalBound a b y_b f A B r / 2 := by
  have hle : 2 * (|y_b| + (∫ s in a..b, |f s|) + (b - a) * A) + 1 ≤
      terminalBound a b y_b f A B r := le_max_left _ _
  linarith

private lemma mul_rpow_le_half_of_ge_terminalBound {a b y_b : ℝ} {f : ℝ → ℝ} {A B r M : ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr₁ : r < 1)
    (hMR : terminalBound a b y_b f A B r ≤ M) :
    (b - a) * B * M ^ r ≤ M / 2 := by
  let R : ℝ := terminalBound a b y_b f A B r
  let C : ℝ := (b - a) * B
  have hR_one : 1 ≤ R := one_le_terminalBound hab hA
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_one
  have hM_pos : 0 < M := hR_pos.trans_le hMR
  have hba : 0 ≤ b - a := by linarith
  have hC : 0 ≤ C := mul_nonneg hba hB
  have hK₀ : 1 ≤ max (2 * C) 1 := le_max_right _ _
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr₁
  have hpow_le : max (2 * C) 1 ≤ R ^ (1 - r) := by
    have hbase : (max (2 * C) 1) ^ (1 - r)⁻¹ ≤ R := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase h1r_pos.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1r_pos.ne', Real.rpow_one] at hpow
  have h2C_le : 2 * C ≤ M ^ (1 - r) :=
    (le_max_left _ _).trans (hpow_le.trans (Real.rpow_le_rpow hR_pos.le hMR h1r_pos.le))
  have hmul := mul_le_mul_of_nonneg_right h2C_le (Real.rpow_nonneg hM_pos.le r)
  rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one] at hmul
  change 2 * C * M ^ r ≤ M at hmul
  linarith

private lemma abs_integral_sub_le_bound {a b y_b A B r R M : ℝ} {f h : ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hf_int : IntegrableOn f (Icc a b))
    (hh_int : IntegrableOn h (Icc a b)) (hMR : 0 ≤ M) (hM_le : M ≤ R)
    (hh_bound : ∀ s ∈ Icc a b, |h s| ≤ A + B * M ^ r) {t : ℝ} (ht : t ∈ Icc a b) :
    |y_b + ∫ s in t..b, (f s - h s)| ≤
      (|y_b| + (∫ s in a..b, |f s|) + (b - a) * A) + (b - a) * B * R ^ r := by
  have hint_sub : IntervalIntegrable (fun s ↦ f s - h s) volume t b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      ((hf_int.sub hh_int).mono_set (Icc_subset_Icc_left ht.1))
  have hint_f : IntervalIntegrable (fun s ↦ |f s|) volume t b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (IntegrableOn.mono_set hf_int.abs (Icc_subset_Icc_left ht.1))
  have hint_at : IntervalIntegrable (fun s ↦ |f s|) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set hf_int.abs (Icc_subset_Icc_right ht.2))
  have h1 : |∫ s in t..b, (f s - h s)| ≤ ∫ s in t..b, (|f s| + (A + B * M ^ r)) := by
    calc |∫ s in t..b, (f s - h s)|
      _ = ‖∫ s in t..b, (f s - h s)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in t..b, ‖f s - h s‖ := intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ s in t..b, (|f s| + (A + B * M ^ r)) := by
        refine intervalIntegral.integral_mono_on ht.2 hint_sub.norm
          (hint_f.add intervalIntegrable_const) fun s hs ↦ ?_
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add le_rfl (hh_bound s ⟨ht.1.trans hs.1, hs.2⟩))
  have h2 : ∫ s in t..b, |f s| ≤ ∫ s in a..b, |f s| := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_at hint_f
    have hnonneg : 0 ≤ ∫ s in a..t, |f s| :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _
    linarith
  have h3 : (b - t) * (A + B * M ^ r) ≤ (b - a) * (A + B * M ^ r) :=
    mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity)
  have h4 : M ^ r ≤ R ^ r := Real.rpow_le_rpow hMR hM_le hr₀
  have h5 : (b - a) * B * M ^ r ≤ (b - a) * B * R ^ r :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) hB)
  rw [intervalIntegral.integral_add hint_f intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  calc |y_b + ∫ s in t..b, (f s - h s)|
    _ ≤ |y_b| + |∫ s in t..b, (f s - h s)| := abs_add_le _ _
    _ ≤ |y_b| + (∫ s in t..b, |f s|) + (b - t) * (A + B * M ^ r) := by linarith
    _ ≤ |y_b| + (∫ s in a..b, |f s|) + (b - a) * (A + B * M ^ r) := by linarith
    _ = (|y_b| + (∫ s in a..b, |f s|) + (b - a) * A) + (b - a) * B * M ^ r := by ring
    _ ≤ (|y_b| + (∫ s in a..b, |f s|) + (b - a) * A) + (b - a) * B * R ^ r := by linarith

private lemma abs_le_terminalBound_of_hasTerminalSingularSol
    {a b y_b A B r : ℝ} {g : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ z : ℝ, |g t z| ≤ A + B * |z| ^ r)
    (hf_int : IntegrableOn f (Icc a b))
    (hy : HasTerminalSingularSol a b g f y_b y) :
    ∀ t ∈ Icc a b, |y t| ≤ terminalBound a b y_b f A B r := by
  let R : ℝ := terminalBound a b y_b f A B r
  obtain ⟨tMax, htMax, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hy.continuousOn.abs
  let M : ℝ := |y tMax|
  have hM_ge : ∀ s ∈ Icc a b, |y s| ≤ M := fun s hs ↦ hmax hs
  suffices hMR : M ≤ R from fun t ht ↦ (hM_ge t ht).trans hMR
  by_contra hgt
  push Not at hgt
  have hy_int := hy.eq_add_intervalIntegral hg_cont hf_int tMax htMax
  have hh_int : IntegrableOn (fun s ↦ g s (y s)) (Icc a b) :=
    (continuousOn_comp_Icc hg_cont hy.continuousOn).integrableOn_Icc
  have hh_bound : ∀ s ∈ Icc a b, |g s (y s)| ≤ A + B * M ^ r := fun s hs ↦
    (hg_bound s hs (y s)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hM_ge s hs) hr₀) hB))
  have hle_sum := abs_integral_sub_le_bound (y_b := y_b) (R := M) hab hA hB hr₀ hf_int hh_int
    (abs_nonneg _) le_rfl hh_bound htMax
  rw [← hy_int] at hle_sum
  have h1 : |y_b| + (∫ s in a..b, |f s|) + (b - a) * A ≤ R / 2 :=
    half_terminalBound_ge_const
  have h2 : (b - a) * B * M ^ r ≤ M / 2 :=
    mul_rpow_le_half_of_ge_terminalBound hab hA hB hr₁ hgt.le
  change M ≤ _ at hle_sum
  linarith

private lemma abs_sub_le_abs_primitive_sub {a b y_b L : ℝ} {f h u : ℝ → ℝ}
    (hab : a ≤ b) (hf_int : IntegrableOn f (Icc a b)) (hh_int : IntegrableOn h (Icc a b))
    (hh_bound : ∀ s ∈ Icc a b, |h s| ≤ L)
    (hu : ∀ t ∈ Icc a b, u t = y_b + ∫ s in t..b, (f s - h s))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    |u t₁ - u t₂| ≤ |(∫ s in a..t₁, (|f s| + L)) - (∫ s in a..t₂, (|f s| + L))| := by
  have hint_sub : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      IntervalIntegrable (fun s ↦ f s - h s) volume p q := fun hp hq hpq ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
      ((hf_int.sub hh_int).mono_set (Icc_subset_Icc hp.1 hq.2))
  have hint_abs : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      IntervalIntegrable (fun s ↦ |f s| + L) volume p q := fun hp hq hpq ↦
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
      (IntegrableOn.mono_set hf_int.abs (Icc_subset_Icc hp.1 hq.2))).add intervalIntegrable_const
  have h_diff_le : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      |u p - u q| ≤ |(∫ s in a..p, (|f s| + L)) - (∫ s in a..q, (|f s| + L))| := by
    intro p q hp hq hpq
    rw [hu p hp, hu q hq, add_sub_add_left_eq_sub]
    have hsplit : (∫ s in p..q, (f s - h s)) + (∫ s in q..b, (f s - h s)) =
        ∫ s in p..b, (f s - h s) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_sub hp hq hpq) (hint_sub hq (right_mem_Icc.mpr hab) hq.2)
    have hsub_eq : (∫ s in p..b, (f s - h s)) - (∫ s in q..b, (f s - h s)) =
        ∫ s in p..q, (f s - h s) := by linarith
    have hsplit_F : (∫ s in a..p, (|f s| + L)) + (∫ s in p..q, (|f s| + L)) =
        ∫ s in a..q, (|f s| + L) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_abs (left_mem_Icc.mpr hab) hp hp.1) (hint_abs hp hq hpq)
    have hbound : |∫ s in p..q, (f s - h s)| ≤ ∫ s in p..q, (|f s| + L) := by
      calc |∫ s in p..q, (f s - h s)|
        _ = ‖∫ s in p..q, (f s - h s)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in p..q, ‖f s - h s‖ := intervalIntegral.norm_integral_le_integral_norm hpq
        _ ≤ ∫ s in p..q, (|f s| + L) := by
          refine intervalIntegral.integral_mono_on hpq (hint_sub hp hq hpq).norm
            (hint_abs hp hq hpq) fun s hs ↦ ?_
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans
            (add_le_add le_rfl (hh_bound s ⟨hp.1.trans hs.1, hs.2.trans hq.2⟩))
    rw [hsub_eq]
    exact hbound.trans (by
      rw [show ∫ s in p..q, (|f s| + L) = (∫ s in a..q, (|f s| + L)) - ∫ s in a..p, (|f s| + L)
        by linarith, abs_sub_comm]
      exact le_abs_self _)
  rcases le_total t₁ t₂ with ht₁₂ | ht₂₁
  · exact h_diff_le ht₁ ht₂ ht₁₂
  · rw [abs_sub_comm, abs_sub_comm (∫ s in a..t₁, _)]
    exact h_diff_le ht₂ ht₁ ht₂₁

private def extIcc {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, ℝ)) (t : ℝ) : ℝ :=
  γ (projIcc a b hab t)

private lemma continuous_extIcc {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, ℝ)) :
    Continuous (extIcc hab γ) :=
  γ.continuous.comp continuous_projIcc

private lemma equicontinuous_of_primitive_bound {a b y_b A B r R : ℝ} {f : ℝ → ℝ}
    {ι : Type*} {F : ι → C(Icc a b, ℝ)} {h : ι → ℝ → ℝ}
    (hab : a ≤ b) (hf_int : IntegrableOn f (Icc a b))
    (hh_int : ∀ i, IntegrableOn (h i) (Icc a b))
    (hh_bound : ∀ i, ∀ s ∈ Icc a b, |h i s| ≤ A + B * R ^ r)
    (hF : ∀ i, ∀ t : Icc a b, F i t = y_b + ∫ s in t.1..b, (f s - h i s)) :
    Equicontinuous fun i ↦ ⇑(F i) := by
  let L : ℝ := A + B * R ^ r
  let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, (|f s| + L)
  have hP_int : IntegrableOn (fun s ↦ |f s| + L) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf_int.abs.add (continuousOn_const.integrableOn_Icc)
  have hP_cont : Continuous (fun t : Icc a b ↦ P t.1) :=
    (uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval hP_int).comp_continuous
      continuous_subtype_val Subtype.prop
  intro t₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt ε hε
  refine ⟨δ, hδ, fun t ht i ↦ ?_⟩
  have hdiff := abs_sub_le_abs_primitive_sub hab hf_int (hh_int i) (hh_bound i)
    (u := extIcc hab (F i))
    (fun s hs ↦ by simpa only [extIcc, projIcc_of_mem hab hs] using hF i ⟨s, hs⟩)
    t₀.2 t.2
  rw [extIcc, extIcc, projIcc_of_mem hab t₀.2, projIcc_of_mem hab t.2] at hdiff
  rw [Real.dist_eq]
  exact hdiff.trans_lt (by simpa only [Real.dist_eq, abs_sub_comm] using hδ_lt ht)

private def terminalOp {a b : ℝ} (hab : a ≤ b) (y_b : ℝ) {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ)) (hf_int : IntegrableOn f (Icc a b))
    (γ : C(Icc a b, ℝ)) : C(Icc a b, ℝ) where
  toFun t := y_b + ∫ s in t.1..b, (f s - g s (extIcc hab γ s))
  continuous_toFun := by
    have hint_uIcc : IntegrableOn (fun s ↦ f s - g s (extIcc hab γ s)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact integrableOn_sub_comp hg_cont hf_int (continuous_extIcc hab γ).continuousOn
    have hprim : ContinuousOn (fun t ↦ ∫ s in t..b, (f s - g s (extIcc hab γ s))) (Icc a b) :=
      uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval_left hint_uIcc
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtype_val Subtype.prop

private lemma terminalOp_apply {a b : ℝ} (hab : a ≤ b) (y_b : ℝ) {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ)) (hf_int : IntegrableOn f (Icc a b))
    (γ : C(Icc a b, ℝ)) (t : Icc a b) :
    terminalOp hab y_b hg_cont hf_int γ t =
      y_b + ∫ s in t.1..b, (f s - g s (extIcc hab γ s)) :=
  rfl

end SublinearBoundAndEquicontinuity

section ExistenceAndContinuousDependence

/-- **Global existence for terminal singular ODEs**: on `[a, b]` (`a < b`), if `g` is jointly
continuous on `[a, b] × ℝ` with sublinear growth `|g t y| ≤ A + B * |y| ^ r` (`0 ≤ r < 1`), and
`f` is integrable on `[a, b]` and continuous on `(a, b)`, then there exists a solution
`y : ℝ → ℝ` satisfying `ODE.HasTerminalSingularSol a b g f y_b y`. -/
theorem exists_hasTerminalSingularSol {a b y_b A B r : ℝ} {g : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hg_cont : ContinuousOn (uncurry g) (Icc a b ×ˢ univ))
    (hg_bound : ∀ t ∈ Icc a b, ∀ y : ℝ, |g t y| ≤ A + B * |y| ^ r)
    (hf_int : IntegrableOn f (Icc a b)) (hf_cont : ContinuousOn f (Ioo a b)) :
    ∃ y : ℝ → ℝ, HasTerminalSingularSol a b g f y_b y := by
  let R : ℝ := terminalBound a b y_b f A B r
  have hR_nonneg : 0 ≤ R := zero_le_one.trans (one_le_terminalBound hab hA)
  let T : C(Icc a b, ℝ) → C(Icc a b, ℝ) := terminalOp hab.le y_b hg_cont hf_int
  let Cset : Set C(Icc a b, ℝ) := closedBall 0 R
  have h_mem_R : ∀ {γ : C(Icc a b, ℝ)}, γ ∈ Cset → ∀ s : ℝ, |extIcc hab.le γ s| ≤ R := by
    intro γ hγ s
    have hdist : dist (γ (projIcc a b hab.le s)) ((0 : C(Icc a b, ℝ)) (projIcc a b hab.le s)) ≤
        R :=
      (ContinuousMap.dist_apply_le_dist _).trans (mem_closedBall.mp hγ)
    simpa only [extIcc, ContinuousMap.coe_zero, Pi.zero_apply, Real.dist_eq, sub_zero] using hdist
  have hgy_int : ∀ γ : C(Icc a b, ℝ),
      IntegrableOn (fun s ↦ g s (extIcc hab.le γ s)) (Icc a b) := fun γ ↦
    (continuousOn_comp_Icc hg_cont (continuous_extIcc hab.le γ).continuousOn).integrableOn_Icc
  have hT_maps : MapsTo T Cset Cset := by
    intro γ hγ
    rw [mem_closedBall, ContinuousMap.dist_le hR_nonneg]
    intro t
    have hbound : ∀ s ∈ Icc a b, |g s (extIcc hab.le γ s)| ≤ A + B * R ^ r := fun s hs ↦
      (hg_bound s hs _).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (h_mem_R hγ s) hr₀) hB))
    have hsum := abs_integral_sub_le_bound (y_b := y_b) (R := R) hab hA hB hr₀ hf_int
      (hgy_int γ) hR_nonneg le_rfl hbound t.2
    have h1 : |y_b| + (∫ s in a..b, |f s|) + (b - a) * A ≤ R / 2 :=
      half_terminalBound_ge_const
    have h2 : (b - a) * B * R ^ r ≤ R / 2 :=
      mul_rpow_le_half_of_ge_terminalBound hab hA hB hr₁ le_rfl
    simpa only [ContinuousMap.coe_zero, Pi.zero_apply, Real.dist_eq, sub_zero, T,
      terminalOp_apply] using hsum.trans (by linarith)
  have hT_contOn : ContinuousOn T Cset := by
    rw [Metric.continuousOn_iff]
    intro γ₀ hγ₀ ε hε
    have hK : IsCompact (Icc a b ×ˢ closedBall (0 : ℝ) R) :=
      isCompact_Icc.prod (isCompact_closedBall 0 R)
    have huc := hK.uniformContinuousOn_of_continuous
      (hg_cont.mono (prod_subset_prod_right fun _ _ ↦ mem_univ _))
    rw [Metric.uniformContinuousOn_iff] at huc
    let ε' : ℝ := ε / (b - a + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨δ, hδ, huc_δ⟩ := huc ε' hε'
    refine ⟨δ, hδ, fun γ hγ hdist ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro t
    have hsub : T γ t - T γ₀ t =
        ∫ s in t.1..b, (g s (extIcc hab.le γ₀ s) - g s (extIcc hab.le γ s)) := by
      have hi₁ := intervalIntegrable_sub_comp hg_cont hf_int
        (continuous_extIcc hab.le γ).continuousOn t.2
      have hi₂ := intervalIntegrable_sub_comp hg_cont hf_int
        (continuous_extIcc hab.le γ₀).continuousOn t.2
      simp only [T, terminalOp_apply, add_sub_add_left_eq_sub]
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
      congr 1; ext s; ring
    rw [Real.dist_eq, hsub]
    have hle : |∫ s in t.1..b, (g s (extIcc hab.le γ₀ s) - g s (extIcc hab.le γ s))| ≤
        ε' * |b - t.1| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc a b :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc t.2 (right_mem_Icc.mpr hab.le)) hs
      have hmem1 : (s, extIcc hab.le γ₀ s) ∈ Icc a b ×ˢ closedBall (0 : ℝ) R :=
        ⟨hs_Icc, mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact h_mem_R hγ₀ s)⟩
      have hmem2 : (s, extIcc hab.le γ s) ∈ Icc a b ×ˢ closedBall (0 : ℝ) R :=
        ⟨hs_Icc, mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact h_mem_R hγ s)⟩
      have hprod_dist : dist (s, extIcc hab.le γ₀ s) (s, extIcc hab.le γ s) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact (ContinuousMap.dist_apply_le_dist _).trans_lt hdist
      exact (huc_δ _ hmem1 _ hmem2 hprod_dist).le
    have habs_le : |b - t.1| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)]
      linarith [t.2.1]
    calc |∫ s in t.1..b, (g s (extIcc hab.le γ₀ s) - g s (extIcc hab.le γ s))|
      _ ≤ ε' * |b - t.1| := hle
      _ ≤ ε' * (b - a) := mul_le_mul_of_nonneg_left habs_le hε'.le
      _ < ε' * (b - a + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hT_compact : IsCompact (closure (T '' Cset)) := by
    have hequi : Equicontinuous fun γ : Cset ↦ ⇑(T γ.1) :=
      equicontinuous_of_primitive_bound (h := fun γ s ↦ g s (extIcc hab.le γ.1 s))
        (F := fun γ : Cset ↦ T γ.1) hab.le hf_int (fun γ ↦ hgy_int γ.1)
        (fun γ s hs ↦ (hg_bound s hs _).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (h_mem_R γ.2 s) hr₀) hB)))
        (fun γ t ↦ terminalOp_apply hab.le y_b hg_cont hf_int γ.1 t)
    have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (f := fun γ : Cset ↦ T γ.1) hequi fun t ↦ by
        refine ⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R, fun γ ↦ ?_⟩
        exact mem_closedBall_zero_iff.mpr
          ((ContinuousMap.norm_coe_le_norm (T γ.1) t).trans
            (mem_closedBall_zero_iff.mp (hT_maps γ.2)))
    rwa [image_eq_range T Cset]
  obtain ⟨γ, -, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    isClosed_closedBall (convex_closedBall 0 R) (nonempty_closedBall.mpr hR_nonneg)
    hT_contOn hT_maps hT_compact
  let y : ℝ → ℝ := extIcc hab.le γ
  refine ⟨y, (hasTerminalSingularSol_iff_eq_add_intervalIntegral hab hg_cont hf_int hf_cont
    (continuous_extIcc hab.le γ).continuousOn).mpr fun t ht ↦ ?_⟩
  have hfix_t : (T γ) ⟨t, ht⟩ = γ ⟨t, ht⟩ := congrArg (· ⟨t, ht⟩) hfix.eq
  simpa only [y, extIcc, projIcc_of_mem hab.le ht, T, terminalOp_apply] using hfix_t.symm

/-- **Continuous parameter dependence for terminal singular ODEs**: if `g : ℝ → ℝ → ℝ → ℝ` is
jointly continuous on `[c₁, c₂] × [a, b] × ℝ`, monotone nondecreasing in `y` for all
`c ∈ [c₁, c₂]` and `t ∈ (a, b)`, and obeys a uniform sublinear growth bound across `c ∈ [c₁, c₂]`,
and `y c` solves `HasTerminalSingularSol a b (g c) f y_b` for every `c ∈ [c₁, c₂]`, then for any
`c₀ ∈ [c₁, c₂]`, `y c → y c₀` uniformly on `[a, b]` as `c → c₀` within `[c₁, c₂]`. -/
theorem tendstoUniformlyOn_hasTerminalSingularSol
    {a b c₁ c₂ y_b A B r : ℝ} {g : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ} {y : ℝ → ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Icc c₁ c₂ ×ˢ Icc a b ×ˢ univ))
    (hg_mono : ∀ c ∈ Icc c₁ c₂, ∀ t ∈ Ioo a b, Monotone (g c t))
    (hg_bound : ∀ c ∈ Icc c₁ c₂, ∀ t ∈ Icc a b, ∀ y : ℝ, |g c t y| ≤ A + B * |y| ^ r)
    (hf_int : IntegrableOn f (Icc a b)) (hf_cont : ContinuousOn f (Ioo a b))
    (hy : ∀ c ∈ Icc c₁ c₂, HasTerminalSingularSol a b (g c) f y_b (y c))
    {c₀ : ℝ} (hc₀ : c₀ ∈ Icc c₁ c₂) :
    TendstoUniformlyOn y (y c₀) (𝓝[Icc c₁ c₂] c₀) (Icc a b) := by
  rw [tendstoUniformlyOn_iff_seq_tendstoUniformlyOn]
  intro c hc
  rw [tendsto_nhdsWithin_iff] at hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc.2
  let u : ℕ → ℝ := fun n ↦ c (n + N)
  have hu_mem : ∀ n, u n ∈ Icc c₁ c₂ := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  have hu_tend : Tendsto u atTop (𝓝 c₀) := hc.1.comp (tendsto_add_atTop_nat N)
  have hg_c_cont : ∀ p ∈ Icc c₁ c₂, ContinuousOn (uncurry (g p)) (Icc a b ×ˢ univ) := by
    intro p hp
    exact hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hq ↦ ⟨hp, hq⟩
  let R : ℝ := terminalBound a b y_b f A B r
  have hy_bound : ∀ n, ∀ t ∈ Icc a b, |y (u n) t| ≤ R := fun n t ht ↦
    abs_le_terminalBound_of_hasTerminalSingularSol hab hA hB hr₀ hr₁
      (hg_c_cont (u n) (hu_mem n)) (hg_bound (u n) (hu_mem n)) hf_int
      (hy (u n) (hu_mem n)) t ht
  let Y : ℕ → C(Icc a b, ℝ) := fun n ↦
    ⟨fun t ↦ y (u n) t.1, (hy (u n) (hu_mem n)).continuousOn.comp_continuous
      continuous_subtype_val Subtype.prop⟩
  let Y₀ : C(Icc a b, ℝ) :=
    ⟨fun t ↦ y c₀ t.1, (hy c₀ hc₀).continuousOn.comp_continuous
      continuous_subtype_val Subtype.prop⟩
  have hY_tend : Tendsto Y atTop (𝓝 Y₀) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq_atTop : ∃ᶠ n in atTop, ε ≤ dist (Y n) Y₀ :=
      frequently_atTop.mpr hfreq
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := extraction_of_frequently_atTop hfreq_atTop
    have hK : IsCompact (closure (range Y)) := by
      refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ fun t ↦ ?_
      · exact equicontinuous_of_primitive_bound
          (h := fun n s ↦ g (u n) s (y (u n) s)) (F := Y) (A := A) (B := B) (R := R) (r := r)
          hab.le hf_int
          (fun n ↦ (continuousOn_comp_Icc (hg_c_cont (u n) (hu_mem n))
            (hy (u n) (hu_mem n)).continuousOn).integrableOn_Icc)
          (fun n s hs ↦ (hg_bound (u n) (hu_mem n) s hs _).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (hy_bound n s hs) hr₀) hB)))
          fun n t ↦ (hy (u n) (hu_mem n)).eq_add_intervalIntegral
            (hg_c_cont (u n) (hu_mem n)) hf_int t.1 t.2
      · exact ⟨closedBall (0 : ℝ) R, isCompact_closedBall 0 R, fun n ↦
          mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hy_bound n t.1 t.2)⟩
    obtain ⟨Z, -, ψ, hψ_mono, hψ_lim⟩ :=
      hK.tendsto_subseq (fun k ↦ subset_closure (mem_range_self (φ k)))
    have h_dist_Z : ε ≤ dist Z Y₀ := by
      have h_dist_tend : Tendsto (fun m ↦ dist (Y (φ (ψ m))) Y₀) atTop (𝓝 (dist Z Y₀)) :=
        hψ_lim.dist tendsto_const_nhds
      exact ge_of_tendsto h_dist_tend (Eventually.of_forall fun m ↦ hφ_dist (ψ m))
    let z : ℝ → ℝ := extIcc hab.le Z
    have hz_cont : Continuous z := continuous_extIcc hab.le Z
    have hz_eq_Z : ∀ t (ht : t ∈ Icc a b), z t = Z ⟨t, ht⟩ := fun t ht ↦ by
      simp only [z, extIcc, projIcc_of_mem hab.le ht]
    have h_unif_Z : Tendsto (fun m ↦ Y (φ (ψ m))) atTop (𝓝 Z) := hψ_lim
    rw [ContinuousMap.tendsto_iff_tendstoUniformly] at h_unif_Z
    have h_int_Z : ∀ t ∈ Icc a b, z t = y_b + ∫ s in t..b, (f s - g c₀ s (z s)) := by
      intro t ht
      let F : ℕ → ℝ → ℝ := fun m s ↦ g (u (φ (ψ m))) s (y (u (φ (ψ m))) s)
      have hF_tend : Tendsto (fun m ↦ ∫ s in t..b, F m s) atTop
          (𝓝 (∫ s in t..b, g c₀ s (z s))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ A + B * R ^ r) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun m ↦ ?_
          have hFc : ContinuousOn (F m) (Icc a b) :=
            continuousOn_comp_Icc (hg_c_cont (u (φ (ψ m))) (hu_mem _))
              (hy (u (φ (ψ m))) (hu_mem _)).continuousOn
          exact (hFc.mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht
            (right_mem_Icc.mpr hab.le)))).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun s hs ↦ ?_
          have hs_Icc : s ∈ Icc a b :=
            uIoc_subset_uIcc.trans (uIcc_subset_Icc ht (right_mem_Icc.mpr hab.le)) hs
          rw [Real.norm_eq_abs]
          exact (hg_bound (u (φ (ψ m))) (hu_mem _) s hs_Icc _).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (hy_bound _ s hs_Icc) hr₀) hB))
        · refine Eventually.of_forall fun s hs ↦ ?_
          have hs_Icc : s ∈ Icc a b :=
            uIoc_subset_uIcc.trans (uIcc_subset_Icc ht (right_mem_Icc.mpr hab.le)) hs
          have h_arg1 : Tendsto (fun m ↦ u (φ (ψ m))) atTop (𝓝 c₀) :=
            hu_tend.comp (hφ_mono.comp hψ_mono).tendsto_atTop
          have h_arg3 : Tendsto (fun m ↦ y (u (φ (ψ m))) s) atTop (𝓝 (z s)) := by
            simpa only [Y, ContinuousMap.coe_mk, hz_eq_Z s hs_Icc] using
              h_unif_Z.tendsto_at ⟨s, hs_Icc⟩
          have h_tuple : Tendsto (fun m ↦ (u (φ (ψ m)), s, y (u (φ (ψ m))) s)) atTop
              (𝓝[Icc c₁ c₂ ×ˢ Icc a b ×ˢ univ] (c₀, s, z s)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (h_arg1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h_arg3)) ?_
            exact Eventually.of_forall fun m ↦ ⟨hu_mem _, hs_Icc, mem_univ _⟩
          exact (hg_cont (c₀, s, z s) ⟨hc₀, hs_Icc, mem_univ _⟩).tendsto.comp h_tuple
      have h_lhs : Tendsto (fun m ↦ y (u (φ (ψ m))) t) atTop (𝓝 (z t)) := by
        simpa only [Y, ContinuousMap.coe_mk, hz_eq_Z t ht] using h_unif_Z.tendsto_at ⟨t, ht⟩
      have h_rhs : Tendsto (fun m ↦ y_b + ∫ s in t..b, (f s - F m s)) atTop
          (𝓝 (y_b + ∫ s in t..b, (f s - g c₀ s (z s)))) := by
        have h_eq : ∀ m, y_b + ∫ s in t..b, (f s - F m s) =
            y_b + ((∫ s in t..b, f s) - ∫ s in t..b, F m s) := fun m ↦ by
          have hf_t : IntervalIntegrable f volume t b :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
              (hf_int.mono_set (Icc_subset_Icc_left ht.1))
          have hFm_t : IntervalIntegrable (F m) volume t b :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
              ((continuousOn_comp_Icc (hg_c_cont (u (φ (ψ m))) (hu_mem _))
                (hy (u (φ (ψ m))) (hu_mem _)).continuousOn).integrableOn_Icc.mono_set
                (Icc_subset_Icc_left ht.1))
          rw [intervalIntegral.integral_sub hf_t hFm_t]
        have hf_t : IntervalIntegrable f volume t b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
            (hf_int.mono_set (Icc_subset_Icc_left ht.1))
        have hgz_t : IntervalIntegrable (fun s ↦ g c₀ s (z s)) volume t b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
            ((continuousOn_comp_Icc (hg_c_cont c₀ hc₀)
              hz_cont.continuousOn).integrableOn_Icc.mono_set (Icc_subset_Icc_left ht.1))
        rw [intervalIntegral.integral_sub hf_t hgz_t]
        simp_rw [h_eq]
        exact tendsto_const_nhds.add (tendsto_const_nhds.sub hF_tend)
      have h_lhs_eq : ∀ m, y (u (φ (ψ m))) t = y_b + ∫ s in t..b, (f s - F m s) := fun m ↦
        (hy (u (φ (ψ m))) (hu_mem _)).eq_add_intervalIntegral
          (hg_c_cont (u (φ (ψ m))) (hu_mem _)) hf_int t ht
      have h_rhs' : Tendsto (fun m ↦ y (u (φ (ψ m))) t) atTop
          (𝓝 (y_b + ∫ s in t..b, (f s - g c₀ s (z s)))) := by
        simpa only [← h_lhs_eq] using h_rhs
      exact tendsto_nhds_unique h_lhs h_rhs'
    have hz_sol : HasTerminalSingularSol a b (g c₀) f y_b z :=
      (hasTerminalSingularSol_iff_eq_add_intervalIntegral hab (hg_c_cont c₀ hc₀) hf_int hf_cont
        hz_cont.continuousOn).mpr h_int_Z
    have h_eqOn : EqOn z (y c₀) (Icc a b) :=
      eqOn_of_hasTerminalSingularSol (hg_mono c₀ hc₀) hz_sol (hy c₀ hc₀)
    have hZY₀ : Z = Y₀ := by
      ext t
      rw [← hz_eq_Z t.1 t.2, h_eqOn t.2]
      rfl
    rw [hZY₀, dist_self] at h_dist_Z
    linarith
  have hu_unif : TendstoUniformlyOn (fun n ↦ y (u n)) (y c₀) atTop (Icc a b) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hY_tend
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hY_tend
  rw [Metric.tendstoUniformlyOn_iff] at hu_unif ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu_unif ε hε)
  refine eventually_atTop.mpr ⟨M + N, fun n hn t ht ↦ ?_⟩
  have hnN : n - N ≥ M := Nat.le_sub_of_add_le hn
  have hadd : n - N + N = n := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left N M) hn)
  simpa only [u, hadd] using hM (n - N) hnN t ht

end ExistenceAndContinuousDependence

/-! ## Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: the terminal singular ODE
`y'(t) = (max (y t) 0) ^ (1 / 2) - (1 - t) ^ (-1 / 2)` on `[0, 1]` with `y(1) = 0` admits a
solution `y : ℝ → ℝ`, and any two solutions coincide on `[0, 1]`. -/
theorem exists_hasTerminalSingularSol_sqrt_witness :
    let g : ℝ → ℝ → ℝ := fun _ y ↦ (max y 0) ^ (1 / 2 : ℝ)
    let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (-(1 / 2 : ℝ))
    ∃ y : ℝ → ℝ, HasTerminalSingularSol 0 1 g f 0 y ∧
      ∀ z : ℝ → ℝ, HasTerminalSingularSol 0 1 g f 0 z → EqOn z y (Icc 0 1) := by
  intro g f
  have hg_cont : ContinuousOn (uncurry g) (Icc 0 1 ×ˢ univ) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_snd.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num))
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, |g t y| ≤ 0 + 1 * |y| ^ (1 / 2 : ℝ) := by
    intro t _ y
    have hmax_nn : 0 ≤ max y 0 := le_max_right y 0
    have hrpow_nn : 0 ≤ (max y 0) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hmax_nn _
    rw [zero_add, one_mul]
    simpa only [g, abs_of_nonneg hrpow_nn] using
      Real.rpow_le_rpow hmax_nn (max_le (le_abs_self y) (abs_nonneg y)) (by norm_num)
  have hf_int : IntegrableOn f (Icc 0 1) := by
    have h0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable f volume 0 1 := by
      simpa only [f, sub_zero, sub_self] using (h0.comp_sub_left 1).symm
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h1
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.2])
  obtain ⟨y, hy⟩ := exists_hasTerminalSingularSol zero_lt_one le_rfl zero_le_one (by norm_num)
    (by norm_num) hg_cont hg_bound hf_int hf_cont
  refine ⟨y, hy, fun z hz ↦ eqOn_of_hasTerminalSingularSol (fun _ _ y₁ y₂ hy₁₂ ↦ ?_) hz hy⟩
  exact Real.rpow_le_rpow (le_max_right y₁ 0) (max_le_max_right 0 hy₁₂) (by norm_num)

/-- **Sharpness counterexample**: dropping monotonicity of `g` in `y` allows non-uniqueness. The
sublinear continuous equation `y'(t) = -2 √(max (y t) 0)` on `[0, 1]` with `y(1) = 0` admits both
`y₁ ≡ 0` and `y₂(t) = (1 - t)^2`. -/
theorem exists_nonunique_terminalSingularSol_nonMonotone :
    let g : ℝ → ℝ → ℝ := fun _ y ↦ -2 * Real.sqrt (max y 0)
    ∃ y₁ y₂ : ℝ → ℝ, HasTerminalSingularSol 0 1 g (fun _ ↦ 0) 0 y₁ ∧
      HasTerminalSingularSol 0 1 g (fun _ ↦ 0) 0 y₂ ∧
      ¬ Monotone (g 0) ∧ y₁ 0 < y₂ 0 := by
  intro g
  refine ⟨fun _ ↦ 0, fun t ↦ (1 - t) ^ 2, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨continuousOn_const, rfl, fun t _ ↦ ?_⟩
    simpa only [g, max_self, Real.sqrt_zero, mul_zero, sub_zero] using
      hasDerivAt_const t (0 : ℝ)
  · refine ⟨((continuous_const.sub continuous_id).pow 2).continuousOn, by norm_num, fun t ht ↦ ?_⟩
    have h_inner : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (((hasDerivAt_id' t).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)
    have h_sq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
      h_inner.pow 2
    refine h_sq.congr_deriv ?_
    dsimp only [g]
    rw [max_eq_left (sq_nonneg (1 - t)), Real.sqrt_sq (by linarith [ht.2])]
    ring
  · intro hmono
    have h01 := hmono zero_le_one
    dsimp only [g] at h01
    norm_num at h01

end Witnesses

end ODE

end
