/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PhasePlaneReduction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subsolution Existence, Linear Endpoint Bounds, and Monotone Limits for Phase-Plane ODEs

Reusable theory for singular first-order phase-plane speed equations `S'(u) = G(u, S(u))` on
`(0, 1) × (0, ∞)` with vanishing boundary conditions `S(0) = S(1) = 0`:

1. **Subsolution existence (`ODE.exists_isPhasePlaneSpeed_of_subsolution`)**: if `G` is
   continuous on `(0, 1) × (0, ∞)`, locally Lipschitz in `s` on compact rectangles, and
   singularly repulsive near `s = 0` (`G(u, s) ≤ -c / s`), then any positive `C([0, 1]) ∩ C¹(0, 1)`
   subsolution `S̄` (`S̄' ≤ G(u, S̄)`, `S̄(0) = S̄(1) = 0`) dominates a solution
   `S` satisfying `ODE.IsPhasePlaneSpeed G S` and `S ≤ S̄` on `[0, 1]`.
2. **Automatic linear endpoint bounds (`ODE.linear_bound_of_isPhasePlaneSpeed`)**: any
   phase-plane speed profile `S` for `G` satisfying `G(u, S(u)) ≤ A` and
   `-A - B (1 - u) / s ≤ G(u, s)` automatically satisfies `S(u) ≤ L min(u, 1 - u)` on `(0, 1)`.
3. **Monotone limit stability (`ODE.exists_isPhasePlaneSpeed_of_monotone_seq`)**: any monotone
   sequence of phase-plane speed profiles `S_n` for `G_n → G` sandwiched between a strictly
   positive lower envelope `m` on `(0, 1)` and a continuous boundary-vanishing upper envelope `U`
   on `[0, 1]` converges pointwise to a solution `S` of `ODE.IsPhasePlaneSpeed G S`.
4. **Concrete witness (`ODE.exists_isPhasePlaneSpeed_fisher_witness`)**: subsolution
   existence and linear endpoint bound verified on the damped logistic phase-plane equation
   `S'(u) = (2 S(u) - u(1 - u)) / S(u)`.

## Main declarations

- `ODE.exists_isPhasePlaneSpeed_of_subsolution`
- `ODE.linear_bound_of_isPhasePlaneSpeed`
- `ODE.exists_isPhasePlaneSpeed_of_monotone_seq`
- `ODE.exists_isPhasePlaneSpeed_fisher_witness`
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped NNReal Topology intervalIntegral

noncomputable section

namespace ODE

/-! ### 1. Clamping Helpers and Compact-Interval Backward Existence -/

section ClampedBackward

private def clampReal (lo hi x : ℝ) : ℝ := min hi (max lo x)

private lemma clampReal_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clampReal lo hi x ∈ Icc lo hi :=
  ⟨le_min h (le_max_left lo x), min_le_left hi _⟩

private lemma clampReal_of_mem {lo hi x : ℝ} (hx : x ∈ Icc lo hi) :
    clampReal lo hi x = x := by
  dsimp [clampReal]
  rw [max_eq_right hx.1, min_eq_right hx.2]

private lemma abs_clampReal_sub_le (lo hi x y : ℝ) :
    |clampReal lo hi x - clampReal lo hi y| ≤ |x - y| := by
  dsimp [clampReal]
  have h1 : |min hi (max lo x) - min hi (max lo y)| ≤ |max lo x - max lo y| := by
    rcases le_total (max lo x) hi with hx | hx <;> rcases le_total (max lo y) hi with hy | hy
    · rw [min_eq_right hx, min_eq_right hy]
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |max lo x - max lo y| ≤ |x - y| := by
    rcases le_total lo x with hx | hx <;> rcases le_total lo y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  exact h1.trans h2

private lemma continuous_clampReal (lo hi : ℝ) : Continuous (clampReal lo hi) :=
  continuous_const.min (continuous_const.max continuous_id)

/-- Backward ODE solution on `[a, b] ⊂ (0, 1)` starting from `S(b) = S̄(b)` and trapped inside
`(0, S̄(u)]` for a locally Lipschitz, `0`-repulsive vector field `G`. -/
private lemma exists_backward_sol_on_Icc {G : ℝ → ℝ → ℝ} {Sbar : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hG_locLip : ∀ a' b' ε M : ℝ, 0 < a' → a' < b' → b' < 1 → 0 < ε → ε ≤ M →
      ∃ L : ℝ≥0, ∀ u ∈ Icc a' b', ∀ s₁ ∈ Icc ε M, ∀ s₂ ∈ Icc ε M,
        |G u s₁ - G u s₂| ≤ L * |s₁ - s₂|)
    (hG_repel : ∀ a' b' : ℝ, 0 < a' → a' < b' → b' < 1 →
      ∃ ε > 0, ∃ c > 0, ∀ u ∈ Icc a' b', ∀ s ∈ Ioc (0 : ℝ) ε, G u s ≤ -c / s)
    (hSbar_cont : ContinuousOn Sbar (Icc 0 1))
    (hSbar_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < Sbar u)
    (hSbar_diff : DifferentiableOn ℝ Sbar (Ioo 0 1))
    (hSbar_sub : ∀ u ∈ Ioo (0 : ℝ) 1, deriv Sbar u ≤ G u (Sbar u)) :
    ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc a b) ∧ γ b = Sbar b ∧
      (∀ u ∈ Icc a b, 0 < γ u ∧ γ u ≤ Sbar u) ∧
      ∀ u ∈ Ioo a b, HasDerivAt γ (G u (γ u)) u := by
  have hIcc_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hSbar_ab : ContinuousOn Sbar (Icc a b) :=
    hSbar_cont.mono (hIcc_Ioo.trans Ioo_subset_Icc_self)
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hSbar_ab
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hSbar_ab
  set m_bar : ℝ := Sbar u_min
  set M_bar : ℝ := Sbar u_max
  have hm_pos : 0 < m_bar := hSbar_pos u_min (hIcc_Ioo hu_min_mem)
  have hmM : m_bar ≤ M_bar := hu_min hu_max_mem
  obtain ⟨ε_rep, hε_rep_pos, c, hc_pos, hrep⟩ := hG_repel a b ha hab hb
  let ε : ℝ := min ε_rep m_bar / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_rep : ε < ε_rep := by
    have : ε ≤ ε_rep / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hε_lt_m : ε < m_bar := by
    have : ε ≤ m_bar / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hlo_le_hi : ε / 2 ≤ M_bar + 1 := by linarith
  obtain ⟨L, hL⟩ := hG_locLip a b (ε / 2) (M_bar + 1) ha hab hb (half_pos hε_pos) hlo_le_hi
  let Gc : ℝ → ℝ → ℝ := fun u s ↦ G u (clampReal (ε / 2) (M_bar + 1) s)
  have hGc_cont : ContinuousOn (Function.uncurry Gc) (Icc a b ×ˢ univ) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, clampReal (ε / 2) (M_bar + 1) p.2))
        (Icc a b ×ˢ univ) :=
      (continuous_fst.prodMk ((continuous_clampReal (ε / 2) (M_bar + 1)).comp
        continuous_snd)).continuousOn
    refine hG_cont.comp hmap fun p hp ↦ ⟨hIcc_Ioo hp.1, ?_⟩
    exact lt_of_lt_of_le (half_pos hε_pos) (clampReal_mem hlo_le_hi p.2).1
  have hGc_lip : ∀ u ∈ Icc a b, ∀ s₁ s₂ : ℝ, ‖Gc u s₁ - Gc u s₂‖ ≤ (L : ℝ) * ‖s₁ - s₂‖ := by
    intro u hu s₁ s₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hL u hu _ (clampReal_mem hlo_le_hi s₁) _ (clampReal_mem hlo_le_hi s₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clampReal_sub_le _ _ s₁ s₂) L.coe_nonneg)
  let γ : ℝ → ℝ := nonautFlow Gc a b b (Sbar b)
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hγ_init : γ b = Sbar b := nonautFlow_init Gc hb_mem (Sbar b)
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    continuousOn_nonautFlow hb_mem hGc_cont hGc_lip (Sbar b)
  have hγ_deriv : ∀ u ∈ Ioo a b, HasDerivAt γ (Gc u (γ u)) u := fun u hu ↦
    hasDerivAt_nonautFlow hb_mem hGc_cont hGc_lip (Sbar b) hu
  have hSbar_in : ∀ u ∈ Icc a b, Sbar u ∈ Icc (ε / 2) (M_bar + 1) := fun u hu ↦
    ⟨by have h1 : m_bar ≤ Sbar u := hu_min hu; linarith [hε_lt_m, hε_pos],
     by have h2 : Sbar u ≤ M_bar := hu_max hu; linarith⟩
  have hγ_le_Sbar : ∀ u ∈ Icc a b, γ u ≤ Sbar u :=
    ode_comparison_ge_of_backward (a := a) (b := b) (K := (L : ℝ)) (F := Gc)
      (φ₁ := Sbar) (φ₂ := γ) (φ₁' := deriv Sbar) (φ₂' := fun u ↦ Gc u (γ u))
      L.coe_nonneg hSbar_ab hγ_cont
      (fun u hu ↦ hSbar_diff.hasDerivAt (Ioo_mem_nhds (hIcc_Ioo (Ioo_subset_Icc_self hu)).1
        (hIcc_Ioo (Ioo_subset_Icc_self hu)).2))
      hγ_deriv
      (fun u hu s₁ s₂ ↦ by
        simpa only [Real.norm_eq_abs] using hGc_lip u (Ioo_subset_Icc_self hu) s₁ s₂)
      (fun u hu ↦ by
        dsimp only [Gc]
        rw [clampReal_of_mem (hSbar_in u (Ioo_subset_Icc_self hu))]
        exact hSbar_sub u (hIcc_Ioo (Ioo_subset_Icc_self hu)))
      (fun _ _ ↦ le_rfl) hγ_init.le
  have hε_in : ε ∈ Icc (ε / 2) (M_bar + 1) := ⟨by linarith, by linarith⟩
  have hε_le_γ : ∀ u ∈ Icc a b, ε ≤ γ u :=
    ode_comparison_ge_of_backward (a := a) (b := b) (K := (L : ℝ)) (F := Gc)
      (φ₁ := γ) (φ₂ := fun _ ↦ ε) (φ₁' := fun u ↦ Gc u (γ u)) (φ₂' := fun _ ↦ 0)
      L.coe_nonneg hγ_cont continuousOn_const hγ_deriv
      (fun u _ ↦ hasDerivAt_const u ε)
      (fun u hu s₁ s₂ ↦ by
        simpa only [Real.norm_eq_abs] using hGc_lip u (Ioo_subset_Icc_self hu) s₁ s₂)
      (fun _ _ ↦ le_rfl)
      (fun u hu ↦ by
        dsimp only [Gc]
        rw [clampReal_of_mem hε_in]
        have h1 := hrep u (Ioo_subset_Icc_self hu) ε ⟨hε_pos, hε_lt_rep.le⟩
        have h2 : -c / ε < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hε_pos
        linarith)
      (by rw [hγ_init]; exact hε_lt_m.le.trans (hu_min hb_mem))
  refine ⟨γ, hγ_cont, hγ_init, fun u hu ↦ ⟨hε_pos.trans_le (hε_le_γ u hu), hγ_le_Sbar u hu⟩,
    fun u hu ↦ ?_⟩
  have hγu_in : γ u ∈ Icc (ε / 2) (M_bar + 1) :=
    ⟨by linarith [hε_le_γ u (Ioo_subset_Icc_self hu)],
     (hγ_le_Sbar u (Ioo_subset_Icc_self hu)).trans
       ((hu_max (Ioo_subset_Icc_self hu)).trans (by linarith))⟩
  simpa only [Gc, clampReal_of_mem hγu_in] using hγ_deriv u hu

/-- Local uniqueness on `[a, b] ⊂ (0, 1)` anchored at `b` for two positive solutions of
`S' = G(u, S)` under compact-rectangle Lipschitz regularity. -/
private lemma eqOn_Icc_of_right_eq {G : ℝ → ℝ → ℝ} {a b : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hG_locLip : ∀ a' b' ε M : ℝ, 0 < a' → a' < b' → b' < 1 → 0 < ε → ε ≤ M →
      ∃ L : ℝ≥0, ∀ u ∈ Icc a' b', ∀ s₁ ∈ Icc ε M, ∀ s₂ ∈ Icc ε M,
        |G u s₁ - G u s₂| ≤ L * |s₁ - s₂|)
    (hγ₁_cont : ContinuousOn γ₁ (Icc a b)) (hγ₂_cont : ContinuousOn γ₂ (Icc a b))
    (hγ₁_pos : ∀ u ∈ Icc a b, 0 < γ₁ u) (hγ₂_pos : ∀ u ∈ Icc a b, 0 < γ₂ u)
    (hγ₁_d : ∀ u ∈ Ioo a b, HasDerivAt γ₁ (G u (γ₁ u)) u)
    (hγ₂_d : ∀ u ∈ Ioo a b, HasDerivAt γ₂ (G u (γ₂ u)) u)
    (hb_eq : γ₁ b ≤ γ₂ b) :
    ∀ u ∈ Icc a b, γ₁ u ≤ γ₂ u := by
  obtain ⟨u₁, hu₁_mem, hu₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hγ₁_cont
  obtain ⟨u₂, hu₂_mem, hu₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hγ₂_cont
  obtain ⟨v₁, hv₁_mem, hv₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hγ₁_cont
  obtain ⟨v₂, hv₂_mem, hv₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hγ₂_cont
  let ε : ℝ := min (γ₁ u₁) (γ₂ u₂)
  let M : ℝ := max (γ₁ v₁) (γ₂ v₂)
  have hε_pos : 0 < ε := lt_min (hγ₁_pos u₁ hu₁_mem) (hγ₂_pos u₂ hu₂_mem)
  have hεM : ε ≤ M := (min_le_left _ _).trans ((hu₁ hv₁_mem).trans (le_max_left _ _))
  obtain ⟨L, hL⟩ := hG_locLip a b ε M ha hab hb hε_pos hεM
  let Gc : ℝ → ℝ → ℝ := fun u s ↦ G u (clampReal ε M s)
  have hγ₁_in : ∀ u ∈ Icc a b, γ₁ u ∈ Icc ε M := fun u hu ↦
    ⟨(min_le_left _ _).trans (hu₁ hu), (hv₁ hu).trans (le_max_left _ _)⟩
  have hγ₂_in : ∀ u ∈ Icc a b, γ₂ u ∈ Icc ε M := fun u hu ↦
    ⟨(min_le_right _ _).trans (hu₂ hu), (hv₂ hu).trans (le_max_right _ _)⟩
  exact ode_comparison_ge_of_backward (a := a) (b := b) (K := (L : ℝ)) (F := Gc)
    (φ₁ := γ₂) (φ₂ := γ₁) (φ₁' := fun u ↦ G u (γ₂ u)) (φ₂' := fun u ↦ G u (γ₁ u))
    L.coe_nonneg hγ₂_cont hγ₁_cont hγ₂_d hγ₁_d
    (fun u hu s₁ s₂ ↦ (hL u (Ioo_subset_Icc_self hu) _ (clampReal_mem hεM s₁) _
      (clampReal_mem hεM s₂)).trans
      (mul_le_mul_of_nonneg_left (abs_clampReal_sub_le _ _ s₁ s₂) L.coe_nonneg))
    (fun u hu ↦ by dsimp [Gc]; rw [clampReal_of_mem (hγ₂_in u (Ioo_subset_Icc_self hu))])
    (fun u hu ↦ by dsimp [Gc]; rw [clampReal_of_mem (hγ₁_in u (Ioo_subset_Icc_self hu))])
    hb_eq

/-- Uniform positive lower bound on `[a, b]` for any positive solution on `(a, b']` (`b < b' < 1`)
under `0`-repulsion `G(u, s) ≤ -c / s`. -/
private lemma uniform_pos_lower_bound_of_repel {G : ℝ → ℝ → ℝ} {a b b' : ℝ}
    (ha : 0 < a) (hab : a < b) (hbb' : b < b') (hb' : b' < 1)
    (hG_repel : ∀ a' b'' : ℝ, 0 < a' → a' < b'' → b'' < 1 →
      ∃ ε > 0, ∃ c > 0, ∀ u ∈ Icc a' b'', ∀ s ∈ Ioc (0 : ℝ) ε, G u s ≤ -c / s) :
    ∃ δ > 0, ∀ γ : ℝ → ℝ,
      ContinuousOn γ (Icc a b') →
      (∀ u ∈ Icc a b', 0 < γ u) →
      (∀ u ∈ Ioo a b', HasDerivAt γ (G u (γ u)) u) →
      ∀ u ∈ Icc a b, δ ≤ γ u := by
  obtain ⟨ε_rep, hε_pos, c, hc_pos, hrep⟩ := hG_repel a b' ha (hab.trans hbb') hb'
  let δ : ℝ := min ε_rep (Real.sqrt (c * (b' - b))) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 0 < Real.sqrt (c * (b' - b)) := Real.sqrt_pos.mpr (mul_pos hc_pos (sub_pos.mpr hbb'))
    positivity
  have hδ_le_rep : δ ≤ ε_rep := by
    have : δ ≤ ε_rep / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ_sq_lt : δ ^ 2 < c * (b' - b) := by
    have h1 : δ ≤ Real.sqrt (c * (b' - b)) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hsq_pos : 0 < c * (b' - b) := mul_pos hc_pos (sub_pos.mpr hbb')
    have h2 : δ ^ 2 ≤ (Real.sqrt (c * (b' - b)) / 2) ^ 2 := by nlinarith
    have h3 : (Real.sqrt (c * (b' - b)) / 2) ^ 2 = c * (b' - b) / 4 := by
      rw [div_pow, Real.sq_sqrt hsq_pos.le]; norm_num
    linarith
  refine ⟨δ, hδ_pos, fun γ hγ_cont hγ_pos hγ_d u₀ hu₀ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hγ_le_δ_Ioo : ∀ u ∈ Ioo u₀ b', γ u ≤ δ := by
    intro u hu
    by_contra hgt
    push Not at hgt
    let S_set : Set ℝ := {x ∈ Icc u₀ u | δ ≤ γ x}
    have hS_ne : S_set.Nonempty := ⟨u, ⟨hu.1.le, le_rfl⟩, hgt.le⟩
    have hS_bdd : BddBelow S_set := ⟨u₀, fun x hx ↦ hx.1.1⟩
    let x₁ : ℝ := sInf S_set
    have hx₁_mem : x₁ ∈ Icc u₀ u :=
      ⟨le_csInf hS_ne fun x hx ↦ hx.1.1, csInf_le hS_bdd ⟨⟨hu.1.le, le_rfl⟩, hgt.le⟩⟩
    have hx₁_ge : δ ≤ γ x₁ := by
      have hcont_u : ContinuousOn γ (Icc u₀ u) :=
        hγ_cont.mono fun (x : ℝ) (hx : x ∈ Icc u₀ u) ↦ ⟨hu₀.1.trans hx.1, hx.2.trans hu.2.le⟩
      have hS_closed : IsClosed S_set :=
        hcont_u.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact (hS_closed.csInf_mem hS_ne hS_bdd).2
    have hu₀_lt_x₁ : u₀ < x₁ := lt_of_le_of_ne hx₁_mem.1 fun h ↦ by
      rw [← h] at hx₁_ge; linarith
    have hx₁_lt_b' : x₁ < b' := hx₁_mem.2.trans_lt hu.2
    have hx₁_eq : γ x₁ = δ := by
      refine le_antisymm ?_ hx₁_ge
      have hlt_left : ∀ᶠ x in 𝓝[<] x₁, γ x < δ := by
        filter_upwards [Ioo_mem_nhdsLT hu₀_lt_x₁] with x hx
        by_contra hge; push Not at hge
        exact (not_le_of_gt hx.2) (csInf_le hS_bdd ⟨⟨hx.1.le, hx.2.le.trans hx₁_mem.2⟩, hge⟩)
      have hcont_x₁ : ContinuousWithinAt γ (Iio x₁) x₁ :=
        (hγ_cont x₁ ⟨hu₀.1.trans hx₁_mem.1, hx₁_lt_b'.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hu₀_lt_x₁) fun x hx ↦
            ⟨hu₀.1.trans hx.1.le, hx.2.le.trans hx₁_lt_b'.le⟩)
      exact le_of_tendsto hcont_x₁ (hlt_left.mono fun _ h ↦ h.le)
    have hderiv_neg : deriv γ x₁ < 0 := by
      have hd := hγ_d x₁ ⟨lt_of_le_of_lt hu₀.1 hu₀_lt_x₁, hx₁_lt_b'⟩
      rw [hd.deriv, hx₁_eq]
      have h1 := hrep x₁ ⟨hu₀.1.trans hx₁_mem.1, hx₁_lt_b'.le⟩ δ ⟨hδ_pos, hδ_le_rep⟩
      have h2 : -c / δ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hδ_pos
      linarith
    have hslope_lt : ∀ᶠ x in 𝓝[<] x₁, γ x₁ < γ x := by
      have hd := hγ_d x₁ ⟨lt_of_le_of_lt hu₀.1 hu₀_lt_x₁, hx₁_lt_b'⟩
      have hlim := hd.tendsto_slope_zero_left
      have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (γ (x₁ + t) - γ x₁) < 0 :=
        hlim.eventually (Iio_mem_nhds (by rwa [← hd.deriv]))
      have hmap : Tendsto (fun x : ℝ ↦ x - x₁) (𝓝[<] x₁) (𝓝[<] 0) := by
        rw [tendsto_nhdsWithin_iff]
        have hsub0 : Tendsto (fun x : ℝ ↦ x - x₁) (𝓝 x₁) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 x₁)).sub (tendsto_const_nhds (x := x₁))
        exact ⟨hsub0.mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ sub_neg.mpr hx⟩
      filter_upwards [hmap.eventually hneg, self_mem_nhdsWithin] with x hx hxlt
      have ht_neg : x - x₁ < 0 := sub_neg.mpr hxlt
      by_contra hle; push Not at hle
      have hpos : 0 ≤ (x - x₁)⁻¹ * (γ (x₁ + (x - x₁)) - γ x₁) :=
        mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.mpr ht_neg).le
          (by simpa using sub_nonpos.mpr hle)
      linarith
    obtain ⟨x, hx_mem, hx_gt⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsLT hu₀_lt_x₁) hslope_lt)
    exact (not_le_of_gt hx_mem.2) (csInf_le hS_bdd
      ⟨⟨hx_mem.1.le, hx_mem.2.le.trans hx₁_mem.2⟩, hx₁_ge.trans hx_gt.le⟩)
  have hu₀_lt_b' : u₀ < b' := hu₀.2.trans_lt hbb'
  have hγ_le_δ : ∀ u ∈ Icc u₀ b', γ u ≤ δ := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with hu_eq0 | hu_gt
    · rw [← hu_eq0]; exact hlt.le
    · rcases eq_or_lt_of_le hu.2 with hu_eq1 | hu_lt
      · rw [hu_eq1]
        have hcont_b' : ContinuousWithinAt γ (Ioo u₀ b') b' :=
          (hγ_cont b' ⟨(hab.trans hbb').le, le_rfl⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset self_mem_nhdsWithin fun (x : ℝ) (hx : x ∈ Ioo u₀ b') ↦
              ⟨hu₀.1.trans hx.1.le, hx.2.le⟩)
        have hne : (𝓝[Ioo u₀ b'] b').NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hu₀_lt_b']
          infer_instance
        exact le_of_tendsto hcont_b'
          (eventually_nhdsWithin_of_forall fun x hx ↦ hγ_le_δ_Ioo x hx)
      · exact hγ_le_δ_Ioo u ⟨hu_gt, hu_lt⟩
  have hslope_le : ∀ u ∈ Ioo u₀ b', deriv γ u ≤ -c / δ := fun u hu ↦ by
    have hu_Icc : u ∈ Icc a b' := ⟨hu₀.1.trans hu.1.le, hu.2.le⟩
    have hd := hγ_d u ⟨hu₀.1.trans_lt hu.1, hu.2⟩
    rw [hd.deriv]
    have hγu_pos : 0 < γ u := hγ_pos u hu_Icc
    have hγu_le : γ u ≤ δ := hγ_le_δ u (Ioo_subset_Icc_self hu)
    have h1 := hrep u hu_Icc (γ u) ⟨hγu_pos, hγu_le.trans hδ_le_rep⟩
    have h2 : c / δ ≤ c / γ u := div_le_div_of_nonneg_left hc_pos.le hγu_pos hγu_le
    have hneg : -c / γ u ≤ -c / δ := by
      rw [neg_div, neg_div]
      exact neg_le_neg h2
    linarith [h1, hneg]
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope γ hu₀_lt_b'
    (hγ_cont.mono fun x hx ↦ ⟨hu₀.1.trans hx.1, hx.2⟩)
    (fun u hu ↦ (hγ_d u ⟨hu₀.1.trans_lt hu.1, hu.2⟩).differentiableAt.differentiableWithinAt)
  have h1 : (γ b' - γ u₀) / (b' - u₀) ≤ -c / δ := hmvt ▸ hslope_le ξ hξ
  have h2 : γ b' - γ u₀ ≤ (-c / δ) * (b' - u₀) :=
    (div_le_iff₀ (sub_pos.mpr hu₀_lt_b')).mp h1
  have h3 : (-c / δ) * (b' - u₀) ≤ (-c / δ) * (b' - b) := by
    have hneg : -c / δ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) hδ_pos
    have hlen : b' - b ≤ b' - u₀ := by linarith [hu₀.2]
    nlinarith
  have h4 : γ b' < 0 := by
    have hmul : δ * ((-c / δ) * (b' - b)) = -(c * (b' - b)) := by field_simp [hδ_pos.ne']
    nlinarith [hδ_pos, hlt, h2, h3, hδ_sq_lt, hmul]
  linarith [hγ_pos b' ⟨(hab.trans hbb').le, le_rfl⟩]

end ClampedBackward

/-! ### 2. Monotone Limit Extraction, Subsolution Existence, and Linear Endpoint Bounds -/

section MonotoneAndSubsolution

private lemma limit_ode_on_compact {G_seq : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {S_seq : ℕ → ℝ → ℝ} {S : ℝ → ℝ} {a b ε_lo M_hi : ℝ} {N₀ : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hG_conv : ∀ K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), IsCompact K →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ K, |G_seq n p.1 p.2 - G p.1 p.2| < ε)
    (hε_pos : 0 < ε_lo) (hεM : ε_lo ≤ M_hi)
    (hS_sol : ∀ n ≥ N₀, ContinuousOn (S_seq n) (Icc a b) ∧
      (∀ u ∈ Icc a b, ε_lo ≤ S_seq n u ∧ S_seq n u ≤ M_hi) ∧
      (∀ u ∈ Ioo a b, HasDerivAt (S_seq n) (G_seq n u (S_seq n u)) u))
    (hS_lim : ∀ u ∈ Icc a b, Tendsto (fun n ↦ S_seq n u) atTop (𝓝 (S u))) :
    ContinuousOn S (Icc a b) ∧
    ∀ u₀ u : ℝ, u₀ ∈ Icc a b → u ∈ Icc a b →
      S u - S u₀ = ∫ x in u₀..u, G x (S x) := by
  have hIcc_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc ε_lo M_hi
  have hK_sub : K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := fun p hp ↦
    ⟨hIcc_Ioo hp.1, hε_pos.trans_le hp.2.1⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, _, hp₀⟩ :=
    hK_comp.exists_isMaxOn (⟨(a, ε_lo), ⟨le_rfl, hab.le⟩, ⟨le_rfl, hεM⟩⟩)
      (hG_cont.mono hK_sub).norm
  let L : ℝ := |G p₀.1 p₀.2| + 1
  have hG_bd : ∀ p ∈ K, |G p.1 p.2| ≤ |G p₀.1 p₀.2| := fun p hp ↦ by
    have hmax : ‖Function.uncurry G p‖ ≤ ‖Function.uncurry G p₀‖ := hp₀ hp
    simpa [Real.norm_eq_abs, Function.uncurry] using hmax
  obtain ⟨N_g, hN_g⟩ := hG_conv K hK_sub hK_comp 1 one_pos
  let N : ℕ := max N₀ N_g
  have hS_bounds : ∀ u ∈ Icc a b, ε_lo ≤ S u ∧ S u ≤ M_hi := fun u hu ↦
    ⟨ge_of_tendsto (hS_lim u hu)
        (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ((hS_sol n hn).2.1 u hu).1⟩),
     le_of_tendsto (hS_lim u hu)
        (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ((hS_sol n hn).2.1 u hu).2⟩)⟩
  have hSn_mem : ∀ n ≥ N₀, ∀ u ∈ Icc a b, (u, S_seq n u) ∈ K := fun n hn u hu ↦
    ⟨hu, (hS_sol n hn).2.1 u hu⟩
  have hS_mem : ∀ u ∈ Icc a b, (u, S u) ∈ K := fun u hu ↦ ⟨hu, hS_bounds u hu⟩
  have hG_seq_bd : ∀ n ≥ N, ∀ u ∈ Icc a b, |G_seq n u (S_seq n u)| ≤ L := fun n hn u hu ↦ by
    have h1 := hN_g n ((le_max_right N₀ N_g).trans hn) (u, S_seq n u)
      (hSn_mem n ((le_max_left N₀ N_g).trans hn) u hu)
    have h2 := hG_bd (u, S_seq n u) (hSn_mem n ((le_max_left N₀ N_g).trans hn) u hu)
    linarith [(abs_sub_abs_le_abs_sub (G_seq n u (S_seq n u)) (G u (S_seq n u)))]
  have hS_lip : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → |S v - S u| ≤ L * |v - u| := by
    intro u v hu hv
    wlog huv : u ≤ v generalizing u v
    · have h1 := this v u hv hu (le_of_not_ge huv)
      rwa [abs_sub_comm u v, abs_sub_comm (S u) (S v)] at h1
    have hmvt : ∀ n ≥ N, |S_seq n v - S_seq n u| ≤ L * (v - u) := fun n hn ↦ by
      have hn₀ : N₀ ≤ n := (le_max_left N₀ N_g).trans hn
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · simp
      · obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (S_seq n) huv_lt
          ((hS_sol n hn₀).1.mono fun x hx ↦ ⟨hu.1.trans (And.left hx), (And.right hx).trans hv.2⟩)
          (fun x hx ↦ ((hS_sol n hn₀).2.2 x
            ⟨hu.1.trans_lt (And.left hx),
              lt_of_lt_of_le (And.right hx) hv.2⟩).differentiableAt.differentiableWithinAt)
        have hξ_ab : ξ ∈ Icc a b := ⟨hu.1.trans (And.left hξ).le, (And.right hξ).le.trans hv.2⟩
        have hξ_Ioo : ξ ∈ Ioo a b :=
          ⟨hu.1.trans_lt (And.left hξ), lt_of_lt_of_le (And.right hξ) hv.2⟩
        have hd_eq : deriv (S_seq n) ξ = G_seq n ξ (S_seq n ξ) :=
          ((hS_sol n hn₀).2.2 ξ hξ_Ioo).deriv
        have hbound : |S_seq n v - S_seq n u| / (v - u) ≤ L := by
          rw [← abs_of_pos (sub_pos.mpr huv_lt), ← abs_div, ← hd, hd_eq]
          exact hG_seq_bd n hn ξ hξ_ab
        exact (div_le_iff₀ (sub_pos.mpr huv_lt)).mp hbound
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    have hlim_diff : Tendsto (fun n ↦ |S_seq n v - S_seq n u|) atTop (𝓝 |S v - S u|) :=
      ((hS_lim v hv).sub (hS_lim u hu)).abs
    exact le_of_tendsto hlim_diff (eventually_atTop.mpr ⟨N, fun n hn ↦ hmvt n hn⟩)
  have hL_nonneg : 0 ≤ L := by positivity
  have hS_cont_ab : ContinuousOn S (Icc a b) := by
    intro u hu
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |S v - S u| ≤ L * |v - u| := hS_lip u v hu hv
      _ < (L + 1) * (ε / (L + 1)) := by
          nlinarith [abs_nonneg (v - u), (show (0 : ℝ) < ε / (L + 1) by positivity)]
      _ = ε := by field_simp [(by positivity : L + 1 ≠ 0)]
  refine ⟨hS_cont_ab, fun u₀ u hu₀ hu ↦ ?_⟩
  have hGS_cont : ContinuousOn (fun x ↦ G x (S x)) (Icc a b) :=
    hG_cont.comp (continuousOn_id.prodMk hS_cont_ab) fun x hx ↦
      ⟨hIcc_Ioo hx, hε_pos.trans_le (hS_bounds x hx).1⟩
  wlog hu₀u : u₀ ≤ u generalizing u₀ u
  · have hswap := this u u₀ hu hu₀ (le_of_not_ge hu₀u)
    rw [intervalIntegral.integral_symm]
    linarith
  rcases eq_or_lt_of_le hu₀u with rfl | hu₀u_lt
  · simp
  have hdiff_bound : ∀ ε > 0, |S u - S u₀ - ∫ x in u₀..u, G x (S x)| ≤ ε := by
    intro ε hε
    let δ₁ : ℝ := ε / (3 * (u - u₀))
    have hδ₁_pos : 0 < δ₁ := by have : 0 < u - u₀ := sub_pos.mpr hu₀u_lt; positivity
    obtain ⟨N₁, hN₁⟩ := hG_conv K hK_sub hK_comp δ₁ hδ₁_pos
    have hG_unif : UniformContinuousOn (Function.uncurry G) K :=
      hK_comp.uniformContinuousOn_of_continuous (hG_cont.mono hK_sub)
    rw [Metric.uniformContinuousOn_iff] at hG_unif
    obtain ⟨η, hη_pos, hη⟩ := hG_unif δ₁ hδ₁_pos
    let k₀ : ℕ := Nat.ceil ((u - u₀) * (L + 2) / (η / 4)) + 1
    have hk₀_pos : (0 : ℝ) < k₀ := by positivity
    let hstep : ℝ := (u - u₀) / k₀
    have hhstep_pos : 0 < hstep := div_pos (sub_pos.mpr hu₀u_lt) hk₀_pos
    have hhstep_small : hstep * (L + 2) < η / 4 := by
      have h1 : (u - u₀) * (L + 2) / (η / 4) ≤ (Nat.ceil ((u - u₀) * (L + 2) / (η / 4)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (u - u₀) * (L + 2) / (η / 4) < k₀ := by
        dsimp [k₀]; push_cast; linarith
      have h3 : (u - u₀) * (L + 2) < k₀ * (η / 4) := (div_lt_iff₀ (by positivity)).mp h2
      dsimp [hstep]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hk₀_pos]
      linarith
    have hhstep_lt_η : hstep < η := by nlinarith [hL_nonneg]
    let xnode : ℕ → ℝ := fun j ↦ u₀ + (j : ℝ) * hstep
    have hxnode_mem : ∀ j ≤ k₀, xnode j ∈ Icc u₀ u := fun j hj ↦ by
      refine ⟨by
        dsimp [xnode]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hhstep_pos.le], ?_⟩
      dsimp [xnode, hstep]
      have hj' : (j : ℝ) ≤ k₀ := by exact_mod_cast hj
      calc u₀ + (j : ℝ) * ((u - u₀) / k₀) ≤ u₀ + (k₀ : ℝ) * ((u - u₀) / k₀) := by gcongr
        _ = u := by field_simp [hk₀_pos.ne']; ring
    have hxnode_ab : ∀ j ≤ k₀, xnode j ∈ Icc a b := fun j hj ↦
      ⟨hu₀.1.trans (hxnode_mem j hj).1, (hxnode_mem j hj).2.trans hu.2⟩
    have hxnode_succ : ∀ j : ℕ, xnode (j + 1) - xnode j = hstep := fun j ↦ by
      dsimp [xnode]; push_cast; ring
    have hxnode_0 : xnode 0 = u₀ := by simp [xnode]
    have hxnode_k₀ : xnode k₀ = u := by
      dsimp [xnode, hstep]; field_simp [hk₀_pos.ne']; ring
    have hconv_fin : ∃ N₂, ∀ n ≥ N₂, ∀ j ≤ k₀, |S_seq n (xnode j) - S (xnode j)| < η / 4 := by
      have hfin : ∀ j : Fin (k₀ + 1), ∃ Mj, ∀ n ≥ Mj,
          |S_seq n (xnode j.1) - S (xnode j.1)| < η / 4 := fun j ↦ by
        have hj_le : j.1 ≤ k₀ := Nat.lt_succ_iff.mp j.2
        exact Metric.tendsto_atTop.mp (hS_lim (xnode j.1) (hxnode_ab j.1 hj_le))
          (η / 4) (by positivity)
      choose M hM using hfin
      refine ⟨Finset.univ.sup M, fun n hn j hj ↦ ?_⟩
      exact hM ⟨j, Nat.lt_succ_of_le hj⟩ n ((Finset.le_sup (Finset.mem_univ _)).trans hn)
    obtain ⟨N₂, hN₂⟩ := hconv_fin
    obtain ⟨Ma, hMa⟩ := Metric.tendsto_atTop.mp (hS_lim u hu) (ε / 6) (by positivity)
    obtain ⟨Mb, hMb⟩ := Metric.tendsto_atTop.mp (hS_lim u₀ hu₀) (ε / 6) (by positivity)
    let N₃ : ℕ := max Ma Mb
    let n : ℕ := max (max N N₃) (max N₁ N₂)
    have hnN : N ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have hn₀ : N₀ ≤ n := (le_max_left N₀ N_g).trans hnN
    have hnN₃ : N₃ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hnN₂ : N₂ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hmvt_j : ∀ j < k₀, ∃ ξ ∈ Ioo (xnode j) (xnode (j + 1)),
        S_seq n (xnode (j + 1)) - S_seq n (xnode j) = G_seq n ξ (S_seq n ξ) * hstep := by
      intro j hj
      have hlt : xnode j < xnode (j + 1) := by linarith [hxnode_succ j]
      have hj_ab : Icc (xnode j) (xnode (j + 1)) ⊆ Icc a b := fun x hx ↦
        ⟨(hxnode_ab j hj.le).1.trans hx.1, hx.2.trans (hxnode_ab (j + 1) hj).2⟩
      obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (S_seq n) hlt
        ((hS_sol n hn₀).1.mono hj_ab)
        (fun x hx ↦ ((hS_sol n hn₀).2.2 x
          ⟨(hxnode_ab j hj.le).1.trans_lt (And.left hx),
            lt_of_lt_of_le (And.right hx) (hxnode_ab (j + 1) hj).2⟩).differentiableAt
          |>.differentiableWithinAt)
      have hξ_Ioo : ξ ∈ Ioo a b :=
        ⟨(hxnode_ab j hj.le).1.trans_lt (And.left hξ),
          lt_of_lt_of_le (And.right hξ) (hxnode_ab (j + 1) hj).2⟩
      have hd_eq : deriv (S_seq n) ξ = G_seq n ξ (S_seq n ξ) :=
        ((hS_sol n hn₀).2.2 ξ hξ_Ioo).deriv
      rw [hd_eq, hxnode_succ j] at hd
      refine ⟨ξ, hξ, ?_⟩
      exact (div_eq_iff hhstep_pos.ne').mp hd.symm
    choose ξ hξ_mem hξ_eq using fun j : Fin k₀ ↦ hmvt_j j.1 j.2
    have hSn_diff_n : S_seq n u - S_seq n u₀ =
        ∑ j : Fin k₀, G_seq n (ξ j) (S_seq n (ξ j)) * hstep := by
      calc S_seq n u - S_seq n u₀
          = S_seq n (xnode k₀) - S_seq n (xnode 0) := by rw [hxnode_k₀, hxnode_0]
        _ = ∑ j ∈ Finset.range k₀, (S_seq n (xnode (j + 1)) - S_seq n (xnode j)) := by
            rw [Finset.sum_range_sub (fun j ↦ S_seq n (xnode j))]
        _ = ∑ j : Fin k₀, (S_seq n (xnode (j.1 + 1)) - S_seq n (xnode j.1)) := by
            rw [Fin.sum_univ_eq_sum_range (fun j ↦ S_seq n (xnode (j + 1)) - S_seq n (xnode j))]
        _ = ∑ j : Fin k₀, G_seq n (ξ j) (S_seq n (ξ j)) * hstep :=
            Finset.sum_congr rfl fun j _ ↦ hξ_eq j
    have hInt_sum : ∫ x in u₀..u, G x (S x) =
        ∑ j : Fin k₀, ∫ x in xnode j.1..xnode (j.1 + 1), G x (S x) := by
      rw [← hxnode_0, ← hxnode_k₀]
      have hint_range : ∀ j < k₀, IntervalIntegrable (fun x ↦ G x (S x)) volume
          (xnode j) (xnode (j + 1)) := fun j hj ↦
        (hGS_cont.mono
          (uIcc_subset_Icc (hxnode_ab j hj.le) (hxnode_ab (j + 1) hj))).intervalIntegrable
      have hrec := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun x ↦ G x (S x)) (a := xnode) hint_range
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in xnode k..xnode (k + 1), G x (S x))]
      exact hrec.symm
    have hstep_err : ∀ j : Fin k₀,
        |G_seq n (ξ j) (S_seq n (ξ j)) * hstep -
          ∫ x in xnode j.1..xnode (j.1 + 1), G x (S x)| ≤ 2 * δ₁ * hstep := by
      intro j
      have hξ_ab : ξ j ∈ Icc a b :=
        ⟨(hxnode_ab j.1 j.2.le).1.trans (hξ_mem j).1.le,
         (hξ_mem j).2.le.trans (hxnode_ab (j.1 + 1) j.2).2⟩
      have hconst : G_seq n (ξ j) (S_seq n (ξ j)) * hstep =
          ∫ _ in xnode j.1..xnode (j.1 + 1), G_seq n (ξ j) (S_seq n (ξ j)) := by
        rw [intervalIntegral.integral_const, hxnode_succ j.1, smul_eq_mul, mul_comm]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        ((hGS_cont.mono (uIcc_subset_Icc (hxnode_ab j.1 j.2.le)
          (hxnode_ab (j.1 + 1) j.2))).intervalIntegrable)]
      have hbound_x : ∀ x ∈ Icc (xnode j.1) (xnode (j.1 + 1)),
          |G_seq n (ξ j) (S_seq n (ξ j)) - G x (S x)| ≤ 2 * δ₁ := by
        intro x hx
        have hx_ab : x ∈ Icc a b :=
          ⟨(hxnode_ab j.1 j.2.le).1.trans hx.1, hx.2.trans (hxnode_ab (j.1 + 1) j.2).2⟩
        have h1 : |G_seq n (ξ j) (S_seq n (ξ j)) - G (ξ j) (S_seq n (ξ j))| < δ₁ :=
          hN₁ n hnN₁ (ξ j, S_seq n (ξ j)) (hSn_mem n hn₀ (ξ j) hξ_ab)
        have hSn_lip : |S_seq n (ξ j) - S_seq n (xnode j.1)| ≤ L * |ξ j - xnode j.1| := by
          have hlt : xnode j.1 < ξ j := (hξ_mem j).1
          obtain ⟨ζ, hζ, hd⟩ := exists_deriv_eq_slope (S_seq n) hlt
            ((hS_sol n hn₀).1.mono fun y hy ↦ ⟨(hxnode_ab j.1 j.2.le).1.trans (And.left hy),
              (And.right hy).trans hξ_ab.2⟩)
            (fun y hy ↦ ((hS_sol n hn₀).2.2 y ⟨(hxnode_ab j.1 j.2.le).1.trans_lt (And.left hy),
              lt_of_lt_of_le (And.right hy) hξ_ab.2⟩).differentiableAt.differentiableWithinAt)
          have hζ_ab : ζ ∈ Icc a b :=
            ⟨(hxnode_ab j.1 j.2.le).1.trans (And.left hζ).le, (And.right hζ).le.trans hξ_ab.2⟩
          have hζ_Ioo : ζ ∈ Ioo a b :=
            ⟨(hxnode_ab j.1 j.2.le).1.trans_lt (And.left hζ),
              lt_of_lt_of_le (And.right hζ) hξ_ab.2⟩
          have hd_eq : deriv (S_seq n) ζ = G_seq n ζ (S_seq n ζ) :=
            ((hS_sol n hn₀).2.2 ζ hζ_Ioo).deriv
          have hb1 : |S_seq n (ξ j) - S_seq n (xnode j.1)| / (ξ j - xnode j.1) ≤ L := by
            rw [← abs_of_pos (sub_pos.mpr hlt), ← abs_div, ← hd, hd_eq]
            exact hG_seq_bd n hnN ζ hζ_ab
          rw [abs_of_pos (sub_pos.mpr hlt)]
          exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hb1
        have hdist_vals : |S_seq n (ξ j) - S x| < η := by
          have hA : |S_seq n (ξ j) - S_seq n (xnode j.1)| ≤ L * hstep := by
            have hlen : |ξ j - xnode j.1| ≤ hstep := by
              rw [abs_of_pos (sub_pos.mpr (hξ_mem j).1)]
              linarith [(hξ_mem j).2, hxnode_succ j.1]
            exact hSn_lip.trans (mul_le_mul_of_nonneg_left hlen hL_nonneg)
          have hB : |S_seq n (xnode j.1) - S (xnode j.1)| < η / 4 :=
            hN₂ n hnN₂ j.1 j.2.le
          have hC : |S (xnode j.1) - S x| ≤ L * hstep := by
            have hlen : |x - xnode j.1| ≤ hstep := by
              rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
              linarith [hx.2, hxnode_succ j.1]
            rw [abs_sub_comm (S (xnode j.1)) (S x)]
            exact (hS_lip (xnode j.1) x (hxnode_ab j.1 j.2.le) hx_ab).trans
              (mul_le_mul_of_nonneg_left hlen hL_nonneg)
          have htri1 := abs_sub_le (S_seq n (ξ j)) (S_seq n (xnode j.1)) (S (xnode j.1))
          have htri2 := abs_sub_le (S_seq n (ξ j)) (S (xnode j.1)) (S x)
          have hsum : 2 * (L * hstep) + η / 4 < η := by
            have h1 : L * hstep ≤ hstep * (L + 2) := by nlinarith [hhstep_pos]
            linarith [hhstep_small, h1]
          linarith
        have hdist_x : |ξ j - x| < η := by
          have hsub : |ξ j - x| ≤ hstep := abs_le.mpr
            ⟨by linarith [(hξ_mem j).1, hx.2, hxnode_succ j.1],
             by linarith [(hξ_mem j).2, hx.1, hxnode_succ j.1]⟩
          exact hsub.trans_lt hhstep_lt_η
        have hdist_pair : dist (ξ j, S_seq n (ξ j)) (x, S x) < η :=
          max_lt (by simpa [Real.dist_eq] using hdist_x)
            (by simpa [Real.dist_eq] using hdist_vals)
        have h2 : |G (ξ j) (S_seq n (ξ j)) - G x (S x)| < δ₁ := by
          simpa [Real.dist_eq] using
            hη (ξ j, S_seq n (ξ j)) (hSn_mem n hn₀ (ξ j) hξ_ab) (x, S x) (hS_mem x hx_ab) hdist_pair
        have htri2 := abs_sub_le (G_seq n (ξ j) (S_seq n (ξ j)))
          (G (ξ j) (S_seq n (ξ j))) (G x (S x))
        linarith
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ G_seq n (ξ j) (S_seq n (ξ j)) - G x (S x)) (C := 2 * δ₁)
        (a := xnode j.1) (b := xnode (j.1 + 1)) fun x hx ↦ by
          rw [uIoc_of_le (by linarith [hxnode_succ j.1])] at hx
          simpa [Real.norm_eq_abs] using hbound_x x (Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at hint_le
      simpa [hxnode_succ j.1, abs_of_pos hhstep_pos] using hint_le
    have hSn_diff_S : |(S_seq n u - S_seq n u₀) - (S u - S u₀)| < ε / 3 := by
      have hA : |S_seq n u - S u| < ε / 6 := by
        simpa [Real.dist_eq] using hMa n ((le_max_left Ma Mb).trans hnN₃)
      have hB : |S_seq n u₀ - S u₀| < ε / 6 := by
        simpa [Real.dist_eq] using hMb n ((le_max_right Ma Mb).trans hnN₃)
      calc |(S_seq n u - S_seq n u₀) - (S u - S u₀)|
          = |(S_seq n u - S u) - (S_seq n u₀ - S u₀)| := by ring_nf
        _ ≤ |S_seq n u - S u| + |S_seq n u₀ - S u₀| := abs_sub _ _
        _ < ε / 6 + ε / 6 := add_lt_add hA hB
        _ = ε / 3 := by ring
    have hsum_err : |∑ j : Fin k₀, (G_seq n (ξ j) (S_seq n (ξ j)) * hstep -
          ∫ x in xnode j.1..xnode (j.1 + 1), G x (S x))| ≤ 2 * δ₁ * hstep * (k₀ : ℝ) := by
      calc |∑ j : Fin k₀, _|
          ≤ ∑ j : Fin k₀, |G_seq n (ξ j) (S_seq n (ξ j)) * hstep -
              ∫ x in xnode j.1..xnode (j.1 + 1), G x (S x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k₀, (2 * δ₁ * hstep) := Finset.sum_le_sum fun j _ ↦ hstep_err j
        _ = 2 * δ₁ * hstep * (k₀ : ℝ) := by simp [mul_comm]
    have h23 : 2 * δ₁ * hstep * (k₀ : ℝ) = (2 / 3) * ε := by
      dsimp [δ₁, hstep]
      field_simp [hk₀_pos.ne', (sub_pos.mpr hu₀u_lt).ne']
    have hmain : |S u - S u₀ - ∫ x in u₀..u, G x (S x)| ≤
        |(S_seq n u - S_seq n u₀) - (S u - S u₀)| +
          |(S_seq n u - S_seq n u₀) - ∫ x in u₀..u, G x (S x)| := by
      rw [abs_sub_comm (S_seq n u - S_seq n u₀) (S u - S u₀)]
      exact abs_sub_le (S u - S u₀) (S_seq n u - S_seq n u₀) (∫ x in u₀..u, G x (S x))
    have hterm2 : |(S_seq n u - S_seq n u₀) - ∫ x in u₀..u, G x (S x)| =
        |∑ j : Fin k₀, (G_seq n (ξ j) (S_seq n (ξ j)) * hstep -
          ∫ x in xnode j.1..xnode (j.1 + 1), G x (S x))| := by
      rw [hSn_diff_n, hInt_sum, ← Finset.sum_sub_distrib]
    have hsum_lt : |∑ j : Fin k₀, (G_seq n (ξ j) (S_seq n (ξ j)) * hstep -
          ∫ x in xnode j.1..xnode (j.1 + 1), G x (S x))| ≤ (2 / 3) * ε :=
      h23 ▸ hsum_err
    linarith [hmain, hterm2, hSn_diff_S, hsum_lt]
  have hzero : |S u - S u₀ - ∫ x in u₀..u, G x (S x)| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hpos
    push Not at hpos
    have := hdiff_bound (|S u - S u₀ - ∫ x in u₀..u, G x (S x)| / 2) (half_pos hpos)
    linarith
  have hsub0 := abs_eq_zero.mp hzero
  linarith

private lemma isPhasePlaneSpeed_of_compact_int_eq {G : ℝ → ℝ → ℝ} {S U : ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hU_cont : ContinuousOn U (Icc 0 1)) (hU0 : U 0 = 0) (hU1 : U 1 = 0)
    (hS_zero : S 0 = 0 ∧ S 1 = 0)
    (hS_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < S u)
    (hS_le_U : ∀ u ∈ Ioo (0 : ℝ) 1, S u ≤ U u)
    (hS_compact_props : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      ContinuousOn S (Icc a b) ∧
      ∀ u₀ u : ℝ, u₀ ∈ Icc a b → u ∈ Icc a b →
        S u - S u₀ = ∫ x in u₀..u, G x (S x)) :
    IsPhasePlaneSpeed G S := by
  have hS_cont_Ioo : ContinuousOn S (Ioo 0 1) := fun u hu ↦ by
    let a : ℝ := u / 2
    let b : ℝ := (u + 1) / 2
    have ha : 0 < a := by dsimp [a]; linarith [hu.1]
    have hab : a < b := by dsimp [a, b]; linarith [hu.1, hu.2]
    have hb : b < 1 := by dsimp [b]; linarith [hu.2]
    have hu_ab : u ∈ Icc a b := ⟨by dsimp [a]; linarith [hu.1], by dsimp [b]; linarith [hu.2]⟩
    have ha_lt_u : a < u := by dsimp [a]; linarith [hu.1]
    have hu_lt_b : u < b := by dsimp [b]; linarith [hu.2]
    exact ((hS_compact_props a b ha hab hb).1 u hu_ab).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ha_lt_u hu_lt_b) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have hS_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt S (G u (S u)) u := fun u hu ↦ by
    let a : ℝ := u / 2
    let b : ℝ := (u + 1) / 2
    have ha : 0 < a := by dsimp [a]; linarith [hu.1]
    have hab : a < b := by dsimp [a, b]; linarith [hu.1, hu.2]
    have hb : b < 1 := by dsimp [b]; linarith [hu.2]
    have ha_lt_u : a < u := by dsimp [a]; linarith [hu.1]
    have hu_lt_b : u < b := by dsimp [b]; linarith [hu.2]
    obtain ⟨hcont_ab, hint_eq⟩ := hS_compact_props a b ha hab hb
    have hIcc_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have hGS_cont : ContinuousOn (fun x ↦ G x (S x)) (Icc a b) :=
      hG_cont.comp (continuousOn_id.prodMk hcont_ab)
        fun x hx ↦ ⟨hIcc_Ioo hx, hS_pos x (hIcc_Ioo hx)⟩
    have hGS_nhds : ContinuousAt (fun x ↦ G x (S x)) u :=
      (hGS_cont u ⟨ha_lt_u.le, hu_lt_b.le⟩).continuousAt
        (Filter.mem_of_superset (Ioo_mem_nhds ha_lt_u hu_lt_b) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hprim := intervalIntegral.integral_hasDerivAt_right
      ((hGS_cont.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩
        ⟨ha_lt_u.le, hu_lt_b.le⟩)).intervalIntegrable)
      ((hGS_cont.mono (Ioo_subset_Icc_self)).stronglyMeasurableAtFilter isOpen_Ioo u
        ⟨ha_lt_u, hu_lt_b⟩)
      hGS_nhds
    have hev : (fun r ↦ S a + ∫ x in a..r, G x (S x)) =ᶠ[𝓝 u] S := by
      filter_upwards [Ioo_mem_nhds ha_lt_u hu_lt_b] with r hr
      have := hint_eq a r ⟨le_rfl, hab.le⟩ ⟨hr.1.le, hr.2.le⟩
      linarith
    exact ((hasDerivAt_const u (S a)).add hprim).congr_of_eventuallyEq hev.symm
      |>.congr_deriv (by ring)
  have hS_diff : DifferentiableOn ℝ S (Ioo 0 1) := fun u hu ↦
    (hS_deriv u hu).differentiableAt.differentiableWithinAt
  have hS_deriv_eq : ∀ u ∈ Ioo (0 : ℝ) 1, deriv S u = G u (S u) := fun u hu ↦
    (hS_deriv u hu).deriv
  have hS_deriv_cont : ContinuousOn (deriv S) (Ioo 0 1) := by
    refine (hG_cont.comp (continuousOn_id.prodMk hS_cont_Ioo)
      fun u hu ↦ ⟨hu, hS_pos u hu⟩).congr ?_
    intro u hu; exact hS_deriv_eq u hu
  have hS_cont_Icc : ContinuousOn S (Icc 0 1) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [ContinuousWithinAt, hS_zero.1, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hU_cont 0 ⟨le_rfl, zero_le_one⟩) ε hε
      refine ⟨min δ 1, lt_min hδ_pos one_pos, fun v hv hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · simpa [hS_zero.1] using hε
      · rcases eq_or_lt_of_le hv.2 with rfl | hv1
        · simpa [hS_zero.2] using hε
        · have hUv : |U v - U 0| < ε :=
            hδ hv (by simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _))
          rw [hU0, sub_zero] at hUv
          have hSv_pos : 0 < S v := hS_pos v ⟨hv0, hv1⟩
          have hSv_le : S v ≤ U v := hS_le_U v ⟨hv0, hv1⟩
          rw [abs_of_pos hSv_pos]
          rw [abs_of_nonneg (hSv_pos.le.trans hSv_le)] at hUv
          exact hSv_le.trans_lt hUv
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [ContinuousWithinAt, hS_zero.2, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.tendsto_nhdsWithin_nhds.mp (hU_cont 1 ⟨zero_le_one, le_rfl⟩) ε hε
        refine ⟨min δ 1, lt_min hδ_pos one_pos, fun v hv hdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at ⊢
        rcases eq_or_lt_of_le hv.1 with rfl | hv0
        · simpa [hS_zero.1] using hε
        · rcases eq_or_lt_of_le hv.2 with rfl | hv1
          · simpa [hS_zero.2] using hε
          · have hUv : |U v - U 1| < ε := hδ hv (lt_of_lt_of_le hdist (min_le_left _ _))
            rw [hU1, sub_zero] at hUv
            have hSv_pos : 0 < S v := hS_pos v ⟨hv0, hv1⟩
            have hSv_le : S v ≤ U v := hS_le_U v ⟨hv0, hv1⟩
            rw [abs_of_pos hSv_pos]
            rw [abs_of_nonneg (hSv_pos.le.trans hSv_le)] at hUv
            exact hSv_le.trans_lt hUv
      · exact (hS_cont_Ioo u ⟨hu0, hu1⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hu0 hu1))
  exact isPhasePlaneSpeed_iff.mpr
    ⟨hS_cont_Icc, hS_zero.1, hS_zero.2, hS_pos, hS_diff, hS_deriv_cont, hS_deriv_eq⟩

private lemma isPhasePlaneSpeed_of_pointwise_limit {G_seq : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {S_seq : ℕ → ℝ → ℝ} {S m U : ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hG_conv : ∀ K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), IsCompact K →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ K, |G_seq n p.1 p.2 - G p.1 p.2| < ε)
    (hS_sol : ∀ n : ℕ, ContinuousOn (S_seq n) (Ioo 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 < S_seq n u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (S_seq n) (G_seq n u (S_seq n u)) u))
    (hm_cont : ContinuousOn m (Ioo 0 1)) (hm_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < m u)
    (hU_cont : ContinuousOn U (Icc 0 1)) (hU0 : U 0 = 0) (hU1 : U 1 = 0)
    (hsandwich : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, m u ≤ S_seq n u ∧ S_seq n u ≤ U u)
    (hS_zero : S 0 = 0 ∧ S 1 = 0)
    (hS_lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ S_seq n u) atTop (𝓝 (S u))) :
    IsPhasePlaneSpeed G S := by
  have hS_bounds : ∀ u ∈ Ioo (0 : ℝ) 1, m u ≤ S u ∧ S u ≤ U u := fun u hu ↦
    ⟨ge_of_tendsto (hS_lim u hu) (Eventually.of_forall fun n ↦ (hsandwich n u hu).1),
     le_of_tendsto (hS_lim u hu) (Eventually.of_forall fun n ↦ (hsandwich n u hu).2)⟩
  refine isPhasePlaneSpeed_of_compact_int_eq hG_cont hU_cont hU0 hU1 hS_zero
    (fun u hu ↦ (hm_pos u hu).trans_le (hS_bounds u hu).1)
    (fun u hu ↦ (hS_bounds u hu).2) fun a b ha hab hb ↦ ?_
  have hIcc_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) (hm_cont.mono hIcc_Ioo)
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
      (hU_cont.mono (hIcc_Ioo.trans Ioo_subset_Icc_self))
  refine limit_ode_on_compact ha hab hb hG_cont hG_conv (hm_pos u_min (hIcc_Ioo hu_min_mem))
    ((hsandwich 0 u_min (hIcc_Ioo hu_min_mem)).1.trans
      ((hsandwich 0 u_min (hIcc_Ioo hu_min_mem)).2.trans (hu_max hu_min_mem)))
    (N₀ := 0) (fun n _ ↦ ⟨(hS_sol n).1.mono hIcc_Ioo,
      fun u hu ↦ ⟨(hu_min hu).trans (hsandwich n u (hIcc_Ioo hu)).1,
        (hsandwich n u (hIcc_Ioo hu)).2.trans (hu_max hu)⟩,
      fun u hu ↦ (hS_sol n).2.2 u (hIcc_Ioo (Ioo_subset_Icc_self hu))⟩)
    (fun u hu ↦ hS_lim u (hIcc_Ioo hu))

/-- **Monotone limit of phase-plane solutions**: if `S_n` is a monotone (or antitone) sequence of
continuous `C¹(0, 1)` solutions of `S'_n(u) = G_n(u, S_n(u))` sandwiched between a continuous
strictly positive lower envelope `m > 0` on `(0, 1)` and a continuous upper envelope `U` on `[0, 1]`
vanishing at `0` and `1`, and `G_n → G` uniformly on compact subsets of `(0, 1) × (0, ∞)`, then
`S_n` converges pointwise on `(0, 1)` to a phase-plane speed profile `S` satisfying
`ODE.IsPhasePlaneSpeed G S`. -/
theorem exists_isPhasePlaneSpeed_of_monotone_seq
    {G_seq : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S_seq : ℕ → ℝ → ℝ}
    {m U : ℝ → ℝ} (hm_mono : Monotone (fun n ↦ S_seq n) ∨ Antitone (fun n ↦ S_seq n))
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hG_conv : ∀ K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ), IsCompact K →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ K, |G_seq n p.1 p.2 - G p.1 p.2| < ε)
    (hS_sol : ∀ n : ℕ, ContinuousOn (S_seq n) (Ioo 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, 0 < S_seq n u) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (S_seq n) (G_seq n u (S_seq n u)) u))
    (hm_cont : ContinuousOn m (Ioo 0 1)) (hm_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < m u)
    (hU_cont : ContinuousOn U (Icc 0 1)) (hU0 : U 0 = 0) (hU1 : U 1 = 0)
    (hsandwich : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, m u ≤ S_seq n u ∧ S_seq n u ≤ U u) :
    ∃ S : ℝ → ℝ, IsPhasePlaneSpeed G S ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ S_seq n u) atTop (𝓝 (S u))) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, m u ≤ S u ∧ S u ≤ U u) := by
  let S : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then limUnder atTop (fun n ↦ S_seq n u) else 0
  have hS_lim : ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦ S_seq n u) atTop (𝓝 (S u)) := fun u hu ↦ by
    simp only [S, hu, ↓reduceIte]
    rcases hm_mono with hmono | hanti
    · have ht : Tendsto (fun n ↦ S_seq n u) atTop (𝓝 (⨆ i, S_seq i u)) :=
        tendsto_atTop_ciSup (fun m n hmn ↦ hmono hmn u)
          ⟨U u, fun y ⟨n, hn⟩ ↦ hn ▸ (hsandwich n u hu).2⟩
      rw [ht.limUnder_eq]
      exact ht
    · have ht : Tendsto (fun n ↦ S_seq n u) atTop (𝓝 (⨅ i, S_seq i u)) :=
        tendsto_atTop_ciInf (fun m n hmn ↦ hanti hmn u)
          ⟨m u, fun y ⟨n, hn⟩ ↦ hn ▸ (hsandwich n u hu).1⟩
      rw [ht.limUnder_eq]
      exact ht
  have hS_zero : S 0 = 0 ∧ S 1 = 0 := ⟨by simp [S], by simp [S]⟩
  have hS_speed := isPhasePlaneSpeed_of_pointwise_limit hG_cont hG_conv hS_sol hm_cont hm_pos
    hU_cont hU0 hU1 hsandwich hS_zero hS_lim
  refine ⟨S, hS_speed, hS_lim, fun u hu ↦ ?_⟩
  exact ⟨ge_of_tendsto (hS_lim u hu) (Eventually.of_forall fun n ↦ (hsandwich n u hu).1),
         le_of_tendsto (hS_lim u hu) (Eventually.of_forall fun n ↦ (hsandwich n u hu).2)⟩

/-- **Automatic linear endpoint bound**: any phase-plane speed profile `S` for `G` satisfying
an upper slope bound `G(u, s) ≤ A` and a singular lower slope bound
`-B - C (1 - u) / s ≤ G(u, s)` (`0 ≤ C`) automatically satisfies the linear boundary envelope
`S(u) ≤ L min(u, 1 - u)` on `(0, 1)`. -/
theorem linear_bound_of_isPhasePlaneSpeed {G : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {A B C : ℝ}
    (hC : 0 ≤ C)
    (hG_up : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s > 0, G u s ≤ A)
    (hG_lo : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s > 0, -B - C * (1 - u) / s ≤ G u s)
    (hS : IsPhasePlaneSpeed G S) :
    ∃ L > 0, ∀ u ∈ Ioo (0 : ℝ) 1, S u ≤ L * min u (1 - u) := by
  let L : ℝ := max (max A 1) ((B + Real.sqrt (B ^ 2 + 4 * C)) / 2 + 1)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one
    ((le_max_right A 1).trans (le_max_left _ _))
  refine ⟨L, hL_pos, fun u hu ↦ ?_⟩
  have h_left : S u ≤ L * u := by
    have hlim : ∀ ε ∈ Ioo (0 : ℝ) u, S u - S ε ≤ L * (u - ε) :=
      fun (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) u) ↦ by
      have hIcc : Icc ε u ⊆ Icc 0 1 := fun x hx ↦
        ⟨hε.1.le.trans hx.1, hx.2.trans hu.2.le⟩
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope S hε.2 (hS.continuousOn.mono hIcc)
        fun (x : ℝ) (hx : x ∈ Ioo ε u) ↦
          (hS.differentiableOn.differentiableAt
            (Ioo_mem_nhds (hε.1.trans hx.1) (hx.2.trans hu.2))).differentiableWithinAt
      have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) 1 :=
        ⟨hε.1.trans hξ.1, hξ.2.trans hu.2⟩
      have hslope_le : deriv S ξ ≤ L := by
        rw [hS.deriv_eq hξ_Ioo]
        exact (hG_up ξ hξ_Ioo (S ξ) (hS.pos hξ_Ioo)).trans
          ((le_max_left A 1).trans (le_max_left _ _))
      have h2 : (S u - S ε) / (u - ε) ≤ L := hmvt ▸ hslope_le
      exact (div_le_iff₀ (sub_pos.mpr hε.2)).mp h2
    have hmem : Icc 0 1 ∈ 𝓝[Ioo (0 : ℝ) u] 0 := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hu.1]
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hu.1)
        fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hu.2.le⟩
    have hcont0 : ContinuousWithinAt (fun ε : ℝ ↦ S u - S ε) (Ioo 0 u) 0 :=
      continuousWithinAt_const.sub
        ((hS.continuousOn 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hmem)
    have hcont1 : ContinuousWithinAt (fun ε : ℝ ↦ L * (u - ε)) (Ioo 0 u) 0 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
    have hnhds : (𝓝[Ioo (0 : ℝ) u] 0).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hu.1]
      infer_instance
    have hle := le_of_tendsto_of_tendsto hcont0 hcont1
      (eventually_nhdsWithin_of_forall fun ε hε ↦ hlim ε hε)
    simpa [hS.zero_left] using hle
  have h_right : S u ≤ L * (1 - u) := by
    have hquad : 0 < L ^ 2 - B * L - C := by
      let r₁ : ℝ := (B + Real.sqrt (B ^ 2 + 4 * C)) / 2
      have hdisc_nn : 0 ≤ B ^ 2 + 4 * C := by positivity
      have hr₁_sq : r₁ ^ 2 - B * r₁ - C = 0 := by
        dsimp [r₁]
        have hsq : Real.sqrt (B ^ 2 + 4 * C) ^ 2 = B ^ 2 + 4 * C := Real.sq_sqrt hdisc_nn
        nlinarith [hsq]
      have hr₁_ge : B ≤ 2 * r₁ := by
        dsimp [r₁]; linarith [Real.sqrt_nonneg (B ^ 2 + 4 * C)]
      have hL_gt : r₁ < L := by
        have : r₁ + 1 ≤ L := le_max_right _ _
        linarith
      nlinarith [hr₁_sq, hr₁_ge, hL_gt]
    by_contra hgt
    push Not at hgt
    let W : Set ℝ := {x ∈ Icc u 1 | S x ≤ L * (1 - x)}
    have hW_ne : W.Nonempty := ⟨1, ⟨hu.2.le, le_rfl⟩, by simp [hS.zero_right]⟩
    have hW_bdd : BddBelow W := ⟨u, fun x hx ↦ hx.1.1⟩
    let x₀ : ℝ := sInf W
    have hx₀_mem : x₀ ∈ Icc u 1 :=
      ⟨le_csInf hW_ne fun x hx ↦ hx.1.1,
        csInf_le hW_bdd ⟨⟨hu.2.le, le_rfl⟩, by simp [hS.zero_right]⟩⟩
    have hx₀_le : S x₀ ≤ L * (1 - x₀) := by
      have hW_closed : IsClosed W := by
        have hcont_sub : ContinuousOn (fun x ↦ S x - L * (1 - x)) (Icc u 1) :=
          (hS.continuousOn.mono fun x hx ↦ ⟨hu.1.le.trans (And.left hx), And.right hx⟩).sub
            (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
        have hW_eq : W = Icc u 1 ∩ {x | S x - L * (1 - x) ≤ 0} := by
          ext x; simp [W]
        rw [hW_eq]
        exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact (hW_closed.csInf_mem hW_ne hW_bdd).2
    have hu_lt_x₀ : u < x₀ := lt_of_le_of_ne hx₀_mem.1 fun h ↦ by
      rw [← h] at hx₀_le; linarith
    have hgt_Ioo : ∀ x ∈ Ioo u x₀, L * (1 - x) < S x := fun x hx ↦ by
      by_contra hle; push Not at hle
      exact (not_le_of_gt hx.2) (csInf_le hW_bdd ⟨⟨hx.1.le, hx.2.le.trans hx₀_mem.2⟩, hle⟩)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope S hu_lt_x₀
      (hS.continuousOn.mono fun x hx ↦
        ⟨hu.1.le.trans (And.left hx), (And.right hx).trans hx₀_mem.2⟩)
      fun (x : ℝ) (hx : x ∈ Ioo u x₀) ↦
        (hS.differentiableOn.differentiableAt
          (Ioo_mem_nhds (hu.1.trans hx.1) (lt_of_lt_of_le hx.2 hx₀_mem.2))).differentiableWithinAt
    have hξ_Ioo : ξ ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu.1.trans hξ.1, lt_of_lt_of_le hξ.2 hx₀_mem.2⟩
    have hslope_lt : deriv S ξ < -L := by
      have hx0_pos : 0 < x₀ - u := sub_pos.mpr hu_lt_x₀
      have h1 : S x₀ - S u < L * (1 - x₀) - L * (1 - u) := by linarith
      have h2 : (S x₀ - S u) / (x₀ - u) < -L :=
        (div_lt_iff₀ hx0_pos).mpr (by nlinarith)
      linarith
    have hG_gt : -L < deriv S ξ := by
      rw [hS.deriv_eq hξ_Ioo]
      have hSξ_gt : L * (1 - ξ) < S ξ := hgt_Ioo ξ hξ
      have hC_bound : C * (1 - ξ) / S ξ ≤ C / L := by
        rcases eq_or_lt_of_le hC with rfl | hC_pos
        · simp
        · have h1 : C * (1 - ξ) / S ξ < C * (1 - ξ) / (L * (1 - ξ)) :=
            div_lt_div_of_pos_left (mul_pos hC_pos (sub_pos.mpr hξ_Ioo.2))
              (mul_pos hL_pos (sub_pos.mpr hξ_Ioo.2)) hSξ_gt
          have h2 : C * (1 - ξ) / (L * (1 - ξ)) = C / L := by
            field_simp [hL_pos.ne', (sub_pos.mpr hξ_Ioo.2).ne']
          linarith
      have hG1 : -B - C / L ≤ G ξ (S ξ) := by linarith [hG_lo ξ hξ_Ioo (S ξ) (hS.pos hξ_Ioo)]
      have hmul_gt : L * (-L) < L * (-B - C / L) := by
        have hid : L * (-B - C / L) = -B * L - C := by field_simp [hL_pos.ne']
        nlinarith
      have hneg_lt : -L < -B - C / L := by nlinarith
      linarith
    linarith
  rw [mul_min_of_nonneg _ _ hL_pos.le]
  exact le_min h_left h_right

/-- **Subsolution existence for first-order phase-plane ODEs** (Malaguti--Marcelli): if
`G : ℝ → ℝ → ℝ` is continuous on `(0, 1) × (0, ∞)`, locally Lipschitz in `s` on every compact
rectangle `[a, b] × [ε, M] ⊂ (0, 1) × (0, ∞)`, and singularly repulsive near `s = 0`
(`G(u, s) ≤ -c / s`), then any positive `C([0, 1]) ∩ C¹(0, 1)` subsolution `S̄` satisfying
`S̄(0) = S̄(1) = 0` and `S̄'(u) ≤ G(u, S̄(u))` on `(0, 1)` dominates a phase-plane speed profile `S`
satisfying `ODE.IsPhasePlaneSpeed G S` and `S ≤ S̄` on `[0, 1]`. -/
theorem exists_isPhasePlaneSpeed_of_subsolution {G : ℝ → ℝ → ℝ} {Sbar : ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hG_locLip : ∀ a' b' ε M : ℝ, 0 < a' → a' < b' → b' < 1 → 0 < ε → ε ≤ M →
      ∃ L : ℝ≥0, ∀ u ∈ Icc a' b', ∀ s₁ ∈ Icc ε M, ∀ s₂ ∈ Icc ε M,
        |G u s₁ - G u s₂| ≤ L * |s₁ - s₂|)
    (hG_repel : ∀ a' b' : ℝ, 0 < a' → a' < b' → b' < 1 →
      ∃ ε > 0, ∃ c > 0, ∀ u ∈ Icc a' b', ∀ s ∈ Ioc (0 : ℝ) ε, G u s ≤ -c / s)
    (hSbar_cont : ContinuousOn Sbar (Icc 0 1))
    (hSbar0 : Sbar 0 = 0) (hSbar1 : Sbar 1 = 0)
    (hSbar_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < Sbar u)
    (hSbar_diff : DifferentiableOn ℝ Sbar (Ioo 0 1))
    (hSbar_sub : ∀ u ∈ Ioo (0 : ℝ) 1, deriv Sbar u ≤ G u (Sbar u)) :
    ∃ S : ℝ → ℝ, IsPhasePlaneSpeed G S ∧ ∀ u ∈ Icc 0 1, S u ≤ Sbar u := by
  let a_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4)
  let b_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 4)
  have ha_pos : ∀ n : ℕ, 0 < a_seq n := fun n ↦ by positivity
  have hb_lt : ∀ n : ℕ, b_seq n < 1 := fun n ↦ by dsimp [b_seq]; linarith [ha_pos n]
  have hab_lt : ∀ n : ℕ, a_seq n < b_seq n := fun n ↦ by
    dsimp [a_seq, b_seq]
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have ha_anti : ∀ n : ℕ, a_seq (n + 1) ≤ a_seq n := fun n ↦ by
    dsimp [a_seq]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hb_mono : ∀ n : ℕ, b_seq n ≤ b_seq (n + 1) := fun n ↦ by
    dsimp [b_seq]; linarith [ha_anti n]
  have hsol_n : ∀ n : ℕ, ∃ γ : ℝ → ℝ,
      ContinuousOn γ (Icc (a_seq n) (b_seq n)) ∧ γ (b_seq n) = Sbar (b_seq n) ∧
      (∀ u ∈ Icc (a_seq n) (b_seq n), 0 < γ u ∧ γ u ≤ Sbar u) ∧
      ∀ u ∈ Ioo (a_seq n) (b_seq n), HasDerivAt γ (G u (γ u)) u := fun n ↦
    exists_backward_sol_on_Icc (ha_pos n) (hab_lt n) (hb_lt n)
      hG_cont hG_locLip hG_repel hSbar_cont hSbar_pos hSbar_diff hSbar_sub
  choose γ hγ_cont hγ_right hγ_bd hγ_d using hsol_n
  have hγ_anti : ∀ n : ℕ, ∀ u ∈ Icc (a_seq n) (b_seq n), γ (n + 1) u ≤ γ n u := by
    intro n u hu
    have hsub : Icc (a_seq n) (b_seq n) ⊆ Icc (a_seq (n + 1)) (b_seq (n + 1)) := fun x hx ↦
      ⟨(ha_anti n).trans hx.1, hx.2.trans (hb_mono n)⟩
    refine eqOn_Icc_of_right_eq (ha_pos n) (hab_lt n) (hb_lt n) hG_locLip
      ((hγ_cont (n + 1)).mono hsub) (hγ_cont n)
      (fun x hx ↦ (hγ_bd (n + 1) x (hsub hx)).1) (fun x hx ↦ (hγ_bd n x hx).1)
      (fun x hx ↦ hγ_d (n + 1) x ⟨(ha_anti n).trans_lt hx.1, hx.2.trans_le (hb_mono n)⟩)
      (fun x hx ↦ hγ_d n x hx) ?_ u hu
    rw [hγ_right n]
    exact (hγ_bd (n + 1) (b_seq n) (hsub ⟨(hab_lt n).le, le_rfl⟩)).2
  have hcover : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N, u ∈ Ioo (a_seq n) (b_seq n) := by
    intro u hu
    obtain ⟨Na, hNa⟩ := exists_nat_gt (1 / u)
    obtain ⟨Nb, hNb⟩ := exists_nat_gt (1 / (1 - u))
    refine ⟨max Na Nb, fun n hn ↦ ?_⟩
    have hn_a : 1 / u < (n : ℝ) + 4 := by
      have : (Na : ℝ) ≤ n := by exact_mod_cast (le_max_left Na Nb).trans hn
      linarith
    have hn_b : 1 / (1 - u) < (n : ℝ) + 4 := by
      have : (Nb : ℝ) ≤ n := by exact_mod_cast (le_max_right Na Nb).trans hn
      linarith
    have ha_lt : a_seq n < u := by
      dsimp [a_seq]
      rw [one_div_lt (by positivity) hu.1]
      exact hn_a
    have hb_gt : u < b_seq n := by
      dsimp [b_seq]
      have h1 : 1 / ((n : ℝ) + 4) < 1 - u := by
        rw [one_div_lt (by positivity) (sub_pos.mpr hu.2)]
        exact hn_b
      linarith
    exact ⟨ha_lt, hb_gt⟩
  have hlower : ∀ k : ℕ, ∃ δ > 0, ∀ n ≥ k + 1,
      ∀ u ∈ Icc (a_seq k) (b_seq k), δ ≤ γ n u := by
    intro k
    have hk_sub : ∀ n ≥ k + 1, Icc (a_seq (k + 1)) (b_seq (k + 1)) ⊆ Icc (a_seq n) (b_seq n) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact Subset.rfl
      | succ m hm ih =>
        exact ih.trans fun x hx ↦ ⟨(ha_anti m).trans hx.1, hx.2.trans (hb_mono m)⟩
    have hb_lt_next : b_seq k < b_seq (k + 1) := by
      dsimp [b_seq]
      have hcast : ((k + 1 : ℕ) : ℝ) + 4 = (k : ℝ) + 5 := by push_cast; ring
      have hlt : (1 : ℝ) / ((k : ℝ) + 5) < 1 / ((k : ℝ) + 4) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      rw [hcast]
      linarith
    have ha_lt_eq : a_seq (k + 1) < a_seq k := by
      dsimp [a_seq]
      have hcast : ((k + 1 : ℕ) : ℝ) + 4 = (k : ℝ) + 5 := by push_cast; ring
      have hlt : (1 : ℝ) / ((k : ℝ) + 5) < 1 / ((k : ℝ) + 4) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      rw [hcast]
      exact hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := uniform_pos_lower_bound_of_repel
      (ha_pos (k + 1)) (ha_lt_eq.trans (hab_lt k)) hb_lt_next (hb_lt (k + 1)) hG_repel
    refine ⟨δ, hδ_pos, fun n hn u hu ↦ ?_⟩
    have h_an : a_seq n ≤ a_seq (k + 1) := (hk_sub n hn ⟨le_rfl, (hab_lt (k + 1)).le⟩).1
    have h_bn : b_seq (k + 1) ≤ b_seq n := (hk_sub n hn ⟨(hab_lt (k + 1)).le, le_rfl⟩).2
    exact hδ (γ n) ((hγ_cont n).mono (hk_sub n hn))
      (fun x hx ↦ (hγ_bd n x (hk_sub n hn hx)).1)
      (fun x hx ↦ hγ_d n x ⟨h_an.trans_lt (And.left hx), (And.right hx).trans_le h_bn⟩)
      u ⟨ha_lt_eq.le.trans hu.1, hu.2⟩
  let S : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then
    sInf {y : ℝ | ∃ n : ℕ, u ∈ Icc (a_seq n) (b_seq n) ∧ y = γ n u} else 0
  have hS_lim : ∀ u ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ γ n u) atTop (𝓝 (S u)) := fun u hu ↦ by
    obtain ⟨N₀, hN₀⟩ := hcover u hu
    have hset_ne : {y : ℝ | ∃ n : ℕ, u ∈ Icc (a_seq n) (b_seq n) ∧ y = γ n u}.Nonempty :=
      ⟨γ N₀ u, N₀, Ioo_subset_Icc_self (hN₀ N₀ le_rfl), rfl⟩
    have hset_bdd : BddBelow {y : ℝ | ∃ n : ℕ, u ∈ Icc (a_seq n) (b_seq n) ∧ y = γ n u} :=
      ⟨0, fun _ ⟨n, hn, hy⟩ ↦ hy ▸ (hγ_bd n u hn).1.le⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_inf : S u < S u + ε := lt_add_of_pos_right _ hε
    simp only [S, hu, ↓reduceIte] at hlt_inf ⊢
    obtain ⟨y₀, ⟨n₀, hn₀_mem, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt hset_ne hlt_inf
    refine ⟨max N₀ n₀, fun n hn ↦ ?_⟩
    have hn₀_n : n₀ ≤ n := (le_max_right N₀ n₀).trans hn
    have hmono_le : γ n u ≤ γ n₀ u := by
      clear hy₀_lt hlt_inf hε hN₀ N₀ hn
      induction n, hn₀_n using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have hu_m : u ∈ Icc (a_seq m) (b_seq m) := by
          clear ih
          induction m, hm using Nat.le_induction with
          | base => exact hn₀_mem
          | succ r _ ihr => exact ⟨(ha_anti r).trans ihr.1, ihr.2.trans (hb_mono r)⟩
        exact (hγ_anti m u hu_m).trans ih
    have hinf_le : sInf {y : ℝ | ∃ m : ℕ, u ∈ Icc (a_seq m) (b_seq m) ∧ y = γ m u} ≤ γ n u :=
      csInf_le hset_bdd ⟨n, Ioo_subset_Icc_self (hN₀ n ((le_max_left N₀ n₀).trans hn)), rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hinf_le)]
    linarith
  have hS_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < S u := fun u hu ↦ by
    obtain ⟨N₀, hN₀⟩ := hcover u hu
    obtain ⟨δ, hδ_pos, hδ⟩ := hlower N₀
    have hge : δ ≤ S u := ge_of_tendsto (hS_lim u hu)
      (eventually_atTop.mpr ⟨N₀ + 1, fun n hn ↦
        hδ n hn u (Ioo_subset_Icc_self (hN₀ N₀ le_rfl))⟩)
    exact hδ_pos.trans_le hge
  have hS_le_bar : ∀ u ∈ Icc (0 : ℝ) 1, S u ≤ Sbar u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp [S, hSbar0]
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simp [S, hSbar1]
      · obtain ⟨N₀, hN₀⟩ := hcover u ⟨hu0, hu1⟩
        exact le_of_tendsto (hS_lim u ⟨hu0, hu1⟩)
          (eventually_atTop.mpr ⟨N₀, fun n hn ↦ (hγ_bd n u (Ioo_subset_Icc_self (hN₀ n hn))).2⟩)
  have hS_speed : IsPhasePlaneSpeed G S := by
    refine isPhasePlaneSpeed_of_compact_int_eq hG_cont hSbar_cont hSbar0 hSbar1
      ⟨by simp [S], by simp [S]⟩ hS_pos (fun u hu ↦ hS_le_bar u (Ioo_subset_Icc_self hu)) ?_
    intro a b ha hab hb
    have hIcc_Ioo : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    obtain ⟨Na, hNa⟩ := hcover a ⟨ha, hab.trans hb⟩
    obtain ⟨Nb, hNb⟩ := hcover b ⟨ha.trans hab, hb⟩
    let k : ℕ := max Na Nb
    have hab_sub_k : Icc a b ⊆ Ioo (a_seq k) (b_seq k) := fun x hx ↦
      ⟨(hNa k (le_max_left Na Nb)).1.trans_le hx.1, hx.2.trans_lt (hNb k (le_max_right Na Nb)).2⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hlower k
    obtain ⟨u_max, _, hu_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
        (hSbar_cont.mono (hIcc_Ioo.trans Ioo_subset_Icc_self))
    have hδ_le_M : δ ≤ Sbar u_max :=
      (hδ (k + 1) le_rfl a (Ioo_subset_Icc_self (hab_sub_k ⟨le_rfl, hab.le⟩))).trans
        ((hγ_bd (k + 1) a (by
          have hk_sub : Icc (a_seq k) (b_seq k) ⊆ Icc (a_seq (k + 1)) (b_seq (k + 1)) := fun x hx ↦
            ⟨(ha_anti k).trans hx.1, hx.2.trans (hb_mono k)⟩
          exact hk_sub (Ioo_subset_Icc_self (hab_sub_k ⟨le_rfl, hab.le⟩)))).2.trans
          (hu_max ⟨le_rfl, hab.le⟩))
    have ha_le_of_le : ∀ m ≥ k, a_seq m ≤ a_seq k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ r _ ih => exact (ha_anti r).trans ih
    have hb_ge_of_le : ∀ m ≥ k, b_seq k ≤ b_seq m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ r _ ih => exact ih.trans (hb_mono r)
    have hk_sub_n : ∀ n ≥ k + 1, Icc a b ⊆ Ioo (a_seq n) (b_seq n) := by
      intro n hn x hx
      have hkx := hab_sub_k hx
      have hk_le : k ≤ n := (Nat.le_succ k).trans hn
      exact ⟨(ha_le_of_le n hk_le).trans_lt hkx.1, hkx.2.trans_le (hb_ge_of_le n hk_le)⟩
    refine limit_ode_on_compact (G_seq := fun _ ↦ G) ha hab hb hG_cont
      (fun _ _ _ ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa using hε⟩)
      hδ_pos hδ_le_M (N₀ := k + 1) ?_ (fun u hu ↦ hS_lim u (hIcc_Ioo hu))
    intro n hn
    have hsub_icc : Icc a b ⊆ Icc (a_seq n) (b_seq n) := fun x hx ↦
      Ioo_subset_Icc_self (hk_sub_n n hn hx)
    refine ⟨(hγ_cont n).mono hsub_icc, fun u hu ↦ ?_, fun u hu ↦
      hγ_d n u (hk_sub_n n hn (Ioo_subset_Icc_self hu))⟩
    exact ⟨hδ n hn u (Ioo_subset_Icc_self (hab_sub_k hu)),
      (hγ_bd n u (hsub_icc hu)).2.trans (hu_max hu)⟩
  exact ⟨S, hS_speed, hS_le_bar⟩

end MonotoneAndSubsolution

/-! ### 3. Concrete Non-Vacuity Witness -/

section Witness

/-- **Concrete subsolution witness**: for the Fisher--KPP phase-plane ODE `G(u, s) = 2 - u(1-u)/s`
and the parabolic subsolution `S̄(u) = u(1 - u)`, `exists_isPhasePlaneSpeed_of_subsolution` yields
an actual `IsPhasePlaneSpeed G S` bounded above by `S̄`. -/
theorem exists_isPhasePlaneSpeed_fisher_witness :
    ∃ S : ℝ → ℝ,
      IsPhasePlaneSpeed (fun u s ↦ (2 * s - u * (1 - u)) / s) S ∧
      ∀ u ∈ Icc (0 : ℝ) 1, S u ≤ u * (1 - u) := by
  let G : ℝ → ℝ → ℝ := fun u s ↦ (2 * s - u * (1 - u)) / s
  let Sbar : ℝ → ℝ := fun u ↦ u * (1 - u)
  refine exists_isPhasePlaneSpeed_of_subsolution (G := G) (Sbar := Sbar) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_snd fun p hp ↦ hp.2.ne'
    exact (continuousOn_const.mul continuousOn_snd).sub
      (continuousOn_fst.mul (continuousOn_const.sub continuousOn_fst))
  · intro a' b' ε M ha' _ hb' hε _
    refine ⟨⟨(1 / (ε ^ 2)), by positivity⟩, fun u hu s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hs₁_pos : 0 < s₁ := hε.trans_le hs₁.1
    have hs₂_pos : 0 < s₂ := hε.trans_le hs₂.1
    have hdiff : G u s₁ - G u s₂ = u * (1 - u) * (s₁ - s₂) / (s₁ * s₂) := by
      dsimp [G]; field_simp [hs₁_pos.ne', hs₂_pos.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_mul]
    have hu_pos : 0 < u := ha'.trans_le hu.1
    have hu_lt : u < 1 := hu.2.trans_lt hb'
    have hu1 : |u| * |1 - u| ≤ 1 := by
      rw [abs_of_pos hu_pos, abs_of_pos (sub_pos.mpr hu_lt)]
      nlinarith
    have hden : ε ^ 2 ≤ |s₁ * s₂| := by
      rw [abs_of_pos (mul_pos hs₁_pos hs₂_pos)]
      nlinarith [hs₁.1, hs₂.1]
    have hinv : |u| * |1 - u| / |s₁ * s₂| ≤ 1 / ε ^ 2 := by
      rw [div_le_div_iff₀ (abs_pos.mpr (mul_pos hs₁_pos hs₂_pos).ne') (by positivity)]
      nlinarith [abs_pos.mpr (mul_pos hs₁_pos hs₂_pos).ne']
    calc |u| * |1 - u| * |s₁ - s₂| / |s₁ * s₂|
        = (|u| * |1 - u| / |s₁ * s₂|) * |s₁ - s₂| := by ring
      _ ≤ (1 / ε ^ 2) * |s₁ - s₂| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  · intro a' b' ha' hab' hb'
    let m₀ : ℝ := min (a' * (1 - a')) (b' * (1 - b'))
    have hm₀_pos : 0 < m₀ :=
      lt_min (mul_pos ha' (sub_pos.mpr (hab'.trans hb')))
        (mul_pos (ha'.trans hab') (sub_pos.mpr hb'))
    refine ⟨m₀ / 4, by positivity, m₀ / 2, by positivity, fun u hu s hs ↦ ?_⟩
    have hu_lb : m₀ ≤ u * (1 - u) := by
      have h1 : a' * (1 - a') ≤ u * (1 - u) ∨ b' * (1 - b') ≤ u * (1 - u) := by
        by_cases h : u ≤ 1 / 2
        · left; nlinarith [hu.1, hu.2, h, ha', hab', hb']
        · right; push Not at h; nlinarith [hu.1, hu.2, h, ha', hab', hb']
      rcases h1 with h1 | h1
      · exact (min_le_left _ _).trans h1
      · exact (min_le_right _ _).trans h1
    dsimp [G]
    rw [div_le_div_iff_of_pos_right hs.1]
    linarith [hs.2]
  · exact (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  · simp [Sbar]
  · simp [Sbar]
  · intro u hu; exact mul_pos hu.1 (sub_pos.mpr hu.2)
  · exact (differentiable_id.mul
      (differentiable_const (1 : ℝ) |>.sub differentiable_id)).differentiableOn
  · intro u hu
    have hd : HasDerivAt Sbar (1 - 2 * u) u := by
      have hd0 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - u) + u * (0 - 1)) u :=
        (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
      convert hd0 using 1; ring
    rw [hd.deriv]
    dsimp [G, Sbar]
    have hpos : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
    rw [le_div_iff₀ hpos]
    nlinarith [hu.1, hu.2]

end Witness

end ODE

