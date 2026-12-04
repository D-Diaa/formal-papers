/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Finite-Grid Gluing and Two-Dimensional Continuation for Nonlinear Goursat

This module packages the finite-grid rectangular gluing machinery used to extend a local `C^m`
solution of the planar nonlinear hyperbolic Goursat problem from a seed box around `(r₀, l₀)` first
horizontally across `[a, b]` and then vertically row-by-row across `[c, d]`.

## Main declarations

* `TauCeti.PDE.rectContinuation_extend_2d`: given a uniform local box solver, uniqueness on
  overlapping ball-enclosed rectangles, and uniform collar jet bounds, builds a `C^m` nonlinear
  Goursat solution on an open rectangle containing `[a, b] ×ˢ [c, d]`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section GridContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_glue {m : ℕ∞} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hu₁ : ContDiffOn ℝ m u₁ U₁) (hu₂ : ContDiffOn ℝ m u₂ U₂)
    (hinter : EqOn u₁ u₂ (U₁ ∩ U₂)) :
    let _ : DecidablePred (· ∈ U₁) := Classical.decPred _
    ContDiffOn ℝ m (fun p ↦ if p ∈ U₁ then u₁ p else u₂ p) (U₁ ∪ U₂) := by
  let _ : DecidablePred (· ∈ U₁) := Classical.decPred _
  let u : ℝ × ℝ → E := fun p ↦ if p ∈ U₁ then u₁ p else u₂ p
  have heq₁ : EqOn u u₁ U₁ := fun p hp ↦ by simp [u, hp]
  have heq₂ : EqOn u u₂ U₂ := fun p hp ↦ by
    by_cases hp1 : p ∈ U₁
    · simp [u, hp1, hinter ⟨hp1, hp⟩]
    · simp [u, hp1]
  dsimp only
  intro p hp
  rcases hp with hp1 | hp2
  · exact ((hu₁.congr heq₁).contDiffAt (hU₁.mem_nhds hp1)).contDiffWithinAt
  · exact ((hu₂.congr heq₂).contDiffAt (hU₂.mem_nhds hp2)).contDiffWithinAt

private def RectSol (m : ℕ∞) (H : ℝ × ℝ → E → E → E → E) (φ ψ : ℝ → E)
    (a b c d r₀ l₀ δ a' b' c' d' : ℝ) : Prop :=
  r₀ ∈ Ioo a' b' ∧ l₀ ∈ Ioo c' d' ∧
  a - δ ≤ a' ∧ b' ≤ b + δ ∧ c - δ ≤ c' ∧ d' ≤ d + δ ∧
  ∃ u : ℝ × ℝ → E,
    ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') ∧
    IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') ∧
    (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) ∧
    (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l)

private lemma rectSol_mono {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {a b c d r₀ l₀ δ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (h : RectSol m H φ ψ a b c d r₀ l₀ δ a₁ b₁ c₁ d₁)
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (hc : c₁ ≤ c₂) (hd : d₂ ≤ d₁)
    (hr₂ : r₀ ∈ Ioo a₂ b₂) (hl₂ : l₀ ∈ Ioo c₂ d₂) :
    RectSol m H φ ψ a b c d r₀ l₀ δ a₂ b₂ c₂ d₂ := by
  rcases h with ⟨_, _, ha₁, hb₁, hc₁, hd₁, u, hcm, hsol, hh, hv⟩
  have hI : Ioo a₂ b₂ ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo ha hb
  have hJ : Ioo c₂ d₂ ⊆ Ioo c₁ d₁ := Ioo_subset_Ioo hc hd
  exact ⟨hr₂, hl₂, ha₁.trans ha, hb.trans hb₁, hc₁.trans hc, hd.trans hd₁,
    u, hcm.mono (Set.prod_mono hI hJ), hsol.mono (Set.prod_mono hI hJ),
    fun r hr ↦ hh r (hI hr), fun l hl ↦ hv l (hJ hl)⟩

private lemma rectSol_uniq_open_rect {H : ℝ × ℝ → E → E → E → E}
    {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)} {ρ : ℝ}
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    {x₁ x₂ y₁ y₂ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx0 : x₀ ∈ Ioo x₁ x₂) (hy0 : y₀ ∈ Ioo y₁ y₂)
    (hsub1 : Ioo x₁ x₂ ×ˢ Ioo y₁ y₂ ⊆ U₁) (hsub2 : Ioo x₁ x₂ ×ˢ Ioo y₁ y₂ ⊆ U₂)
    (hu1 : IsNonlinearGoursatSolOn H u₁ U₁) (hu2 : IsNonlinearGoursatSolOn H u₂ U₂)
    (hK1 : ∀ p ∈ Ioo x₁ x₂ ×ˢ Ioo y₁ y₂,
      ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2))
    (hK2 : ∀ p ∈ Ioo x₁ x₂ ×ˢ Ioo y₁ y₂,
      ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ)
    (hhor : ∀ r ∈ Ioo x₁ x₂, u₁ (r, y₀) = u₂ (r, y₀))
    (hver : ∀ l ∈ Ioo y₁ y₂, u₁ (x₀, l) = u₂ (x₀, l)) :
    EqOn u₁ u₂ (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) := by
  intro p hp
  let Ix := Icc (min x₀ p.1) (max x₀ p.1)
  let Jy := Icc (min y₀ p.2) (max y₀ p.2)
  have hIx : Ix ⊆ Ioo x₁ x₂ := fun r hr ↦
    ⟨lt_of_lt_of_le (lt_min hx0.1 hp.1.1) hr.1, lt_of_le_of_lt hr.2 (max_lt hx0.2 hp.1.2)⟩
  have hJy : Jy ⊆ Ioo y₁ y₂ := fun l hl ↦
    ⟨lt_of_lt_of_le (lt_min hy0.1 hp.2.1) hl.1, lt_of_le_of_lt hl.2 (max_lt hy0.2 hp.2.2)⟩
  have hprod : Ix ×ˢ Jy ⊆ Ioo x₁ x₂ ×ˢ Ioo y₁ y₂ := Set.prod_mono hIx hJy
  have heq := huniq_ball hU₁ hU₂ ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_left _ _, le_max_left _ _⟩ (hprod.trans hsub1) (hprod.trans hsub2) hu1 hu2
    (fun q hq ↦ hK1 q (hprod hq)) (fun q hq ↦ hK2 q (hprod hq))
    (fun r hr ↦ hhor r (hIx hr)) (fun l hl ↦ hver l (hJy hl))
  exact heq ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩

private lemma rectSol_glue_two {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)} {a b c d r₀ l₀ δ ρ B_K' G_2 : ℝ}
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    (hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2)
    {a₁ b₁ c₁ d₁ x₀ y₀ r_box a_t b_t c_t d_t : ℝ} {u₁ u_box : ℝ × ℝ → E}
    (hr₁ : r₀ ∈ Ioo a₁ b₁) (hl₁ : l₀ ∈ Ioo c₁ d₁)
    (ha₁ : a - δ ≤ a₁) (hb₁ : b₁ ≤ b + δ) (hc₁ : c - δ ≤ c₁) (hd₁ : d₁ ≤ d + δ)
    (hu₁_cm : ContDiffOn ℝ m u₁ (Ioo a₁ b₁ ×ˢ Ioo c₁ d₁))
    (hu₁_sol : IsNonlinearGoursatSolOn H u₁ (Ioo a₁ b₁ ×ˢ Ioo c₁ d₁))
    (hu₁_h : ∀ r ∈ Ioo a₁ b₁, u₁ (r, l₀) = φ r) (hu₁_v : ∀ l ∈ Ioo c₁ d₁, u₁ (r₀, l) = ψ l)
    (hr_pos : 0 < r_box) (hx0 : x₀ ∈ Ioo a₁ b₁) (hy0 : y₀ ∈ Ioo c₁ d₁)
    (hub_cm : ContDiffOn ℝ m u_box
      (Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box)))
    (hub_sol : IsNonlinearGoursatSolOn H u_box
      (Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box)))
    (hub_ball : ∀ p ∈ Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box),
      ∃ z₀ ∈ R ×ˢ K_D, (p, u_box p, partialFst u_box p, partialSnd u_box p) ∈ Metric.ball z₀ ρ)
    (hhor : ∀ r ∈ Ioo (max a₁ (x₀ - r_box)) (min b₁ (x₀ + r_box)), u₁ (r, y₀) = u_box (r, y₀))
    (hver : ∀ l ∈ Ioo (max c₁ (y₀ - r_box)) (min d₁ (y₀ + r_box)), u₁ (x₀, l) = u_box (x₀, l))
    (htr_h : ∀ r ∈ Ioo a_t b_t, (r, l₀) ∈ Ioo a₁ b₁ ×ˢ Ioo c₁ d₁ ∨
      ((r, l₀) ∈ Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box) ∧
        u_box (r, l₀) = φ r))
    (htr_v : ∀ l ∈ Ioo c_t d_t, (r₀, l) ∈ Ioo a₁ b₁ ×ˢ Ioo c₁ d₁ ∨
      ((r₀, l) ∈ Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box) ∧
        u_box (r₀, l) = ψ l))
    (hrt : r₀ ∈ Ioo a_t b_t) (hlt : l₀ ∈ Ioo c_t d_t)
    (hat : a - δ ≤ a_t) (hbt : b_t ≤ b + δ) (hct : c - δ ≤ c_t) (hdt : d_t ≤ d + δ)
    (hcov : Ioo a_t b_t ×ˢ Ioo c_t d_t ⊆
      (Ioo a₁ b₁ ×ˢ Ioo c₁ d₁) ∪
        (Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box))) :
    RectSol m H φ ψ a b c d r₀ l₀ δ a_t b_t c_t d_t := by
  let U₁ := Ioo a₁ b₁ ×ˢ Ioo c₁ d₁
  let U₂ := Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box)
  have hU₁ : IsOpen U₁ := isOpen_Ioo.prod isOpen_Ioo
  have hU₂ : IsOpen U₂ := isOpen_Ioo.prod isOpen_Ioo
  have hIinter : U₁ ∩ U₂ =
      Ioo (max a₁ (x₀ - r_box)) (min b₁ (x₀ + r_box)) ×ˢ
        Ioo (max c₁ (y₀ - r_box)) (min d₁ (y₀ + r_box)) := by
    ext ⟨x, y⟩; simp [U₁, U₂, and_assoc, and_left_comm]
  have hinter : EqOn u₁ u_box (U₁ ∩ U₂) := by
    rw [hIinter]
    refine rectSol_uniq_open_rect huniq_ball hU₁ hU₂
      ⟨max_lt hx0.1 (by linarith only [hr_pos]), lt_min hx0.2 (by linarith only [hr_pos])⟩
      ⟨max_lt hy0.1 (by linarith only [hr_pos]), lt_min hy0.2 (by linarith only [hr_pos])⟩
      (hIinter ▸ inter_subset_left) (hIinter ▸ inter_subset_right) hu₁_sol hub_sol
      (fun p hp ↦ (hgood_collar hr₁ hl₁ ha₁ hb₁ hc₁ hd₁ hu₁_cm hu₁_sol hu₁_h hu₁_v p
        ((hIinter ▸ inter_subset_left) hp)).1)
      (fun p hp ↦ hub_ball p ((hIinter ▸ inter_subset_right) hp)) hhor hver
  let _ : DecidablePred (· ∈ U₁) := Classical.decPred _
  let u_g : ℝ × ℝ → E := fun p ↦ if p ∈ U₁ then u₁ p else u_box p
  have hu_g_cm : ContDiffOn ℝ m u_g (U₁ ∪ U₂) :=
    contDiffOn_glue hU₁ hU₂ hu₁_cm hub_cm hinter
  have hu_g_sol : IsNonlinearGoursatSolOn H u_g (U₁ ∪ U₂) :=
    IsNonlinearGoursatSolOn.glue hU₁ hU₂ hu₁_sol hub_sol hinter
  refine ⟨hrt, hlt, hat, hbt, hct, hdt, u_g, hu_g_cm.mono hcov, hu_g_sol.mono hcov,
    fun r hr ↦ ?_, fun l hl ↦ ?_⟩
  · rcases htr_h r hr with h1 | ⟨_, h2eq⟩
    · have h1' : (r, l₀) ∈ U₁ := h1
      simp only [u_g, h1', ↓reduceIte]; exact hu₁_h r h1.1
    · by_cases h1 : (r, l₀) ∈ U₁
      · simp only [u_g, h1, ↓reduceIte]; exact hu₁_h r h1.1
      · simp only [u_g, h1, ↓reduceIte]; exact h2eq
  · rcases htr_v l hl with h1 | ⟨_, h2eq⟩
    · have h1' : (r₀, l) ∈ U₁ := h1
      simp only [u_g, h1', ↓reduceIte]; exact hu₁_v l h1.2
    · by_cases h1 : (r₀, l) ∈ U₁
      · simp only [u_g, h1, ↓reduceIte]; exact hu₁_v l h1.2
      · simp only [u_g, h1, ↓reduceIte]; exact h2eq

private lemma rectSol_row_box_step {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {Ω : Set (ℝ × ℝ)} {I₀ J₀ : Set ℝ} {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {a b c d r₀ l₀ δ ρ B_K' G_2 L_trace : ℝ}
    (hρ : 0 < ρ) (hBK'_le_Lt : B_K' ≤ L_trace) (hG2_le_Lt : G_2 ≤ L_trace)
    (hcollar_Icc : ∀ {a' b' c' d' : ℝ},
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Icc a' b' ×ˢ Icc c' d' ⊆ Ω ∧ Icc a' b' ⊆ I₀ ∧ Icc c' d' ⊆ J₀)
    (hbox_solve : ∀ {p₀ : ℝ × ℝ} {I_c J_c : Set ℝ} {φ_c ψ_c : ℝ → E} {r_box : ℝ},
      0 < r_box → r_box ≤ δ →
      Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ Ω →
      IsOpen I_c → p₀.1 ∈ I_c → Icc (p₀.1 - r_box) (p₀.1 + r_box) ⊆ I_c →
      IsOpen J_c → p₀.2 ∈ J_c → Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ J_c →
      ContDiffOn ℝ m φ_c I_c → ContDiffOn ℝ m ψ_c J_c → φ_c p₀.1 = ψ_c p₀.2 →
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv φ_c r‖ ≤ L_trace) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace) →
      (∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace) →
      ∃ u : ℝ × ℝ → E,
        ContDiffOn ℝ m u (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        IsNonlinearGoursatSolOn H u
          (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        (∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
          ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ) ∧
        (∀ r ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box), u (r, p₀.2) = φ_c r) ∧
        (∀ l ∈ Ioo (p₀.2 - r_box) (p₀.2 + r_box), u (p₀.1, l) = ψ_c l))
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    (hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x₀ y₀ r_box a_t b_t c_t d_t : ℝ}
    (h1 : RectSol m H φ ψ a b c d r₀ l₀ δ a₁ b₁ c₁ d₁)
    (h2 : RectSol m H φ ψ a b c d r₀ l₀ δ a₂ b₂ c₂ d₂)
    (hr_pos : 0 < r_box) (hr_le : r_box ≤ δ)
    (hx01 : x₀ ∈ Ioo a₁ b₁) (hy01 : y₀ ∈ Ioo c₁ d₁)
    (hx02 : x₀ ∈ Ioo a₂ b₂) (hy02 : y₀ ∈ Ioo c₂ d₂)
    (hIx_sub : Icc (x₀ - r_box) (x₀ + r_box) ⊆ Ioo a₂ b₂)
    (hJy_sub : Icc (y₀ - r_box) (y₀ + r_box) ⊆ Ioo c₁ d₁)
    (hrt : r₀ ∈ Ioo a_t b_t) (hlt : l₀ ∈ Ioo c_t d_t)
    (hat : a - δ ≤ a_t) (hbt : b_t ≤ b + δ) (hct : c - δ ≤ c_t) (hdt : d_t ≤ d + δ)
    (hsub_x : Ioo a_t b_t ⊆ Ioo a₂ b₂) (hsub_y : Ioo c_t d_t ⊆ Ioo c₁ d₁)
    (hcov : Ioo a_t b_t ×ˢ Ioo c_t d_t ⊆
      (Ioo a₁ b₁ ×ˢ Ioo c₁ d₁) ∪ (Ioo a₂ b₂ ×ˢ Ioo c₂ d₂) ∪
        (Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box))) :
    RectSol m H φ ψ a b c d r₀ l₀ δ a_t b_t c_t d_t := by
  rcases h1 with ⟨hr₁, hl₁, ha₁, hb₁, hc₁, hd₁, u₁, hu₁_cm, hu₁_sol, hu₁_h, hu₁_v⟩
  rcases h2 with ⟨hr₂, hl₂, ha₂, hb₂, hc₂, hd₂, u₂, hu₂_cm, hu₂_sol, hu₂_h, hu₂_v⟩
  let U₁ := Ioo a₁ b₁ ×ˢ Ioo c₁ d₁
  let U₂ := Ioo a₂ b₂ ×ˢ Ioo c₂ d₂
  let U₃ := Ioo (x₀ - r_box) (x₀ + r_box) ×ˢ Ioo (y₀ - r_box) (y₀ + r_box)
  have hU₁ : IsOpen U₁ := isOpen_Ioo.prod isOpen_Ioo
  have hU₂ : IsOpen U₂ := isOpen_Ioo.prod isOpen_Ioo
  have hU₃ : IsOpen U₃ := isOpen_Ioo.prod isOpen_Ioo
  have hU12_eq : U₁ ∩ U₂ =
      Ioo (max a₁ a₂) (min b₁ b₂) ×ˢ Ioo (max c₁ c₂) (min d₁ d₂) := by
    ext ⟨x, y⟩; simp [U₁, U₂, and_assoc, and_left_comm]
  have h12 : EqOn u₁ u₂ (U₁ ∩ U₂) := by
    rw [hU12_eq]
    refine rectSol_uniq_open_rect huniq_ball hU₁ hU₂
      ⟨max_lt hr₁.1 hr₂.1, lt_min hr₁.2 hr₂.2⟩ ⟨max_lt hl₁.1 hl₂.1, lt_min hl₁.2 hl₂.2⟩
      (hU12_eq ▸ inter_subset_left) (hU12_eq ▸ inter_subset_right) hu₁_sol hu₂_sol
      (fun p hp ↦ (hgood_collar hr₁ hl₁ ha₁ hb₁ hc₁ hd₁ hu₁_cm hu₁_sol hu₁_h hu₁_v p
        ((hU12_eq ▸ inter_subset_left) hp)).1)
      (fun p hp ↦ by
        obtain ⟨z₀, hz0, hzb⟩ := (hgood_collar hr₂ hl₂ ha₂ hb₂ hc₂ hd₂ hu₂_cm hu₂_sol hu₂_h hu₂_v
          p ((hU12_eq ▸ inter_subset_right) hp)).1
        exact ⟨z₀, hz0, Metric.ball_subset_ball (by linarith only [hρ]) hzb⟩)
      (fun r hr ↦ by
        rw [hu₁_h r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩,
          hu₂_h r ⟨(le_max_right _ _).trans_lt hr.1, hr.2.trans_le (min_le_right _ _)⟩])
      (fun l hl ↦ by
        rw [hu₁_v l ⟨(le_max_left _ _).trans_lt hl.1, hl.2.trans_le (min_le_left _ _)⟩,
          hu₂_v l ⟨(le_max_right _ _).trans_lt hl.1, hl.2.trans_le (min_le_right _ _)⟩])
  have hbox_Om : Icc (x₀ - r_box) (x₀ + r_box) ×ˢ Icc (y₀ - r_box) (y₀ + r_box) ⊆ Ω :=
    (hcollar_Icc
      (ha₂.trans (hIx_sub ⟨le_rfl, by linarith only [hr_pos]⟩).1.le)
      ((hIx_sub ⟨by linarith only [hr_pos], le_rfl⟩).2.le.trans hb₂)
      (hc₁.trans (hJy_sub ⟨le_rfl, by linarith only [hr_pos]⟩).1.le)
      ((hJy_sub ⟨by linarith only [hr_pos], le_rfl⟩).2.le.trans hd₁)).1
  let φ_c : ℝ → E := fun r ↦ u₂ (r, y₀)
  let ψ_c : ℝ → E := fun l ↦ u₁ (x₀, l)
  have hφ_c : ContDiffOn ℝ m φ_c (Ioo a₂ b₂) :=
    hu₂_cm.comp (contDiffOn_id.prodMk contDiffOn_const) fun r hr ↦ ⟨hr, hy02⟩
  have hψ_c : ContDiffOn ℝ m ψ_c (Ioo c₁ d₁) :=
    hu₁_cm.comp (contDiffOn_const.prodMk contDiffOn_id) fun l hl ↦ ⟨hx01, hl⟩
  have hcmp : φ_c x₀ = ψ_c y₀ := (h12 ⟨⟨hx01, hy01⟩, ⟨hx02, hy02⟩⟩).symm
  have hfst_eq : deriv φ_c x₀ = partialFst u₁ (x₀, y₀) := by
    change partialFst u₂ (x₀, y₀) = partialFst u₁ (x₀, y₀)
    exact (partialFst_congrOn (hU₁.inter hU₂) ⟨⟨hx01, hy01⟩, ⟨hx02, hy02⟩⟩ h12).symm
  have hz_ball : ∃ z₀ ∈ R ×ˢ K_D,
      ((x₀, y₀), φ_c x₀, deriv φ_c x₀, deriv ψ_c y₀) ∈ Metric.ball z₀ (ρ / 2) := by
    rw [hcmp, hfst_eq]
    exact (hgood_collar hr₁ hl₁ ha₁ hb₁ hc₁ hd₁ hu₁_cm hu₁_sol hu₁_h hu₁_v (x₀, y₀)
      ⟨hx01, hy01⟩).1
  have hbd1 : ∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv φ_c r‖ ≤ L_trace := fun r hr ↦
    ((hgood_collar hr₂ hl₂ ha₂ hb₂ hc₂ hd₂ hu₂_cm hu₂_sol hu₂_h hu₂_v (r, y₀)
      ⟨hIx_sub hr, hy02⟩).2.1).trans hBK'_le_Lt
  have hbd2 : ∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace := fun r hr ↦
    ((hgood_collar hr₂ hl₂ ha₂ hb₂ hc₂ hd₂ hu₂_cm hu₂_sol hu₂_h hu₂_v (r, y₀)
      ⟨hIx_sub hr, hy02⟩).2.2.2.1).trans hG2_le_Lt
  have hbd3 : ∀ l ∈ Icc (y₀ - r_box) (y₀ + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace := fun l hl ↦
    ((hgood_collar hr₁ hl₁ ha₁ hb₁ hc₁ hd₁ hu₁_cm hu₁_sol hu₁_h hu₁_v (x₀, l)
      ⟨hx01, hJy_sub hl⟩).2.2.2.2).trans hG2_le_Lt
  obtain ⟨u_box, hub_cm, hub_sol, hub_ball, hub_h, hub_v⟩ :=
    hbox_solve (p₀ := (x₀, y₀)) hr_pos hr_le hbox_Om isOpen_Ioo hx02 hIx_sub
      isOpen_Ioo hy01 hJy_sub hφ_c hψ_c hcmp hz_ball hbd1 hbd2 hbd3
  have hU13_eq : U₁ ∩ U₃ =
      Ioo (max a₁ (x₀ - r_box)) (min b₁ (x₀ + r_box)) ×ˢ
        Ioo (max c₁ (y₀ - r_box)) (min d₁ (y₀ + r_box)) := by
    ext ⟨x, y⟩; simp [U₁, U₃, and_assoc, and_left_comm]
  have h13 : EqOn u₁ u_box (U₁ ∩ U₃) := by
    rw [hU13_eq]
    refine rectSol_uniq_open_rect huniq_ball hU₁ hU₃
      ⟨max_lt hx01.1 (by linarith only [hr_pos]), lt_min hx01.2 (by linarith only [hr_pos])⟩
      ⟨max_lt hy01.1 (by linarith only [hr_pos]), lt_min hy01.2 (by linarith only [hr_pos])⟩
      (hU13_eq ▸ inter_subset_left) (hU13_eq ▸ inter_subset_right) hu₁_sol hub_sol
      (fun p hp ↦ (hgood_collar hr₁ hl₁ ha₁ hb₁ hc₁ hd₁ hu₁_cm hu₁_sol hu₁_h hu₁_v p
        ((hU13_eq ▸ inter_subset_left) hp)).1)
      (fun p hp ↦ hub_ball p ((hU13_eq ▸ inter_subset_right) hp))
      (fun r hr ↦ by
        have hr1 : r ∈ Ioo a₁ b₁ :=
          ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩
        have hr3 : r ∈ Ioo (x₀ - r_box) (x₀ + r_box) :=
          ⟨(le_max_right _ _).trans_lt hr.1, hr.2.trans_le (min_le_right _ _)⟩
        rw [hub_h r hr3]
        exact h12 ⟨⟨hr1, hy01⟩, ⟨hIx_sub (Ioo_subset_Icc_self hr3), hy02⟩⟩)
      (fun l hl ↦ (hub_v l ⟨(le_max_right _ _).trans_lt hl.1,
        hl.2.trans_le (min_le_right _ _)⟩).symm)
  have hU23_eq : U₂ ∩ U₃ =
      Ioo (max a₂ (x₀ - r_box)) (min b₂ (x₀ + r_box)) ×ˢ
        Ioo (max c₂ (y₀ - r_box)) (min d₂ (y₀ + r_box)) := by
    ext ⟨x, y⟩; simp [U₂, U₃, and_assoc, and_left_comm]
  have h23 : EqOn u₂ u_box (U₂ ∩ U₃) := by
    rw [hU23_eq]
    refine rectSol_uniq_open_rect huniq_ball hU₂ hU₃
      ⟨max_lt hx02.1 (by linarith only [hr_pos]), lt_min hx02.2 (by linarith only [hr_pos])⟩
      ⟨max_lt hy02.1 (by linarith only [hr_pos]), lt_min hy02.2 (by linarith only [hr_pos])⟩
      (hU23_eq ▸ inter_subset_left) (hU23_eq ▸ inter_subset_right) hu₂_sol hub_sol
      (fun p hp ↦ (hgood_collar hr₂ hl₂ ha₂ hb₂ hc₂ hd₂ hu₂_cm hu₂_sol hu₂_h hu₂_v p
        ((hU23_eq ▸ inter_subset_left) hp)).1)
      (fun p hp ↦ hub_ball p ((hU23_eq ▸ inter_subset_right) hp))
      (fun r hr ↦ (hub_h r ⟨(le_max_right _ _).trans_lt hr.1,
        hr.2.trans_le (min_le_right _ _)⟩).symm)
      (fun l hl ↦ by
        have hl2 : l ∈ Ioo c₂ d₂ :=
          ⟨(le_max_left _ _).trans_lt hl.1, hl.2.trans_le (min_le_left _ _)⟩
        have hl3 : l ∈ Ioo (y₀ - r_box) (y₀ + r_box) :=
          ⟨(le_max_right _ _).trans_lt hl.1, hl.2.trans_le (min_le_right _ _)⟩
        rw [hub_v l hl3]
        exact (h12 ⟨⟨hx01, hJy_sub (Ioo_subset_Icc_self hl3)⟩, ⟨hx02, hl2⟩⟩).symm)
  let _ : DecidablePred (· ∈ U₁) := Classical.decPred _
  let u₁₂ : ℝ × ℝ → E := fun p ↦ if p ∈ U₁ then u₁ p else u₂ p
  have hu₁₂_cm : ContDiffOn ℝ m u₁₂ (U₁ ∪ U₂) := contDiffOn_glue hU₁ hU₂ hu₁_cm hu₂_cm h12
  have hu₁₂_sol : IsNonlinearGoursatSolOn H u₁₂ (U₁ ∪ U₂) :=
    IsNonlinearGoursatSolOn.glue hU₁ hU₂ hu₁_sol hu₂_sol h12
  have h12_3 : EqOn u₁₂ u_box ((U₁ ∪ U₂) ∩ U₃) := by
    rintro p ⟨hp1 | hp2, hp3⟩
    · simp [u₁₂, hp1, h13 ⟨hp1, hp3⟩]
    · by_cases hp1 : p ∈ U₁
      · simp [u₁₂, hp1, h13 ⟨hp1, hp3⟩]
      · simp [u₁₂, hp1, h23 ⟨hp2, hp3⟩]
  let _ : DecidablePred (· ∈ U₁ ∪ U₂) := Classical.decPred _
  let u₁₂₃ : ℝ × ℝ → E := fun p ↦ if p ∈ U₁ ∪ U₂ then u₁₂ p else u_box p
  have hu₁₂₃_cm : ContDiffOn ℝ m u₁₂₃ ((U₁ ∪ U₂) ∪ U₃) :=
    contDiffOn_glue (hU₁.union hU₂) hU₃ hu₁₂_cm hub_cm h12_3
  have hu₁₂₃_sol : IsNonlinearGoursatSolOn H u₁₂₃ ((U₁ ∪ U₂) ∪ U₃) :=
    IsNonlinearGoursatSolOn.glue (hU₁.union hU₂) hU₃ hu₁₂_sol hub_sol h12_3
  refine ⟨hrt, hlt, hat, hbt, hct, hdt, u₁₂₃, hu₁₂₃_cm.mono hcov, hu₁₂₃_sol.mono hcov,
    fun r hr ↦ ?_, fun l hl ↦ ?_⟩
  · have hm2 : (r, l₀) ∈ U₂ := ⟨hsub_x hr, hl₂⟩
    have hm12 : (r, l₀) ∈ U₁ ∪ U₂ := Or.inr hm2
    simp only [u₁₂₃, hm12, ↓reduceIte, u₁₂]
    split_ifs with hm1
    · exact hu₁_h r hm1.1
    · exact hu₂_h r hm2.1
  · have hm1 : (r₀, l) ∈ U₁ := ⟨hr₁, hsub_y hl⟩
    have hm12 : (r₀, l) ∈ U₁ ∪ U₂ := Or.inl hm1
    simp only [u₁₂₃, hm12, ↓reduceIte, u₁₂, hm1]
    exact hu₁_v l hm1.2

private lemma rectSol_row_seed {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {Ω : Set (ℝ × ℝ)} {I₀ J₀ : Set ℝ} {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {a b c d r₀ l₀ δ ρ B_K' G_2 L_trace : ℝ}
    (hJ₀ : IsOpen J₀) (hψ : ContDiffOn ℝ m ψ J₀)
    (hBK'_le_Lt : B_K' ≤ L_trace) (hG2_le_Lt : G_2 ≤ L_trace)
    (hcollar_Icc : ∀ {a' b' c' d' : ℝ},
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Icc a' b' ×ˢ Icc c' d' ⊆ Ω ∧ Icc a' b' ⊆ I₀ ∧ Icc c' d' ⊆ J₀)
    (hψ_deriv2_bd : ∀ {y₀ r_box : ℝ},
      c - δ ≤ y₀ - r_box → y₀ + r_box ≤ d + δ →
      ∀ l ∈ Icc (y₀ - r_box) (y₀ + r_box), ‖deriv (deriv ψ) l‖ ≤ L_trace)
    (hbox_solve : ∀ {p₀ : ℝ × ℝ} {I_c J_c : Set ℝ} {φ_c ψ_c : ℝ → E} {r_box : ℝ},
      0 < r_box → r_box ≤ δ →
      Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ Ω →
      IsOpen I_c → p₀.1 ∈ I_c → Icc (p₀.1 - r_box) (p₀.1 + r_box) ⊆ I_c →
      IsOpen J_c → p₀.2 ∈ J_c → Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ J_c →
      ContDiffOn ℝ m φ_c I_c → ContDiffOn ℝ m ψ_c J_c → φ_c p₀.1 = ψ_c p₀.2 →
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv φ_c r‖ ≤ L_trace) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace) →
      (∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace) →
      ∃ u : ℝ × ℝ → E,
        ContDiffOn ℝ m u (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        IsNonlinearGoursatSolOn H u
          (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        (∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
          ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ) ∧
        (∀ r ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box), u (r, p₀.2) = φ_c r) ∧
        (∀ l ∈ Ioo (p₀.2 - r_box) (p₀.2 + r_box), u (p₀.1, l) = ψ_c l))
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    (hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2)
    {a_P b_P c_P d_P y₀ r_box c_t d_t : ℝ}
    (hP : RectSol m H φ ψ a b c d r₀ l₀ δ a_P b_P c_P d_P)
    (hr_pos : 0 < r_box) (hr_le : r_box ≤ δ)
    (hy0P : y₀ ∈ Ioo c_P d_P) (hIx_sub : Icc (r₀ - r_box) (r₀ + r_box) ⊆ Ioo a_P b_P)
    (hy_lo : c - δ ≤ y₀ - r_box) (hy_hi : y₀ + r_box ≤ d + δ)
    (hlt : l₀ ∈ Ioo c_t d_t) (hct : c - δ ≤ c_t) (hdt : d_t ≤ d + δ)
    (hcov_y : Ioo c_t d_t ⊆ Ioo c_P d_P ∪ Ioo (y₀ - r_box) (y₀ + r_box)) :
    RectSol m H φ ψ a b c d r₀ l₀ δ (r₀ - r_box) (r₀ + r_box) c_t d_t := by
  rcases hP with ⟨hrP, hlP, haP, hbP, hcP, hdP, u_P, huP_cm, huP_sol, huP_h, huP_v⟩
  have ha_lo : a - δ ≤ r₀ - r_box := haP.trans (hIx_sub ⟨le_rfl, by linarith only [hr_pos]⟩).1.le
  have hb_hi : r₀ + r_box ≤ b + δ := (hIx_sub ⟨by linarith only [hr_pos], le_rfl⟩).2.le.trans hbP
  obtain ⟨hOm, _, hJ⟩ := hcollar_Icc ha_lo hb_hi hy_lo hy_hi
  let φ_c : ℝ → E := fun r ↦ u_P (r, y₀)
  have hφ_c : ContDiffOn ℝ m φ_c (Ioo a_P b_P) :=
    huP_cm.comp (contDiffOn_id.prodMk contDiffOn_const) fun r hr ↦ ⟨hr, hy0P⟩
  have hcmp : φ_c r₀ = ψ y₀ := huP_v y₀ hy0P
  have hsnd_eq : deriv ψ y₀ = partialSnd u_P (r₀, y₀) := by
    rw [partialSnd_def]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy0P)
      fun l hl ↦ (huP_v l hl).symm)
  have hz_ball : ∃ z₀ ∈ R ×ˢ K_D,
      ((r₀, y₀), φ_c r₀, deriv φ_c r₀, deriv ψ y₀) ∈ Metric.ball z₀ (ρ / 2) := by
    rw [hsnd_eq]
    exact (hgood_collar hrP hlP haP hbP hcP hdP huP_cm huP_sol huP_h huP_v (r₀, y₀)
      ⟨hrP, hy0P⟩).1
  have hbd1 : ∀ r ∈ Icc (r₀ - r_box) (r₀ + r_box), ‖deriv φ_c r‖ ≤ L_trace := fun r hr ↦
    ((hgood_collar hrP hlP haP hbP hcP hdP huP_cm huP_sol huP_h huP_v (r, y₀)
      ⟨hIx_sub hr, hy0P⟩).2.1).trans hBK'_le_Lt
  have hbd2 : ∀ r ∈ Icc (r₀ - r_box) (r₀ + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace := fun r hr ↦
    ((hgood_collar hrP hlP haP hbP hcP hdP huP_cm huP_sol huP_h huP_v (r, y₀)
      ⟨hIx_sub hr, hy0P⟩).2.2.2.1).trans hG2_le_Lt
  obtain ⟨u_box, hub_cm, hub_sol, hub_ball, hub_h, hub_v⟩ :=
    hbox_solve (p₀ := (r₀, y₀)) hr_pos hr_le hOm isOpen_Ioo hrP hIx_sub
      hJ₀ (hJ ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩) hJ
      hφ_c hψ hcmp hz_ball hbd1 hbd2 (hψ_deriv2_bd hy_lo hy_hi)
  refine rectSol_glue_two huniq_ball hgood_collar hrP hlP haP hbP hcP hdP huP_cm huP_sol huP_h
    huP_v hr_pos hrP hy0P hub_cm hub_sol hub_ball
    (fun r hr ↦ (hub_h r ⟨(le_max_right _ _).trans_lt hr.1,
      hr.2.trans_le (min_le_right _ _)⟩).symm)
    (fun l hl ↦ by
      rw [huP_v l ⟨(le_max_left _ _).trans_lt hl.1, hl.2.trans_le (min_le_left _ _)⟩,
        hub_v l ⟨(le_max_right _ _).trans_lt hl.1, hl.2.trans_le (min_le_right _ _)⟩])
    (fun r hr ↦ Or.inl ⟨hIx_sub (Ioo_subset_Icc_self hr), hlP⟩)
    (fun l hl ↦ by
      rcases hcov_y hl with h1 | h2
      · exact Or.inl ⟨hrP, h1⟩
      · exact Or.inr ⟨⟨⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩, h2⟩, hub_v l h2⟩)
    ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩ hlt ha_lo hb_hi hct hdt
    (fun p hp ↦ by
      rcases hcov_y hp.2 with h1 | h2
      · exact Or.inl ⟨hIx_sub (Ioo_subset_Icc_self hp.1), h1⟩
      · exact Or.inr ⟨hp.1, h2⟩)

private lemma rectSol_row_march {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {Ω : Set (ℝ × ℝ)} {I₀ J₀ : Set ℝ} {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {a b c d r₀ l₀ δ ρ B_K' G_2 L_trace : ℝ}
    (hab : a < b) (hr₀ : r₀ ∈ Icc a b) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hBK'_le_Lt : B_K' ≤ L_trace) (hG2_le_Lt : G_2 ≤ L_trace)
    (hcollar_Icc : ∀ {a' b' c' d' : ℝ},
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Icc a' b' ×ˢ Icc c' d' ⊆ Ω ∧ Icc a' b' ⊆ I₀ ∧ Icc c' d' ⊆ J₀)
    (hbox_solve : ∀ {p₀ : ℝ × ℝ} {I_c J_c : Set ℝ} {φ_c ψ_c : ℝ → E} {r_box : ℝ},
      0 < r_box → r_box ≤ δ →
      Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ Ω →
      IsOpen I_c → p₀.1 ∈ I_c → Icc (p₀.1 - r_box) (p₀.1 + r_box) ⊆ I_c →
      IsOpen J_c → p₀.2 ∈ J_c → Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ J_c →
      ContDiffOn ℝ m φ_c I_c → ContDiffOn ℝ m ψ_c J_c → φ_c p₀.1 = ψ_c p₀.2 →
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv φ_c r‖ ≤ L_trace) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace) →
      (∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace) →
      ∃ u : ℝ × ℝ → E,
        ContDiffOn ℝ m u (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        IsNonlinearGoursatSolOn H u
          (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        (∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
          ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ) ∧
        (∀ r ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box), u (r, p₀.2) = φ_c r) ∧
        (∀ l ∈ Ioo (p₀.2 - r_box) (p₀.2 + r_box), u (p₀.1, l) = ψ_c l))
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    (hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2)
    {α α' c_k d_k y₀ : ℝ} {nR nL : ℕ} {ρH c_row d_row : ℕ → ℝ}
    (hα'_ge : 5 * δ / 8 ≤ α') (hα_lt : α' < α) (hα_le : α ≤ 3 * δ / 4)
    (hnR : (b + α' - r₀) / (δ / 4) < nR) (hnL : (r₀ - (a - α')) / (δ / 4) < nL)
    (hρH_bds : ∀ k ≤ nR + nL, δ / 2 < ρH k ∧ ρH k < 5 * δ / 8)
    (hy0P : y₀ ∈ Ioo c_k d_k)
    (hgood_P : RectSol m H φ ψ a b c d r₀ l₀ δ (a - α) (b + α) c_k d_k)
    (hseed : RectSol m H φ ψ a b c d r₀ l₀ δ (r₀ - ρH 0) (r₀ + ρH 0) (c_row 0) (d_row 0))
    (hmono_y : ∀ k < nR + nL, c_row k ≤ c_row (k + 1) ∧ d_row (k + 1) ≤ d_row k)
    (hl0_row : ∀ k ≤ nR + nL, l₀ ∈ Ioo (c_row k) (d_row k))
    (hy0_row : ∀ k ≤ nR + nL, y₀ ∈ Ioo (c_row k) (d_row k))
    (hy_col : ∀ k ≤ nR + nL, c - δ ≤ c_row k ∧ d_row k ≤ d + δ)
    (hy_box : ∀ k < nR + nL,
      Icc (y₀ - ρH (k + 1)) (y₀ + ρH (k + 1)) ⊆ Ioo (c_row k) (d_row k))
    (hy_cov : ∀ k < nR + nL,
      Ioo (c_row (k + 1)) (d_row (k + 1)) ⊆ Ioo c_k d_k ∪ Ioo (y₀ - ρH (k + 1)) (y₀ + ρH (k + 1))) :
    RectSol m H φ ψ a b c d r₀ l₀ δ (a - α') (b + α') (c_row (nR + nL)) (d_row (nR + nL)) := by
  have hright : ∀ k ≤ nR, ∃ b_k : ℝ, b_k < b + α ∧
      min (b + α') (r₀ + ρH 0 + (k : ℝ) * (δ / 4)) ≤ b_k ∧
      RectSol m H φ ψ a b c d r₀ l₀ δ (r₀ - ρH 0) b_k (c_row k) (d_row k) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨_, h0_lt⟩ := hρH_bds 0 (Nat.zero_le _)
      exact ⟨r₀ + ρH 0, by linarith only [hr₀.2, h0_lt, hα'_ge, hα_lt], by simp, hseed⟩
    | succ k ih =>
      intro hk
      obtain ⟨b_k, hbk_lt, hbk_lo, hgood_k⟩ := ih (Nat.le_of_succ_le hk)
      have hk_tot : k < nR + nL := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (Nat.le_add_right _ _)
      obtain ⟨hk1_gt, hk1_lt⟩ := hρH_bds (k + 1) (Nat.succ_le_of_lt hk_tot)
      obtain ⟨h0_gt, h0_lt⟩ := hρH_bds 0 (Nat.zero_le _)
      obtain ⟨hcy_le, hdy_le⟩ := hmono_y k hk_tot
      by_cases hdone : b + α' ≤ b_k
      · refine ⟨b_k, hbk_lt, (min_le_left _ _).trans hdone,
          rectSol_mono hgood_k le_rfl le_rfl hcy_le hdy_le hgood_k.1
            (hl0_row (k + 1) (Nat.succ_le_of_lt hk_tot))⟩
      · push Not at hdone
        have hbk_prog : r₀ + ρH 0 + (k : ℝ) * (δ / 4) ≤ b_k := by
          rcases min_cases (b + α') (r₀ + ρH 0 + (k : ℝ) * (δ / 4)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            linarith only [heq ▸ hbk_lo, hdone]
        let r_box := ρH (k + 1)
        let targR := b + α' + (α - α') / 2
        let x₀ := min (b_k - δ / 4) (targR - r_box)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (δ / 4) := by positivity
        have hx0_in_k : x₀ ∈ Ioo (r₀ - ρH 0) b_k :=
          ⟨lt_min (by linarith only [hbk_prog, h0_gt, hk_nn, hδ])
              (by dsimp [targR, r_box]; linarith only [hr₀.2, hα'_ge, hα_lt, hk1_lt, h0_gt, hδ]),
            (min_le_left _ _).trans_lt (by linarith only [hδ])⟩
        have hIx_sub : Icc (x₀ - r_box) (x₀ + r_box) ⊆ Ioo (a - α) (b + α) := by
          intro r hr
          have hhi : x₀ + r_box ≤ targR := by
            have := min_le_right (b_k - δ / 4) (targR - r_box); dsimp [x₀]; linarith only [this]
          have hlo : a - α < x₀ - r_box := by
            rcases min_cases (b_k - δ / 4) (targR - r_box) with ⟨heq, _⟩ | ⟨heq, _⟩
            · dsimp [x₀, r_box] at heq ⊢
              linarith only [heq, hbk_prog, hr₀.1, h0_gt, hk_nn, hk1_lt, hα'_ge, hα_lt, hδ]
            · dsimp [x₀, targR, r_box] at heq ⊢
              linarith only [heq, hab, hα'_ge, hα_lt, hk1_lt, hδ]
          exact ⟨by linarith only [hr.1, hlo],
            by dsimp [targR] at hhi; linarith only [hr.2, hhi, hα_lt]⟩
        have hbk_lt_next : b_k < x₀ + r_box := by
          rcases min_cases (b_k - δ / 4) (targR - r_box) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            (dsimp [x₀, targR, r_box] at heq ⊢; linarith only [heq, hk1_gt, hdone, hα_lt, hδ])
        have hnext_lo : min (b + α') (r₀ + ρH 0 + ((k + 1 : ℕ) : ℝ) * (δ / 4)) ≤ x₀ + r_box := by
          push_cast
          rcases min_cases (b_k - δ / 4) (targR - r_box) with ⟨heq, _⟩ | ⟨heq, _⟩
          · refine (min_le_right _ _).trans ?_
            dsimp [x₀, r_box] at heq ⊢; linarith only [heq, hbk_prog, hk1_gt, hδ]
          · refine (min_le_left _ _).trans ?_
            dsimp [x₀, targR, r_box] at heq ⊢; linarith only [heq, hα_lt]
        have hnext_lt : x₀ + r_box < b + α :=
          (hIx_sub ⟨by linarith only [hk1_gt, hδ], le_rfl⟩).2
        refine ⟨x₀ + r_box, hnext_lt, hnext_lo,
          rectSol_row_box_step hρ hBK'_le_Lt hG2_le_Lt hcollar_Icc hbox_solve huniq_ball
            hgood_collar hgood_k hgood_P (by linarith only [hk1_gt, hδ])
            (by linarith only [hk1_lt, hδ]) hx0_in_k (hy0_row k hk_tot.le)
            (hIx_sub ⟨by linarith only [hk1_gt, hδ], by linarith only [hk1_gt, hδ]⟩) hy0P
            hIx_sub (hy_box k hk_tot)
            ⟨by linarith only [h0_gt, hδ], by linarith only [hgood_k.1.2, hbk_lt_next]⟩
            (hl0_row (k + 1) (Nat.succ_le_of_lt hk_tot)) hgood_k.2.2.1
            (by linarith only [hnext_lt, hα_le, hδ])
            (hy_col (k + 1) (Nat.succ_le_of_lt hk_tot)).1
            (hy_col (k + 1) (Nat.succ_le_of_lt hk_tot)).2
            (fun r hr ↦ ⟨by linarith only [hr.1, hr₀.1, h0_lt, hα'_ge, hα_lt], hr.2.trans hnext_lt⟩)
            (Ioo_subset_Ioo hcy_le hdy_le) (fun p hp ↦ by
              by_cases hpx : p.1 < b_k
              · exact Or.inl (Or.inl ⟨⟨hp.1.1, hpx⟩, Ioo_subset_Ioo hcy_le hdy_le hp.2⟩)
              · rcases hy_cov k hk_tot hp.2 with hpy | hpy
                · exact Or.inl (Or.inr ⟨⟨by linarith only [hp.1.1, hr₀.1, h0_lt, hα'_ge, hα_lt],
                    hp.1.2.trans hnext_lt⟩, hpy⟩)
                · exact Or.inr ⟨⟨by linarith only [hpx, hx0_in_k.2, hk1_gt, hδ], hp.1.2⟩, hpy⟩)⟩
  obtain ⟨bR, hbR_lt, hbR_lo, hgood_R⟩ := hright nR le_rfl
  have hbR_ge : b + α' ≤ bR := by
    obtain ⟨h0_gt, _⟩ := hρH_bds 0 (Nat.zero_le _)
    have h1 : b + α' < r₀ + ρH 0 + (nR : ℝ) * (δ / 4) := by
      have := (div_lt_iff₀ (by linarith only [hδ] : (0 : ℝ) < δ / 4)).mp hnR
      linarith only [this, h0_gt, hδ]
    linarith only [min_eq_left h1.le ▸ hbR_lo]
  have hleft : ∀ k ≤ nL, ∃ a_k : ℝ, a - α < a_k ∧
      a_k ≤ max (a - α') (r₀ - ρH 0 - (k : ℝ) * (δ / 4)) ∧
      RectSol m H φ ψ a b c d r₀ l₀ δ a_k bR (c_row (nR + k)) (d_row (nR + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨_, h0_lt⟩ := hρH_bds 0 (Nat.zero_le _)
      exact ⟨r₀ - ρH 0, by linarith only [hr₀.1, h0_lt, hα'_ge, hα_lt], by simp,
        by simpa using hgood_R⟩
    | succ k ih =>
      intro hk
      obtain ⟨a_k, hak_gt, hak_hi, hgood_k⟩ := ih (Nat.le_of_succ_le hk)
      have hk_tot : nR + k < nR + nL := Nat.add_lt_add_left (Nat.lt_of_succ_le hk) nR
      have hidx : nR + (k + 1) = nR + k + 1 := (Nat.add_assoc nR k 1).symm
      obtain ⟨hk1_gt, hk1_lt⟩ := hρH_bds (nR + k + 1) (Nat.succ_le_of_lt hk_tot)
      obtain ⟨h0_gt, h0_lt⟩ := hρH_bds 0 (Nat.zero_le _)
      obtain ⟨hcy_le, hdy_le⟩ := hmono_y (nR + k) hk_tot
      by_cases hdone : a_k ≤ a - α'
      · refine ⟨a_k, hak_gt, hdone.trans (le_max_left _ _), ?_⟩
        rw [hidx]
        exact rectSol_mono hgood_k le_rfl le_rfl hcy_le hdy_le hgood_k.1
          (hl0_row (nR + k + 1) (Nat.succ_le_of_lt hk_tot))
      · push Not at hdone
        have hak_prog : a_k ≤ r₀ - ρH 0 - (k : ℝ) * (δ / 4) := by
          rcases max_cases (a - α') (r₀ - ρH 0 - (k : ℝ) * (δ / 4)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            linarith only [heq ▸ hak_hi, hdone]
        let r_box := ρH (nR + k + 1)
        let targL := a - α' - (α - α') / 2
        let x₀ := max (a_k + δ / 4) (targL + r_box)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (δ / 4) := by positivity
        have hx0_in_k : x₀ ∈ Ioo a_k bR :=
          ⟨(by linarith only [hδ] : a_k < a_k + δ / 4).trans_le (le_max_left _ _),
            max_lt (by linarith only [hak_prog, hr₀.2, hbR_ge, h0_gt, hk_nn, hα'_ge, hδ])
              (by dsimp [targL, r_box]; linarith only [hab, hbR_ge, hα'_ge, hα_lt, hk1_lt, hδ])⟩
        have hIx_sub : Icc (x₀ - r_box) (x₀ + r_box) ⊆ Ioo (a - α) (b + α) := by
          intro r hr
          have hlo : targL ≤ x₀ - r_box := by
            have := le_max_right (a_k + δ / 4) (targL + r_box); dsimp [x₀]; linarith only [this]
          have hhi : x₀ + r_box < b + α := by
            rcases max_cases (a_k + δ / 4) (targL + r_box) with ⟨heq, _⟩ | ⟨heq, _⟩
            · dsimp [x₀, r_box] at heq ⊢
              linarith only [heq, hak_prog, hr₀.2, h0_gt, hk_nn, hk1_lt, hα'_ge, hα_lt, hδ]
            · dsimp [x₀, targL, r_box] at heq ⊢
              linarith only [heq, hab, hα'_ge, hα_lt, hk1_lt, hδ]
          exact ⟨by dsimp [targL] at hlo; linarith only [hr.1, hlo, hα_lt],
            by linarith only [hr.2, hhi]⟩
        have hnext_lt_ak : x₀ - r_box < a_k := by
          rcases max_cases (a_k + δ / 4) (targL + r_box) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            (dsimp [x₀, targL, r_box] at heq ⊢; linarith only [heq, hk1_gt, hdone, hα_lt, hδ])
        have hnext_hi : x₀ - r_box ≤ max (a - α') (r₀ - ρH 0 - ((k + 1 : ℕ) : ℝ) * (δ / 4)) := by
          push_cast
          rcases max_cases (a_k + δ / 4) (targL + r_box) with ⟨heq, _⟩ | ⟨heq, _⟩
          · refine le_trans ?_ (le_max_right _ _)
            dsimp [x₀, r_box] at heq ⊢; linarith only [heq, hak_prog, hk1_gt, hδ]
          · refine le_trans ?_ (le_max_left _ _)
            dsimp [x₀, targL, r_box] at heq ⊢; linarith only [heq, hα_lt]
        have hnext_gt : a - α < x₀ - r_box :=
          (hIx_sub ⟨le_rfl, by linarith only [hk1_gt, hδ]⟩).1
        refine ⟨x₀ - r_box, hnext_gt, hnext_hi, ?_⟩
        rw [hidx]
        exact rectSol_row_box_step hρ hBK'_le_Lt hG2_le_Lt hcollar_Icc hbox_solve huniq_ball
          hgood_collar hgood_k hgood_P (by linarith only [hk1_gt, hδ])
          (by linarith only [hk1_lt, hδ]) hx0_in_k (hy0_row (nR + k) hk_tot.le)
          (hIx_sub ⟨by linarith only [hk1_gt, hδ], by linarith only [hk1_gt, hδ]⟩) hy0P
          hIx_sub (hy_box (nR + k) hk_tot)
          ⟨by linarith only [hgood_k.1.1, hnext_lt_ak], hgood_k.1.2⟩
          (hl0_row (nR + k + 1) (Nat.succ_le_of_lt hk_tot))
          (by linarith only [hnext_gt, hα_le, hδ]) hgood_k.2.2.2.1
          (hy_col (nR + k + 1) (Nat.succ_le_of_lt hk_tot)).1
          (hy_col (nR + k + 1) (Nat.succ_le_of_lt hk_tot)).2
          (fun r hr ↦ ⟨hnext_gt.trans hr.1, hr.2.trans hbR_lt⟩)
          (Ioo_subset_Ioo hcy_le hdy_le) (fun p hp ↦ by
            by_cases hpx : a_k < p.1
            · exact Or.inl (Or.inl ⟨⟨hpx, hp.1.2⟩, Ioo_subset_Ioo hcy_le hdy_le hp.2⟩)
            · rcases hy_cov (nR + k) hk_tot hp.2 with hpy | hpy
              · exact Or.inl (Or.inr ⟨⟨hnext_gt.trans hp.1.1, hp.1.2.trans hbR_lt⟩, hpy⟩)
              · exact Or.inr ⟨⟨hp.1.1, by linarith only [hpx, hx0_in_k.1, hk1_gt, hδ]⟩, hpy⟩)
  obtain ⟨aL, _, haL_hi, hgood_L⟩ := hleft nL le_rfl
  have haL_le : aL ≤ a - α' := by
    obtain ⟨h0_gt, _⟩ := hρH_bds 0 (Nat.zero_le _)
    have h1 : r₀ - ρH 0 - (nL : ℝ) * (δ / 4) < a - α' := by
      have := (div_lt_iff₀ (by linarith only [hδ] : (0 : ℝ) < δ / 4)).mp hnL
      linarith only [this, h0_gt, hδ]
    linarith only [max_eq_left h1.le ▸ haL_hi]
  exact rectSol_mono hgood_L haL_le hbR_ge le_rfl le_rfl
    ⟨by linarith only [hr₀.1, hα'_ge, hδ], by linarith only [hr₀.2, hα'_ge, hδ]⟩
    (hl0_row (nR + nL) le_rfl)

private lemma rectSol_initial_strip {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {Ω : Set (ℝ × ℝ)} {I₀ J₀ : Set ℝ} {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {a b c d r₀ l₀ δ ρ B_K' G_2 L_trace : ℝ}
    (hab : a < b) (hr₀ : r₀ ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hG2_le_Lt : G_2 ≤ L_trace)
    (hI₀ : IsOpen I₀) (hI_sub : Icc a b ⊆ I₀) (hJ₀ : IsOpen J₀) (hJ_sub : Icc c d ⊆ J₀)
    (hφ : ContDiffOn ℝ m φ I₀) (hψ : ContDiffOn ℝ m ψ J₀) (hcompat : φ r₀ = ψ l₀)
    (hinit_K : ((r₀, l₀), φ r₀, deriv φ r₀, deriv ψ l₀) ∈ R ×ˢ K_D)
    (hdx0_init : ‖deriv φ r₀‖ ≤ B_K')
    (hcollar_Icc : ∀ {a' b' c' d' : ℝ},
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Icc a' b' ×ˢ Icc c' d' ⊆ Ω ∧ Icc a' b' ⊆ I₀ ∧ Icc c' d' ⊆ J₀)
    (hφ_deriv_bds : ∀ {x₀ r_box : ℝ}, 0 < r_box → r_box ≤ δ →
      a - δ ≤ x₀ - r_box → x₀ + r_box ≤ b + δ → ‖deriv φ x₀‖ ≤ B_K' →
      (∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv φ r‖ ≤ L_trace) ∧
      (∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv (deriv φ) r‖ ≤ L_trace))
    (hψ_deriv2_bd : ∀ {y₀ r_box : ℝ},
      c - δ ≤ y₀ - r_box → y₀ + r_box ≤ d + δ →
      ∀ l ∈ Icc (y₀ - r_box) (y₀ + r_box), ‖deriv (deriv ψ) l‖ ≤ L_trace)
    (hbox_solve : ∀ {p₀ : ℝ × ℝ} {I_c J_c : Set ℝ} {φ_c ψ_c : ℝ → E} {r_box : ℝ},
      0 < r_box → r_box ≤ δ →
      Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ Ω →
      IsOpen I_c → p₀.1 ∈ I_c → Icc (p₀.1 - r_box) (p₀.1 + r_box) ⊆ I_c →
      IsOpen J_c → p₀.2 ∈ J_c → Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ J_c →
      ContDiffOn ℝ m φ_c I_c → ContDiffOn ℝ m ψ_c J_c → φ_c p₀.1 = ψ_c p₀.2 →
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv φ_c r‖ ≤ L_trace) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace) →
      (∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace) →
      ∃ u : ℝ × ℝ → E,
        ContDiffOn ℝ m u (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        IsNonlinearGoursatSolOn H u
          (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        (∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
          ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ) ∧
        (∀ r ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box), u (r, p₀.2) = φ_c r) ∧
        (∀ l ∈ Ioo (p₀.2 - r_box) (p₀.2 + r_box), u (p₀.1, l) = ψ_c l))
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    (hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2) :
    RectSol m H φ ψ a b c d r₀ l₀ δ (a - 3 * δ / 4) (b + 3 * δ / 4)
      (l₀ - 3 * δ / 4) (l₀ + 3 * δ / 4) := by
  have hseed0 : RectSol m H φ ψ a b c d r₀ l₀ δ
      (r₀ - 7 * δ / 8) (r₀ + 7 * δ / 8) (l₀ - 7 * δ / 8) (l₀ + 7 * δ / 8) := by
    have ha0 : a - δ ≤ r₀ - 7 * δ / 8 := by linarith only [hr₀.1, hδ]
    have hb0 : r₀ + 7 * δ / 8 ≤ b + δ := by linarith only [hr₀.2, hδ]
    have hc0 : c - δ ≤ l₀ - 7 * δ / 8 := by linarith only [hl₀.1, hδ]
    have hd0 : l₀ + 7 * δ / 8 ≤ d + δ := by linarith only [hl₀.2, hδ]
    obtain ⟨hOm, hI, hJ⟩ := hcollar_Icc ha0 hb0 hc0 hd0
    obtain ⟨hbd1, hbd2⟩ := hφ_deriv_bds (by linarith only [hδ]) (by linarith only [hδ])
      ha0 hb0 hdx0_init
    have hz0 : ∃ z₀ ∈ R ×ˢ K_D,
        ((r₀, l₀), φ r₀, deriv φ r₀, deriv ψ l₀) ∈ Metric.ball z₀ (ρ / 2) :=
      ⟨_, hinit_K, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨u₀, hcm, hsol, _, hh, hv⟩ :=
      hbox_solve (p₀ := (r₀, l₀)) (r_box := 7 * δ / 8) (by linarith only [hδ])
        (by linarith only [hδ]) hOm hI₀ (hI_sub hr₀) hI hJ₀ (hJ_sub hl₀) hJ
        hφ hψ hcompat hz0 hbd1 hbd2 (hψ_deriv2_bd hc0 hd0)
    exact ⟨⟨by linarith only [hδ], by linarith only [hδ]⟩,
      ⟨by linarith only [hδ], by linarith only [hδ]⟩, ha0, hb0, hc0, hd0, u₀, hcm, hsol, hh, hv⟩
  -- Helper: single horizontal step along `l = l₀` from a `RectSol` with vertical radius `ρ_old`.
  have hstep_l0 : ∀ {a_k b_k ρ_old r_box x₀ a_t b_t : ℝ},
      RectSol m H φ ψ a b c d r₀ l₀ δ a_k b_k (l₀ - ρ_old) (l₀ + ρ_old) →
      0 < r_box → r_box < ρ_old → r_box ≤ δ → x₀ ∈ Ioo a_k b_k →
      a - δ ≤ x₀ - r_box → x₀ + r_box ≤ b + δ →
      r₀ ∈ Ioo a_t b_t → a - δ ≤ a_t → b_t ≤ b + δ →
      Ioo a_t b_t ⊆ Ioo a_k b_k ∪ Ioo (x₀ - r_box) (x₀ + r_box) →
      RectSol m H φ ψ a b c d r₀ l₀ δ a_t b_t (l₀ - r_box) (l₀ + r_box) := by
    rintro a_k b_k ρ_old r_box x₀ a_t b_t
      ⟨hrk, hlk, hak, hbk, hck, hdk, u_k, huk_cm, huk_sol, huk_h, huk_v⟩
      hr_pos hr_lt hr_le hx0 hx_lo hx_hi hrt hat hbt hcov_x
    have hy_lo : c - δ ≤ l₀ - r_box := by linarith only [hl₀.1, hr_le]
    have hy_hi : l₀ + r_box ≤ d + δ := by linarith only [hl₀.2, hr_le]
    obtain ⟨hOm, hI, _⟩ := hcollar_Icc hx_lo hx_hi hy_lo hy_hi
    let ψ_c : ℝ → E := fun l ↦ u_k (x₀, l)
    have hψ_c : ContDiffOn ℝ m ψ_c (Ioo (l₀ - ρ_old) (l₀ + ρ_old)) :=
      huk_cm.comp (contDiffOn_const.prodMk contDiffOn_id) fun l hl ↦ ⟨hx0, hl⟩
    have hcmp : φ x₀ = ψ_c l₀ := (huk_h x₀ hx0).symm
    have hfst_eq : deriv φ x₀ = partialFst u_k (x₀, l₀) := by
      rw [partialFst_def]
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx0)
        fun r hr ↦ (huk_h r hr).symm)
    have hcol_x0 := hgood_collar hrk hlk hak hbk hck hdk huk_cm huk_sol huk_h huk_v
      (x₀, l₀) ⟨hx0, hlk⟩
    have hz_ball : ∃ z₀ ∈ R ×ˢ K_D,
        ((x₀, l₀), φ x₀, deriv φ x₀, deriv ψ_c l₀) ∈ Metric.ball z₀ (ρ / 2) := by
      rw [hcmp, hfst_eq]; exact hcol_x0.1
    obtain ⟨hbd1, hbd2⟩ := hφ_deriv_bds hr_pos hr_le hx_lo hx_hi (hfst_eq ▸ hcol_x0.2.1)
    have hJ_sub_box : Icc (l₀ - r_box) (l₀ + r_box) ⊆ Ioo (l₀ - ρ_old) (l₀ + ρ_old) :=
      fun l hl ↦ ⟨by linarith only [hl.1, hr_lt], by linarith only [hl.2, hr_lt]⟩
    have hbd3 : ∀ l ∈ Icc (l₀ - r_box) (l₀ + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace := fun l hl ↦
      ((hgood_collar hrk hlk hak hbk hck hdk huk_cm huk_sol huk_h huk_v
        (x₀, l) ⟨hx0, hJ_sub_box hl⟩).2.2.2.2).trans hG2_le_Lt
    obtain ⟨u_box, hub_cm, hub_sol, hub_ball, hub_h, hub_v⟩ :=
      hbox_solve (p₀ := (x₀, l₀)) hr_pos hr_le hOm hI₀
        (hI ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩) hI isOpen_Ioo hlk
        hJ_sub_box hφ hψ_c hcmp hz_ball hbd1 hbd2 hbd3
    exact rectSol_glue_two huniq_ball hgood_collar hrk hlk hak hbk hck hdk huk_cm huk_sol huk_h
      huk_v hr_pos hx0 hlk hub_cm hub_sol hub_ball
      (fun r hr ↦ by
        rw [huk_h r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩,
          hub_h r ⟨(le_max_right _ _).trans_lt hr.1, hr.2.trans_le (min_le_right _ _)⟩])
      (fun l hl ↦ (hub_v l ⟨(le_max_right _ _).trans_lt hl.1,
        hl.2.trans_le (min_le_right _ _)⟩).symm)
      (fun r hr ↦ by
        rcases hcov_x hr with h1 | h2
        · exact Or.inl ⟨h1, hlk⟩
        · exact Or.inr ⟨⟨h2, ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩⟩, hub_h r h2⟩)
      (fun l hl ↦ Or.inl ⟨hrk, hJ_sub_box (Ioo_subset_Icc_self hl)⟩)
      hrt ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩ hat hbt hy_lo hy_hi (fun p hp ↦ by
        rcases hcov_x hp.1 with h1 | h2
        · exact Or.inl ⟨h1, hJ_sub_box (Ioo_subset_Icc_self hp.2)⟩
        · exact Or.inr ⟨h2, hp.2⟩)
  -- Right march along `l = l₀` shrinking vertical radius inside `[13δ/16, 7δ/8]`.
  obtain ⟨nR, hnR⟩ := exists_nat_gt ((b + 3 * δ / 4 - (r₀ + 7 * δ / 8)) / (δ / 4))
  let εR : ℝ := (δ / 16) / ((nR : ℝ) + 1)
  have hεR : 0 < εR := div_pos (by linarith only [hδ]) (by positivity)
  let ρR : ℕ → ℝ := fun k ↦ 7 * δ / 8 - (k : ℝ) * εR
  have hright : ∀ k ≤ nR, ∃ b_k : ℝ, b_k ≤ b + 7 * δ / 8 ∧
      min (b + 3 * δ / 4) (r₀ + 7 * δ / 8 + (k : ℝ) * (δ / 4)) ≤ b_k ∧
      RectSol m H φ ψ a b c d r₀ l₀ δ (r₀ - 7 * δ / 8) b_k (l₀ - ρR k) (l₀ + ρR k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨r₀ + 7 * δ / 8, by linarith only [hr₀.2, hδ], by simp, ?_⟩
      simpa [ρR] using hseed0
    | succ k ih =>
      intro hk
      obtain ⟨b_k, hbk_hi, hbk_lo, hgood_k⟩ := ih (Nat.le_of_succ_le hk)
      have hρ_k1_gt : 13 * δ / 16 ≤ ρR (k + 1) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (nR : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
        have hmul : ((k + 1 : ℕ) : ℝ) * εR ≤ δ / 16 := by
          dsimp [εR]
          rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm _ (δ / 16)]
          exact mul_le_mul_of_nonneg_left hk1 (by linarith only [hδ])
        dsimp [ρR]; linarith only [hmul]
      have hρ_lt : ρR (k + 1) < ρR k := by dsimp [ρR]; push_cast; linarith only [hεR]
      have hρ_le : ρR (k + 1) ≤ 7 * δ / 8 := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * εR := by positivity
        dsimp [ρR]; linarith only [this]
      by_cases hdone : b + 3 * δ / 4 ≤ b_k
      · refine ⟨b_k, hbk_hi, (min_le_left _ _).trans hdone,
          rectSol_mono hgood_k le_rfl le_rfl (by linarith only [hρ_lt]) (by linarith only [hρ_lt])
            hgood_k.1 ⟨by linarith only [hρ_k1_gt, hδ], by linarith only [hρ_k1_gt, hδ]⟩⟩
      · push Not at hdone
        have hbk_prog : r₀ + 7 * δ / 8 + (k : ℝ) * (δ / 4) ≤ b_k := by
          rcases min_cases (b + 3 * δ / 4) (r₀ + 7 * δ / 8 + (k : ℝ) * (δ / 4)) with
            ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith only [heq ▸ hbk_lo, hdone]
        let r_box := ρR (k + 1)
        let x₀ := min (b_k - δ / 4) (b + 7 * δ / 8 - r_box)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (δ / 4) := by positivity
        have hx0_in : x₀ ∈ Ioo (r₀ - 7 * δ / 8) b_k :=
          ⟨lt_min (by linarith only [hbk_prog, hk_nn, hδ]) (by linarith only [hr₀.2, hρ_le, hδ]),
            (min_le_left _ _).trans_lt (by linarith only [hδ])⟩
        have hx_lo : a - δ ≤ x₀ - r_box := by
          rcases min_cases (b_k - δ / 4) (b + 7 * δ / 8 - r_box) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            dsimp [x₀] <;> linarith only [heq, hr₀.1, hbk_prog, hk_nn, hρ_le, hab, hδ]
        have hx_hi : x₀ + r_box ≤ b + 7 * δ / 8 := by
          have := min_le_right (b_k - δ / 4) (b + 7 * δ / 8 - r_box)
          dsimp [x₀]; linarith only [this]
        have hbk_lt_next : b_k < x₀ + r_box := by
          rcases min_cases (b_k - δ / 4) (b + 7 * δ / 8 - r_box) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            dsimp [x₀] <;> linarith only [heq, hρ_k1_gt, hdone, hδ]
        have hnext_lo : min (b + 3 * δ / 4) (r₀ + 7 * δ / 8 + ((k + 1 : ℕ) : ℝ) * (δ / 4)) ≤
            x₀ + r_box := by
          push_cast
          rcases min_cases (b_k - δ / 4) (b + 7 * δ / 8 - r_box) with ⟨heq, _⟩ | ⟨heq, _⟩
          · refine (min_le_right _ _).trans ?_
            dsimp [x₀]; linarith only [heq, hbk_prog, hρ_k1_gt, hδ]
          · refine (min_le_left _ _).trans ?_; dsimp [x₀]; linarith only [heq, hδ]
        refine ⟨x₀ + r_box, hx_hi, hnext_lo,
          hstep_l0 hgood_k (by linarith only [hρ_k1_gt, hδ]) hρ_lt (by linarith only [hρ_le, hδ])
            hx0_in hx_lo (by linarith only [hx_hi, hδ])
            ⟨by linarith only [hδ], by linarith only [hgood_k.1.2, hbk_lt_next]⟩
            hgood_k.2.2.1 (by linarith only [hx_hi, hδ]) (fun r hr ↦ by
              by_cases hr1 : r < b_k
              · exact Or.inl ⟨hr.1, hr1⟩
              · exact Or.inr ⟨by linarith only [hr1, hx0_in.2, hρ_k1_gt, hδ], hr.2⟩)⟩
  obtain ⟨bR, _, hbR_lo, hgood_R⟩ := hright nR le_rfl
  have hbR_ge : b + 3 * δ / 4 ≤ bR := by
    have h1 : b + 3 * δ / 4 < r₀ + 7 * δ / 8 + (nR : ℝ) * (δ / 4) := by
      have := (div_lt_iff₀ (by linarith only [hδ] : (0 : ℝ) < δ / 4)).mp hnR; linarith only [this]
    linarith only [min_eq_left h1.le ▸ hbR_lo]
  have hR_base : RectSol m H φ ψ a b c d r₀ l₀ δ
      (r₀ - 7 * δ / 8) (b + 3 * δ / 4) (l₀ - 13 * δ / 16) (l₀ + 13 * δ / 16) := by
    have hρR_ge : 13 * δ / 16 ≤ ρR nR := by
      have hmul : (nR : ℝ) * εR ≤ δ / 16 := by
        dsimp [εR]
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm _ (δ / 16)]
        exact mul_le_mul_of_nonneg_left (by linarith : (nR : ℝ) ≤ (nR : ℝ) + 1)
          (by linarith only [hδ])
      dsimp [ρR]; linarith only [hmul]
    exact rectSol_mono hgood_R le_rfl hbR_ge (by linarith only [hρR_ge]) (by linarith only [hρR_ge])
      ⟨by linarith only [hδ], by linarith only [hr₀.2, hδ]⟩
      ⟨by linarith only [hδ], by linarith only [hδ]⟩
  -- Left march along `l = l₀` shrinking vertical radius inside `[3δ/4, 13δ/16]`.
  obtain ⟨nL, hnL⟩ := exists_nat_gt ((r₀ - 7 * δ / 8 - (a - 3 * δ / 4)) / (δ / 4))
  let εL : ℝ := (δ / 16) / ((nL : ℝ) + 1)
  have hεL : 0 < εL := div_pos (by linarith only [hδ]) (by positivity)
  let ρL : ℕ → ℝ := fun k ↦ 13 * δ / 16 - (k : ℝ) * εL
  have hleft : ∀ k ≤ nL, ∃ a_k : ℝ, a - 7 * δ / 8 ≤ a_k ∧
      a_k ≤ max (a - 3 * δ / 4) (r₀ - 7 * δ / 8 - (k : ℝ) * (δ / 4)) ∧
      RectSol m H φ ψ a b c d r₀ l₀ δ a_k (b + 3 * δ / 4) (l₀ - ρL k) (l₀ + ρL k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨r₀ - 7 * δ / 8, by linarith only [hr₀.1, hδ], by simp, ?_⟩
      simpa [ρL] using hR_base
    | succ k ih =>
      intro hk
      obtain ⟨a_k, hak_lo, hak_hi, hgood_k⟩ := ih (Nat.le_of_succ_le hk)
      have hρ_k1_gt : 3 * δ / 4 ≤ ρL (k + 1) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (nL : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
        have hmul : ((k + 1 : ℕ) : ℝ) * εL ≤ δ / 16 := by
          dsimp [εL]
          rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm _ (δ / 16)]
          exact mul_le_mul_of_nonneg_left hk1 (by linarith only [hδ])
        dsimp [ρL]; linarith only [hmul]
      have hρ_lt : ρL (k + 1) < ρL k := by dsimp [ρL]; push_cast; linarith only [hεL]
      have hρ_le : ρL (k + 1) ≤ 13 * δ / 16 := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * εL := by positivity
        dsimp [ρL]; linarith only [this]
      by_cases hdone : a_k ≤ a - 3 * δ / 4
      · refine ⟨a_k, hak_lo, hdone.trans (le_max_left _ _),
          rectSol_mono hgood_k le_rfl le_rfl (by linarith only [hρ_lt]) (by linarith only [hρ_lt])
            hgood_k.1 ⟨by linarith only [hρ_k1_gt, hδ], by linarith only [hρ_k1_gt, hδ]⟩⟩
      · push Not at hdone
        have hak_prog : a_k ≤ r₀ - 7 * δ / 8 - (k : ℝ) * (δ / 4) := by
          rcases max_cases (a - 3 * δ / 4) (r₀ - 7 * δ / 8 - (k : ℝ) * (δ / 4)) with
            ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith only [heq ▸ hak_hi, hdone]
        let r_box := ρL (k + 1)
        let x₀ := max (a_k + δ / 4) (a - 7 * δ / 8 + r_box)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (δ / 4) := by positivity
        have hx0_in : x₀ ∈ Ioo a_k (b + 3 * δ / 4) :=
          ⟨(by linarith only [hδ] : a_k < a_k + δ / 4).trans_le (le_max_left _ _),
            max_lt (by linarith only [hak_prog, hr₀.2, hk_nn, hδ])
              (by linarith only [hab, hρ_le, hδ])⟩
        have hx_lo : a - 7 * δ / 8 ≤ x₀ - r_box := by
          have := le_max_right (a_k + δ / 4) (a - 7 * δ / 8 + r_box)
          dsimp [x₀]; linarith only [this]
        have hx_hi : x₀ + r_box ≤ b + δ := by
          rcases max_cases (a_k + δ / 4) (a - 7 * δ / 8 + r_box) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            dsimp [x₀] <;> linarith only [heq, hak_prog, hr₀.2, hk_nn, hab, hρ_le, hδ]
        have hnext_lt_ak : x₀ - r_box < a_k := by
          rcases max_cases (a_k + δ / 4) (a - 7 * δ / 8 + r_box) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
            dsimp [x₀] <;> linarith only [heq, hρ_k1_gt, hdone, hδ]
        have hnext_hi : x₀ - r_box ≤
            max (a - 3 * δ / 4) (r₀ - 7 * δ / 8 - ((k + 1 : ℕ) : ℝ) * (δ / 4)) := by
          push_cast
          rcases max_cases (a_k + δ / 4) (a - 7 * δ / 8 + r_box) with ⟨heq, _⟩ | ⟨heq, _⟩
          · refine le_trans ?_ (le_max_right _ _)
            dsimp [x₀]; linarith only [heq, hak_prog, hρ_k1_gt, hδ]
          · refine le_trans ?_ (le_max_left _ _); dsimp [x₀]; linarith only [heq, hδ]
        refine ⟨x₀ - r_box, hx_lo, hnext_hi,
          hstep_l0 hgood_k (by linarith only [hρ_k1_gt, hδ]) hρ_lt (by linarith only [hρ_le, hδ])
            hx0_in (by linarith only [hx_lo, hδ]) hx_hi
            ⟨by linarith only [hgood_k.1.1, hnext_lt_ak], hgood_k.1.2⟩
            (by linarith only [hx_lo, hδ]) hgood_k.2.2.2.1 (fun r hr ↦ by
              by_cases hr1 : a_k < r
              · exact Or.inl ⟨hr1, hr.2⟩
              · exact Or.inr ⟨hr.1, by linarith only [hr1, hx0_in.1, hρ_k1_gt, hδ]⟩)⟩
  obtain ⟨aL, _, haL_hi, hgood_L⟩ := hleft nL le_rfl
  have haL_le : aL ≤ a - 3 * δ / 4 := by
    have h1 : r₀ - 7 * δ / 8 - (nL : ℝ) * (δ / 4) < a - 3 * δ / 4 := by
      have := (div_lt_iff₀ (by linarith only [hδ] : (0 : ℝ) < δ / 4)).mp hnL; linarith only [this]
    linarith only [max_eq_left h1.le ▸ haL_hi]
  have hρL_ge : 3 * δ / 4 ≤ ρL nL := by
    have hmul : (nL : ℝ) * εL ≤ δ / 16 := by
      dsimp [εL]
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm _ (δ / 16)]
      exact mul_le_mul_of_nonneg_left (by linarith : (nL : ℝ) ≤ (nL : ℝ) + 1)
        (by linarith only [hδ])
    dsimp [ρL]; linarith only [hmul]
  exact rectSol_mono hgood_L haL_le le_rfl (by linarith only [hρL_ge]) (by linarith only [hρL_ge])
    ⟨by linarith only [hr₀.1, hδ], by linarith only [hr₀.2, hδ]⟩
    ⟨by linarith only [hδ], by linarith only [hδ]⟩

/-- Two-dimensional finite-grid continuation of a `C^m` planar nonlinear Goursat
solution over `[a, b] ×ˢ [c, d]` from a uniform local box solver, ball-neighborhood
uniqueness, and collar jet estimates. -/
theorem rectContinuation_extend_2d {m : ℕ∞} {H : ℝ × ℝ → E → E → E → E} {φ ψ : ℝ → E}
    {Ω : Set (ℝ × ℝ)} {I₀ J₀ : Set ℝ} {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {a b c d r₀ l₀ δ ρ B_K' G_2 L_trace : ℝ}
    (hab : a < b) (hr₀ : r₀ ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hBK'_le_Lt : B_K' ≤ L_trace) (hG2_le_Lt : G_2 ≤ L_trace)
    (hI₀ : IsOpen I₀) (hI_sub : Icc a b ⊆ I₀) (hJ₀ : IsOpen J₀) (hJ_sub : Icc c d ⊆ J₀)
    (hφ : ContDiffOn ℝ m φ I₀) (hψ : ContDiffOn ℝ m ψ J₀) (hcompat : φ r₀ = ψ l₀)
    (hinit_K : ((r₀, l₀), φ r₀, deriv φ r₀, deriv ψ l₀) ∈ R ×ˢ K_D)
    (hdx0_init : ‖deriv φ r₀‖ ≤ B_K')
    (hcollar_Icc : ∀ {a' b' c' d' : ℝ},
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      Icc a' b' ×ˢ Icc c' d' ⊆ Ω ∧ Icc a' b' ⊆ I₀ ∧ Icc c' d' ⊆ J₀)
    (hφ_deriv_bds : ∀ {x₀ r_box : ℝ}, 0 < r_box → r_box ≤ δ →
      a - δ ≤ x₀ - r_box → x₀ + r_box ≤ b + δ → ‖deriv φ x₀‖ ≤ B_K' →
      (∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv φ r‖ ≤ L_trace) ∧
      (∀ r ∈ Icc (x₀ - r_box) (x₀ + r_box), ‖deriv (deriv φ) r‖ ≤ L_trace))
    (hψ_deriv2_bd : ∀ {y₀ r_box : ℝ},
      c - δ ≤ y₀ - r_box → y₀ + r_box ≤ d + δ →
      ∀ l ∈ Icc (y₀ - r_box) (y₀ + r_box), ‖deriv (deriv ψ) l‖ ≤ L_trace)
    (hbox_solve : ∀ {p₀ : ℝ × ℝ} {I_c J_c : Set ℝ} {φ_c ψ_c : ℝ → E} {r_box : ℝ},
      0 < r_box → r_box ≤ δ →
      Icc (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ Ω →
      IsOpen I_c → p₀.1 ∈ I_c → Icc (p₀.1 - r_box) (p₀.1 + r_box) ⊆ I_c →
      IsOpen J_c → p₀.2 ∈ J_c → Icc (p₀.2 - r_box) (p₀.2 + r_box) ⊆ J_c →
      ContDiffOn ℝ m φ_c I_c → ContDiffOn ℝ m ψ_c J_c → φ_c p₀.1 = ψ_c p₀.2 →
      (∃ z₀ ∈ R ×ˢ K_D, (p₀, φ_c p₀.1, deriv φ_c p₀.1, deriv ψ_c p₀.2) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv φ_c r‖ ≤ L_trace) →
      (∀ r ∈ Icc (p₀.1 - r_box) (p₀.1 + r_box), ‖deriv (deriv φ_c) r‖ ≤ L_trace) →
      (∀ l ∈ Icc (p₀.2 - r_box) (p₀.2 + r_box), ‖deriv (deriv ψ_c) l‖ ≤ L_trace) →
      ∃ u : ℝ × ℝ → E,
        ContDiffOn ℝ m u (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        IsNonlinearGoursatSolOn H u
          (Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box)) ∧
        (∀ p ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box) ×ˢ Ioo (p₀.2 - r_box) (p₀.2 + r_box),
          ∃ z₀ ∈ R ×ˢ K_D, (p, u p, partialFst u p, partialSnd u p) ∈ Metric.ball z₀ ρ) ∧
        (∀ r ∈ Ioo (p₀.1 - r_box) (p₀.1 + r_box), u (r, p₀.2) = φ_c r) ∧
        (∀ l ∈ Ioo (p₀.2 - r_box) (p₀.2 + r_box), u (p₀.1, l) = ψ_c l))
    (huniq_ball : ∀ {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)},
      IsOpen U₁ → IsOpen U₂ → x₀ ∈ Icc a₁ b₁ → y₀ ∈ Icc c₁ d₁ →
      Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁ → Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂ →
      IsNonlinearGoursatSolOn H u₁ U₁ → IsNonlinearGoursatSolOn H u₂ U₂ →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2)) →
      (∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
        ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ) →
      (∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀)) →
      (∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) →
      EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁))
    (hgood_collar : ∀ {a' b' c' d' : ℝ} {u : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      a - δ ≤ a' → b' ≤ b + δ → c - δ ≤ c' → d' ≤ d + δ →
      ContDiffOn ℝ m u (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u (r, l₀) = φ r) → (∀ l ∈ Ioo c' d', u (r₀, l) = ψ l) →
      ∀ q ∈ Ioo a' b' ×ˢ Ioo c' d',
        (∃ z₀ ∈ R ×ˢ K_D,
          (q, u q, partialFst u q, partialSnd u q) ∈ Metric.ball z₀ (ρ / 2)) ∧
        ‖partialFst u q‖ ≤ B_K' ∧ ‖partialSnd u q‖ ≤ B_K' ∧
        ‖partialFst (partialFst u) q‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u) q‖ ≤ G_2) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Icc a b ×ˢ Icc c d ⊆ U ∧ U ⊆ Ω ∧
      ∃ u : ℝ × ℝ → E, ContDiffOn ℝ m u U ∧ IsNonlinearGoursatSolOn H u U ∧
        (∀ r ∈ Icc a b, u (r, l₀) = φ r) ∧ (∀ l ∈ Icc c d, u (r₀, l) = ψ l) := by
  have hstrip0 := rectSol_initial_strip hab hr₀ hl₀ hδ hρ hG2_le_Lt hI₀ hI_sub hJ₀ hJ_sub
    hφ hψ hcompat hinit_K hdx0_init hcollar_Icc hφ_deriv_bds hψ_deriv2_bd hbox_solve huniq_ball
    hgood_collar
  have hrow_up : ∀ {α α' c_k d_k : ℝ},
      5 * δ / 8 ≤ α' → α' < α → α ≤ 3 * δ / 4 →
      c_k ≤ l₀ - 3 * δ / 4 → l₀ + 3 * δ / 4 ≤ d_k → d_k ≤ d →
      RectSol m H φ ψ a b c d r₀ l₀ δ (a - α) (b + α) c_k d_k →
      ∃ d_next : ℝ, d_k + δ / 4 < d_next ∧
        RectSol m H φ ψ a b c d r₀ l₀ δ (a - α') (b + α') c_k d_next := by
    intro α α' c_k d_k hα'_ge hα_lt hα_le hck_le hdk_ge hdk_le hgood_P
    let y₀ : ℝ := d_k - δ / 4
    have hy0_eq : y₀ = d_k - δ / 4 := rfl
    obtain ⟨nR, hnR⟩ := exists_nat_gt ((b + α' - r₀) / (δ / 4))
    obtain ⟨nL, hnL⟩ := exists_nat_gt ((r₀ - (a - α')) / (δ / 4))
    let Ntot : ℕ := nR + nL + 2
    let εH : ℝ := (δ / 8) / ((Ntot : ℝ) + 1)
    have hεH : 0 < εH := div_pos (by linarith only [hδ]) (by positivity)
    let ρH : ℕ → ℝ := fun k ↦ 5 * δ / 8 - ((k : ℝ) + 1) * εH
    have hρH_bds : ∀ k ≤ nR + nL, δ / 2 < ρH k ∧ ρH k < 5 * δ / 8 := fun k hk ↦ by
      have hk1 : ((k : ℝ) + 1) < (Ntot : ℝ) + 1 := by
        have : k + 1 < Ntot + 1 := by omega
        exact_mod_cast this
      have hmul : ((k : ℝ) + 1) * εH < δ / 8 := by
        dsimp [εH]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm _ (δ / 8)]
        exact mul_lt_mul_of_pos_left hk1 (by linarith only [hδ])
      have hpos : 0 < ((k : ℝ) + 1) * εH := by positivity
      exact ⟨by dsimp [ρH]; linarith only [hmul], by dsimp [ρH]; linarith only [hpos]⟩
    have hρH_dec : ∀ k, ρH (k + 1) < ρH k := fun k ↦ by
      dsimp [ρH]; push_cast; linarith only [hεH]
    obtain ⟨h0_gt, h0_lt⟩ := hρH_bds 0 (Nat.zero_le _)
    have hseed_up : RectSol m H φ ψ a b c d r₀ l₀ δ
        (r₀ - ρH 0) (r₀ + ρH 0) c_k (y₀ + ρH 0) :=
      rectSol_row_seed (y₀ := y₀) (r_box := ρH 0) hJ₀ hψ hBK'_le_Lt hG2_le_Lt hcollar_Icc
        hψ_deriv2_bd
      hbox_solve huniq_ball hgood_collar hgood_P (by linarith only [h0_gt, hδ])
      (by linarith only [h0_lt, hδ])
      ⟨by linarith only [hy0_eq, hck_le, hdk_ge, hδ], by linarith only [hy0_eq, hδ]⟩
      (fun r hr ↦ ⟨by linarith only [hr.1, hr₀.1, h0_lt, hα'_ge, hα_lt],
        by linarith only [hr.2, hr₀.2, h0_lt, hα'_ge, hα_lt]⟩)
      (by linarith only [hy0_eq, hl₀.1, hdk_ge, h0_lt, hδ])
      (by linarith only [hy0_eq, hdk_le, h0_lt, hδ])
      ⟨hgood_P.2.1.1, by linarith only [hy0_eq, hgood_P.2.1.2, h0_gt, hδ]⟩ hgood_P.2.2.2.2.1
      (by linarith only [hy0_eq, hdk_le, h0_lt, hδ]) (fun l hl ↦ by
        by_cases hl1 : l < d_k
        · exact Or.inl ⟨hl.1, hl1⟩
        · exact Or.inr ⟨by linarith only [hy0_eq, not_lt.mp hl1, h0_gt, hδ], hl.2⟩)
    obtain ⟨hend_gt, _⟩ := hρH_bds (nR + nL) le_rfl
    refine ⟨y₀ + ρH (nR + nL), by dsimp [y₀]; linarith only [hend_gt],
      rectSol_row_march (y₀ := y₀) (c_row := fun _ ↦ c_k) (d_row := fun k ↦ y₀ + ρH k)
        hab hr₀ hδ hρ hBK'_le_Lt hG2_le_Lt hcollar_Icc hbox_solve huniq_ball
        hgood_collar hα'_ge hα_lt hα_le hnR hnL hρH_bds
        ⟨by linarith only [hy0_eq, hck_le, hdk_ge, hδ], by linarith only [hy0_eq, hδ]⟩
        hgood_P hseed_up
        (fun k _ ↦ ⟨le_rfl, by linarith only [hρH_dec k]⟩)
        (fun k hk ↦ ⟨hgood_P.2.1.1,
          by linarith only [hy0_eq, hgood_P.2.1.2, (hρH_bds k hk).1, hδ]⟩)
        (fun k hk ↦ ⟨by linarith only [hy0_eq, hck_le, hdk_ge, hδ],
          by linarith only [(hρH_bds k hk).1, hδ]⟩)
        (fun k hk ↦ ⟨hgood_P.2.2.2.2.1,
          by linarith only [hy0_eq, hdk_le, (hρH_bds k hk).2, hδ]⟩)
        (fun k hk l hl ↦ ⟨by linarith only [hy0_eq, hl.1, hck_le, hdk_ge,
            (hρH_bds (k + 1) hk).2, hδ],
          by linarith only [hl.2, hρH_dec k]⟩)
        (fun k hk l hl ↦ by
          by_cases hl1 : l < d_k
          · exact Or.inl ⟨hl.1, hl1⟩
          · exact Or.inr ⟨by linarith only [hy0_eq, not_lt.mp hl1,
              (hρH_bds (k + 1) hk).1, hδ], hl.2⟩)⟩
  have hrow_down : ∀ {α α' c_k d_k : ℝ},
      5 * δ / 8 ≤ α' → α' < α → α ≤ 3 * δ / 4 →
      c ≤ c_k → c_k ≤ l₀ - 3 * δ / 4 → l₀ + 3 * δ / 4 ≤ d_k →
      RectSol m H φ ψ a b c d r₀ l₀ δ (a - α) (b + α) c_k d_k →
      ∃ c_next : ℝ, c_next < c_k - δ / 4 ∧
        RectSol m H φ ψ a b c d r₀ l₀ δ (a - α') (b + α') c_next d_k := by
    intro α α' c_k d_k hα'_ge hα_lt hα_le hck_ge hck_le hdk_ge hgood_P
    let y₀ : ℝ := c_k + δ / 4
    have hy0_eq : y₀ = c_k + δ / 4 := rfl
    obtain ⟨nR, hnR⟩ := exists_nat_gt ((b + α' - r₀) / (δ / 4))
    obtain ⟨nL, hnL⟩ := exists_nat_gt ((r₀ - (a - α')) / (δ / 4))
    let Ntot : ℕ := nR + nL + 2
    let εH : ℝ := (δ / 8) / ((Ntot : ℝ) + 1)
    have hεH : 0 < εH := div_pos (by linarith only [hδ]) (by positivity)
    let ρH : ℕ → ℝ := fun k ↦ 5 * δ / 8 - ((k : ℝ) + 1) * εH
    have hρH_bds : ∀ k ≤ nR + nL, δ / 2 < ρH k ∧ ρH k < 5 * δ / 8 := fun k hk ↦ by
      have hk1 : ((k : ℝ) + 1) < (Ntot : ℝ) + 1 := by
        have : k + 1 < Ntot + 1 := by omega
        exact_mod_cast this
      have hmul : ((k : ℝ) + 1) * εH < δ / 8 := by
        dsimp [εH]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm _ (δ / 8)]
        exact mul_lt_mul_of_pos_left hk1 (by linarith only [hδ])
      have hpos : 0 < ((k : ℝ) + 1) * εH := by positivity
      exact ⟨by dsimp [ρH]; linarith only [hmul], by dsimp [ρH]; linarith only [hpos]⟩
    have hρH_dec : ∀ k, ρH (k + 1) < ρH k := fun k ↦ by
      dsimp [ρH]; push_cast; linarith only [hεH]
    obtain ⟨h0_gt, h0_lt⟩ := hρH_bds 0 (Nat.zero_le _)
    have hseed_dn : RectSol m H φ ψ a b c d r₀ l₀ δ
        (r₀ - ρH 0) (r₀ + ρH 0) (y₀ - ρH 0) d_k :=
      rectSol_row_seed (y₀ := y₀) (r_box := ρH 0) hJ₀ hψ hBK'_le_Lt hG2_le_Lt hcollar_Icc
        hψ_deriv2_bd
      hbox_solve huniq_ball hgood_collar hgood_P (by linarith only [h0_gt, hδ])
      (by linarith only [h0_lt, hδ])
      ⟨by linarith only [hy0_eq, hδ], by linarith only [hy0_eq, hck_le, hdk_ge, hδ]⟩
      (fun r hr ↦ ⟨by linarith only [hr.1, hr₀.1, h0_lt, hα'_ge, hα_lt],
        by linarith only [hr.2, hr₀.2, h0_lt, hα'_ge, hα_lt]⟩)
      (by linarith only [hy0_eq, hck_ge, h0_lt, hδ])
      (by linarith only [hy0_eq, hl₀.2, hck_le, h0_lt, hδ])
      ⟨by linarith only [hy0_eq, hgood_P.2.1.1, h0_gt, hδ], hgood_P.2.1.2⟩
      (by linarith only [hy0_eq, hck_ge, h0_lt, hδ]) hgood_P.2.2.2.2.2.1 (fun l hl ↦ by
        by_cases hl1 : c_k < l
        · exact Or.inl ⟨hl1, hl.2⟩
        · exact Or.inr ⟨hl.1, by linarith only [hy0_eq, not_lt.mp hl1, h0_gt, hδ]⟩)
    obtain ⟨hend_gt, _⟩ := hρH_bds (nR + nL) le_rfl
    refine ⟨y₀ - ρH (nR + nL), by dsimp [y₀]; linarith only [hend_gt],
      rectSol_row_march (y₀ := y₀) (c_row := fun k ↦ y₀ - ρH k) (d_row := fun _ ↦ d_k)
        hab hr₀ hδ hρ hBK'_le_Lt hG2_le_Lt hcollar_Icc hbox_solve huniq_ball
        hgood_collar hα'_ge hα_lt hα_le hnR hnL hρH_bds
        ⟨by linarith only [hy0_eq, hδ], by linarith only [hy0_eq, hck_le, hdk_ge, hδ]⟩
        hgood_P hseed_dn
        (fun k _ ↦ ⟨by linarith only [hρH_dec k], le_rfl⟩)
        (fun k hk ↦ ⟨by linarith only [hy0_eq, hgood_P.2.1.1, (hρH_bds k hk).1, hδ],
          hgood_P.2.1.2⟩)
        (fun k hk ↦ ⟨by linarith only [(hρH_bds k hk).1, hδ],
          by linarith only [hy0_eq, hck_le, hdk_ge, hδ]⟩)
        (fun k hk ↦ ⟨by linarith only [hy0_eq, hck_ge, (hρH_bds k hk).2, hδ],
          hgood_P.2.2.2.2.2.1⟩)
        (fun k hk l hl ↦ ⟨by linarith only [hl.1, hρH_dec k],
          by linarith only [hy0_eq, hl.2, hck_le, hdk_ge, (hρH_bds (k + 1) hk).2, hδ]⟩)
        (fun k hk l hl ↦ by
          by_cases hl1 : c_k < l
          · exact Or.inl ⟨hl1, hl.2⟩
          · exact Or.inr ⟨hl.1, by linarith only [hy0_eq, not_lt.mp hl1,
              (hρH_bds (k + 1) hk).1, hδ]⟩)⟩
  -- Finite vertical induction upward past `d` and downward past `c`.
  obtain ⟨MU, hMU⟩ := exists_nat_gt ((d - (l₀ + 3 * δ / 4)) / (δ / 4))
  obtain ⟨MD, hMD⟩ := exists_nat_gt ((l₀ - 3 * δ / 4 - c) / (δ / 4))
  let Mtot : ℕ := MU + MD + 1
  let εV : ℝ := (δ / 8) / (Mtot : ℝ)
  have hεV : 0 < εV := div_pos (by linarith only [hδ]) (by positivity)
  let αV : ℕ → ℝ := fun k ↦ 3 * δ / 4 - (k : ℝ) * εV
  have hαV_ge : ∀ k ≤ MU + MD, 5 * δ / 8 ≤ αV k := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (Mtot : ℝ) := by
      have : k ≤ Mtot := by omega
      exact_mod_cast this
    have hmul : (k : ℝ) * εV ≤ δ / 8 := by
      dsimp [εV]
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm _ (δ / 8)]
      exact mul_le_mul_of_nonneg_left hk_le (by linarith only [hδ])
    dsimp [αV]; linarith only [hmul]
  have hαV_le : ∀ k, αV k ≤ 3 * δ / 4 := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) * εV := by positivity
    dsimp [αV]; linarith only [this]
  have hαV_dec : ∀ k, αV (k + 1) < αV k := fun k ↦ by dsimp [αV]; push_cast; linarith only [hεV]
  have hup : ∀ k ≤ MU, ∃ d_k : ℝ, l₀ + 3 * δ / 4 ≤ d_k ∧
      (d < d_k ∨ l₀ + 3 * δ / 4 + (k : ℝ) * (δ / 4) ≤ d_k) ∧
      RectSol m H φ ψ a b c d r₀ l₀ δ (a - αV k) (b + αV k) (l₀ - 3 * δ / 4) d_k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨l₀ + 3 * δ / 4, le_rfl, Or.inr (by simp), ?_⟩
      simpa [αV] using hstrip0
    | succ k ih =>
      intro hk
      obtain ⟨d_k, hdk_ge, hdk_prog, hgood_k⟩ := ih (Nat.le_of_succ_le hk)
      have hα_next := hαV_ge (k + 1) (le_trans hk (Nat.le_add_right _ _))
      have hdec := hαV_dec k
      by_cases hdone : d < d_k
      · refine ⟨d_k, hdk_ge, Or.inl hdone,
          rectSol_mono hgood_k (by linarith only [hdec]) (by linarith only [hdec]) le_rfl le_rfl
            ⟨by linarith only [hr₀.1, hα_next, hδ], by linarith only [hr₀.2, hα_next, hδ]⟩
            hgood_k.2.1⟩
      · push Not at hdone
        have hdk_lin : l₀ + 3 * δ / 4 + (k : ℝ) * (δ / 4) ≤ d_k := by
          rcases hdk_prog with hlt | hle
          · linarith only [hlt, hdone]
          · exact hle
        obtain ⟨d_next, hdn_gt, hgood_next⟩ :=
          hrow_up hα_next hdec (hαV_le k) le_rfl hdk_ge hdone hgood_k
        refine ⟨d_next, by linarith only [hdk_ge, hdn_gt, hδ],
          Or.inr (by push_cast; linarith only [hdk_lin, hdn_gt]), hgood_next⟩
  obtain ⟨d_top, hd_top_ge, hd_top_prog, hgood_top⟩ := hup MU le_rfl
  have hd_top_gt : d < d_top := by
    rcases hd_top_prog with hlt | hle
    · exact hlt
    · have := (div_lt_iff₀ (by linarith only [hδ] : (0 : ℝ) < δ / 4)).mp hMU
      linarith only [this, hle]
  have hdn : ∀ k ≤ MD, ∃ c_k : ℝ, c_k ≤ l₀ - 3 * δ / 4 ∧
      (c_k < c ∨ c_k ≤ l₀ - 3 * δ / 4 - (k : ℝ) * (δ / 4)) ∧
      RectSol m H φ ψ a b c d r₀ l₀ δ (a - αV (MU + k)) (b + αV (MU + k)) c_k d_top := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨l₀ - 3 * δ / 4, le_rfl, Or.inr (by simp), by simpa using hgood_top⟩
    | succ k ih =>
      intro hk
      obtain ⟨c_k, hck_le, hck_prog, hgood_k⟩ := ih (Nat.le_of_succ_le hk)
      have hα_next := hαV_ge (MU + (k + 1)) (Nat.add_le_add_left hk MU)
      have hdec : αV (MU + (k + 1)) < αV (MU + k) := by
        simpa [Nat.add_assoc] using hαV_dec (MU + k)
      by_cases hdone : c_k < c
      · refine ⟨c_k, hck_le, Or.inl hdone,
          rectSol_mono hgood_k (by linarith only [hdec]) (by linarith only [hdec]) le_rfl le_rfl
            ⟨by linarith only [hr₀.1, hα_next, hδ], by linarith only [hr₀.2, hα_next, hδ]⟩
            hgood_k.2.1⟩
      · push Not at hdone
        have hck_lin : c_k ≤ l₀ - 3 * δ / 4 - (k : ℝ) * (δ / 4) := by
          rcases hck_prog with hlt | hle
          · linarith only [hlt, hdone]
          · exact hle
        obtain ⟨c_next, hcn_lt, hgood_next⟩ :=
          hrow_down hα_next hdec (hαV_le (MU + k)) hdone hck_le hd_top_ge hgood_k
        refine ⟨c_next, by linarith only [hck_le, hcn_lt, hδ],
          Or.inr (by push_cast; linarith only [hck_lin, hcn_lt]), hgood_next⟩
  obtain ⟨c_bot, _, hc_bot_prog, hgood_fin⟩ := hdn MD le_rfl
  have hc_bot_lt : c_bot < c := by
    rcases hc_bot_prog with hlt | hle
    · exact hlt
    · have := (div_lt_iff₀ (by linarith only [hδ] : (0 : ℝ) < δ / 4)).mp hMD
      linarith only [this, hle]
  have hα_fin : 0 < αV (MU + MD) := by linarith only [hαV_ge (MU + MD) le_rfl, hδ]
  rcases hgood_fin with ⟨_, _, ha_f, hb_f, hc_f, hd_f, u_fin, hu_cm, hu_sol, hu_h, hu_v⟩
  let U_fin := Ioo (a - αV (MU + MD)) (b + αV (MU + MD)) ×ˢ Ioo c_bot d_top
  have hI_fin : Icc a b ⊆ Ioo (a - αV (MU + MD)) (b + αV (MU + MD)) :=
    fun r hr ↦ ⟨by linarith only [hr.1, hα_fin], by linarith only [hr.2, hα_fin]⟩
  have hJ_fin : Icc c d ⊆ Ioo c_bot d_top :=
    fun l hl ↦ ⟨by linarith only [hl.1, hc_bot_lt], by linarith only [hl.2, hd_top_gt]⟩
  obtain ⟨hOm_fin, _, _⟩ := hcollar_Icc ha_f hb_f hc_f hd_f
  exact ⟨U_fin, isOpen_Ioo.prod isOpen_Ioo, Set.prod_mono hI_fin hJ_fin,
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hOm_fin,
    u_fin, hu_cm, hu_sol, fun r hr ↦ hu_h r (hI_fin hr), fun l hl ↦ hu_v l (hJ_fin hl)⟩

end GridContinuation

end TauCeti.PDE

end
