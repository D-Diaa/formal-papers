/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BanachStrongConvexity
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import PaperLib.Analysis.Convex.BrondstedRockafellar
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Banach Strong Duality and Fréchet Differentiability of the Conjugate

Subdifferential surjectivity and global Fréchet differentiability of the Fenchel conjugate on real
Banach spaces (Zălinescu Theorem 3.5.8 and Corollary 3.5.11), together with an infinite-dimensional
Hilbert witness on `ℓ²(ℕ, ℝ)` and an incomplete pre-Hilbert counterexample demonstrating
necessity of Banach completeness.

## Main declarations

* **Banach strong duality & conjugate smoothness**:
  `Convex.fenchelConjugate_strongDualPairing_ne_bot`,
  `Convex.fenchelConjugate_strongDualPairing_ne_top`,
  `Convex.existsUnique_mem_subdifferential_strongDual`,
  `Convex.toReal_fenchelConjugate_eq_pairing_sub_of_mem_subdifferential`,
  `Convex.toReal_fenchelConjugate_sub_sub_pairing_bounds_of_mem_subdifferential`,
  `Convex.hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential`,
  `Convex.differentiable_toReal_fenchelConjugate`,
  `Convex.continuous_toReal_fenchelConjugate`,
  `Convex.convexOn_toReal_fenchelConjugate_strongDual`.
* **Witnesses & counterexample**: `Convex.lp_two_strongConvex_duality_witness`,
  `Convex.finiteSupportL2_incomplete_counterexample`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Convex

open TauCeti

/-! ### Subdifferential surjectivity and conjugate Fréchet differentiability on Banach spaces -/

section BanachStrongDuality

section ConjugateDomain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any proper function `f : X → EReal`, the Fenchel conjugate with respect to
`strongDualPairing` never takes the value `⊥`. -/
theorem fenchelConjugate_strongDualPairing_ne_bot {f : X → EReal} (hf_prop : IsProper f)
    (ξ : StrongDual ℝ X) :
    fenchelConjugate strongDualPairing f ξ ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := (isProper_iff.1 hf_prop).2
  exact fenchelConjugate_ne_bot strongDualPairing hx₀ ξ

private lemma isMinOn_sub_strongDual_iff_mem_subdifferential_aux {f : X → EReal}
    (hf_prop : IsProper f) (ξ : StrongDual ℝ X) (x : X) :
    IsMinOn (fun z ↦ f z - (ξ z : EReal)) univ x ↔ ξ ∈ subdifferential strongDualPairing f x := by
  have hf_bot : ∀ z, f z ≠ ⊥ := (isProper_iff.1 hf_prop).1
  obtain ⟨x₀, hx₀⟩ := (isProper_iff.1 hf_prop).2
  rw [isMinOn_univ_iff, mem_subdifferential_iff]
  constructor
  · intro hmin
    have hx_top : f x ≠ ⊤ := by
      intro hxt
      have hle := hmin x₀
      rw [hxt, EReal.top_sub_coe, top_le_iff] at hle
      have hne : f x₀ - (ξ x₀ : EReal) ≠ ⊤ := by
        rw [sub_eq_add_neg, ← EReal.coe_neg]
        exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
      exact hne hle
    refine ⟨hf_bot x, hx_top, fun x' ↦ ?_⟩
    rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · rw [hx']; exact le_top
    · have hle := hmin x'
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        strongDualPairing_apply, map_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · rintro ⟨_, hx_top, hsub⟩ x'
    rcases eq_or_ne (f x') ⊤ with hx' | hx'
    · rw [hx', EReal.top_sub_coe]; exact le_top
    · have hle := hsub x'
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        strongDualPairing_apply, map_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_toReal hx' (hf_bot x'),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- Explicit evaluation of the real conjugate at any subgradient pair
`ξ ∈ subdifferential strongDualPairing f x`:
`(f⋆ ξ).toReal = ξ x - (f x).toReal`. -/
theorem toReal_fenchelConjugate_eq_pairing_sub_of_mem_subdifferential {f : X → EReal}
    {x : X} {ξ : StrongDual ℝ X} (hx : ξ ∈ subdifferential strongDualPairing f x) :
    (fenchelConjugate strongDualPairing f ξ).toReal = ξ x - (f x).toReal := by
  have hfy := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential strongDualPairing hx
  rw [strongDualPairing_apply] at hfy
  linarith

end ConjugateDomain

section CompleteBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- On a real Banach space, the Fenchel conjugate of a proper, lower semicontinuous,
`μ`-strongly convex functional (`0 < μ`) is everywhere finite (`≠ ⊤`) on `StrongDual ℝ X`. -/
theorem fenchelConjugate_strongDualPairing_ne_top {f : X → EReal} {μ : ℝ}
    (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f) (hf_sc : IsStrongConvexEReal μ f)
    (hμ : 0 < μ) (ξ : StrongDual ℝ X) :
    fenchelConjugate strongDualPairing f ξ ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := (isProper_iff.1 hf_prop).2
  have hf_conv : _root_.Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} :=
    convex_epigraph_of_isStrongConvexEReal hf_sc hμ.le
  obtain ⟨x_star, ℓ_star, -, hsub_star, -⟩ :=
    exists_mem_subdifferential_norm_sub_le hf_prop hf_lsc hf_conv hx₀ zero_lt_one
  rw [← strongDualPairing_def] at hsub_star
  set C : ℝ := ξ x_star - (f x_star).toReal + ‖ξ - ℓ_star‖ ^ 2 / (2 * μ)
  have hle : fenchelConjugate strongDualPairing f ξ ≤ (C : EReal) := by
    refine fenchelConjugate_le strongDualPairing fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.sub_top]; exact bot_le
    · have hf_bot := (isProper_iff.1 hf_prop).1
      have hquad := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf_sc
        hsub_star hfx
      rw [← EReal.coe_toReal hfx (hf_bot x), strongDualPairing_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      have hnorm : (ξ - ℓ_star) (x - x_star) ≤ ‖ξ - ℓ_star‖ * ‖x - x_star‖ :=
        (le_abs_self _).trans ((ξ - ℓ_star).le_opNorm (x - x_star))
      have hsq : 0 ≤ (‖ξ - ℓ_star‖ - μ * ‖x - x_star‖) ^ 2 := sq_nonneg _
      have hcs : ‖ξ - ℓ_star‖ * ‖x - x_star‖ - (μ / 2) * ‖x - x_star‖ ^ 2 ≤
          ‖ξ - ℓ_star‖ ^ 2 / (2 * μ) := by
        have hmul : 2 * μ * (‖ξ - ℓ_star‖ * ‖x - x_star‖ - (μ / 2) * ‖x - x_star‖ ^ 2) ≤
            2 * μ * (‖ξ - ℓ_star‖ ^ 2 / (2 * μ)) := by
          have h2μ : 2 * μ ≠ 0 := by positivity
          field_simp
          linarith
        exact le_of_mul_le_mul_left hmul (by positivity)
      have hid : (ξ - ℓ_star) (x - x_star) = ξ x - ξ x_star - ℓ_star (x - x_star) := by
        rw [sub_apply, map_sub]
      rw [strongDualPairing_apply] at hquad
      linarith
  exact ne_top_of_le_ne_top (EReal.coe_ne_top C) hle

/-- **Unique subdifferential inversion on a Banach space** (Zălinescu Theorem 3.5.8): for a proper,
lower semicontinuous, `μ`-strongly convex functional (`0 < μ`) on a real Banach space `X`, every
`ξ : StrongDual ℝ X` belongs to the subdifferential of `f` at a unique point `x : X`. -/
theorem existsUnique_mem_subdifferential_strongDual {f : X → EReal} {μ : ℝ}
    (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f) (hf_sc : IsStrongConvexEReal μ f)
    (hμ : 0 < μ) (ξ : StrongDual ℝ X) :
    ∃! x : X, ξ ∈ subdifferential strongDualPairing f x := by
  let g : X → EReal := fun z ↦ f z - (ξ z : EReal)
  have hf_bot : ∀ z, f z ≠ ⊥ := (isProper_iff.1 hf_prop).1
  obtain ⟨x₀, hx₀⟩ := (isProper_iff.1 hf_prop).2
  have hg_sc : IsStrongConvexEReal μ g := isStrongConvexEReal_sub_continuousLinearMap hf_sc ξ
  have hg_bot : ∀ z, g z ≠ ⊥ := (isStrongConvexEReal_iff.1 hg_sc).1
  have hg_lsc : LowerSemicontinuous g := by
    simpa only [g, Function.comp_apply, Pi.neg_apply, EReal.coe_neg, ← sub_eq_add_neg] using
      hf_lsc.add' (continuous_coe_real_ereal.comp ξ.continuous.neg).lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  set m : EReal := ⨅ z : X, g z
  have hm_top : m ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (iInf_le g x₀)
    rw [show g x₀ = f x₀ + ((-ξ x₀ : ℝ) : EReal) from by simp [g, sub_eq_add_neg]]
    exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _)
  have hconj_top := fenchelConjugate_strongDualPairing_ne_top hf_prop hf_lsc hf_sc hμ ξ
  set M : ℝ := (fenchelConjugate strongDualPairing f ξ).toReal
  have hm_ge : ((-M : ℝ) : EReal) ≤ m := by
    refine le_iInf fun z ↦ ?_
    rcases eq_or_ne (f z) ⊤ with hfz | hfz
    · simp [g, hfz]
    · have hfy := le_toReal_add_toReal_fenchelConjugate strongDualPairing hfz hconj_top
      rw [strongDualPairing_apply] at hfy
      change ((-M : ℝ) : EReal) ≤ f z - (ξ z : EReal)
      rw [← EReal.coe_toReal hfz (hf_bot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hm_bot : m ≠ ⊥ := fun h ↦ EReal.coe_ne_bot (-M) (le_bot_iff.1 (h ▸ hm_ge))
  set r : ℝ := m.toReal
  have hm_coe : (r : EReal) = m := EReal.coe_toReal hm_top hm_bot
  have hex_seq : ∀ n : ℕ, ∃ z : X, g z < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    intro n
    have hlt : m < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hm_coe, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    simpa only [m, iInf_lt_iff] using hlt
  choose u hu_lt using hex_seq
  have hu_top : ∀ n : ℕ, g (u n) ≠ ⊤ := fun n htop ↦
    not_le_of_gt (hu_lt n) (htop ▸ le_top)
  have hu_real_lt : ∀ n : ℕ, (g (u n)).toReal < r + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have h := hu_lt n
    rwa [← EReal.coe_toReal (hu_top n) (hg_bot (u n)), EReal.coe_lt_coe_iff] at h
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < μ * ε ^ 2 / 8 by positivity)
    refine ⟨N, fun m_idx hm_idx n_idx hn_idx ↦ ?_⟩
    set w : X := (1 / 2 : ℝ) • u m_idx + (1 / 2 : ℝ) • u n_idx
    have hg_sc_dom := (isStrongConvexEReal_iff.1 hg_sc).2
    have hw_top : g w ≠ ⊤ :=
      hg_sc_dom.1 (hu_top m_idx) (hu_top n_idx) (by norm_num) (by norm_num) (by norm_num)
    have hsc := hg_sc_dom.2
    have hmid := hsc (hu_top m_idx) (hu_top n_idx) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hw_ge : r ≤ (g w).toReal := by
      have hle : (r : EReal) ≤ g w := hm_coe.symm ▸ iInf_le g w
      rwa [← EReal.coe_toReal hw_top (hg_bot w), EReal.coe_le_coe_iff] at hle
    have hm1 : 1 / ((m_idx : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_idx 1)
    have hn1 : 1 / ((n_idx : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_idx 1)
    have hdist_sq : ‖u m_idx - u n_idx‖ ^ 2 < ε ^ 2 := by
      have h8 : (μ / 8) * ‖u m_idx - u n_idx‖ ^ 2 < μ * ε ^ 2 / 8 := by
        have hlt1 := hu_real_lt m_idx
        have hlt2 := hu_real_lt n_idx
        linarith
      nlinarith
    rw [dist_eq_norm]
    by_contra! hle
    have hsq : ε ^ 2 ≤ ‖u m_idx - u n_idx‖ ^ 2 := pow_le_pow_left₀ hε.le hle 2
    linarith
  obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_le_of_lt : ∀ b : ℝ, r < b → g x_star ≤ (b : EReal) := by
    intro b hb
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
    have hev : ∀ᶠ n : ℕ in atTop, u n ∈ g ⁻¹' Iic (b : EReal) := by
      refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hlt : g (u n) < (b : EReal) :=
        (hu_lt n).trans (EReal.coe_lt_coe_iff.2 (by linarith))
      exact hlt.le
    exact (hg_lsc.isClosed_preimage (b : EReal)).mem_of_tendsto hx_lim hev
  have hx_le : g x_star ≤ (r : EReal) := by
    rcases eq_or_ne (g x_star) ⊤ with htop | htop
    · exfalso
      have h1 := hx_le_of_lt (r + 1) (lt_add_one r)
      rw [htop, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    · rw [← EReal.coe_toReal htop (hg_bot x_star), EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hb := hx_le_of_lt (r + ε) (lt_add_of_pos_right r hε)
      rwa [← EReal.coe_toReal htop (hg_bot x_star), EReal.coe_le_coe_iff] at hb
  have hx_min : IsMinOn g univ x_star := by
    rw [isMinOn_univ_iff]
    intro z
    exact hx_le.trans (hm_coe ▸ iInf_le g z)
  have hx_sub : ξ ∈ subdifferential strongDualPairing f x_star :=
    (isMinOn_sub_strongDual_iff_mem_subdifferential_aux hf_prop ξ x_star).1 hx_min
  exact ⟨x_star, hx_sub, fun y hy_sub ↦
    eq_of_mem_subdifferential_of_isStrongConvexEReal_pairing hf_sc hμ hy_sub hx_sub⟩

section ConjugateSmoothness

variable {f : X → EReal} {μ : ℝ} (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
  (hf_sc : IsStrongConvexEReal μ f) (hμ : 0 < μ)
include hf_prop hf_lsc hf_sc hμ

/-- **Quadratic Fréchet-Taylor sandwich for the Fenchel conjugate** at any subgradient pair
`(x, ξ)` on `StrongDual ℝ X`:
`0 ≤ (f⋆ (ξ + h)).toReal - (f⋆ ξ).toReal - h x ≤ (1 / (2 * μ)) * ‖h‖ ^ 2`. -/
theorem toReal_fenchelConjugate_sub_sub_pairing_bounds_of_mem_subdifferential
    {x : X} {ξ : StrongDual ℝ X} (hx : ξ ∈ subdifferential strongDualPairing f x)
    (h : StrongDual ℝ X) :
    0 ≤ (fenchelConjugate strongDualPairing f (ξ + h)).toReal -
        (fenchelConjugate strongDualPairing f ξ).toReal - h x ∧
      (fenchelConjugate strongDualPairing f (ξ + h)).toReal -
        (fenchelConjugate strongDualPairing f ξ).toReal - h x ≤
          (1 / (2 * μ)) * ‖h‖ ^ 2 := by
  obtain ⟨x', hx', -⟩ := existsUnique_mem_subdifferential_strongDual hf_prop hf_lsc hf_sc hμ (ξ + h)
  have hval := toReal_fenchelConjugate_eq_pairing_sub_of_mem_subdifferential hx
  have hval' := toReal_fenchelConjugate_eq_pairing_sub_of_mem_subdifferential hx'
  have hx_top : f x ≠ ⊤ := ne_top_of_mem_subdifferential strongDualPairing hx
  have hx'_top : f x' ≠ ⊤ := ne_top_of_mem_subdifferential strongDualPairing hx'
  have hconj'_top := fenchelConjugate_strongDualPairing_ne_top hf_prop hf_lsc hf_sc hμ (ξ + h)
  have hlow_fy := le_toReal_add_toReal_fenchelConjugate strongDualPairing hx_top hconj'_top
  rw [strongDualPairing_apply, add_apply] at hlow_fy
  have hlow : 0 ≤ (fenchelConjugate strongDualPairing f (ξ + h)).toReal -
      (fenchelConjugate strongDualPairing f ξ).toReal - h x := by
    linarith
  have hquad := toReal_add_pairing_add_half_mul_norm_sq_le_of_mem_subdifferential hf_sc
    hx hx'_top
  rw [strongDualPairing_apply, map_sub] at hquad
  have hnorm : h (x' - x) ≤ ‖h‖ * ‖x' - x‖ := (le_abs_self _).trans (h.le_opNorm (x' - x))
  have hsq : ‖h‖ * ‖x' - x‖ - (μ / 2) * ‖x' - x‖ ^ 2 ≤ (1 / (2 * μ)) * ‖h‖ ^ 2 := by
    have h0 : 0 ≤ (‖h‖ - μ * ‖x' - x‖) ^ 2 := sq_nonneg _
    have h2μ : 0 < 2 * μ := by positivity
    have hmul : (2 * μ) * (‖h‖ * ‖x' - x‖ - (μ / 2) * ‖x' - x‖ ^ 2) ≤
        (2 * μ) * ((1 / (2 * μ)) * ‖h‖ ^ 2) := by
      have hne : 2 * μ ≠ 0 := h2μ.ne'
      field_simp
      linarith
    exact le_of_mul_le_mul_left hmul h2μ
  have hupp : (fenchelConjugate strongDualPairing f (ξ + h)).toReal -
      (fenchelConjugate strongDualPairing f ξ).toReal - h x ≤ (1 / (2 * μ)) * ‖h‖ ^ 2 := by
    rw [hval, hval', add_apply]
    have hlin : h x' - h x = h (x' - x) := (map_sub h x' x).symm
    linarith
  exact ⟨hlow, hupp⟩

/-- **Global Fréchet differentiability of the Fenchel conjugate on a Banach space**
(Zălinescu Corollary 3.5.11): for any `ξ ∈ subdifferential strongDualPairing f x`, the derivative
of `η ↦ (fenchelConjugate strongDualPairing f η).toReal` at `ξ` is
`NormedSpace.inclusionInDoubleDual ℝ X x`. -/
theorem hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential
    {x : X} {ξ : StrongDual ℝ X} (hx : ξ ∈ subdifferential strongDualPairing f x) :
    HasFDerivAt (fun η : StrongDual ℝ X ↦ (fenchelConjugate strongDualPairing f η).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X x) ξ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have hδ : 0 < 2 * μ * c := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : StrongDual ℝ X) hδ] with h hh
  rw [mem_ball, dist_zero_right] at hh
  obtain ⟨hlow, hupp⟩ :=
    toReal_fenchelConjugate_sub_sub_pairing_bounds_of_mem_subdifferential hf_prop hf_lsc hf_sc hμ
      hx h
  rw [NormedSpace.dual_def, Real.norm_eq_abs, abs_of_nonneg hlow]
  have hquad : (1 / (2 * μ)) * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have hmul : (1 / (2 * μ)) * ‖h‖ ≤ c := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    calc (1 / (2 * μ)) * ‖h‖ ^ 2 = ((1 / (2 * μ)) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)
  exact hupp.trans hquad

/-- Global Fréchet differentiability of `η ↦ (fenchelConjugate strongDualPairing f η).toReal` on
`StrongDual ℝ X`. -/
theorem differentiable_toReal_fenchelConjugate :
    Differentiable ℝ (fun η : StrongDual ℝ X ↦ (fenchelConjugate strongDualPairing f η).toReal) :=
  fun ξ ↦ by
    obtain ⟨_, hx, -⟩ := existsUnique_mem_subdifferential_strongDual hf_prop hf_lsc hf_sc hμ ξ
    exact (hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential hf_prop hf_lsc hf_sc hμ
      hx).differentiableAt

/-- Global continuity of `η ↦ (fenchelConjugate strongDualPairing f η).toReal` on
`StrongDual ℝ X`. -/
theorem continuous_toReal_fenchelConjugate :
    Continuous (fun η : StrongDual ℝ X ↦ (fenchelConjugate strongDualPairing f η).toReal) :=
  (differentiable_toReal_fenchelConjugate hf_prop hf_lsc hf_sc hμ).continuous

/-- Global convexity of `η ↦ (fenchelConjugate strongDualPairing f η).toReal` on
`StrongDual ℝ X`. -/
theorem convexOn_toReal_fenchelConjugate_strongDual :
    ConvexOn ℝ univ (fun η : StrongDual ℝ X ↦ (fenchelConjugate strongDualPairing f η).toReal) := by
  have hdom : {η : StrongDual ℝ X | fenchelConjugate strongDualPairing f η ≠ ⊤} = univ := by
    ext η
    simp [fenchelConjugate_strongDualPairing_ne_top hf_prop hf_lsc hf_sc hμ η]
  rw [← hdom]
  exact convexOn_toReal (convex_epigraph_fenchelConjugate strongDualPairing f)
    (fenchelConjugate_strongDualPairing_ne_bot hf_prop)

end ConjugateSmoothness

end CompleteBanach

end BanachStrongDuality

/-! ### Infinite-dimensional Banach witness and completeness-sharpness counterexample -/

section Witnesses

private lemma isStrongConvexEReal_one_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsStrongConvexEReal 1 (fun x : H ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  refine isStrongConvexEReal_coe (strongConvexOn_iff_convex.2 ?_)
  have hconst : (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x; ring
  rw [hconst]
  exact convexOn_const 0 convex_univ

private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  set d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  have hli : LinearIndependent ℝ
      (fun i : Fin (d + 1) ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 1) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x i.1) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_single, lp.coeFn_zero, Pi.zero_apply] at hval
    have hsum : ∑ j : Fin (d + 1), c j * (Pi.single (M := fun _ : ℕ ↦ ℝ) j.1 (1 : ℝ)) i.1 =
        c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hjne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
        simp [Pi.single_eq_of_ne hjne]
      · simp
    simpa only [hsum] using hval
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- **Infinite-dimensional Banach witness** on `ℓ²(ℕ, ℝ)`: the quadratic potential
`f x = (1 / 2) * ‖x‖ ^ 2` is proper, lower semicontinuous, and `1`-strongly convex on the
infinite-dimensional Banach space `lp (fun _ : ℕ ↦ ℝ) 2`, and for every
`ξ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` with Riesz representer
`z = (InnerProductSpace.toDual ℝ _).symm ξ`, we have
`ξ ∈ subdifferential strongDualPairing f z`, `f⋆ ξ = (1 / 2) * ‖ξ‖ ^ 2`, and the Fréchet
derivative of `f⋆` at `ξ` equals `NormedSpace.inclusionInDoubleDual ℝ _ z`. -/
theorem lp_two_strongConvex_duality_witness :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let f : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    ¬ FiniteDimensional ℝ X ∧ CompleteSpace X ∧ IsProper f ∧ LowerSemicontinuous f ∧
      IsStrongConvexEReal 1 f ∧ ∀ ξ : StrongDual ℝ X,
        let z := (InnerProductSpace.toDual ℝ X).symm ξ
        ξ ∈ subdifferential strongDualPairing f z ∧
        fenchelConjugate strongDualPairing f ξ = (((1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : EReal) ∧
        HasFDerivAt (fun η : StrongDual ℝ X ↦ (fenchelConjugate strongDualPairing f η).toReal)
          (NormedSpace.inclusionInDoubleDual ℝ X z) ξ := by
  dsimp only
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let f : X → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hprop : IsProper f := isProper_coe (fun x : X ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
  have hlsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  have hsc : IsStrongConvexEReal 1 f := isStrongConvexEReal_one_half_norm_sq
  refine ⟨not_finiteDimensional_lp_two, inferInstance, hprop, hlsc, hsc, fun ξ ↦ ?_⟩
  set z : X := (InnerProductSpace.toDual ℝ X).symm ξ
  have hz_eq : ∀ x : X, ξ x = ⟪z, x⟫ := fun x ↦ by
    rw [← (InnerProductSpace.toDual ℝ X).apply_symm_apply ξ]
    rfl
  have hsub : ξ ∈ subdifferential strongDualPairing f z := by
    rw [← isMinOn_sub_strongDual_iff_mem_subdifferential_aux hprop ξ z, isMinOn_univ_iff]
    intro x
    change (((1 / 2 : ℝ) * ‖z‖ ^ 2 - ξ z : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖x‖ ^ 2 - ξ x : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, hz_eq z, hz_eq x, real_inner_self_eq_norm_sq]
    have hsq : 0 ≤ ‖x - z‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    have hcomm : ⟪x, z⟫ = ⟪z, x⟫ := real_inner_comm _ _
    linarith
  have hconj : fenchelConjugate strongDualPairing f ξ = (((1 / 2 : ℝ) * ‖ξ‖ ^ 2 : ℝ) : EReal) := by
    have hne_top := fenchelConjugate_strongDualPairing_ne_top hprop hlsc hsc zero_lt_one ξ
    have hne_bot := fenchelConjugate_strongDualPairing_ne_bot hprop ξ
    rw [← EReal.coe_toReal hne_top hne_bot,
      toReal_fenchelConjugate_eq_pairing_sub_of_mem_subdifferential hsub,
      EReal.coe_eq_coe_iff, hz_eq z, real_inner_self_eq_norm_sq]
    dsimp only [f]
    rw [EReal.toReal_coe, show ‖z‖ = ‖ξ‖ from (InnerProductSpace.toDual ℝ X).symm.norm_map ξ]
    ring
  exact ⟨hsub, hconj,
    hasFDerivAt_toReal_fenchelConjugate_of_mem_subdifferential hprop hlsc hsc zero_lt_one hsub⟩

/-- **Incomplete normed-space counterexample** on `E₀ := TauCeti.finiteSupportL2 ℝ`:
the quadratic potential `f₀ x = (1 / 2) * ‖x‖ ^ 2` is proper, continuous, and `1`-strongly convex on
the incomplete pre-Hilbert space `E₀`, yet the functional `ξ x = ∑ k, x k / (k + 1)` induced by
`a k = 1 / (k + 1)` in `ℓ² \ E₀` admits neither a minimizer of `f₀ - ξ` nor a subdifferential
point in `E₀`, and the Fréchet derivative of `f₀⋆` at `ξ` lies outside
`Set.range (NormedSpace.inclusionInDoubleDual ℝ E₀)`. -/
theorem finiteSupportL2_incomplete_counterexample :
    let E₀ := TauCeti.finiteSupportL2 ℝ
    let f₀ : E₀ → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    ¬ CompleteSpace E₀ ∧ IsProper f₀ ∧ Continuous f₀ ∧ IsStrongConvexEReal 1 f₀ ∧
      ∃ (a : lp (fun _ : ℕ ↦ ℝ) 2) (ξ : StrongDual ℝ E₀),
        (∀ k : ℕ, a k = 1 / ((k : ℝ) + 1)) ∧ a ∉ E₀ ∧
        (∀ x : E₀, ξ x = ⟪a, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫) ∧
        (¬ ∃ x : E₀, IsMinOn (fun z ↦ f₀ z - (ξ z : EReal)) univ x) ∧
        (¬ ∃ x : E₀, ξ ∈ subdifferential strongDualPairing f₀ x) ∧
        (∃ Φ : StrongDual ℝ (StrongDual ℝ E₀),
          HasFDerivAt (fun η : StrongDual ℝ E₀ ↦ (fenchelConjugate strongDualPairing f₀ η).toReal)
            Φ ξ ∧ Φ ∉ Set.range (NormedSpace.inclusionInDoubleDual ℝ E₀)) := by
  dsimp only
  let l2 := lp (fun _ : ℕ ↦ ℝ) 2
  let E₀ := TauCeti.finiteSupportL2 ℝ
  let f₀ : E₀ → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  have hprop : IsProper f₀ := isProper_coe (fun x : E₀ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
  have hcont : Continuous f₀ :=
    continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2))
  have hsc : IsStrongConvexEReal 1 f₀ := isStrongConvexEReal_one_half_norm_sq
  have ha_mem : Memℓp (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) 2 := by
    apply memℓp_gen
    have hsum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
      have h2 := Real.summable_one_div_nat_pow.2 one_lt_two
      rw [← summable_nat_add_iff 1] at h2
      simpa only [Nat.cast_add, Nat.cast_one] using h2
    refine hsum.congr fun k ↦ ?_
    simp
  let a : l2 := ⟨fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1), ha_mem⟩
  have ha_not : a ∉ E₀ := by
    rw [mem_finiteSupportL2_iff]
    have hsupp : Function.support (fun k : ℕ ↦ a k) = univ := by
      ext k
      simp only [Function.mem_support, mem_univ, iff_true, a]
      positivity
    rw [hsupp]
    exact Set.infinite_univ
  let ξ : StrongDual ℝ E₀ := (innerSL ℝ a).comp E₀.subtypeL
  have hξ_apply : ∀ x : E₀, ξ x = ⟪a, (x : l2)⟫ := fun x ↦ rfl
  have hno_min : ¬ ∃ x : E₀, IsMinOn (fun z ↦ f₀ z - (ξ z : EReal)) univ x := by
    rintro ⟨x, hx⟩
    have hx_ne : (x : l2) ≠ a := fun h ↦ ha_not (h ▸ x.2)
    have hr_pos : 0 < dist a (x : l2) := dist_pos.2 hx_ne.symm
    obtain ⟨z, hzE, hzd⟩ :=
      Metric.mem_closure_iff.1 ((dense_finiteSupportL2 ℝ) a) (dist a (x : l2)) hr_pos
    let y : E₀ := ⟨z, hzE⟩
    have hle := hx (mem_univ y)
    change (((1 / 2 : ℝ) * ‖x‖ ^ 2 - ξ x : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * ‖y‖ ^ 2 - ξ y : ℝ) : EReal) at hle
    rw [EReal.coe_le_coe_iff, hξ_apply x, hξ_apply y, show ‖x‖ = ‖(x : l2)‖ from rfl,
      show ‖y‖ = ‖(y : l2)‖ from rfl] at hle
    have hsq_lt : ‖(y : l2) - a‖ ^ 2 < ‖(x : l2) - a‖ ^ 2 := by
      have h1 : ‖(y : l2) - a‖ < ‖(x : l2) - a‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (y : l2) a, dist_comm (x : l2) a]
        exact hzd
      exact sq_lt_sq' (by linarith [norm_nonneg ((y : l2) - a)]) h1
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsq_lt
    have hc1 : ⟪(x : l2), a⟫ = ⟪a, (x : l2)⟫ := real_inner_comm _ _
    have hc2 : ⟪(y : l2), a⟫ = ⟪a, (y : l2)⟫ := real_inner_comm _ _
    linarith
  have hno_sub : ¬ ∃ x : E₀, ξ ∈ subdifferential strongDualPairing f₀ x := by
    rintro ⟨x, hx⟩
    exact hno_min ⟨x, (isMinOn_sub_strongDual_iff_mem_subdifferential_aux hprop ξ x).2 hx⟩
  let res : StrongDual ℝ l2 →ₗᵢ[ℝ] StrongDual ℝ E₀ :=
    { toLinearMap :=
        { toFun := fun ψ ↦ ψ.comp E₀.subtypeL
          map_add' := fun ψ₁ ψ₂ ↦ by ext x; simp
          map_smul' := fun c ψ ↦ by ext x; simp }
      norm_map' := fun ψ ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun x ↦ ?_
          exact ψ.le_opNorm (x : l2)
        · refine ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg _) fun z ↦ ?_
          have hmem : ∀ u ∈ (E₀ : Set l2), ‖ψ u‖ ≤ ‖ψ.comp E₀.subtypeL‖ * ‖u‖ := by
            intro u hu
            exact (ψ.comp E₀.subtypeL).le_opNorm ⟨u, hu⟩
          exact (dense_finiteSupportL2 ℝ).induction hmem
            (isClosed_le (continuous_norm.comp ψ.continuous)
              (continuous_const.mul continuous_norm)) z }
  let resEquiv : StrongDual ℝ l2 ≃ₗᵢ[ℝ] StrongDual ℝ E₀ :=
    LinearIsometryEquiv.ofSurjective res (Submodule.surjective_precomp_subtypeL E₀)
  have hresEquiv_apply : ∀ (ψ : StrongDual ℝ l2) (x : E₀), resEquiv ψ x = ψ (x : l2) :=
    fun _ _ ↦ rfl
  have hresEquiv_symm_apply : ∀ (η : StrongDual ℝ E₀) (x : E₀),
      resEquiv.symm η (x : l2) = η x := fun η x ↦ by
    rw [← hresEquiv_apply (resEquiv.symm η) x, resEquiv.apply_symm_apply]
  have hconj_eq : ∀ η : StrongDual ℝ E₀,
      (fenchelConjugate strongDualPairing f₀ η).toReal = (1 / 2 : ℝ) * ‖η‖ ^ 2 := by
    intro η
    set ηBar : StrongDual ℝ l2 := resEquiv.symm η
    set z_η : l2 := (InnerProductSpace.toDual ℝ l2).symm ηBar
    have hz_η_norm : ‖z_η‖ = ‖η‖ := by
      rw [LinearIsometryEquiv.norm_map, resEquiv.symm.norm_map]
    have hη_eq : ∀ x : E₀, η x = ⟪z_η, (x : l2)⟫ := fun x ↦ by
      rw [← hresEquiv_symm_apply η x]
      change ηBar (x : l2) = ⟪z_η, (x : l2)⟫
      rw [← (InnerProductSpace.toDual ℝ l2).apply_symm_apply ηBar]
      rfl
    have hupper : fenchelConjugate strongDualPairing f₀ η ≤
        (((1 / 2 : ℝ) * ‖η‖ ^ 2 : ℝ) : EReal) := by
      refine fenchelConjugate_le strongDualPairing fun x ↦ ?_
      rw [strongDualPairing_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h1 : η x ≤ ‖η‖ * ‖x‖ := (le_abs_self _).trans (η.le_opNorm x)
      have h2 : 0 ≤ (‖η‖ - ‖x‖) ^ 2 := sq_nonneg _
      linarith
    have hlower : (((1 / 2 : ℝ) * ‖η‖ ^ 2 : ℝ) : EReal) ≤
        fenchelConjugate strongDualPairing f₀ η := by
      have hbot := fenchelConjugate_strongDualPairing_ne_bot hprop η
      have htop := ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hδ : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by positivity)
      obtain ⟨z, hzE, hzd⟩ :=
        Metric.mem_closure_iff.1 ((dense_finiteSupportL2 ℝ) z_η) (Real.sqrt (2 * ε)) hδ
      let x : E₀ := ⟨z, hzE⟩
      have h1 : ‖(x : l2) - z_η‖ < Real.sqrt (2 * ε) := by
        rw [← dist_eq_norm, dist_comm]
        exact hzd
      have hdist_sq : ‖(x : l2) - z_η‖ ^ 2 < 2 * ε := by
        have h2 := sq_lt_sq' (by linarith [norm_nonneg ((x : l2) - z_η)]) h1
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hsub := sub_le_fenchelConjugate strongDualPairing f₀ x η
      rw [strongDualPairing_apply] at hsub
      change (↑(η x) - (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) ≤ _ at hsub
      rw [← EReal.coe_sub, ← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hsub
      have hnorm_x : ‖x‖ = ‖(x : l2)‖ := rfl
      have hc : ⟪z_η, (x : l2)⟫ = ⟪(x : l2), z_η⟫ := real_inner_comm _ _
      rw [norm_sub_sq_real, hz_η_norm] at hdist_sq
      rw [hη_eq x, hnorm_x, hc] at hsub
      linarith
    have heq_ereal : fenchelConjugate strongDualPairing f₀ η =
        (((1 / 2 : ℝ) * ‖η‖ ^ 2 : ℝ) : EReal) :=
      le_antisymm hupper hlower
    rw [heq_ereal, EReal.toReal_coe]
  let Φ : StrongDual ℝ (StrongDual ℝ E₀) :=
    (NormedSpace.inclusionInDoubleDual ℝ l2 a).comp
      resEquiv.symm.toLinearIsometry.toContinuousLinearMap
  have hξ_res : resEquiv (innerSL ℝ a) = ξ := by
    ext x; rfl
  have hΦ_deriv : HasFDerivAt
      (fun η : StrongDual ℝ E₀ ↦ (fenchelConjugate strongDualPairing f₀ η).toReal) Φ ξ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro c hc
    have hδ : 0 < 2 * c := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : StrongDual ℝ E₀) hδ] with h hh
    rw [mem_ball, dist_zero_right] at hh
    rw [hconj_eq (ξ + h), hconj_eq ξ]
    set z_h : l2 := (InnerProductSpace.toDual ℝ l2).symm (resEquiv.symm h)
    have hz_h_norm : ‖z_h‖ = ‖h‖ := by
      rw [LinearIsometryEquiv.norm_map, resEquiv.symm.norm_map]
    have h2 : resEquiv.symm h = innerSL ℝ z_h := by
      ext u
      rw [← (InnerProductSpace.toDual ℝ l2).apply_symm_apply (resEquiv.symm h)]
      rfl
    have h_sum_norm : ‖ξ + h‖ ^ 2 = ‖a + z_h‖ ^ 2 := by
      have h1 : resEquiv.symm (ξ + h) = innerSL ℝ (a + z_h) := by
        rw [map_add, ← hξ_res, resEquiv.symm_apply_apply, h2, map_add]
      rw [← resEquiv.symm.norm_map (ξ + h), h1, innerSL_apply_norm]
    have hξ_norm : ‖ξ‖ = ‖a‖ := by
      rw [← hξ_res, resEquiv.norm_map, innerSL_apply_norm]
    have hΦ_val : Φ h = ⟪a, z_h⟫ := by
      change (resEquiv.symm h) a = ⟪a, z_h⟫
      rw [h2, innerSL_apply_apply, real_inner_comm]
    have hdiff : (1 / 2 : ℝ) * ‖ξ + h‖ ^ 2 - (1 / 2 : ℝ) * ‖ξ‖ ^ 2 - Φ h =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      rw [h_sum_norm, hξ_norm, hΦ_val, norm_add_sq_real, hz_h_norm]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hhalf : (1 / 2 : ℝ) * ‖h‖ ≤ c := by linarith
    calc (1 / 2 : ℝ) * ‖h‖ ^ 2 = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hhalf (norm_nonneg h)
  have hΦ_not_range : Φ ∉ Set.range (NormedSpace.inclusionInDoubleDual ℝ E₀) := by
    rintro ⟨x, hx⟩
    set h_test : StrongDual ℝ E₀ := resEquiv (innerSL ℝ (a - (x : l2)))
    have hval := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ E₀) ↦ Ψ h_test) hx
    rw [NormedSpace.dual_def] at hval
    have hleft : h_test x = ⟪a - (x : l2), (x : l2)⟫ := rfl
    have hright : Φ h_test = ⟪a - (x : l2), a⟫ := by
      change (resEquiv.symm h_test) a = ⟪a - (x : l2), a⟫
      rw [show resEquiv.symm h_test = innerSL ℝ (a - (x : l2)) from
        resEquiv.symm_apply_apply _, innerSL_apply_apply]
    rw [hleft, hright] at hval
    have hnorm0 : ‖a - (x : l2)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right]
      linarith
    have ha_eq : (x : l2) = a := (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))).symm
    exact ha_not (ha_eq ▸ x.2)
  exact ⟨not_completeSpace_finiteSupportL2 ℝ, hprop, hcont, hsc,
    a, ξ, fun _ ↦ rfl, ha_not, hξ_apply, hno_min, hno_sub, Φ, hΦ_deriv, hΦ_not_range⟩

end Witnesses

end Convex

end
