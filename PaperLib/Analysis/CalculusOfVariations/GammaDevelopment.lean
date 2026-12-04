/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Anzellotti–Baldo Asymptotic Developments by Γ-Convergence

When a singular perturbation family `F : ℝ → X → EReal` (`ε → 0⁺`) admits a zeroth-order `Γ`-limit
`G 0` with a degenerate minimizer set `{u | G 0 u = m 0}`, selection of physical limit states is
governed by the Anzellotti–Baldo recursive hierarchy of rescaled energies
`F^{(i + 1)}_ε(u) = (F^{(i)}_ε(u) - m_i) / ε` and their successive `Γ`-limits `G i`.

This module formalizes Anzellotti–Baldo recursive asymptotic developments by `Γ`-convergence
(`PaperLib.Analysis.CalculusOfVariations.rescaledGammaStep`,
`PaperLib.Analysis.CalculusOfVariations.HasGammaLiminfDevelopment`,
`PaperLib.Analysis.CalculusOfVariations.HasGammaLimsupDevelopment`,
`PaperLib.Analysis.CalculusOfVariations.HasGammaAsymptoticDevelopment`) of arbitrary finite order
`k : ℕ` along `𝓝[>] (0 : ℝ)`, proving closed-form polynomial rescaling, uniqueness of limit
hierarchies and minimum levels, homeomorphism invariance, polynomial constant developments, domain
localization onto lower-order minimizers, minimizer-restricted `Γ`-limit criteria, hierarchical
selection of filter and sequential `o(ε ^ k)`-approximate minimizers, and polynomial asymptotic
expansions of real global infima with explicit eventual finiteness guards.

## Main definitions

* `PaperLib.Analysis.CalculusOfVariations.rescaledGammaStep`: recursive Anzellotti–Baldo rescaled
  functional hierarchy associated to `F : ℝ → X → EReal` and real minimum levels `m : ℕ → ℝ`.
* `PaperLib.Analysis.CalculusOfVariations.HasGammaLiminfDevelopment`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaLimsupDevelopment`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaAsymptoticDevelopment`: order-`k` Anzellotti–Baldo
  `Γ`-liminf, `Γ`-limsup, and `Γ`-convergence asymptotic developments along `𝓝[>] (0 : ℝ)`.

## Main results

* `PaperLib.Analysis.CalculusOfVariations.rescaledGammaStep_eq_div_pow`,
  `PaperLib.Analysis.CalculusOfVariations.rescaledGammaStep_add`,
  `PaperLib.Analysis.CalculusOfVariations.rescaledGammaStep_congr_min`: closed-form polynomial
  rescaling, index-shift identity, and level congruence.
* `PaperLib.Analysis.CalculusOfVariations.HasGammaAsymptoticDevelopment.unique_limit`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaAsymptoticDevelopment.unique_min`,
  `PaperLib.Analysis.CalculusOfVariations.Homeomorph.hasGammaAsymptoticDevelopment_comp_iff`,
  `PaperLib.Analysis.CalculusOfVariations.hasGammaAsymptoticDevelopment_const_polynomial`:
  uniqueness of limit hierarchies and minimum levels, homeomorphism invariance, and constant
  polynomial developments.
* `PaperLib.Analysis.CalculusOfVariations.HasGammaAsymptoticDevelopment.apply_eq_top_of_ne`,
  `PaperLib.Analysis.CalculusOfVariations.HasGammaAsymptoticDevelopment.isMinOn_univ_of_ne_top`,
  `PaperLib.Analysis.CalculusOfVariations.hasGammaLiminf_sub_div_iff_on_minimizers`,
  `PaperLib.Analysis.CalculusOfVariations.hasGammaLimsup_sub_div_iff_on_minimizers`: domain
  localization onto lower-order minimizers and minimizer-restricted `Γ`-limit criteria.
* `HasGammaAsymptoticDevelopment.isMinOn_univ_of_tendsto_approxMinimizer`,
  `HasGammaAsymptoticDevelopment.isMinOn_univ_of_seq_tendsto_approxMinimizer`,
  `eventually_coe_toReal_iInf_eq_of_tendsto_rescaledGammaStep`,
  `isLittleO_toReal_iInf_sub_sum_of_tendsto_rescaledGammaStep`,
  `HasGammaAsymptoticDevelopment.isLittleO_toReal_iInf_sub_sum`,
  `HasGammaAsymptoticDevelopment.isLittleO_toReal_iInf_sub_sum_of_seqCompactSpace` (all in
  `PaperLib.Analysis.CalculusOfVariations`): hierarchical minimizer selection and order-`k`
  polynomial expansion of global infima.

## References

* G. Anzellotti and S. Baldo, *Asymptotic development by Γ-convergence* (1993), Applied Mathematics
  and Optimization 27(2), 105--123.
* A. Braides, *Γ-convergence for Beginners* (2002), Oxford University Press, Chapter 1.
* G. Dal Maso, *An Introduction to Γ-Convergence* (1993), Birkhäuser, Chapters 4, 7, and 8.

## Tags

Gamma-convergence, asymptotic development, Anzellotti-Baldo, domain localization,
singular perturbation
-/

public section

noncomputable section

open Asymptotics Filter Finset Set Topology

namespace PaperLib.Analysis.CalculusOfVariations

/-! ### Anzellotti–Baldo rescaled hierarchy and order-`k` asymptotic developments -/

section RescaledHierarchy

variable {X : Type*}

/-- Recursive Anzellotti–Baldo rescaled functional hierarchy associated to `F : ℝ → X → EReal` and
real minimum levels `m : ℕ → ℝ`: step `0` is `F`, and step `i + 1` is
`fun ε u ↦ (rescaledGammaStep F m i ε u - (m i : EReal)) / (ε : EReal)`. -/
@[expose]
def rescaledGammaStep (F : ℝ → X → EReal) (m : ℕ → ℝ) : ℕ → ℝ → X → EReal
  | 0, ε, u => F ε u
  | i + 1, ε, u => (rescaledGammaStep F m i ε u - (m i : EReal)) / (ε : EReal)

/-- The zeroth Anzellotti–Baldo rescaled step `rescaledGammaStep F m 0` is `F` itself. -/
@[simp, grind =]
theorem rescaledGammaStep_zero (F : ℝ → X → EReal) (m : ℕ → ℝ) (ε : ℝ) (u : X) :
    rescaledGammaStep F m 0 ε u = F ε u := rfl

/-- Recursive step equation for `rescaledGammaStep F m (i + 1)`. -/
@[simp, grind =]
theorem rescaledGammaStep_succ (F : ℝ → X → EReal) (m : ℕ → ℝ) (i : ℕ) (ε : ℝ) (u : X) :
    rescaledGammaStep F m (i + 1) ε u =
      (rescaledGammaStep F m i ε u - (m i : EReal)) / (ε : EReal) := rfl

/-- Closed-form polynomial expression for the `i`-th Anzellotti–Baldo rescaled step when `0 < ε`:
`rescaledGammaStep F m i ε u = (F ε u - ∑ j ∈ range i, ε ^ j * m j) / ε ^ i`. -/
theorem rescaledGammaStep_eq_div_pow (F : ℝ → X → EReal) (m : ℕ → ℝ) (i : ℕ) {ε : ℝ}
    (hε : 0 < ε) (u : X) :
    rescaledGammaStep F m i ε u =
      (F ε u - ((∑ j ∈ range i, ε ^ j * m j : ℝ) : EReal)) / ((ε ^ i : ℝ) : EReal) := by
  induction i with
  | zero =>
    simp only [rescaledGammaStep_zero, range_zero, sum_empty, pow_zero, EReal.coe_zero,
      EReal.coe_one, sub_zero, div_one]
  | succ i ih =>
    rw [rescaledGammaStep_succ, ih, sum_range_succ, pow_succ]
    have hc : 0 < ε ^ i := pow_pos hε i
    have hc_pos : (0 : EReal) < ((ε ^ i : ℝ) : EReal) := EReal.coe_pos.2 hc
    have hd_pos : (0 : EReal) < (ε : EReal) := EReal.coe_pos.2 hε
    have hcd_pos : (0 : EReal) < ((ε ^ i * ε : ℝ) : EReal) := EReal.coe_pos.2 (mul_pos hc hε)
    induction F ε u with
    | bot =>
      rw [EReal.bot_sub, EReal.bot_div_of_pos_ne_top hc_pos (EReal.coe_ne_top _),
        EReal.bot_sub, EReal.bot_div_of_pos_ne_top hd_pos (EReal.coe_ne_top _),
        EReal.bot_sub, EReal.bot_div_of_pos_ne_top hcd_pos (EReal.coe_ne_top _)]
    | coe r =>
      rw [← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_sub, ← EReal.coe_div,
        ← EReal.coe_sub, ← EReal.coe_div]
      congr 1
      have hc0 : ε ^ i ≠ 0 := hc.ne'
      have hd0 : ε ≠ 0 := hε.ne'
      field_simp
      ring
    | top =>
      rw [EReal.top_sub_coe, EReal.top_div_of_pos_ne_top hc_pos (EReal.coe_ne_top _),
        EReal.top_sub_coe, EReal.top_div_of_pos_ne_top hd_pos (EReal.coe_ne_top _),
        EReal.top_sub_coe, EReal.top_div_of_pos_ne_top hcd_pos (EReal.coe_ne_top _)]

/-- Index-shift identity: step `i + n` of `(F, m)` coincides with step `n` starting from
`rescaledGammaStep F m i` with shifted minimum levels `fun j ↦ m (i + j)`. -/
theorem rescaledGammaStep_add (F : ℝ → X → EReal) (m : ℕ → ℝ) (i n : ℕ) (ε : ℝ) (u : X) :
    rescaledGammaStep F m (i + n) ε u =
      rescaledGammaStep (rescaledGammaStep F m i) (fun j ↦ m (i + j)) n ε u := by
  induction n with
  | zero => simp
  | succ n ih => simp [← Nat.add_assoc, ih]

/-- Level congruence: `rescaledGammaStep F m i` depends only on `m j` for `j < i`. -/
theorem rescaledGammaStep_congr_min (F : ℝ → X → EReal) {m m' : ℕ → ℝ} {i : ℕ}
    (hm : ∀ j < i, m j = m' j) (ε : ℝ) (u : X) :
    rescaledGammaStep F m i ε u = rescaledGammaStep F m' i ε u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj), hm i (Nat.lt_succ_self i)]

/-- Eventual congruence of `rescaledGammaStep F m i` along `𝓝[>] (0 : ℝ)`. -/
theorem eventuallyEq_rescaledGammaStep {F F' : ℝ → X → EReal} (m : ℕ → ℝ) (i : ℕ)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = F' ε) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), rescaledGammaStep F m i ε = rescaledGammaStep F' m i ε := by
  filter_upwards [self_mem_nhdsWithin, hF] with ε hε hEq
  ext u
  rw [rescaledGammaStep_eq_div_pow F m i hε u, rescaledGammaStep_eq_div_pow F' m i hε u, hEq]

end RescaledHierarchy

section DevelopmentDefsAndStructure

variable {X : Type*} [TopologicalSpace X]

/-- Order-`k` Anzellotti–Baldo `Γ`-liminf asymptotic development along `𝓝[>] (0 : ℝ)`:
`(⨅ u : X, G j u) = m j` for `j < k` and `HasGammaLiminf (𝓝[>] 0) (rescaledGammaStep F m j) (G j)`
for `j ≤ k`. -/
@[expose]
def HasGammaLiminfDevelopment (k : ℕ) (F : ℝ → X → EReal) (G : ℕ → X → EReal)
    (m : ℕ → ℝ) : Prop :=
  (∀ j < k, (⨅ u : X, G j u) = (m j : EReal)) ∧
    ∀ j ≤ k, HasGammaLiminf (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j)

/-- Order-`k` Anzellotti–Baldo `Γ`-limsup asymptotic development along `𝓝[>] (0 : ℝ)`:
`(⨅ u : X, G j u) = m j` for `j < k` and `HasGammaLimsup (𝓝[>] 0) (rescaledGammaStep F m j) (G j)`
for `j ≤ k`. -/
@[expose]
def HasGammaLimsupDevelopment (k : ℕ) (F : ℝ → X → EReal) (G : ℕ → X → EReal)
    (m : ℕ → ℝ) : Prop :=
  (∀ j < k, (⨅ u : X, G j u) = (m j : EReal)) ∧
    ∀ j ≤ k, HasGammaLimsup (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j)

/-- Order-`k` Anzellotti–Baldo asymptotic development by `Γ`-convergence along `𝓝[>] (0 : ℝ)`:
`(⨅ u : X, G j u) = m j` for `j < k` and
`TendstoGammaFilter (𝓝[>] 0) (rescaledGammaStep F m j) (G j)` for `j ≤ k`. -/
@[expose]
def HasGammaAsymptoticDevelopment (k : ℕ) (F : ℝ → X → EReal) (G : ℕ → X → EReal)
    (m : ℕ → ℝ) : Prop :=
  (∀ j < k, (⨅ u : X, G j u) = (m j : EReal)) ∧
    ∀ j ≤ k, TendstoGammaFilter (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j)

/-- Characterization of `HasGammaLiminfDevelopment` by lower-order infima and `Γ`-liminf
inequalities at each rescaled step. -/
theorem hasGammaLiminfDevelopment_iff {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaLiminfDevelopment k F G m ↔
      (∀ j < k, (⨅ u : X, G j u) = (m j : EReal)) ∧
        ∀ j ≤ k, HasGammaLiminf (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j) := Iff.rfl

/-- Characterization of `HasGammaLimsupDevelopment` by lower-order infima and `Γ`-limsup
inequalities at each rescaled step. -/
theorem hasGammaLimsupDevelopment_iff {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaLimsupDevelopment k F G m ↔
      (∀ j < k, (⨅ u : X, G j u) = (m j : EReal)) ∧
        ∀ j ≤ k, HasGammaLimsup (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j) := Iff.rfl

/-- Characterization of `HasGammaAsymptoticDevelopment` by lower-order infima and `Γ`-convergence
at each rescaled step. -/
theorem hasGammaAsymptoticDevelopment_iff {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaAsymptoticDevelopment k F G m ↔
      (∀ j < k, (⨅ u : X, G j u) = (m j : EReal)) ∧
        ∀ j ≤ k, TendstoGammaFilter (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j) := Iff.rfl

/-- Projects the minimum-level identity `(⨅ u, G j u) = (m j : EReal)` for `j < k` from
`HasGammaLiminfDevelopment`. -/
theorem HasGammaLiminfDevelopment.iInf_eq {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLiminfDevelopment k F G m) {j : ℕ} (hj : j < k) :
    (⨅ u : X, G j u) = (m j : EReal) := h.1 j hj

/-- Lower bound `(m j : EReal) ≤ G j u` for every `j < k` and `u : X` in an order-`k` `Γ`-liminf
development. -/
theorem HasGammaLiminfDevelopment.le_apply {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLiminfDevelopment k F G m) {j : ℕ} (hj : j < k) (u : X) :
    (m j : EReal) ≤ G j u := h.iInf_eq hj ▸ iInf_le (G j) u

/-- Projects `HasGammaLiminf` at step `j ≤ k` from `HasGammaLiminfDevelopment`. -/
theorem HasGammaLiminfDevelopment.hasGammaLiminf {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLiminfDevelopment k F G m) {j : ℕ} (hj : j ≤ k) :
    HasGammaLiminf (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j) := h.2 j hj

/-- Projects the minimum-level identity `(⨅ u, G j u) = (m j : EReal)` for `j < k` from
`HasGammaLimsupDevelopment`. -/
theorem HasGammaLimsupDevelopment.iInf_eq {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLimsupDevelopment k F G m) {j : ℕ} (hj : j < k) :
    (⨅ u : X, G j u) = (m j : EReal) := h.1 j hj

/-- Lower bound `(m j : EReal) ≤ G j u` for every `j < k` and `u : X` in an order-`k` `Γ`-limsup
development. -/
theorem HasGammaLimsupDevelopment.le_apply {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLimsupDevelopment k F G m) {j : ℕ} (hj : j < k) (u : X) :
    (m j : EReal) ≤ G j u := h.iInf_eq hj ▸ iInf_le (G j) u

/-- Projects `HasGammaLimsup` at step `j ≤ k` from `HasGammaLimsupDevelopment`. -/
theorem HasGammaLimsupDevelopment.hasGammaLimsup {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLimsupDevelopment k F G m) {j : ℕ} (hj : j ≤ k) :
    HasGammaLimsup (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j) := h.2 j hj

/-- Projects the minimum-level identity `(⨅ u, G j u) = (m j : EReal)` for `j < k` from
`HasGammaAsymptoticDevelopment`. -/
theorem HasGammaAsymptoticDevelopment.iInf_eq {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m) {j : ℕ} (hj : j < k) :
    (⨅ u : X, G j u) = (m j : EReal) := h.1 j hj

/-- Lower bound `(m j : EReal) ≤ G j u` for every `j < k` and `u : X` in an order-`k` asymptotic
development. -/
theorem HasGammaAsymptoticDevelopment.le_apply {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m) {j : ℕ} (hj : j < k) (u : X) :
    (m j : EReal) ≤ G j u := h.iInf_eq hj ▸ iInf_le (G j) u

/-- Projects `TendstoGammaFilter` at step `j ≤ k` from `HasGammaAsymptoticDevelopment`. -/
theorem HasGammaAsymptoticDevelopment.tendstoGammaFilter {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m) {j : ℕ}
    (hj : j ≤ k) : TendstoGammaFilter (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m j) (G j) := h.2 j hj

/-- Projects `HasGammaLiminfDevelopment` from `HasGammaAsymptoticDevelopment`. -/
theorem HasGammaAsymptoticDevelopment.hasGammaLiminfDevelopment {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m) :
    HasGammaLiminfDevelopment k F G m := ⟨h.1, fun j hj ↦ (h.2 j hj).hasGammaLiminf⟩

/-- Projects `HasGammaLimsupDevelopment` from `HasGammaAsymptoticDevelopment`. -/
theorem HasGammaAsymptoticDevelopment.hasGammaLimsupDevelopment {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m) :
    HasGammaLimsupDevelopment k F G m := ⟨h.1, fun j hj ↦ (h.2 j hj).hasGammaLimsup⟩

/-- Splitting equivalence between `HasGammaAsymptoticDevelopment` and the conjunction of
`HasGammaLiminfDevelopment` and `HasGammaLimsupDevelopment`. -/
theorem hasGammaAsymptoticDevelopment_iff_liminf_and_limsup {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} :
    HasGammaAsymptoticDevelopment k F G m ↔
      HasGammaLiminfDevelopment k F G m ∧ HasGammaLimsupDevelopment k F G m :=
  ⟨fun h ↦ ⟨h.hasGammaLiminfDevelopment, h.hasGammaLimsupDevelopment⟩,
    fun ⟨⟨hm, hinf⟩, ⟨_, hsup⟩⟩ ↦ ⟨hm, fun j hj ↦ ⟨hinf j hj, hsup j hj⟩⟩⟩

/-- Order-`0` characterization of `HasGammaLiminfDevelopment`. -/
theorem hasGammaLiminfDevelopment_zero_iff {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ} :
    HasGammaLiminfDevelopment 0 F G m ↔ HasGammaLiminf (𝓝[>] (0 : ℝ)) F (G 0) :=
  ⟨fun h ↦ h.2 0 le_rfl, fun h ↦ ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
    fun _ hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; exact h⟩⟩

/-- Order-`0` characterization of `HasGammaLimsupDevelopment`. -/
theorem hasGammaLimsupDevelopment_zero_iff {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ} :
    HasGammaLimsupDevelopment 0 F G m ↔ HasGammaLimsup (𝓝[>] (0 : ℝ)) F (G 0) :=
  ⟨fun h ↦ h.2 0 le_rfl, fun h ↦ ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
    fun _ hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; exact h⟩⟩

/-- Order-`0` characterization of `HasGammaAsymptoticDevelopment`. -/
theorem hasGammaAsymptoticDevelopment_zero_iff {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaAsymptoticDevelopment 0 F G m ↔ TendstoGammaFilter (𝓝[>] (0 : ℝ)) F (G 0) := by
  rw [hasGammaAsymptoticDevelopment_iff_liminf_and_limsup, hasGammaLiminfDevelopment_zero_iff,
    hasGammaLimsupDevelopment_zero_iff, tendstoGammaFilter_iff]

private lemma forall_lt_le_succ_iff {P Q : ℕ → Prop} {k : ℕ} :
    ((∀ j < k + 1, P j) ∧ ∀ j ≤ k + 1, Q j) ↔
      ((∀ j < k, P j) ∧ ∀ j ≤ k, Q j) ∧ P k ∧ Q (k + 1) :=
  ⟨fun ⟨hP, hQ⟩ ↦ ⟨⟨fun j hj ↦ hP j (Nat.lt_succ_of_lt hj),
      fun j hj ↦ hQ j (Nat.le_succ_of_le hj)⟩, hP k (Nat.lt_succ_self k), hQ (k + 1) le_rfl⟩,
    fun ⟨⟨hP, hQ⟩, hPk, hQk⟩ ↦
      ⟨fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hP j) fun h ↦ h ▸ hPk,
        fun j hj ↦ (Nat.le_iff_lt_or_eq.1 hj).elim
          (fun h ↦ hQ j (Nat.lt_succ_iff.1 h)) fun h ↦ h ▸ hQk⟩⟩

/-- Inductive characterization of `HasGammaLiminfDevelopment` at order `k + 1`. -/
theorem hasGammaLiminfDevelopment_succ_iff {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaLiminfDevelopment (k + 1) F G m ↔
      HasGammaLiminfDevelopment k F G m ∧
        (⨅ u : X, G k u) = (m k : EReal) ∧
        HasGammaLiminf (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m (k + 1)) (G (k + 1)) :=
  forall_lt_le_succ_iff

/-- Inductive characterization of `HasGammaLimsupDevelopment` at order `k + 1`. -/
theorem hasGammaLimsupDevelopment_succ_iff {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaLimsupDevelopment (k + 1) F G m ↔
      HasGammaLimsupDevelopment k F G m ∧
        (⨅ u : X, G k u) = (m k : EReal) ∧
        HasGammaLimsup (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m (k + 1)) (G (k + 1)) :=
  forall_lt_le_succ_iff

/-- Inductive characterization of `HasGammaAsymptoticDevelopment` at order `k + 1`. -/
theorem hasGammaAsymptoticDevelopment_succ_iff {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} :
    HasGammaAsymptoticDevelopment (k + 1) F G m ↔
      HasGammaAsymptoticDevelopment k F G m ∧
        (⨅ u : X, G k u) = (m k : EReal) ∧
        TendstoGammaFilter (𝓝[>] (0 : ℝ)) (rescaledGammaStep F m (k + 1)) (G (k + 1)) :=
  forall_lt_le_succ_iff

/-- Monotonicity in order for `HasGammaLiminfDevelopment`. -/
theorem HasGammaLiminfDevelopment.mono_order {k l : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLiminfDevelopment k F G m) (hlk : l ≤ k) :
    HasGammaLiminfDevelopment l F G m :=
  ⟨fun j hj ↦ h.1 j (hj.trans_le hlk), fun j hj ↦ h.2 j (hj.trans hlk)⟩

/-- Monotonicity in order for `HasGammaLimsupDevelopment`. -/
theorem HasGammaLimsupDevelopment.mono_order {k l : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaLimsupDevelopment k F G m) (hlk : l ≤ k) :
    HasGammaLimsupDevelopment l F G m :=
  ⟨fun j hj ↦ h.1 j (hj.trans_le hlk), fun j hj ↦ h.2 j (hj.trans hlk)⟩

/-- Monotonicity in order for `HasGammaAsymptoticDevelopment`. -/
theorem HasGammaAsymptoticDevelopment.mono_order {k l : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal}
    {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m) (hlk : l ≤ k) :
    HasGammaAsymptoticDevelopment l F G m :=
  ⟨fun j hj ↦ h.1 j (hj.trans_le hlk), fun j hj ↦ h.2 j (hj.trans hlk)⟩

/-- Uniqueness of the limit functionals `G j` (`j ≤ k`) in an order-`k` asymptotic development. -/
theorem HasGammaAsymptoticDevelopment.unique_limit {k : ℕ} {F : ℝ → X → EReal}
    {G G' : ℕ → X → EReal} {m m' : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    (h' : HasGammaAsymptoticDevelopment k F G' m') {j : ℕ} (hj : j ≤ k) :
    G j = G' j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hstep : rescaledGammaStep F m j = rescaledGammaStep F m' j := by
      ext ε u
      refine rescaledGammaStep_congr_min F (fun i hi ↦ EReal.coe_eq_coe_iff.1 ?_) ε u
      rw [← h.iInf_eq (hi.trans_le hj), ← h'.iInf_eq (hi.trans_le hj), ih i hi (hi.le.trans hj)]
    exact (hstep ▸ h.tendstoGammaFilter hj).unique (h'.tendstoGammaFilter hj)

/-- Uniqueness of the minimum levels `m j` (`j < k`) in an order-`k` asymptotic development. -/
theorem HasGammaAsymptoticDevelopment.unique_min {k : ℕ} {F : ℝ → X → EReal}
    {G G' : ℕ → X → EReal} {m m' : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    (h' : HasGammaAsymptoticDevelopment k F G' m') {j : ℕ} (hj : j < k) :
    m j = m' j :=
  EReal.coe_eq_coe_iff.1 <| by
    rw [← h.iInf_eq hj, ← h'.iInf_eq hj, h.unique_limit h' hj.le]

/-- Eventual congruence of `HasGammaLiminfDevelopment` along `𝓝[>] (0 : ℝ)`. -/
theorem HasGammaLiminfDevelopment.congr_eventuallyEq {k : ℕ} {F F' : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaLiminfDevelopment k F G m)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = F' ε) :
    HasGammaLiminfDevelopment k F' G m :=
  ⟨h.1, fun j hj ↦ (h.2 j hj).congr_eventuallyEq (eventuallyEq_rescaledGammaStep m j hF) rfl⟩

/-- Eventual congruence of `HasGammaLimsupDevelopment` along `𝓝[>] (0 : ℝ)`. -/
theorem HasGammaLimsupDevelopment.congr_eventuallyEq {k : ℕ} {F F' : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaLimsupDevelopment k F G m)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = F' ε) :
    HasGammaLimsupDevelopment k F' G m :=
  ⟨h.1, fun j hj ↦ (h.2 j hj).congr_eventuallyEq (eventuallyEq_rescaledGammaStep m j hF) rfl⟩

/-- Eventual congruence of `HasGammaAsymptoticDevelopment` along `𝓝[>] (0 : ℝ)`. -/
theorem HasGammaAsymptoticDevelopment.congr_eventuallyEq {k : ℕ} {F F' : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = F' ε) :
    HasGammaAsymptoticDevelopment k F' G m :=
  ⟨h.1, fun j hj ↦ (h.2 j hj).congr_eventuallyEq (eventuallyEq_rescaledGammaStep m j hF) rfl⟩

/-- Homeomorphism invariance of `rescaledGammaStep`. -/
theorem Homeomorph.rescaledGammaStep_comp {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    (F : ℝ → X → EReal) (m : ℕ → ℝ) (i : ℕ) (ε : ℝ) (y : Y) :
    rescaledGammaStep (fun ε y ↦ F ε (e y)) m i ε y = rescaledGammaStep F m i ε (e y) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

private lemma homeomorph_dev_comp_iff {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X)
    {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    {PX : (ℝ → X → EReal) → (X → EReal) → Prop}
    {PY : (ℝ → Y → EReal) → (Y → EReal) → Prop}
    (hP : ∀ {F₀ : ℝ → X → EReal} {G₀ : X → EReal},
      PY (fun ε y ↦ F₀ ε (e y)) (G₀ ∘ e) ↔ PX F₀ G₀) :
    ((∀ j < k, (⨅ y : Y, G j (e y)) = (m j : EReal)) ∧
      ∀ j ≤ k, PY (rescaledGammaStep (fun ε y ↦ F ε (e y)) m j) (fun y ↦ G j (e y))) ↔
      (∀ j < k, (⨅ x : X, G j x) = (m j : EReal)) ∧
        ∀ j ≤ k, PX (rescaledGammaStep F m j) (G j) := by
  refine and_congr (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
    (forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_)
  · rw [e.surjective.iInf_comp]
  · have hstep : rescaledGammaStep (fun ε y ↦ F ε (e y)) m j =
        fun ε y ↦ rescaledGammaStep F m j ε (e y) :=
      funext fun ε ↦ funext fun y ↦ Homeomorph.rescaledGammaStep_comp e F m j ε y
    rw [hstep]
    exact hP

/-- Homeomorphism invariance of `HasGammaLiminfDevelopment`. -/
theorem Homeomorph.hasGammaLiminfDevelopment_comp_iff {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ X) {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ} :
    HasGammaLiminfDevelopment k (fun ε y ↦ F ε (e y)) (fun j y ↦ G j (e y)) m ↔
      HasGammaLiminfDevelopment k F G m :=
  homeomorph_dev_comp_iff e (Homeomorph.hasGammaLiminf_comp_iff e)

/-- Homeomorphism invariance of `HasGammaLimsupDevelopment`. -/
theorem Homeomorph.hasGammaLimsupDevelopment_comp_iff {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ X) {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ} :
    HasGammaLimsupDevelopment k (fun ε y ↦ F ε (e y)) (fun j y ↦ G j (e y)) m ↔
      HasGammaLimsupDevelopment k F G m :=
  homeomorph_dev_comp_iff e (Homeomorph.hasGammaLimsup_comp_iff e)

/-- Homeomorphism invariance of `HasGammaAsymptoticDevelopment`. -/
theorem Homeomorph.hasGammaAsymptoticDevelopment_comp_iff {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ X) {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ} :
    HasGammaAsymptoticDevelopment k (fun ε y ↦ F ε (e y)) (fun j y ↦ G j (e y)) m ↔
      HasGammaAsymptoticDevelopment k F G m := by
  rw [hasGammaAsymptoticDevelopment_iff_liminf_and_limsup,
    hasGammaAsymptoticDevelopment_iff_liminf_and_limsup]
  exact and_congr (Homeomorph.hasGammaLiminfDevelopment_comp_iff e)
    (Homeomorph.hasGammaLimsupDevelopment_comp_iff e)

/-- On any nonempty topological space `X`, the spatially constant polynomial family
`F ε u = ∑ j ∈ range (k + 1), ε ^ j * m j` admits an order-`k` asymptotic development with
constant limit functionals `G j u = m j`. -/
theorem hasGammaAsymptoticDevelopment_const_polynomial [Nonempty X] (k : ℕ) (m : ℕ → ℝ) :
    HasGammaAsymptoticDevelopment k
      (fun (ε : ℝ) (_ : X) ↦ ((∑ j ∈ range (k + 1), ε ^ j * m j : ℝ) : EReal))
      (fun (j : ℕ) (_ : X) ↦ (m j : EReal)) m := by
  refine ⟨fun j _ ↦ iInf_const, fun j hjk ↦ ?_⟩
  -- Step 1: Show that the shifted tail polynomial converges to `m j` as `ε → 0⁺`.
  have hrem : Tendsto
      (fun ε : ℝ ↦ (((∑ i ∈ Finset.Ico j (k + 1), ε ^ (i - j) * m i : ℝ) : EReal)))
      (𝓝[>] (0 : ℝ)) (𝓝 (m j : EReal)) := by
    have hcont : Continuous (fun ε : ℝ ↦ ∑ i ∈ Finset.Ico j (k + 1), ε ^ (i - j) * m i) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_pow (i - j)).mul continuous_const
    have hval : (∑ i ∈ Finset.Ico j (k + 1), (0 : ℝ) ^ (i - j) * m i) = m j := by
      have hj_mem : j ∈ Finset.Ico j (k + 1) :=
        Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_of_le hjk⟩
      rw [← Finset.add_sum_erase _ _ hj_mem, Nat.sub_self, pow_zero, one_mul]
      have hzero : ∑ i ∈ (Finset.Ico j (k + 1)).erase j, (0 : ℝ) ^ (i - j) * m i = 0 :=
        sum_eq_zero fun i hi ↦ by
          obtain ⟨hne, hmem⟩ := mem_erase.1 hi
          have hsub : i - j ≠ 0 := by have := (Finset.mem_Ico.1 hmem).1; omega
          rw [zero_pow hsub, zero_mul]
      rw [hzero, add_zero]
    exact EReal.tendsto_coe.2 (hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  -- Step 2: Match the `j`-th rescaled step with the shifted tail polynomial for `ε > 0`.
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rescaledGammaStep (fun ε (_ : X) ↦ ((∑ i ∈ range (k + 1), ε ^ i * m i : ℝ) : EReal)) m j ε =
        fun _ ↦ ((∑ i ∈ Finset.Ico j (k + 1), ε ^ (i - j) * m i : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    ext u
    rw [rescaledGammaStep_eq_div_pow _ m j hε u, ← EReal.coe_sub, ← EReal.coe_div]
    congr 1
    rw [(sum_Ico_eq_sub _ (Nat.le_succ_of_le hjk)).symm]
    have hfac : ∑ i ∈ Finset.Ico j (k + 1), ε ^ i * m i =
        ε ^ j * ∑ i ∈ Finset.Ico j (k + 1), ε ^ (i - j) * m i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.1 hi).1]
    rw [hfac, mul_div_cancel_left₀ _ (pow_pos hε j).ne']
  have hconst : TendstoGammaFilter (𝓝[>] (0 : ℝ))
      (fun (ε : ℝ) (_ : X) ↦ ((∑ i ∈ Finset.Ico j (k + 1), ε ^ (i - j) * m i : ℝ) : EReal))
      (fun _ : X ↦ (m j : EReal)) :=
    ⟨fun _ _ _ ↦ hrem.liminf_eq.symm.le,
      fun u ↦ ⟨fun _ ↦ u, tendsto_const_nhds, hrem.limsup_eq.le⟩⟩
  exact hconst.congr_eventuallyEq (heq.mono fun _ h ↦ h.symm) rfl

end DevelopmentDefsAndStructure

/-- Positive and negative witnesses for `HasGammaLiminfDevelopment`, `HasGammaLimsupDevelopment`,
and `HasGammaAsymptoticDevelopment` on any nonempty topological space `X`. -/
theorem exists_hasGammaAsymptoticDevelopment_and_not (X : Type*) [TopologicalSpace X]
    [Nonempty X] (k : ℕ) :
    (∃ (F : ℝ → X → EReal) (G : ℕ → X → EReal) (m : ℕ → ℝ),
      HasGammaAsymptoticDevelopment k F G m) ∧
    (∃ (F : ℝ → X → EReal) (G : ℕ → X → EReal) (m : ℕ → ℝ),
      ¬ HasGammaLiminfDevelopment k F G m) ∧
    (∃ (F : ℝ → X → EReal) (G : ℕ → X → EReal) (m : ℕ → ℝ),
      ¬ HasGammaLimsupDevelopment k F G m) ∧
    (∃ (F : ℝ → X → EReal) (G : ℕ → X → EReal) (m : ℕ → ℝ),
      ¬ HasGammaAsymptoticDevelopment k F G m) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hpos := hasGammaAsymptoticDevelopment_const_polynomial (X := X) k fun j ↦ (j + 1 : ℝ)
  have hnot_inf : ¬ HasGammaLiminfDevelopment k (fun _ (_ : X) ↦ 0) (fun _ _ ↦ 1) (fun _ ↦ 1) :=
    fun h ↦ not_le_of_gt zero_lt_one <| by
      simpa only [rescaledGammaStep_zero, liminf_const] using
        (h.hasGammaLiminf (Nat.zero_le k)).le_liminf_const x₀
  have hnot_sup : ¬ HasGammaLimsupDevelopment k (fun _ (_ : X) ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) :=
    fun h ↦ by
      obtain ⟨_, -, hle⟩ := (h.hasGammaLimsup (Nat.zero_le k)).exists_tendsto_limsup_le x₀
      exact not_le_of_gt zero_lt_one
        (by simpa only [rescaledGammaStep_zero, limsup_const] using hle)
  exact ⟨⟨_, _, _, hpos⟩, ⟨_, _, _, hnot_inf⟩, ⟨_, _, _, hnot_sup⟩,
    ⟨_, _, _, fun h ↦ hnot_inf h.hasGammaLiminfDevelopment⟩⟩

/-! ### Domain localization onto lower-order minimizers -/

section DomainLocalization

variable {X : Type*} [TopologicalSpace X]

/-- Blow-up of the rescaled `liminf` outside the minimizer set: if `H` satisfies `HasGammaLiminf`
toward `G₀` as `ε → 0⁺` and `(m₀ : EReal) < G₀ u`, then `(H ε (u_ε ε) - m₀) / ε` has `liminf = ⊤`
along every `u_ε → u`. -/
theorem liminf_sub_div_eq_top_of_hasGammaLiminf {H : ℝ → X → EReal} {G₀ : X → EReal} {m₀ : ℝ}
    (hinf : HasGammaLiminf (𝓝[>] (0 : ℝ)) H G₀) {u : X} (hgt : (m₀ : EReal) < G₀ u)
    {u_ε : ℝ → X} (hu : Tendsto u_ε (𝓝[>] (0 : ℝ)) (𝓝 u)) :
    liminf (fun ε ↦ (H ε (u_ε ε) - (m₀ : EReal)) / (ε : EReal)) (𝓝[>] (0 : ℝ)) = ⊤ := by
  obtain ⟨r, hmr, hru⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
  have hδ : 0 < r - m₀ := sub_pos.2 (EReal.coe_lt_coe_iff.1 hmr)
  have hliminf := hinf.le_liminf hu
  rw [le_liminf_iff] at hliminf
  have hevH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (r : EReal) < H ε (u_ε ε) := hliminf (r : EReal) hru
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  have hlim_top : Tendsto (fun ε : ℝ ↦ (((r - m₀) / ε : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
    rw [EReal.tendsto_coe_nhds_top_iff]
    exact (Filter.Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero).congr
      fun ε ↦ (div_eq_mul_inv (r - m₀) ε).symm
  have hevM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((M + 1 : ℝ) : EReal) < (((r - m₀) / ε : ℝ) : EReal) :=
    (tendsto_order.1 hlim_top).1 ((M + 1 : ℝ) : EReal) (EReal.coe_lt_top (M + 1))
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((M + 1 : ℝ) : EReal) ≤ (H ε (u_ε ε) - (m₀ : EReal)) / (ε : EReal) := by
    filter_upwards [self_mem_nhdsWithin, hevH, hevM] with ε hε hH hM
    have hε_pos : (0 : EReal) < (ε : EReal) := EReal.coe_pos.2 hε
    refine hM.le.trans ?_
    rw [EReal.coe_div, EReal.coe_sub]
    exact EReal.div_le_div_right_of_nonneg hε_pos.le (EReal.sub_le_sub hH.le le_rfl)
  exact (EReal.coe_lt_coe_iff.2 (lt_add_one M)).trans_le
    (le_liminf_of_le (by isBoundedDefault) hbound)

/-- One-step domain localization: if `H` satisfies `HasGammaLiminf` toward `G₀` and
`(H ε · - m₀) / ε` satisfies `HasGammaLimsup` toward `G₁` as `ε → 0⁺`, then `G₁ u = ⊤` whenever
`(m₀ : EReal) < G₀ u`. -/
theorem apply_eq_top_of_hasGammaLiminf_of_hasGammaLimsup_sub_div {H : ℝ → X → EReal}
    {G₀ G₁ : X → EReal} {m₀ : ℝ} (hinf₀ : HasGammaLiminf (𝓝[>] (0 : ℝ)) H G₀)
    (hsup₁ : HasGammaLimsup (𝓝[>] (0 : ℝ)) (fun ε u ↦ (H ε u - (m₀ : EReal)) / (ε : EReal)) G₁)
    {u : X} (hgt : (m₀ : EReal) < G₀ u) :
    G₁ u = ⊤ := by
  obtain ⟨u_ε, hu_lim, hu_sup⟩ := hsup₁.exists_tendsto_limsup_le u
  have htop := liminf_sub_div_eq_top_of_hasGammaLiminf hinf₀ hgt hu_lim
  exact top_unique (htop ▸ le_trans liminf_le_limsup hu_sup)

/-- Adjacent-step domain localization: if `i < k` and `G i u ≠ m i`, then `G (i + 1) u = ⊤`. -/
theorem HasGammaAsymptoticDevelopment.apply_succ_eq_top_of_ne {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    {i : ℕ} (hi : i < k) {u : X} (hne : G i u ≠ (m i : EReal)) :
    G (i + 1) u = ⊤ :=
  apply_eq_top_of_hasGammaLiminf_of_hasGammaLimsup_sub_div
    (h.tendstoGammaFilter hi.le).hasGammaLiminf
    (h.tendstoGammaFilter (Nat.succ_le_of_lt hi)).hasGammaLimsup
    (lt_of_le_of_ne (h.le_apply hi u) hne.symm)

/-- **Anzellotti–Baldo domain localization theorem**: under `HasGammaAsymptoticDevelopment k F G m`,
whenever `i < j ≤ k` and `G i u ≠ (m i : EReal)`, we have `G j u = ⊤`. -/
theorem HasGammaAsymptoticDevelopment.apply_eq_top_of_ne {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    {i j : ℕ} (hij : i < j) (hjk : j ≤ k) {u : X} (hne : G i u ≠ (m i : EReal)) :
    G j u = ⊤ := by
  induction j with
  | zero => exact (Nat.not_lt_zero i hij).elim
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | rfl
    · have htop_prev : G j u = ⊤ := ih hlt (Nat.le_of_succ_le hjk)
      exact h.apply_succ_eq_top_of_ne (Nat.lt_of_succ_le hjk) (htop_prev ▸ EReal.top_ne_coe _)
    · exact h.apply_succ_eq_top_of_ne (Nat.lt_of_succ_le hjk) hne

/-- If `G j u ≠ ⊤` for some `j ≤ k` in an order-`k` asymptotic development, then `G i u = m i`
for every `i < j`. -/
theorem HasGammaAsymptoticDevelopment.apply_eq_min_of_ne_top {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    {i j : ℕ} (hij : i < j) (hjk : j ≤ k) {u : X} (htop : G j u ≠ ⊤) :
    G i u = (m i : EReal) :=
  by_contra fun hne ↦ htop (h.apply_eq_top_of_ne hij hjk hne)

/-- If `G j u ≠ ⊤` for some `j ≤ k` in an order-`k` asymptotic development, then `u` minimizes
`G i` globally on `Set.univ` for every `i < j`. -/
theorem HasGammaAsymptoticDevelopment.isMinOn_univ_of_ne_top {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    {i j : ℕ} (hij : i < j) (hjk : j ≤ k) {u : X} (htop : G j u ≠ ⊤) :
    IsMinOn (G i) univ u := fun v _ ↦ by
  rw [h.apply_eq_min_of_ne_top hij hjk htop]
  exact h.le_apply (hij.trans_le hjk) v

/-- **Minimizer-restricted `Γ`-liminf criterion**: when `H` satisfies `HasGammaLiminf` toward `G₀`
with `(⨅ u, G₀ u) = m₀`, verifying `HasGammaLiminf` of `(H ε · - m₀) / ε` toward `G₁` reduces to
points `u` where `G₀ u = m₀`. -/
theorem hasGammaLiminf_sub_div_iff_on_minimizers {H : ℝ → X → EReal} {G₀ G₁ : X → EReal} {m₀ : ℝ}
    (hinf₀ : HasGammaLiminf (𝓝[>] (0 : ℝ)) H G₀) (hm₀ : (⨅ u : X, G₀ u) = (m₀ : EReal)) :
    HasGammaLiminf (𝓝[>] (0 : ℝ)) (fun ε u ↦ (H ε u - (m₀ : EReal)) / (ε : EReal)) G₁ ↔
      ∀ u : X, G₀ u = (m₀ : EReal) → ∀ u_ε : ℝ → X, Tendsto u_ε (𝓝[>] (0 : ℝ)) (𝓝 u) →
        G₁ u ≤ liminf (fun ε ↦ (H ε (u_ε ε) - (m₀ : EReal)) / (ε : EReal)) (𝓝[>] (0 : ℝ)) := by
  rw [hasGammaLiminf_iff]
  refine ⟨fun h u _ u_ε hu ↦ h hu, fun h u u_ε hu ↦ ?_⟩
  have hle : (m₀ : EReal) ≤ G₀ u := hm₀ ▸ iInf_le G₀ u
  rcases eq_or_lt_of_le hle with heq | hgt
  · exact h u heq.symm u_ε hu
  · exact (liminf_sub_div_eq_top_of_hasGammaLiminf hinf₀ hgt hu).symm ▸ le_top

/-- **Minimizer-restricted `Γ`-limsup criterion**: when `G₁ u = ⊤` outside `{u | G₀ u = m₀}`,
verifying `HasGammaLimsup` of `(H ε · - m₀) / ε` toward `G₁` reduces to points `u` where
`G₀ u = m₀`. -/
theorem hasGammaLimsup_sub_div_iff_on_minimizers {H : ℝ → X → EReal} {G₀ G₁ : X → EReal} {m₀ : ℝ}
    (htop : ∀ u : X, G₀ u ≠ (m₀ : EReal) → G₁ u = ⊤) :
    HasGammaLimsup (𝓝[>] (0 : ℝ)) (fun ε u ↦ (H ε u - (m₀ : EReal)) / (ε : EReal)) G₁ ↔
      ∀ u : X, G₀ u = (m₀ : EReal) → ∃ u_ε : ℝ → X, Tendsto u_ε (𝓝[>] (0 : ℝ)) (𝓝 u) ∧
        limsup (fun ε ↦ (H ε (u_ε ε) - (m₀ : EReal)) / (ε : EReal)) (𝓝[>] (0 : ℝ)) ≤ G₁ u := by
  rw [hasGammaLimsup_iff]
  refine ⟨fun h u _ ↦ h u, fun h u ↦ ?_⟩
  by_cases heq : G₀ u = (m₀ : EReal)
  · exact h u heq
  · exact ⟨fun _ ↦ u, tendsto_const_nhds, (htop u heq).symm ▸ le_top⟩

end DomainLocalization

/-! ### Hierarchical minimizer selection and polynomial infimum expansion -/

section AsymptoticsAndSelection

/-- Exact rescaling identity for global infima when `0 < ε`:
`⨅ u, rescaledGammaStep F m i ε u = ((⨅ u, F ε u) - ∑ j ∈ range i, ε ^ j * m j) / ε ^ i`. -/
theorem iInf_rescaledGammaStep_eq {X : Type*} {F : ℝ → X → EReal} (m : ℕ → ℝ) (i : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    (⨅ u, rescaledGammaStep F m i ε u) =
      ((⨅ u, F ε u) - ((∑ j ∈ range i, ε ^ j * m j : ℝ) : EReal)) / ((ε ^ i : ℝ) : EReal) := by
  have hp_pos : (0 : EReal) < ((ε ^ i : ℝ) : EReal) := EReal.coe_pos.2 (pow_pos hε i)
  have hp_top : ((ε ^ i : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    rw [EReal.div_lt_iff hp_pos hp_top] at hr
    have hlt : ⨅ u, F ε u < r * ((ε ^ i : ℝ) : EReal) +
        ((∑ j ∈ range i, ε ^ j * m j : ℝ) : EReal) := by
      have hr' := EReal.add_lt_add_right_coe hr (∑ j ∈ range i, ε ^ j * m j)
      simpa only [EReal.sub_add_cancel] using hr'
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 hlt
    refine (iInf_le _ u).trans ?_
    rw [rescaledGammaStep_eq_div_pow F m i hε u, EReal.div_le_iff_le_mul hp_pos hp_top,
      mul_comm ((ε ^ i : ℝ) : EReal) r]
    exact EReal.sub_le_of_le_add hu.le
  · refine le_iInf fun u ↦ ?_
    rw [rescaledGammaStep_eq_div_pow F m i hε u]
    exact EReal.div_le_div_right_of_nonneg hp_pos.le (EReal.sub_le_sub (iInf_le (F ε) u) le_rfl)

private lemma ereal_sub_div_le_add_div {A I : EReal} {S r c : ℝ} (hc : 0 < c)
    (hI : A ≤ I + (r : EReal)) :
    (A - (S : EReal)) / (c : EReal) ≤
      (I - (S : EReal)) / (c : EReal) + ((r / c : ℝ) : EReal) := by
  have hc0 : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.2 hc.le
  have hsub : A - (S : EReal) ≤ (I - (S : EReal)) + (r : EReal) := by
    simpa only [sub_eq_add_neg, add_right_comm] using add_le_add_left hI (-(S : EReal))
  simpa only [EReal.add_div_of_nonneg_right hc0, ← EReal.coe_div] using
    EReal.div_le_div_right_of_nonneg hc0 hsub

private lemma tendsto_coe_div_pow_zero_of_isLittleO {ι : Type*} {l : Filter ι} {ε r : ι → ℝ}
    {j k : ℕ} (hjk : j ≤ k) (hε : Tendsto ε l (𝓝[>] (0 : ℝ)))
    (hr : r =o[l] fun i ↦ (ε i) ^ k) :
    Tendsto (fun i ↦ ((r i / (ε i) ^ j : ℝ) : EReal)) l (𝓝 0) := by
  have hr_j : r =o[l] fun i ↦ (ε i) ^ j := by
    refine hr.trans_isBigO (Asymptotics.isBigO_iff.2 ⟨1, ?_⟩)
    filter_upwards [hε.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i hi
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg hi.1.le k),
      Real.norm_of_nonneg (pow_nonneg hi.1.le j)]
    exact pow_le_pow_of_le_one hi.1.le hi.2.le hjk
  have hdiv_zero : Tendsto (fun i ↦ (r i / (ε i) ^ j : ℝ)) l (𝓝 0) :=
    (isLittleO_iff_tendsto' (by
      filter_upwards [hε.eventually self_mem_nhdsWithin] with i hi hp
      exact absurd hp (pow_pos hi j).ne')).1 hr_j
  exact EReal.coe_zero ▸ EReal.tendsto_coe.2 hdiv_zero

/-- Any `o(ε ^ k)`-approximate minimizer family `u` satisfies
`liminf (rescaledGammaStep F m j ε (u ε)) ≤ liminf (⨅ v, rescaledGammaStep F m j ε v)` for all
`j ≤ k`. -/
theorem liminf_rescaledGammaStep_le_liminf_iInf_of_isLittleO {X : Type*} {F : ℝ → X → EReal}
    (m : ℕ → ℝ) {k j : ℕ} (hjk : j ≤ k) {u : ℝ → X} {r : ℝ → ℝ}
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε (u ε) ≤ (⨅ v, F ε v) + (r ε : EReal))
    (hr : r =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ k) :
    liminf (fun ε ↦ rescaledGammaStep F m j ε (u ε)) (𝓝[>] (0 : ℝ)) ≤
      liminf (fun ε ↦ ⨅ v, rescaledGammaStep F m j ε v) (𝓝[>] (0 : ℝ)) := by
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rescaledGammaStep F m j ε (u ε) ≤
        (⨅ v, rescaledGammaStep F m j ε v) + ((r ε / ε ^ j : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin, hmin] with ε hε hF
    rw [rescaledGammaStep_eq_div_pow F m j hε (u ε), iInf_rescaledGammaStep_eq m j hε]
    exact ereal_sub_div_le_add_div (pow_pos hε j) hF
  have hlim_ereal : Tendsto (fun ε : ℝ ↦ ((r ε / ε ^ j : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_coe_div_pow_zero_of_isLittleO (ε := id) hjk tendsto_id hr
  calc liminf (fun ε ↦ rescaledGammaStep F m j ε (u ε)) (𝓝[>] (0 : ℝ))
      ≤ liminf (fun ε ↦ ((r ε / ε ^ j : ℝ) : EReal) + ⨅ v, rescaledGammaStep F m j ε v)
          (𝓝[>] (0 : ℝ)) :=
        liminf_le_liminf (hbound.mono fun _ h ↦ h.trans_eq (add_comm _ _))
    _ ≤ limsup (fun ε : ℝ ↦ ((r ε / ε ^ j : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) +
          liminf (fun ε ↦ ⨅ v, rescaledGammaStep F m j ε v) (𝓝[>] (0 : ℝ)) :=
        EReal.liminf_add_le
          (.inl (by rw [hlim_ereal.limsup_eq]; exact EReal.zero_ne_bot))
          (.inl (by rw [hlim_ereal.limsup_eq]; exact EReal.zero_ne_top))
    _ = liminf (fun ε ↦ ⨅ v, rescaledGammaStep F m j ε v) (𝓝[>] (0 : ℝ)) := by
        rw [hlim_ereal.limsup_eq, zero_add]

variable {X : Type*} [TopologicalSpace X]

/-- **Hierarchical minimization (minimum value)**: if `u : ℝ → X` is an `o(ε ^ k)`-approximate
minimizer with `Tendsto u (𝓝[>] 0) (𝓝 u₀)`, then `G j u₀ = ⨅ x, G j x` for every `j ≤ k`. -/
theorem HasGammaAsymptoticDevelopment.eq_iInf_of_tendsto_approxMinimizer {k : ℕ}
    {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) {u₀ : X} {u : ℝ → X}
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀)) {r : ℝ → ℝ}
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε (u ε) ≤ (⨅ x, F ε x) + (r ε : EReal))
    (hr : r =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ k) {j : ℕ} (hjk : j ≤ k) :
    G j u₀ = ⨅ x, G j x := by
  have hΓ := h.tendstoGammaFilter hjk
  exact le_antisymm
    ((hΓ.hasGammaLiminf.le_liminf_iInf_of_liminf_le hu
      (liminf_rescaledGammaStep_le_liminf_iInf_of_isLittleO m hjk hmin hr)).trans
      (le_trans liminf_le_limsup hΓ.hasGammaLimsup.limsup_iInf_le))
    (iInf_le (G j) u₀)

/-- **Hierarchical minimization (global minimizer)**: if `u : ℝ → X` is an `o(ε ^ k)`-approximate
minimizer with `Tendsto u (𝓝[>] 0) (𝓝 u₀)`, then `IsMinOn (G j) Set.univ u₀` for every `j ≤ k`. -/
theorem HasGammaAsymptoticDevelopment.isMinOn_univ_of_tendsto_approxMinimizer {k : ℕ}
    {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) {u₀ : X} {u : ℝ → X}
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀)) {r : ℝ → ℝ}
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε (u ε) ≤ (⨅ x, F ε x) + (r ε : EReal))
    (hr : r =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ k) {j : ℕ} (hjk : j ≤ k) :
    IsMinOn (G j) univ u₀ := fun x _ ↦
  (h.eq_iInf_of_tendsto_approxMinimizer hu hmin hr hjk).trans_le (iInf_le (G j) x)

/-- If `u : ℝ → X` is an `o(ε ^ k)`-approximate minimizer with `Tendsto u (𝓝[>] 0) (𝓝 u₀)` and
`(⨅ x, G k x) = m k`, then `G j u₀ = (m j : EReal)` for every `j ≤ k`. -/
theorem HasGammaAsymptoticDevelopment.apply_eq_min_of_tendsto_approxMinimizer {k : ℕ}
    {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) (hmk : (⨅ x : X, G k x) = (m k : EReal))
    {u₀ : X} {u : ℝ → X} (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀)) {r : ℝ → ℝ}
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε (u ε) ≤ (⨅ x, F ε x) + (r ε : EReal))
    (hr : r =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ k) {j : ℕ} (hjk : j ≤ k) :
    G j u₀ = (m j : EReal) := by
  rw [h.eq_iInf_of_tendsto_approxMinimizer hu hmin hr hjk]
  rcases lt_or_eq_of_le hjk with hjlt | rfl
  · exact h.iInf_eq hjlt
  · exact hmk

/-- Convergence of the `j`-th rescaled infima along a convergent `o(ε ^ k)`-approximate minimizer
family `u → u₀`. -/
theorem HasGammaAsymptoticDevelopment.tendsto_iInf_rescaledGammaStep {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    {u₀ : X} {u : ℝ → X} (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀)) {r : ℝ → ℝ}
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε (u ε) ≤ (⨅ x, F ε x) + (r ε : EReal))
    (hr : r =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ k) {j : ℕ} (hjk : j ≤ k) :
    Tendsto (fun ε ↦ ⨅ x, rescaledGammaStep F m j ε x) (𝓝[>] (0 : ℝ)) (𝓝 (⨅ x, G j x)) := by
  have hΓ := h.tendstoGammaFilter hjk
  refine tendsto_of_le_liminf_of_limsup_le ?_ hΓ.hasGammaLimsup.limsup_iInf_le
  rw [← h.eq_iInf_of_tendsto_approxMinimizer hu hmin hr hjk]
  exact hΓ.hasGammaLiminf.le_liminf_iInf_of_liminf_le hu
    (liminf_rescaledGammaStep_le_liminf_iInf_of_isLittleO m hjk hmin hr)

/-- **Sequential cluster-point hierarchical minimization**: if `ε_n → 0⁺`, `u_n → u₀`, and `u_n`
is an `o((ε_n n) ^ k)`-approximate minimizer along `ε_n`, then `IsMinOn (G j) Set.univ u₀` for
every `j ≤ k`. -/
theorem HasGammaAsymptoticDevelopment.isMinOn_univ_of_seq_tendsto_approxMinimizer {k : ℕ}
    {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) {ε_n : ℕ → ℝ}
    (hε_lim : Tendsto ε_n atTop (𝓝[>] (0 : ℝ))) {u₀ : X} {u_n : ℕ → X}
    (hu : Tendsto u_n atTop (𝓝 u₀)) {r : ℕ → ℝ}
    (hmin : ∀ᶠ n in atTop, F (ε_n n) (u_n n) ≤ (⨅ x, F (ε_n n) x) + (r n : EReal))
    (hr : r =o[atTop] fun n : ℕ ↦ (ε_n n) ^ k) {j : ℕ} (hjk : j ≤ k) :
    IsMinOn (G j) univ u₀ := by
  -- Step 1: Extract a strictly decreasing subsequence `ε_n ∘ φ → 0⁺`.
  obtain ⟨φ, hφ_mono, hanti⟩ := exists_strictAnti_subseq_of_tendsto_nhdsGT_zero hε_lim
  have hε_sub : Tendsto (ε_n ∘ φ) atTop (𝓝[>] (0 : ℝ)) := hε_lim.comp hφ_mono.tendsto_atTop
  have hu_sub : Tendsto (u_n ∘ φ) atTop (𝓝 u₀) := hu.comp hφ_mono.tendsto_atTop
  have hmin_sub : ∀ᶠ n in atTop,
      F (ε_n (φ n)) (u_n (φ n)) ≤ (⨅ x, F (ε_n (φ n)) x) + (r (φ n) : EReal) :=
    hφ_mono.tendsto_atTop.eventually hmin
  have hε_pos : ∀ᶠ n in atTop, 0 < ε_n (φ n) := hε_sub.eventually self_mem_nhdsWithin
  have hlim_ereal : Tendsto (fun n : ℕ ↦ ((r (φ n) / (ε_n (φ n)) ^ j : ℝ) : EReal)) atTop (𝓝 0) :=
    tendsto_coe_div_pow_zero_of_isLittleO hjk hε_sub (hr.comp_tendsto hφ_mono.tendsto_atTop)
  -- Step 2: Compare `u_n ∘ φ` against a `Γ`-limsup recovery family for an arbitrary `y : X`.
  have hΓ := h.tendstoGammaFilter hjk
  intro y _
  obtain ⟨y_ε, -, hy_ε_sup⟩ := hΓ.hasGammaLimsup.exists_tendsto_limsup_le y
  have hy_comp_sup : limsup (fun n ↦ rescaledGammaStep F m j (ε_n (φ n)) (y_ε (ε_n (φ n)))) atTop ≤
      G j y :=
    (hε_sub.limsup_comp_le_limsup (u := fun ε ↦ rescaledGammaStep F m j ε (y_ε ε))).trans hy_ε_sup
  have hbound : ∀ᶠ n in atTop,
      rescaledGammaStep F m j (ε_n (φ n)) (u_n (φ n)) ≤
        rescaledGammaStep F m j (ε_n (φ n)) (y_ε (ε_n (φ n))) +
          ((r (φ n) / (ε_n (φ n)) ^ j : ℝ) : EReal) := by
    filter_upwards [hε_pos, hmin_sub] with n hn hF
    rw [rescaledGammaStep_eq_div_pow F m j hn (u_n (φ n)),
      rescaledGammaStep_eq_div_pow F m j hn (y_ε (ε_n (φ n)))]
    exact ereal_sub_div_le_add_div (pow_pos hn j)
      (hF.trans (add_le_add_left (iInf_le (F (ε_n (φ n))) _) _))
  calc G j u₀
      ≤ liminf (fun n ↦ rescaledGammaStep F m j (ε_n (φ n)) (u_n (φ n))) atTop :=
        hΓ.hasGammaLiminf.le_liminf_seq_of_strictAnti hanti hε_sub hu_sub
    _ ≤ limsup (fun n ↦ rescaledGammaStep F m j (ε_n (φ n)) (y_ε (ε_n (φ n))) +
          ((r (φ n) / (ε_n (φ n)) ^ j : ℝ) : EReal)) atTop :=
        le_trans (liminf_le_liminf hbound) liminf_le_limsup
    _ ≤ limsup (fun n ↦ rescaledGammaStep F m j (ε_n (φ n)) (y_ε (ε_n (φ n)))) atTop +
          limsup (fun n : ℕ ↦ ((r (φ n) / (ε_n (φ n)) ^ j : ℝ) : EReal)) atTop :=
        EReal.limsup_add_le
          (.inr (by rw [hlim_ereal.limsup_eq]; exact EReal.zero_ne_top))
          (.inr (by rw [hlim_ereal.limsup_eq]; exact EReal.zero_ne_bot))
    _ ≤ G j y := by
        rw [hlim_ereal.limsup_eq, add_zero]
        exact hy_comp_sup

/-- Sequential cluster-point minimum values: if `ε_n → 0⁺`, `u_n → u₀` is an
`o((ε_n n) ^ k)`-approximate minimizer, and `(⨅ x, G k x) = m k`, then `G j u₀ = (m j : EReal)`
for all `j ≤ k`. -/
theorem HasGammaAsymptoticDevelopment.apply_eq_min_of_seq_tendsto_approxMinimizer {k : ℕ}
    {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) (hmk : (⨅ x : X, G k x) = (m k : EReal))
    {ε_n : ℕ → ℝ} (hε_lim : Tendsto ε_n atTop (𝓝[>] (0 : ℝ))) {u₀ : X} {u_n : ℕ → X}
    (hu : Tendsto u_n atTop (𝓝 u₀)) {r : ℕ → ℝ}
    (hmin : ∀ᶠ n in atTop, F (ε_n n) (u_n n) ≤ (⨅ x, F (ε_n n) x) + (r n : EReal))
    (hr : r =o[atTop] fun n : ℕ ↦ (ε_n n) ^ k) {j : ℕ} (hjk : j ≤ k) :
    G j u₀ = (m j : EReal) := by
  have hmin_j := h.isMinOn_univ_of_seq_tendsto_approxMinimizer hε_lim hu hmin hr hjk
  have hiInf : G j u₀ = ⨅ x, G j x :=
    le_antisymm (le_iInf fun x ↦ hmin_j (mem_univ x)) (iInf_le (G j) u₀)
  rw [hiInf]
  rcases lt_or_eq_of_le hjk with hjlt | rfl
  · exact h.iInf_eq hjlt
  · exact hmk

/-- **Eventual finiteness guard on `⨅ x, F ε x`**: whenever `⨅ x, rescaledGammaStep F m k ε x`
converges to `(m k : EReal)` as `ε → 0⁺`, `⨅ x, F ε x` is eventually neither `⊥` nor `⊤`, so
`((⨅ x, F ε x).toReal : EReal) = ⨅ x, F ε x`. -/
theorem eventually_coe_toReal_iInf_eq_of_tendsto_rescaledGammaStep {X : Type*} {k : ℕ}
    {F : ℝ → X → EReal} {m : ℕ → ℝ}
    (htendsto : Tendsto (fun ε ↦ ⨅ x, rescaledGammaStep F m k ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (m k : EReal))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((⨅ x, F ε x).toReal : EReal) = ⨅ x, F ε x := by
  have hev_fin := htendsto.eventually
    (Ioo_mem_nhds (EReal.bot_lt_coe (m k)) (EReal.coe_lt_top (m k)))
  filter_upwards [self_mem_nhdsWithin, hev_fin] with ε hε hmem
  have hp_pos : (0 : EReal) < ((ε ^ k : ℝ) : EReal) := EReal.coe_pos.2 (pow_pos hε k)
  rw [iInf_rescaledGammaStep_eq m k hε] at hmem
  refine EReal.coe_toReal (fun htop ↦ ?_) (fun hbot ↦ ?_)
  · rw [htop, EReal.top_sub_coe, EReal.top_div_of_pos_ne_top hp_pos (EReal.coe_ne_top _)] at hmem
    exact hmem.2.false
  · rw [hbot, EReal.bot_sub, EReal.bot_div_of_pos_ne_top hp_pos (EReal.coe_ne_top _)] at hmem
    exact hmem.1.false

/-- **Polynomial asymptotic expansion of global infima**: whenever
`⨅ x, rescaledGammaStep F m k ε x → (m k : EReal)` as `ε → 0⁺`, the real global infima satisfy
`(fun ε ↦ (⨅ x, F ε x).toReal - ∑ j ∈ range (k + 1), ε ^ j * m j) =o[𝓝[>] 0] (fun ε ↦ ε ^ k)`. -/
theorem isLittleO_toReal_iInf_sub_sum_of_tendsto_rescaledGammaStep {X : Type*} {k : ℕ}
    {F : ℝ → X → EReal} {m : ℕ → ℝ}
    (htendsto : Tendsto (fun ε ↦ ⨅ x, rescaledGammaStep F m k ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (m k : EReal))) :
    (fun ε : ℝ ↦ (⨅ x, F ε x).toReal - ∑ j ∈ range (k + 1), ε ^ j * m j) =o[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ k := by
  have hF_fin := eventually_coe_toReal_iInf_eq_of_tendsto_rescaledGammaStep htendsto
  have hreal_lim : Tendsto (fun ε : ℝ ↦ (⨅ x, rescaledGammaStep F m k ε x).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (m k)) := by
    have h :=
      (EReal.tendsto_toReal (EReal.coe_ne_top (m k)) (EReal.coe_ne_bot (m k))).comp htendsto
    rwa [EReal.toReal_coe] at h
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε hp
    exact absurd hp (pow_pos hε k).ne'
  · have hsub : Tendsto (fun ε : ℝ ↦ (⨅ x, rescaledGammaStep F m k ε x).toReal - m k)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hreal_lim.sub (tendsto_const_nhds (x := m k))
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hF_fin] with ε hε hcoe
    have hstep_toReal :
        (⨅ x, rescaledGammaStep F m k ε x).toReal =
          ((⨅ x, F ε x).toReal - ∑ j ∈ range k, ε ^ j * m j) / ε ^ k := by
      rw [iInf_rescaledGammaStep_eq m k hε, ← hcoe, ← EReal.coe_sub, ← EReal.coe_div,
        EReal.toReal_coe, EReal.toReal_coe]
    rw [hstep_toReal, sum_range_succ]
    have hp : ε ^ k ≠ 0 := (pow_pos hε k).ne'
    field_simp
    ring

/-- **Full Anzellotti–Baldo expansion along a convergent `o(ε ^ k)`-approximate minimizer**: when
`HasGammaAsymptoticDevelopment k F G m`, `(⨅ x, G k x) = m k`, and `u → u₀` is an
`o(ε ^ k)`-approximate minimizer, `⨅ x, F ε x` is eventually finite real and its real part expands
as `∑ j ∈ range (k + 1), ε ^ j * m j + o(ε ^ k)`. -/
theorem HasGammaAsymptoticDevelopment.isLittleO_toReal_iInf_sub_sum {k : ℕ} {F : ℝ → X → EReal}
    {G : ℕ → X → EReal} {m : ℕ → ℝ} (h : HasGammaAsymptoticDevelopment k F G m)
    (hmk : (⨅ x : X, G k x) = (m k : EReal)) {u₀ : X} {u : ℝ → X}
    (hu : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀)) {r : ℝ → ℝ}
    (hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε (u ε) ≤ (⨅ x, F ε x) + (r ε : EReal))
    (hr : r =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ k) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ((⨅ x, F ε x).toReal : EReal) = ⨅ x, F ε x) ∧
      ((fun ε : ℝ ↦ (⨅ x, F ε x).toReal - ∑ j ∈ range (k + 1), ε ^ j * m j) =o[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ k) := by
  have htendsto : Tendsto (fun ε ↦ ⨅ x, rescaledGammaStep F m k ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (m k : EReal)) :=
    hmk ▸ h.tendsto_iInf_rescaledGammaStep hu hmin hr le_rfl
  exact ⟨eventually_coe_toReal_iInf_eq_of_tendsto_rescaledGammaStep htendsto,
    isLittleO_toReal_iInf_sub_sum_of_tendsto_rescaledGammaStep htendsto⟩

/-- On a sequentially compact space `X`, `HasGammaAsymptoticDevelopment k F G m` and
`(⨅ x, G k x) = m k` unconditionally imply `⨅ x, rescaledGammaStep F m k ε x → m k` as `ε → 0⁺`
without assuming exact minimizers exist at positive `ε`. -/
theorem HasGammaAsymptoticDevelopment.tendsto_iInf_rescaledGammaStep_of_seqCompactSpace
    [SeqCompactSpace X] {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) (hmk : (⨅ x : X, G k x) = (m k : EReal)) :
    Tendsto (fun ε ↦ ⨅ x, rescaledGammaStep F m k ε x) (𝓝[>] (0 : ℝ)) (𝓝 (m k : EReal)) := by
  have hΓ := h.tendstoGammaFilter le_rfl
  refine tendsto_of_le_liminf_of_limsup_le ?_ (hmk ▸ hΓ.hasGammaLimsup.limsup_iInf_le)
  -- Step 1: Assume `liminf` drops below `m k` and extract sequences `ε_n → 0⁺`, `u_n` below `c`.
  by_contra! hlt
  obtain ⟨c, hc_gt, hc_lt⟩ := EReal.exists_between_coe_real hlt
  have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ x : X, rescaledGammaStep F m k ε x < (c : EReal) :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hc_gt).mono fun _ hε ↦ iInf_lt_iff.1 hε
  obtain ⟨ε_n, hε_lim, hprop⟩ := exists_seq_forall_of_frequently hfreq
  choose u_n hu_n using hprop
  -- Step 2: Pass to a convergent subsequence of `u_n` and a strictly decreasing subsequence of
  -- `ε_n`.
  obtain ⟨u₀, φ, hφ_mono, hu_sub⟩ := SeqCompactSpace.tendsto_subseq u_n
  have hε_sub : Tendsto (ε_n ∘ φ) atTop (𝓝[>] (0 : ℝ)) := hε_lim.comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, hψ_mono, hanti⟩ := exists_strictAnti_subseq_of_tendsto_nhdsGT_zero hε_sub
  have hη_lim : Tendsto (ε_n ∘ φ ∘ ψ) atTop (𝓝[>] (0 : ℝ)) := hε_sub.comp hψ_mono.tendsto_atTop
  have hu_η : Tendsto (u_n ∘ φ ∘ ψ) atTop (𝓝 u₀) := hu_sub.comp hψ_mono.tendsto_atTop
  have hle_seq : (m k : EReal) ≤
      liminf (fun n ↦ rescaledGammaStep F m k (ε_n (φ (ψ n))) (u_n (φ (ψ n)))) atTop :=
    (hmk ▸ iInf_le (G k) u₀).trans
      (hΓ.hasGammaLiminf.le_liminf_seq_of_strictAnti hanti hη_lim hu_η)
  have hle_c : liminf (fun n ↦ rescaledGammaStep F m k (ε_n (φ (ψ n))) (u_n (φ (ψ n)))) atTop ≤
      (c : EReal) :=
    (liminf_le_liminf (Eventually.of_forall fun n ↦ (hu_n (φ (ψ n))).le)).trans_eq (liminf_const _)
  exact not_le_of_gt hc_lt (hle_seq.trans hle_c)

/-- **Polynomial infimum expansion on sequentially compact spaces**: when `X` is sequentially
compact, `HasGammaAsymptoticDevelopment k F G m` and `(⨅ x, G k x) = m k` unconditionally guarantee
eventual finiteness of `⨅ x, F ε x` and
`(fun ε ↦ (⨅ x, F ε x).toReal - ∑ j ∈ range (k + 1), ε ^ j * m j) =o[𝓝[>] 0] (fun ε ↦ ε ^ k)`. -/
theorem HasGammaAsymptoticDevelopment.isLittleO_toReal_iInf_sub_sum_of_seqCompactSpace
    [SeqCompactSpace X] {k : ℕ} {F : ℝ → X → EReal} {G : ℕ → X → EReal} {m : ℕ → ℝ}
    (h : HasGammaAsymptoticDevelopment k F G m) (hmk : (⨅ x : X, G k x) = (m k : EReal)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ((⨅ x, F ε x).toReal : EReal) = ⨅ x, F ε x) ∧
      ((fun ε : ℝ ↦ (⨅ x, F ε x).toReal - ∑ j ∈ range (k + 1), ε ^ j * m j) =o[𝓝[>] (0 : ℝ)]
        fun ε : ℝ ↦ ε ^ k) := by
  have htendsto := h.tendsto_iInf_rescaledGammaStep_of_seqCompactSpace hmk
  exact ⟨eventually_coe_toReal_iInf_eq_of_tendsto_rescaledGammaStep htendsto,
    isLittleO_toReal_iInf_sub_sum_of_tendsto_rescaledGammaStep htendsto⟩

end AsymptoticsAndSelection

section Examples

-- Non-constant order-1 Anzellotti–Baldo development on `ℝ` (`F ε x = x ^ 2 + ε * (x - 1) ^ 2`):
-- `G 0 x = x ^ 2` (`m 0 = 0`), `G 1 x = if x = 0 then 1 else ⊤` (`m 1 = 1`),
-- demonstrating strict domain localization (`G 1 1 = ⊤`) and order-1 expansion `0 + ε + o(ε)`.
private def quadDevF (ε x : ℝ) : EReal :=
  ((x ^ 2 + ε * (x - 1) ^ 2 : ℝ) : EReal)

private def quadDevG : ℕ → ℝ → EReal
  | 0, x => ((x ^ 2 : ℝ) : EReal)
  | 1, x => if x = 0 then 1 else ⊤
  | _ + 2, _ => ⊤

private def quadDevM (j : ℕ) : ℝ :=
  if j = 1 then 1 else 0

private lemma hasGammaAsymptoticDevelopment_quadDev :
    HasGammaAsymptoticDevelopment 1 quadDevF quadDevG quadDevM := by
  rw [hasGammaAsymptoticDevelopment_succ_iff, hasGammaAsymptoticDevelopment_zero_iff]
  have hm0 : (⨅ u : ℝ, quadDevG 0 u) = (quadDevM 0 : EReal) :=
    le_antisymm ((iInf_le (quadDevG 0) 0).trans_eq (by simp [quadDevG, quadDevM]))
      (le_iInf fun x ↦ by simpa [quadDevG, quadDevM] using EReal.coe_nonneg.2 (sq_nonneg x))
  have hinf0 : HasGammaLiminf (𝓝[>] (0 : ℝ)) quadDevF (quadDevG 0) := fun x u hu ↦ by
    have hlim : Tendsto (fun ε : ℝ ↦ u ε ^ 2 + ε * (u ε - 1) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (x ^ 2)) := by
      simpa only [id_eq, zero_mul, add_zero] using
        (hu.pow 2).add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul ((hu.sub_const 1).pow 2))
    exact (EReal.tendsto_coe.2 hlim).liminf_eq.symm.le
  refine ⟨⟨hinf0, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩, hm0, ?_⟩
  · have hlim : Tendsto (fun ε : ℝ ↦ x ^ 2 + ε * (x - 1) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (x ^ 2)) := by
      simpa only [id_eq, zero_mul, add_zero] using
        (tendsto_const_nhds (x := x ^ 2)).add
          (((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul
            (tendsto_const_nhds (x := (x - 1) ^ 2)))
    exact (EReal.tendsto_coe.2 hlim).limsup_eq.le
  · rw [tendstoGammaFilter_iff]
    constructor
    · change HasGammaLiminf (𝓝[>] (0 : ℝ))
        (fun ε u ↦ (quadDevF ε u - (quadDevM 0 : EReal)) / (ε : EReal)) (quadDevG 1)
      rw [hasGammaLiminf_sub_div_iff_on_minimizers hinf0 hm0]
      rintro u hu u_ε hu_ε
      have hu0 : u = 0 := by
        have hsq : (u ^ 2 : ℝ) = 0 :=
          EReal.coe_eq_coe_iff.1 (by simpa [quadDevG, quadDevM] using hu)
        exact sq_eq_zero_iff.1 hsq
      subst hu0
      have hlb : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (((u_ε ε - 1) ^ 2 : ℝ) : EReal) ≤
            (quadDevF ε (u_ε ε) - (quadDevM 0 : EReal)) / (ε : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [quadDevF, quadDevM, zero_ne_one, ↓reduceIte, EReal.coe_zero, sub_zero,
          ← EReal.coe_div, EReal.coe_le_coe_iff]
        rw [le_div_iff₀ hε]
        nlinarith [sq_nonneg (u_ε ε)]
      have hlim1 : Tendsto (fun ε : ℝ ↦ (((u_ε ε - 1) ^ 2 : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : EReal)) :=
        EReal.tendsto_coe.2 (by simpa using (hu_ε.sub_const 1).pow 2)
      calc quadDevG 1 0 = 1 := by simp [quadDevG]
        _ = liminf (fun ε : ℝ ↦ (((u_ε ε - 1) ^ 2 : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) :=
          hlim1.liminf_eq.symm
        _ ≤ liminf (fun ε : ℝ ↦ (quadDevF ε (u_ε ε) - (quadDevM 0 : EReal)) / (ε : EReal))
            (𝓝[>] (0 : ℝ)) := liminf_le_liminf hlb
    · change HasGammaLimsup (𝓝[>] (0 : ℝ))
        (fun ε u ↦ (quadDevF ε u - (quadDevM 0 : EReal)) / (ε : EReal)) (quadDevG 1)
      rw [hasGammaLimsup_sub_div_iff_on_minimizers (G₀ := quadDevG 0) (fun u hu ↦ by
        have hne : u ≠ 0 := fun h ↦ hu (by simp [h, quadDevG, quadDevM])
        simp [quadDevG, hne])]
      rintro u hu
      have hu0 : u = 0 := by
        have hsq : (u ^ 2 : ℝ) = 0 :=
          EReal.coe_eq_coe_iff.1 (by simpa [quadDevG, quadDevM] using hu)
        exact sq_eq_zero_iff.1 hsq
      subst hu0
      refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
      have hev1 : (fun ε : ℝ ↦ (quadDevF ε 0 - (quadDevM 0 : EReal)) / (ε : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun _ ↦ (1 : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [quadDevF, quadDevM, zero_ne_one, ↓reduceIte, EReal.coe_zero, sub_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, even_two, Even.neg_pow,
          one_pow, mul_one, zero_add, ← EReal.coe_div]
        rw [div_self hε.ne', EReal.coe_one]
      rw [limsup_congr hev1, limsup_const]
      simp [quadDevG]

example :
    quadDevG 1 1 = ⊤ ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ((⨅ x, quadDevF ε x).toReal : EReal) = ⨅ x, quadDevF ε x) ∧
      ((fun ε : ℝ ↦ (⨅ x, quadDevF ε x).toReal - ∑ j ∈ range 2, ε ^ j * quadDevM j)
        =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 1) := by
  have hdev := hasGammaAsymptoticDevelopment_quadDev
  have hmk : (⨅ x : ℝ, quadDevG 1 x) = (quadDevM 1 : EReal) := by
    refine le_antisymm ((iInf_le (quadDevG 1) 0).trans_eq (by simp [quadDevG, quadDevM]))
      (le_iInf fun x ↦ ?_)
    by_cases hx : x = 0 <;> simp [quadDevG, quadDevM, hx]
  have hmin : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      quadDevF ε 0 ≤ (⨅ x, quadDevF ε x) + ((ε ^ 2 : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hlow : ((ε - ε ^ 2 : ℝ) : EReal) ≤ ⨅ x, quadDevF ε x := by
      refine le_iInf fun x ↦ EReal.coe_le_coe_iff.2 ?_
      have hmul : 0 ≤ (1 + ε) * (x ^ 2 + ε * (x - 1) ^ 2 - (ε - ε ^ 2)) := by
        have hsq : 0 ≤ ((1 + ε) * x - ε) ^ 2 + ε ^ 3 := by positivity
        nlinarith
      have hdiff : 0 ≤ x ^ 2 + ε * (x - 1) ^ 2 - (ε - ε ^ 2) :=
        nonneg_of_mul_nonneg_right hmul (by linarith)
      linarith
    calc quadDevF ε 0 = (ε : EReal) := by simp [quadDevF]
      _ = ((ε - ε ^ 2 : ℝ) : EReal) + ((ε ^ 2 : ℝ) : EReal) := by
        rw [← EReal.coe_add, sub_add_cancel]
      _ ≤ (⨅ x, quadDevF ε x) + ((ε ^ 2 : ℝ) : EReal) := add_le_add hlow le_rfl
  have hr : (fun ε : ℝ ↦ ε ^ 2) =o[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 1 := by
    have h1 : (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε := isBigO_refl _ _
    have h2 : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      isLittleO_id_one.mono nhdsWithin_le_nhds
    simpa only [pow_two, pow_one, mul_one] using h1.mul_isLittleO h2
  refine ⟨hdev.apply_eq_top_of_ne zero_lt_one le_rfl (by simp [quadDevG, quadDevM]), ?_⟩
  exact hdev.isLittleO_toReal_iInf_sub_sum hmk tendsto_const_nhds hmin hr

end Examples

end PaperLib.Analysis.CalculusOfVariations
