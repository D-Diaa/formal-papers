/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Lower Hadamard Conditional and Directional Derivatives

This module develops the calculus of lower Hadamard (contingent) conditional derivatives and
Hadamard directional differentiability relative to a constraint set `S ⊆ E` in real seminormed and
finite-dimensional normed spaces, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Hadamard within-filter and lower conditional derivative**: `hadamardWithinFilter`,
   `neBot_hadamardWithinFilter_iff`, `lowerHadamardDeriv`, `lowerHadamardDeriv_eq_top_of_notMem`,
   `lowerHadamardDeriv_antitone_set`, sequential characterizations
   (`lowerHadamardDeriv_le_liminf_of_tendsto`, `exists_seq_tendsto_of_lowerHadamardDeriv_lt`),
   indicator-extension equivalence (`lowerHadamardDeriv_eq_liminf_indicator`), and first-order
   optimality at a local minimum (`lowerHadamardDeriv_nonneg_of_isLocalMinOn`).
2. **Hadamard directional differentiability**: `HasHadamardDerivWithinAt`,
   `HadamardDifferentiableWithinAt`, `HadamardDifferentiableOn`, `hadamardDeriv`, coincidence with
   `lowerHadamardDeriv`, sum/product/square/sum-of-squares and inner-product norm-squared rules,
   zero-derivative perturbation invariance, and continuity on `S` in finite dimensions.
3. **Concrete witnesses**: evaluation of Hadamard directional derivatives on a closed half-plane in
   `EuclideanSpace ℝ (Fin 2)` at the origin.

## Main definitions

- `VariationalAnalysis.hadamardWithinFilter`: the approach filter
  `(𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) ⊓ 𝓟 {p : ℝ × E | x + p.1 • p.2 ∈ S}`.
- `VariationalAnalysis.hadamardQuotient`: the extended-real difference quotient
  `(t⁻¹ * (f (x + t • u') - f x) : ℝ) : EReal`.
- `VariationalAnalysis.lowerHadamardDeriv`: the lower Hadamard conditional derivative
  `liminf (hadamardQuotient f x) (hadamardWithinFilter S x u)`.
- `VariationalAnalysis.HasHadamardDerivWithinAt`,
  `VariationalAnalysis.HadamardDifferentiableWithinAt`,
  `VariationalAnalysis.HadamardDifferentiableOn`, `VariationalAnalysis.hadamardDeriv`:
  Hadamard directional differentiability relative to `S` and its extended-real derivative.

## Main results

- `VariationalAnalysis.neBot_hadamardWithinFilter_iff`: nontriviality of `hadamardWithinFilter`
  characterizes membership in `posTangentConeAt S x`.
- `VariationalAnalysis.lowerHadamardDeriv_eq_top_of_notMem`,
  `VariationalAnalysis.lowerHadamardDeriv_antitone_set`,
  `VariationalAnalysis.lowerHadamardDeriv_le_liminf_of_tendsto`,
  `VariationalAnalysis.exists_seq_tendsto_of_lowerHadamardDeriv_lt`,
  `VariationalAnalysis.lowerHadamardDeriv_eq_liminf_indicator`.
- `VariationalAnalysis.lowerHadamardDeriv_nonneg_of_isLocalMinOn`: first-order necessary optimality
  at a constrained local minimum.
- `VariationalAnalysis.HadamardDifferentiableWithinAt.hadamardDeriv_eq_lowerHadamardDeriv`,
  `VariationalAnalysis.HasHadamardDerivWithinAt.sum_sq`,
  `VariationalAnalysis.hasHadamardDerivWithinAt_norm_sub_sq`,
  `VariationalAnalysis.lowerHadamardDeriv_add_of_hasHadamardDerivWithinAt_zero`.
- `VariationalAnalysis.HadamardDifferentiableOn.continuousOn`: every function Hadamard
  differentiable on `S` in finite dimensions is continuous on `S`.
- `VariationalAnalysis.exists_hadamardDeriv_halfPlane_witness_fin2`: closed half-plane witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

- V. F. Demyanov and A. M. Rubinov, *Constructive Nonsmooth Analysis*, Peter Lang, 1995,
  ISBN 3-631-46271-9.
- J.-P. Aubin and H. Frankowska, *Set-Valued Analysis*, Birkhäuser, 2009,
  doi:10.1007/978-0-8176-4848-0.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000,
  doi:10.1007/978-1-4612-1394-9.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  doi:10.1007/978-3-642-02431-3.

## Tags

Hadamard derivative, contingent derivative, variational analysis, directional differentiability,
tangent cone, first-order optimality
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace

namespace VariationalAnalysis

private lemma isCoboundedUnder_ge_ereal {α : Type*} (l : Filter α) (f : α → EReal) :
    IsCoboundedUnder (· ≥ ·) l f :=
  ⟨⊤, fun _ _ ↦ le_top⟩

private lemma isBoundedUnder_ge_ereal {α : Type*} (l : Filter α) (f : α → EReal) :
    IsBoundedUnder (· ≥ ·) l f :=
  ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩

private lemma tendsto_nhdsWithin_Ioi_fst_mem_nhds {E : Type*} [PseudoMetricSpace E] (n : ℕ)
    (u : E) :
    {p : ℝ × E | (0 < p.1 ∧ p.1 < 1 / ((n : ℝ) + 1)) ∧ p.2 ∈ Metric.ball u (1 / ((n : ℝ) + 1))} ∈
      𝓝[>] (0 : ℝ) ×ˢ 𝓝 u := by
  have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  convert prod_mem_prod (inter_mem_nhdsWithin _ (Iio_mem_nhds hr)) (Metric.ball_mem_nhds u hr)
    using 1
  ext p
  simp [and_assoc]

private lemma tendsto_zero_of_pos_lt_one_div_succ {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht_lt : ∀ n, t n < 1 / ((n : ℝ) + 1)) : Tendsto t atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (ht_pos n).le) (fun n ↦ (ht_lt n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_of_dist_lt_one_div_succ {E : Type*} [PseudoMetricSpace E] {w : ℕ → E} {u : E}
    (hw_lt : ∀ n, dist (w n) u < 1 / ((n : ℝ) + 1)) : Tendsto w atTop (𝓝 u) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hw_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-! ### 1. Lower Hadamard Conditional Derivative -/

section LowerHadamard

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional approach filter `(𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) ⊓ 𝓟 {p : ℝ × E | x + p.1 • p.2 ∈ S}`
along pairs `(t, u')` with `t > 0`, `(t, u') → (0, u)`, and `x + t • u' ∈ S`. -/
@[expose] def hadamardWithinFilter (S : Set E) (x u : E) : Filter (ℝ × E) :=
  (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) ⊓ 𝓟 {p : ℝ × E | x + p.1 • p.2 ∈ S}

/-- Definitional unfolding of `hadamardWithinFilter`. -/
theorem hadamardWithinFilter_def (S : Set E) (x u : E) :
    hadamardWithinFilter S x u = (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) ⊓ 𝓟 {p : ℝ × E | x + p.1 • p.2 ∈ S} :=
  rfl

private lemma tendsto_hadamardWithinFilter_seq {S : Set E} {x u : E}
    {t : ℕ → ℝ} {w : ℕ → E} (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 u)) (hS : ∀ᶠ n in atTop, x + t n • w n ∈ S) :
    Tendsto (fun n ↦ (t n, w n)) atTop (hadamardWithinFilter S x u) :=
  tendsto_inf.mpr ⟨(tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩).prodMk hw,
    tendsto_principal.mpr hS⟩

private lemma eventually_pos_fst_hadamardWithinFilter (S : Set E) (x u : E) :
    ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u, 0 < p.1 :=
  (tendsto_fst.eventually (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).filter_mono inf_le_left

private lemma eventually_mem_hadamardWithinFilter (S : Set E) (x u : E) :
    ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u, x + p.1 • p.2 ∈ S :=
  Filter.Eventually.filter_mono inf_le_right (mem_principal_self _)

/-- `hadamardWithinFilter S x u` is nontrivial if and only if `u` belongs to the positive
Bouligand tangent cone `posTangentConeAt S x`. -/
theorem neBot_hadamardWithinFilter_iff {S : Set E} {x u : E} :
    (hadamardWithinFilter S x u).NeBot ↔ u ∈ posTangentConeAt S x := by
  constructor
  · intro hne
    have hex : ∀ n : ℕ, ∃ p : ℝ × E,
        ((0 < p.1 ∧ p.1 < 1 / ((n : ℝ) + 1)) ∧ p.2 ∈ Metric.ball u (1 / ((n : ℝ) + 1))) ∧
          x + p.1 • p.2 ∈ S := fun n ↦
      (inf_principal_neBot_iff.mp hne) _ (tendsto_nhdsWithin_Ioi_fst_mem_nhds n u)
    choose p hp1 hp2 using hex
    exact mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, fun n ↦ (hp1 n).1.1,
        tendsto_zero_of_pos_lt_one_div_succ (fun n ↦ (hp1 n).1.1) (fun n ↦ (hp1 n).1.2),
        tendsto_of_dist_lt_one_div_succ (fun n ↦ Metric.mem_ball.mp (hp1 n).2), hp2⟩
  · intro hu
    obtain ⟨t, w, ht_pos, ht0, hw, hS⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu
    refine inf_principal_neBot_iff.mpr fun U hU ↦ ?_
    have ht_prod : Tendsto (fun n ↦ (t n, w n)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) :=
      (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩).prodMk hw
    obtain ⟨n, hn⟩ := (ht_prod.eventually hU).exists
    exact ⟨(t n, w n), hn, hS n⟩

/-- Outside `posTangentConeAt S x`, `hadamardWithinFilter S x u` is `⊥`. -/
theorem hadamardWithinFilter_eq_bot_of_notMem {S : Set E} {x u : E}
    (hu : u ∉ posTangentConeAt S x) : hadamardWithinFilter S x u = ⊥ :=
  not_neBot.mp (mt neBot_hadamardWithinFilter_iff.mp hu)

/-- The extended-real difference quotient `((t⁻¹ * (f (x + t • u') - f x) : ℝ) : EReal)`. -/
@[expose] noncomputable def hadamardQuotient (f : E → ℝ) (x : E) (p : ℝ × E) : EReal :=
  ((p.1⁻¹ * (f (x + p.1 • p.2) - f x) : ℝ) : EReal)

/-- Definitional unfolding of `hadamardQuotient`. -/
theorem hadamardQuotient_def (f : E → ℝ) (x : E) :
    hadamardQuotient f x = fun p : ℝ × E ↦ ((p.1⁻¹ * (f (x + p.1 • p.2) - f x) : ℝ) : EReal) :=
  rfl

@[simp, grind =]
theorem hadamardQuotient_apply (f : E → ℝ) (x : E) (p : ℝ × E) :
    hadamardQuotient f x p = ((p.1⁻¹ * (f (x + p.1 • p.2) - f x) : ℝ) : EReal) :=
  rfl

/-- The lower Hadamard (contingent) conditional derivative of `f : E → ℝ` with respect to `S` at
`x` in direction `u`:
`liminf_{(t, u') → (+0, u), x + t • u' ∈ S} t⁻¹ * (f (x + t • u') - f x)`,
taking the value `⊤` (`+∞`) when `u ∉ posTangentConeAt S x`. -/
@[expose] noncomputable def lowerHadamardDeriv (f : E → ℝ) (S : Set E) (x u : E) : EReal :=
  liminf (hadamardQuotient f x) (hadamardWithinFilter S x u)

/-- Definitional unfolding of `lowerHadamardDeriv`. -/
theorem lowerHadamardDeriv_def (f : E → ℝ) (S : Set E) (x u : E) :
    lowerHadamardDeriv f S x u = liminf (hadamardQuotient f x) (hadamardWithinFilter S x u) :=
  rfl

/-- Outside `posTangentConeAt S x`, the lower Hadamard conditional derivative equals `⊤`. -/
theorem lowerHadamardDeriv_eq_top_of_notMem (f : E → ℝ) {S : Set E} {x u : E}
    (hu : u ∉ posTangentConeAt S x) : lowerHadamardDeriv f S x u = ⊤ := by
  rw [lowerHadamardDeriv_def, hadamardWithinFilter_eq_bot_of_notMem hu, liminf_bot]

/-- If `lowerHadamardDeriv f S x u < ⊤`, then `u ∈ posTangentConeAt S x`. -/
theorem mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top {f : E → ℝ} {S : Set E} {x u : E}
    (h : lowerHadamardDeriv f S x u < ⊤) : u ∈ posTangentConeAt S x := by
  by_contra hu
  rw [lowerHadamardDeriv_eq_top_of_notMem f hu] at h
  exact lt_irrefl ⊤ h

/-- Enlarging the constraint set `S₁ ⊆ S₂` can only decrease `lowerHadamardDeriv`. -/
theorem lowerHadamardDeriv_antitone_set (f : E → ℝ) {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (x u : E) :
    lowerHadamardDeriv f S₂ x u ≤ lowerHadamardDeriv f S₁ x u := by
  refine liminf_le_liminf_of_le (inf_le_inf_left _ (principal_mono.mpr ?_))
  intro p hp
  exact hS hp

/-- Any feasible sequence `(t_n, w_n) → (+0, u)` with `x + t_n • w_n ∈ S` yields an upper bound
on `lowerHadamardDeriv f S x u` by the sequential `liminf` of difference quotients. -/
theorem lowerHadamardDeriv_le_liminf_of_tendsto (f : E → ℝ) {S : Set E} {x u : E}
    {t : ℕ → ℝ} {w : ℕ → E} (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 u)) (hS : ∀ᶠ n in atTop, x + t n • w n ∈ S) :
    lowerHadamardDeriv f S x u ≤
      liminf (fun n ↦ (((t n)⁻¹ * (f (x + t n • w n) - f x) : ℝ) : EReal)) atTop := by
  have ht_prod := tendsto_hadamardWithinFilter_seq ht_pos ht0 hw hS
  rw [lowerHadamardDeriv_def, liminf_eq]
  refine sSup_le fun a ha ↦ ?_
  have ha' : ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u, a ≤ hadamardQuotient f x p := ha
  rw [liminf_eq]
  exact le_sSup (ht_prod.eventually ha')

/-- If the difference quotients along a feasible sequence `(t_n, w_n) → (+0, u)` converge in
`EReal` to `L`, then `lowerHadamardDeriv f S x u ≤ L`. -/
theorem lowerHadamardDeriv_le_of_tendsto (f : E → ℝ) {S : Set E} {x u : E}
    {t : ℕ → ℝ} {w : ℕ → E} {L : EReal} (ht_pos : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 u))
    (hS : ∀ᶠ n in atTop, x + t n • w n ∈ S)
    (hlim : Tendsto (fun n ↦ (((t n)⁻¹ * (f (x + t n • w n) - f x) : ℝ) : EReal)) atTop (𝓝 L)) :
    lowerHadamardDeriv f S x u ≤ L := by
  calc
    lowerHadamardDeriv f S x u ≤
        liminf (fun n ↦ (((t n)⁻¹ * (f (x + t n • w n) - f x) : ℝ) : EReal)) atTop :=
      lowerHadamardDeriv_le_liminf_of_tendsto f ht_pos ht0 hw hS
    _ = L := hlim.liminf_eq

/-- If `lowerHadamardDeriv f S x u < a`, there exist sequences `t_n > 0` with `t_n → 0` and
`w_n → u` such that `x + t_n • w_n ∈ S` and every difference quotient is strictly below `a`. -/
theorem exists_seq_tendsto_of_lowerHadamardDeriv_lt {f : E → ℝ} {S : Set E} {x u : E} {a : EReal}
    (hlt : lowerHadamardDeriv f S x u < a) :
    ∃ (t : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 u) ∧ (∀ n, x + t n • w n ∈ S) ∧
      ∀ n, (((t n)⁻¹ * (f (x + t n • w n) - f x) : ℝ) : EReal) < a := by
  have hfreq : ∃ᶠ p in hadamardWithinFilter S x u, hadamardQuotient f x p < a :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_ereal _ _) hlt
  have hex : ∀ n : ℕ, ∃ p : ℝ × E,
      ((0 < p.1 ∧ p.1 < 1 / ((n : ℝ) + 1)) ∧ p.2 ∈ Metric.ball u (1 / ((n : ℝ) + 1))) ∧
        (x + p.1 • p.2 ∈ S ∧ hadamardQuotient f x p < a) := by
    intro n
    have hmem' : {p : ℝ × E | (0 < p.1 ∧ p.1 < 1 / ((n : ℝ) + 1)) ∧
        p.2 ∈ Metric.ball u (1 / ((n : ℝ) + 1))} ∩ {p : ℝ × E | x + p.1 • p.2 ∈ S} ∈
          hadamardWithinFilter S x u :=
      inter_mem_inf (tendsto_nhdsWithin_Ioi_fst_mem_nhds n u) (mem_principal_self _)
    obtain ⟨p, hp3, hp1, hp2⟩ := (hfreq.and_eventually hmem').exists
    exact ⟨p, hp1, hp2, hp3⟩
  choose p hp1 hp2 hp3 using hex
  exact ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, fun n ↦ (hp1 n).1.1,
    tendsto_zero_of_pos_lt_one_div_succ (fun n ↦ (hp1 n).1.1) (fun n ↦ (hp1 n).1.2),
    tendsto_of_dist_lt_one_div_succ (fun n ↦ Metric.mem_ball.mp (hp1 n).2), hp2, hp3⟩

/-- Indicator-extension characterization of `lowerHadamardDeriv`: extending `f` by `⊤` outside
`S` yields the unconstrained `liminf` along `(t, u') → (+0, u)`. -/
theorem lowerHadamardDeriv_eq_liminf_indicator (f : E → ℝ) (S : Set E) (x u : E) :
    lowerHadamardDeriv f S x u =
      liminf (fun p : ℝ × E ↦
        have _ := Classical.decPred fun q : ℝ × E ↦ x + q.1 • q.2 ∈ S
        if x + p.1 • p.2 ∈ S then hadamardQuotient f x p else ⊤) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) := by
  classical
  let g : ℝ × E → EReal := fun p ↦ if x + p.1 • p.2 ∈ S then hadamardQuotient f x p else ⊤
  refine le_antisymm ?_ ?_
  · rw [lowerHadamardDeriv_def, liminf_eq]
    refine sSup_le fun a ha ↦ ?_
    have ha' : ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u, a ≤ hadamardQuotient f x p := ha
    refine le_liminf_of_le (isCoboundedUnder_ge_ereal _ _) ?_
    rw [hadamardWithinFilter_def, eventually_inf_principal] at ha'
    filter_upwards [ha'] with p hp
    by_cases hpS : x + p.1 • p.2 ∈ S
    · simpa [g, hpS] using hp hpS
    · simp only [hpS, ↓reduceIte, le_top]
  · rw [liminf_eq]
    refine sSup_le fun a ha ↦ ?_
    have ha' : ∀ᶠ p : ℝ × E in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 u, a ≤ g p := ha
    refine le_liminf_of_le (isCoboundedUnder_ge_ereal _ _) ?_
    filter_upwards [ha'.filter_mono inf_le_left,
      eventually_mem_hadamardWithinFilter S x u] with p hp hpS
    simpa [g, hpS] using hp

/-- First-order necessary optimality condition: if `f` attains a local minimum on `S` at `x`,
then `0 ≤ lowerHadamardDeriv f S x u` in every direction `u : E`. -/
theorem lowerHadamardDeriv_nonneg_of_isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (hmin : IsLocalMinOn f S x) (u : E) : 0 ≤ lowerHadamardDeriv f S x u := by
  refine le_liminf_of_le (isCoboundedUnder_ge_ereal _ _) ?_
  have hprod : Tendsto (fun p : ℝ × E ↦ x + p.1 • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 x) := by
    have ht0 : Tendsto (fun p : ℝ × E ↦ p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 u) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul tendsto_snd)
  have hmin_ev : ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u,
      x + p.1 • p.2 ∈ S → f x ≤ f (x + p.1 • p.2) :=
    (hprod.eventually (eventually_nhdsWithin_iff.mp hmin)).filter_mono inf_le_left
  filter_upwards [eventually_pos_fst_hadamardWithinFilter S x u, hmin_ev,
    eventually_mem_hadamardWithinFilter S x u] with p hp1 hp2 hpS
  rw [hadamardQuotient_apply, EReal.coe_nonneg]
  exact mul_nonneg (inv_nonneg.mpr hp1.le) (sub_nonneg.mpr (hp2 hpS))

/-- At any `x ∈ S`, `lowerHadamardDeriv f S x 0 ≤ 0`. -/
theorem lowerHadamardDeriv_zero_dir_nonpos (f : E → ℝ) {S : Set E} {x : E} (hx : x ∈ S) :
    lowerHadamardDeriv f S x 0 ≤ 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ ((((1 / ((n : ℝ) + 1))⁻¹ *
      (f (x + (1 / ((n : ℝ) + 1)) • (0 : E)) - f x)) : ℝ) : EReal)) atTop (𝓝 0) := by
    simp
  exact lowerHadamardDeriv_le_of_tendsto f (t := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (w := fun _ : ℕ ↦ (0 : E)) (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    tendsto_const_nhds (Eventually.of_forall fun _ ↦ by simpa using hx) hlim

end LowerHadamard

/-! ### 2. Hadamard Directional Differentiability and Calculus -/

section HadamardDiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasHadamardDerivWithinAt f S x u d` means that the difference quotient
`t⁻¹ * (f (x + t • u') - f x)` converges to `d : ℝ` along `hadamardWithinFilter S x u`. -/
@[expose] def HasHadamardDerivWithinAt (f : E → ℝ) (S : Set E) (x u : E) (d : ℝ) : Prop :=
  Tendsto (fun p : ℝ × E ↦ p.1⁻¹ * (f (x + p.1 • p.2) - f x)) (hadamardWithinFilter S x u) (𝓝 d)

/-- Definitional unfolding of `HasHadamardDerivWithinAt`. -/
theorem hasHadamardDerivWithinAt_def (f : E → ℝ) (S : Set E) (x u : E) (d : ℝ) :
    HasHadamardDerivWithinAt f S x u d =
      Tendsto (fun p : ℝ × E ↦ p.1⁻¹ * (f (x + p.1 • p.2) - f x))
        (hadamardWithinFilter S x u) (𝓝 d) :=
  rfl

/-- `f` is Hadamard directionally differentiable at `x` along `S` in direction `u` if it admits a
finite Hadamard directional derivative `d : ℝ`. -/
@[expose] def HadamardDifferentiableWithinAt (f : E → ℝ) (S : Set E) (x u : E) : Prop :=
  ∃ d : ℝ, HasHadamardDerivWithinAt f S x u d

/-- Definitional unfolding of `HadamardDifferentiableWithinAt`. -/
theorem hadamardDifferentiableWithinAt_def (f : E → ℝ) (S : Set E) (x u : E) :
    HadamardDifferentiableWithinAt f S x u = ∃ d : ℝ, HasHadamardDerivWithinAt f S x u d :=
  rfl

/-- `f` is Hadamard differentiable on `S` if for every `x ∈ S` and every contingent direction
`u ∈ posTangentConeAt S x`, `f` is Hadamard directionally differentiable at `x` along `S` in
direction `u`. -/
@[expose] def HadamardDifferentiableOn (f : E → ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ u ∈ posTangentConeAt S x, HadamardDifferentiableWithinAt f S x u

/-- Definitional unfolding of `HadamardDifferentiableOn`. -/
theorem hadamardDifferentiableOn_def (f : E → ℝ) (S : Set E) :
    HadamardDifferentiableOn f S =
      ∀ x ∈ S, ∀ u ∈ posTangentConeAt S x, HadamardDifferentiableWithinAt f S x u :=
  rfl

/-- The conditional Hadamard directional derivative `hadamardDeriv f S x u : EReal`, equal to the
unique real Hadamard derivative `(d : EReal)` when `u ∈ posTangentConeAt S x` and to `⊤` (`+∞`)
when `u ∉ posTangentConeAt S x`. -/
@[expose] noncomputable def hadamardDeriv (f : E → ℝ) (S : Set E) (x u : E) : EReal := by
  classical
  exact if u ∈ posTangentConeAt S x then
    ((Classical.epsilon (HasHadamardDerivWithinAt f S x u) : ℝ) : EReal)
  else ⊤

/-- Outside `posTangentConeAt S x`, `hadamardDeriv f S x u` equals `⊤`. -/
theorem hadamardDeriv_eq_top_of_notMem (f : E → ℝ) {S : Set E} {x u : E}
    (hu : u ∉ posTangentConeAt S x) : hadamardDeriv f S x u = ⊤ := by
  classical
  simp [hadamardDeriv, hu]

/-- Uniqueness of the finite Hadamard directional derivative in contingent directions. -/
theorem HasHadamardDerivWithinAt.unique {f : E → ℝ} {S : Set E} {x u : E} {d₁ d₂ : ℝ}
    (hu : u ∈ posTangentConeAt S x) (h₁ : HasHadamardDerivWithinAt f S x u d₁)
    (h₂ : HasHadamardDerivWithinAt f S x u d₂) : d₁ = d₂ := by
  have _ : (hadamardWithinFilter S x u).NeBot := neBot_hadamardWithinFilter_iff.mpr hu
  exact tendsto_nhds_unique h₁ h₂

/-- When `u ∈ posTangentConeAt S x` and `HasHadamardDerivWithinAt f S x u d`, `hadamardDeriv`
equals `(d : EReal)`. -/
theorem HasHadamardDerivWithinAt.hadamardDeriv_eq {f : E → ℝ} {S : Set E} {x u : E} {d : ℝ}
    (hu : u ∈ posTangentConeAt S x) (h : HasHadamardDerivWithinAt f S x u d) :
    hadamardDeriv f S x u = (d : EReal) := by
  classical
  simp only [hadamardDeriv, hu, ↓reduceIte]
  congr 1
  exact (Classical.epsilon_spec ⟨d, h⟩).unique hu h

/-- When `u ∈ posTangentConeAt S x` and `HasHadamardDerivWithinAt f S x u d`, `lowerHadamardDeriv`
equals `(d : EReal)`. -/
theorem HasHadamardDerivWithinAt.lowerHadamardDeriv_eq {f : E → ℝ} {S : Set E} {x u : E} {d : ℝ}
    (hu : u ∈ posTangentConeAt S x) (h : HasHadamardDerivWithinAt f S x u d) :
    lowerHadamardDeriv f S x u = (d : EReal) := by
  have _ : (hadamardWithinFilter S x u).NeBot := neBot_hadamardWithinFilter_iff.mpr hu
  exact (EReal.tendsto_coe.mpr h).liminf_eq

/-- Whenever `HadamardDifferentiableWithinAt f S x u` holds, `hadamardDeriv f S x u` coincides with
`lowerHadamardDeriv f S x u` (both equal `(d : EReal)` for `u ∈ posTangentConeAt S x`, and both
equal `⊤` otherwise). -/
theorem HadamardDifferentiableWithinAt.hadamardDeriv_eq_lowerHadamardDeriv {f : E → ℝ} {S : Set E}
    {x u : E} (h : HadamardDifferentiableWithinAt f S x u) :
    hadamardDeriv f S x u = lowerHadamardDeriv f S x u := by
  by_cases hu : u ∈ posTangentConeAt S x
  · obtain ⟨d, hd⟩ := h
    rw [hd.hadamardDeriv_eq hu, hd.lowerHadamardDeriv_eq hu]
  · rw [hadamardDeriv_eq_top_of_notMem f hu, lowerHadamardDeriv_eq_top_of_notMem f hu]

/-- Evaluation of `HasHadamardDerivWithinAt` along any feasible sequence `(t_n, w_n) → (+0, u)`
with `x + t_n • w_n ∈ S`. -/
theorem HasHadamardDerivWithinAt.tendsto_seq {f : E → ℝ} {S : Set E} {x u : E} {d : ℝ}
    (h : HasHadamardDerivWithinAt f S x u d) {t : ℕ → ℝ} {w : ℕ → E}
    (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 u))
    (hS : ∀ᶠ n in atTop, x + t n • w n ∈ S) :
    Tendsto (fun n ↦ (t n)⁻¹ * (f (x + t n • w n) - f x)) atTop (𝓝 d) :=
  h.comp (tendsto_hadamardWithinFilter_seq ht_pos ht0 hw hS)

/-- Restricting to a subset `S₁ ⊆ S₂` preserves `HasHadamardDerivWithinAt`. -/
theorem HasHadamardDerivWithinAt.mono_set {f : E → ℝ} {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂)
    {x u : E} {d : ℝ} (h : HasHadamardDerivWithinAt f S₂ x u d) :
    HasHadamardDerivWithinAt f S₁ x u d :=
  h.mono_left (inf_le_inf_left _ (principal_mono.mpr fun _ hp ↦ hS hp))

/-- Restricting to a subset `S₁ ⊆ S₂` preserves `HadamardDifferentiableOn`. -/
theorem HadamardDifferentiableOn.mono {f : E → ℝ} {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂)
    (h : HadamardDifferentiableOn f S₂) : HadamardDifferentiableOn f S₁ := by
  intro x hx u hu
  have hu' : u ∈ posTangentConeAt S₂ x := by
    obtain ⟨t, w, ht_pos, ht0, hw, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu
    exact mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, w, ht_pos, ht0, hw, fun n ↦ hS (hmem n)⟩
  obtain ⟨d, hd⟩ := h x (hS hx) u hu'
  exact ⟨d, hd.mono_set hS⟩

/-- A constant function has Hadamard derivative `0`. -/
theorem hasHadamardDerivWithinAt_const (c : ℝ) (S : Set E) (x u : E) :
    HasHadamardDerivWithinAt (fun _ : E ↦ c) S x u 0 := by
  simpa [HasHadamardDerivWithinAt] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ × E ↦ (0 : ℝ)) (hadamardWithinFilter S x u) (𝓝 0))

/-- Sum rule for `HasHadamardDerivWithinAt`. -/
theorem HasHadamardDerivWithinAt.add {f g : E → ℝ} {S : Set E} {x u : E} {df dg : ℝ}
    (hf : HasHadamardDerivWithinAt f S x u df) (hg : HasHadamardDerivWithinAt g S x u dg) :
    HasHadamardDerivWithinAt (fun y ↦ f y + g y) S x u (df + dg) := by
  have hsum : Tendsto (fun p : ℝ × E ↦
      p.1⁻¹ * (f (x + p.1 • p.2) - f x) + p.1⁻¹ * (g (x + p.1 • p.2) - g x))
      (hadamardWithinFilter S x u) (𝓝 (df + dg)) := Filter.Tendsto.add hf hg
  refine hsum.congr fun p ↦ ?_
  ring

/-- Constant-multiple rule for `HasHadamardDerivWithinAt`. -/
theorem HasHadamardDerivWithinAt.const_mul (c : ℝ) {f : E → ℝ} {S : Set E} {x u : E} {df : ℝ}
    (hf : HasHadamardDerivWithinAt f S x u df) :
    HasHadamardDerivWithinAt (fun y ↦ c * f y) S x u (c * df) := by
  have hmul : Tendsto (fun p : ℝ × E ↦ c * (p.1⁻¹ * (f (x + p.1 • p.2) - f x)))
      (hadamardWithinFilter S x u) (𝓝 (c * df)) := Filter.Tendsto.const_mul c hf
  refine hmul.congr fun p ↦ ?_
  ring

/-- Product rule for `HasHadamardDerivWithinAt`. -/
theorem HasHadamardDerivWithinAt.mul {f g : E → ℝ} {S : Set E} {x u : E} {df dg : ℝ}
    (hf : HasHadamardDerivWithinAt f S x u df) (hg : HasHadamardDerivWithinAt g S x u dg) :
    HasHadamardDerivWithinAt (fun y ↦ f y * g y) S x u (df * g x + f x * dg) := by
  have ht0 : Tendsto (fun p : ℝ × E ↦ p.1) (hadamardWithinFilter S x u) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp (tendsto_fst.mono_left inf_le_left)
  have hf_lim : Tendsto (fun p : ℝ × E ↦ f (x + p.1 • p.2))
      (hadamardWithinFilter S x u) (𝓝 (f x)) := by
    have h1 : Tendsto (fun p : ℝ × E ↦ f x + p.1 * (p.1⁻¹ * (f (x + p.1 • p.2) - f x)))
        (hadamardWithinFilter S x u) (𝓝 (f x + 0 * df)) :=
      tendsto_const_nhds.add (ht0.mul hf)
    rw [zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_pos_fst_hadamardWithinFilter S x u] with p hp
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, add_sub_cancel]
  have hprod : Tendsto (fun p : ℝ × E ↦
      (p.1⁻¹ * (f (x + p.1 • p.2) - f x)) * g x +
        f (x + p.1 • p.2) * (p.1⁻¹ * (g (x + p.1 • p.2) - g x)))
      (hadamardWithinFilter S x u) (𝓝 (df * g x + f x * dg)) :=
    (Filter.Tendsto.mul hf tendsto_const_nhds).add (hf_lim.mul hg)
  refine hprod.congr fun p ↦ ?_
  ring

/-- Squaring rule for `HasHadamardDerivWithinAt`: `(f^2)'_H(x; u; S) = 2 * f(x) * d`. -/
theorem HasHadamardDerivWithinAt.sq {f : E → ℝ} {S : Set E} {x u : E} {df : ℝ}
    (hf : HasHadamardDerivWithinAt f S x u df) :
    HasHadamardDerivWithinAt (fun y ↦ (f y) ^ 2) S x u (2 * f x * df) := by
  have hmul := hf.mul hf
  have hring : df * f x + f x * df = 2 * f x * df := by ring
  rw [hring] at hmul
  refine hmul.congr fun p ↦ ?_
  ring

/-- Finite sum-of-squares rule for `HasHadamardDerivWithinAt`. -/
theorem HasHadamardDerivWithinAt.sum_sq {ι : Type*} (s : Finset ι) {h : ι → E → ℝ}
    {S : Set E} {x u : E} {dh : ι → ℝ}
    (hh : ∀ j ∈ s, HasHadamardDerivWithinAt (h j) S x u (dh j)) :
    HasHadamardDerivWithinAt (fun y ↦ ∑ j ∈ s, (h j y) ^ 2) S x u
      (∑ j ∈ s, 2 * h j x * dh j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasHadamardDerivWithinAt_const 0 S x u
  | @insert a s ha ih =>
    have ha' : HasHadamardDerivWithinAt (fun y ↦ (h a y) ^ 2) S x u (2 * h a x * dh a) :=
      (hh a (Finset.mem_insert_self a s)).sq
    have hs' : HasHadamardDerivWithinAt (fun y ↦ ∑ j ∈ s, (h j y) ^ 2) S x u
        (∑ j ∈ s, 2 * h j x * dh j) :=
      ih fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert ha] using ha'.add hs'

/-- Sum rule for `HadamardDifferentiableOn`. -/
theorem HadamardDifferentiableOn.add {f g : E → ℝ} {S : Set E}
    (hf : HadamardDifferentiableOn f S) (hg : HadamardDifferentiableOn g S) :
    HadamardDifferentiableOn (fun y ↦ f y + g y) S := by
  intro x hx u hu
  obtain ⟨df, hdf⟩ := hf x hx u hu
  obtain ⟨dg, hdg⟩ := hg x hx u hu
  exact ⟨df + dg, hdf.add hdg⟩

/-- Constant-multiple rule for `HadamardDifferentiableOn`. -/
theorem HadamardDifferentiableOn.const_mul (c : ℝ) {f : E → ℝ} {S : Set E}
    (hf : HadamardDifferentiableOn f S) :
    HadamardDifferentiableOn (fun y ↦ c * f y) S := by
  intro x hx u hu
  obtain ⟨df, hdf⟩ := hf x hx u hu
  exact ⟨c * df, hdf.const_mul c⟩

/-- Squaring rule for `HadamardDifferentiableOn`. -/
theorem HadamardDifferentiableOn.sq {f : E → ℝ} {S : Set E}
    (hf : HadamardDifferentiableOn f S) :
    HadamardDifferentiableOn (fun y ↦ (f y) ^ 2) S := by
  intro x hx u hu
  obtain ⟨df, hdf⟩ := hf x hx u hu
  exact ⟨2 * f x * df, hdf.sq⟩

/-- Finite sum-of-squares rule for `HadamardDifferentiableOn`. -/
theorem HadamardDifferentiableOn.sum_sq {ι : Type*} (s : Finset ι) {h : ι → E → ℝ} {S : Set E}
    (hh : ∀ j ∈ s, HadamardDifferentiableOn (h j) S) :
    HadamardDifferentiableOn (fun y ↦ ∑ j ∈ s, (h j y) ^ 2) S := by
  intro x hx u hu
  have hex : ∀ j : ι, ∃ d : ℝ, j ∈ s → HasHadamardDerivWithinAt (h j) S x u d := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨d, hd⟩ := hh j hj x hx u hu
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose dh hdh using hex
  exact ⟨_, HasHadamardDerivWithinAt.sum_sq s fun j hj ↦ hdh j hj⟩

/-- In a real inner product space, `y ↦ ‖y - x₀‖ ^ 2` has Hadamard derivative `2 * ⟪x - x₀, u⟫_ℝ`
at `x` in direction `u` along any set `S`. -/
theorem hasHadamardDerivWithinAt_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x₀ : H) (S : Set H) (x u : H) :
    HasHadamardDerivWithinAt (fun y ↦ ‖y - x₀‖ ^ 2) S x u (2 * ⟪x - x₀, u⟫_ℝ) := by
  have ht0 : Tendsto (fun p : ℝ × H ↦ p.1) (hadamardWithinFilter S x u) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp (tendsto_fst.mono_left inf_le_left)
  have hu0 : Tendsto (fun p : ℝ × H ↦ p.2) (hadamardWithinFilter S x u) (𝓝 u) :=
    tendsto_snd.mono_left inf_le_left
  have hlim : Tendsto (fun p : ℝ × H ↦ p.1 * ‖p.2‖ ^ 2 + 2 * ⟪x - x₀, p.2⟫_ℝ)
      (hadamardWithinFilter S x u) (𝓝 (0 * ‖u‖ ^ 2 + 2 * ⟪x - x₀, u⟫_ℝ)) :=
    (ht0.mul (hu0.norm.pow 2)).add (tendsto_const_nhds.mul (tendsto_const_nhds.inner hu0))
  rw [zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_pos_fst_hadamardWithinFilter S x u] with p hp
  have hsub : x + p.1 • p.2 - x₀ = (x - x₀) + p.1 • p.2 := by abel
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hp.le, inner_smul_right]
  have hpne : p.1 ≠ 0 := hp.ne'
  field_simp
  ring

private lemma lowerHadamardDeriv_add_le_of_hasHadamardDerivWithinAt_zero (φ ψ : E → ℝ)
    {S : Set E} {x u : E} (hψ : HasHadamardDerivWithinAt ψ S x u 0) :
    lowerHadamardDeriv (fun y ↦ φ y + ψ y) S x u ≤ lowerHadamardDeriv φ S x u := by
  by_contra! hlt_c
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt_c
  induction c with
  | top => exact not_lt_of_ge le_top hc2
  | bot => exact not_lt_bot hc1
  | coe r =>
    obtain ⟨b, hb1, hb2⟩ := exists_between hc1
    induction b with
    | top => exact not_lt_of_ge le_top hb2
    | bot => exact not_lt_bot hb1
    | coe r' =>
      have hr'r : r' < r := EReal.coe_lt_coe_iff.mp hb2
      obtain ⟨t, w, ht_pos, ht0, hw, hS, hlt⟩ := exists_seq_tendsto_of_lowerHadamardDeriv_lt hb1
      have hψ_seq : Tendsto (fun n ↦ (t n)⁻¹ * (ψ (x + t n • w n) - ψ x)) atTop (𝓝 0) :=
        hψ.tendsto_seq ht_pos ht0 hw (Eventually.of_forall hS)
      have hev_ψ : ∀ᶠ n in atTop, (t n)⁻¹ * (ψ (x + t n • w n) - ψ x) < r - r' :=
        (tendsto_order.mp hψ_seq).2 (r - r') (sub_pos.mpr hr'r)
      have hlim_le : liminf (fun n ↦ (((t n)⁻¹ * ((φ (x + t n • w n) + ψ (x + t n • w n)) -
          (φ x + ψ x)) : ℝ) : EReal)) atTop ≤ (r : EReal) := by
        refine liminf_le_of_frequently_le (Eventually.frequently ?_) (isBoundedUnder_ge_ereal _ _)
        filter_upwards [hev_ψ] with n hn
        have hφn : (t n)⁻¹ * (φ (x + t n • w n) - φ x) < r' :=
          EReal.coe_lt_coe_iff.mp (hlt n)
        rw [EReal.coe_le_coe_iff]
        calc
          (t n)⁻¹ * ((φ (x + t n • w n) + ψ (x + t n • w n)) - (φ x + ψ x))
              = (t n)⁻¹ * (φ (x + t n • w n) - φ x) + (t n)⁻¹ * (ψ (x + t n • w n) - ψ x) := by
            ring
          _ ≤ r := by linarith
      have hle := (lowerHadamardDeriv_le_liminf_of_tendsto (fun y ↦ φ y + ψ y) ht_pos ht0 hw
        (Eventually.of_forall hS)).trans hlim_le
      exact not_lt_of_ge hle hc2

/-- Adding a function `g` with zero Hadamard directional derivative at `x` along `S` in direction
`u` leaves `lowerHadamardDeriv f S x u` unchanged. -/
theorem lowerHadamardDeriv_add_of_hasHadamardDerivWithinAt_zero (f : E → ℝ) {g : E → ℝ}
    {S : Set E} {x u : E} (hg : HasHadamardDerivWithinAt g S x u 0) :
    lowerHadamardDeriv (fun y ↦ f y + g y) S x u = lowerHadamardDeriv f S x u := by
  have hneg : HasHadamardDerivWithinAt (fun y ↦ -g y) S x u 0 := by
    simpa using hg.const_mul (-1)
  refine le_antisymm (lowerHadamardDeriv_add_le_of_hasHadamardDerivWithinAt_zero f g hg) ?_
  simpa only [add_neg_cancel_right] using
    lowerHadamardDeriv_add_le_of_hasHadamardDerivWithinAt_zero (fun y ↦ f y + g y) (fun y ↦ -g y)
      hneg

/-- At `u = 0` and `x ∈ S`, `HasHadamardDerivWithinAt f S x 0 0` implies
`hadamardDeriv f S x 0 = 0`. -/
theorem hadamardDeriv_zero_dir_eq_zero {f : E → ℝ} {S : Set E} {x : E} (hx : x ∈ S)
    (hf : HasHadamardDerivWithinAt f S x 0 0) : hadamardDeriv f S x 0 = 0 :=
  hf.hadamardDeriv_eq (zero_mem_posTangentConeAt_of_mem hx)

/-- In a finite-dimensional real normed space, every function that is Hadamard differentiable on
`S` is continuous on `S`. -/
theorem HadamardDifferentiableOn.continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → ℝ} {S : Set F}
    (hf : HadamardDifferentiableOn f S) : ContinuousOn f S := by
  rw [Metric.continuousOn_iff]
  intro x hx
  -- Step 1: Suppose continuity on `S` fails at `x`, giving `y n ∈ S` with `y n → x` and
  -- `dist (f (y n)) (f x) ≥ ε > 0`.
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hcontra⟩ := hnot
  have hex : ∀ n : ℕ, ∃ y ∈ S, dist y x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f y) (f x) := fun n ↦
    hcontra (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hyS hydist hyf using hex
  have hy_ne : ∀ n : ℕ, y n ≠ x := fun n h_eq ↦ by
    have h0 := hyf n
    rw [h_eq, dist_self] at h0
    linarith
  -- Step 2: Normalize increments into `t n = ‖y n - x‖ > 0` and unit directions `w n` on the
  -- compact unit sphere, extracting a convergent subsequence `w (φ k) → u ∈ posTangentConeAt S x`.
  let t : ℕ → ℝ := fun n ↦ ‖y n - x‖
  let w : ℕ → F := fun n ↦ (t n)⁻¹ • (y n - x)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne n))
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_zero_of_pos_lt_one_div_succ ht_pos fun n ↦ by
      simpa [t, dist_eq_norm] using hydist n
  have hw_sphere : ∀ n : ℕ, w n ∈ Metric.sphere (0 : F) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm]
    simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
    dsimp only [t]
    exact inv_mul_cancel₀ (ht_pos n).ne'
  obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : F) 1).tendsto_subseq hw_sphere
  have hS_sub : ∀ k : ℕ, x + t (φ k) • w (φ k) ∈ S := fun k ↦ by
    have hstep : x + t (φ k) • w (φ k) = y (φ k) := by
      simp only [w, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    rw [hstep]
    exact hyS (φ k)
  have hu_tan : u ∈ posTangentConeAt S x :=
    mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨fun k ↦ t (φ k), fun k ↦ w (φ k), fun k ↦ ht_pos (φ k),
        ht0.comp hφ_mono.tendsto_atTop, hφ_lim, hS_sub⟩
  -- Step 3: Hadamard differentiability at `(x, u)` forces `f (y (φ k)) - f x → 0 * d = 0`,
  -- contradicting `ε ≤ dist (f (y (φ k))) (f x)`.
  obtain ⟨d, hd⟩ := hf x hx u hu_tan
  have hquot_lim : Tendsto (fun k ↦ (t (φ k))⁻¹ * (f (x + t (φ k) • w (φ k)) - f x))
      atTop (𝓝 d) :=
    hd.tendsto_seq (fun k ↦ ht_pos (φ k)) (ht0.comp hφ_mono.tendsto_atTop) hφ_lim
      (Eventually.of_forall hS_sub)
  have hdiff_lim : Tendsto (fun k ↦ f (y (φ k)) - f x) atTop (𝓝 (0 * d)) := by
    have hmul := (ht0.comp hφ_mono.tendsto_atTop).mul hquot_lim
    refine hmul.congr fun k ↦ ?_
    have hstep : x + t (φ k) • w (φ k) = y (φ k) := by
      simp only [w, smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    dsimp only [Function.comp_apply]
    rw [hstep, ← mul_assoc, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_mul]
  rw [zero_mul] at hdiff_lim
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdiff_lim) ε hε
  have hlt := hK K le_rfl
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq] at hlt
  linarith [hyf (φ K)]

end HadamardDiff

/-! ### 3. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` illustrating `lowerHadamardDeriv` and
`hadamardDeriv` on the closed half-plane `S = {x | 0 ≤ x 0}` at `0`:
1. `f(x) = |x 0| + (x 1)^2` is Hadamard differentiable on `S` at `0` in every contingent direction
   `u` with `0 ≤ u 0`, with derivative `u 0`;
2. `0` is a global (hence local) minimizer of `f` on `S`, and `0 ≤ lowerHadamardDeriv f S 0 u` for
   all `u`;
3. For `u = (-1, 0) ∉ posTangentConeAt S 0`, `lowerHadamardDeriv f S 0 u = ⊤`. -/
theorem exists_hadamardDeriv_halfPlane_witness_fin2 :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsClosed S ∧ IsMinOn f S 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ u 0 →
        HasHadamardDerivWithinAt f S 0 u (u 0) ∧
        lowerHadamardDeriv f S 0 u = ((u 0 : ℝ) : EReal)) ∧
      (let uOut : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1)
       lowerHadamardDeriv f S 0 uOut = ⊤) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + (x 1) ^ 2
  refine ⟨S, f, isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0), ?_, ?_, ?_⟩
  · intro _ _
    simp only [f, PiLp.zero_apply, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact add_nonneg (abs_nonneg _) (sq_nonneg _)
  · intro u hu0
    have hu_tan : u ∈ posTangentConeAt S 0 := by
      refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ u, fun _ ↦ by positivity,
          tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun n ↦ ?_⟩
      change 0 ≤ ((0 : EuclideanSpace ℝ (Fin 2)) + (1 / ((n : ℝ) + 1)) • u) 0
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) hu0
    have hd : HasHadamardDerivWithinAt f S 0 u (u 0) := by
      have ht0 : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1)
          (hadamardWithinFilter S 0 u) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).comp (tendsto_fst.mono_left inf_le_left)
      have hu_lim : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2)
          (hadamardWithinFilter S 0 u) (𝓝 u) :=
        tendsto_snd.mono_left inf_le_left
      have hlim : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 + p.1 * (p.2 1) ^ 2)
          (hadamardWithinFilter S 0 u) (𝓝 (u 0 + 0 * (u 1) ^ 2)) :=
        ((PiLp.continuous_apply 2 _ 0).tendsto u |>.comp hu_lim).add
          (ht0.mul (((PiLp.continuous_apply 2 _ 1).tendsto u |>.comp hu_lim).pow 2))
      rw [zero_mul, add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_pos_fst_hadamardWithinFilter S 0 u,
        eventually_mem_hadamardWithinFilter S 0 u] with p hp hpS
      have hp0 : 0 ≤ p.1 * p.2 0 := by
        simpa [S, PiLp.smul_apply, smul_eq_mul] using hpS
      simp only [f, PiLp.zero_apply, zero_add, PiLp.smul_apply, smul_eq_mul,
        abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
      rw [abs_of_nonneg hp0]
      have hpne : p.1 ≠ 0 := hp.ne'
      field_simp
    exact ⟨hd, hd.lowerHadamardDeriv_eq hu_tan⟩
  · dsimp only
    let uOut : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1)
    have huOut : uOut ∉ posTangentConeAt S 0 := by
      intro hmem
      obtain ⟨t, w, ht_pos, _, hw, hS⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hmem
      have hw0 : Tendsto (fun n ↦ w n 0) atTop (𝓝 (uOut 0)) :=
        ((PiLp.continuous_apply 2 _ 0).tendsto uOut).comp hw
      have huOut0 : uOut 0 = -1 := by simp [uOut]
      rw [huOut0] at hw0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw0) (1 / 2) (by norm_num)
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_neg_eq_add, abs_lt] at hlt
      have hnonneg : 0 ≤ t N * w N 0 := by
        simpa [S, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hS N
      have hwN_nonneg : 0 ≤ w N 0 := nonneg_of_mul_nonneg_right hnonneg (ht_pos N)
      linarith
    exact lowerHadamardDeriv_eq_top_of_notMem f huOut

end Witnesses

end VariationalAnalysis
