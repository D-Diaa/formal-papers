/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Semicontinuity.Defs

import PaperLib.Analysis.Convex.DirectionalDerivative
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Kneser--Fan and Shapiro--Kleywegt Stochastic Minimax Theorems

Abstract Kneser--Fan minimax duality for compact convex minimizing sets and abstract convex-closed
maximizing families (without requiring a vector-space or topological structure on the maximizing
index set), finite convex hulls of measures (`Optimization.measureConvexHull`), Portmanteau upper
semicontinuity of expectations of bounded upper semicontinuous integrands on
`MeasureTheory.ProbabilityMeasure`, and the Shapiro--Kleywegt stochastic minimax theorem for weakly
compact ambiguity sets of probability measures.

## Main declarations

* **Abstract Kneser--Fan minimax duality**:
  `Optimization.forall_exists_le_iff_exists_forall_le_kneser`,
  `Optimization.exists_minimax_attainment_kneser`,
  `Optimization.exists_isMinOn_sSup_eq_sSup_sInf`,
  `Optimization.kneser_minimax_eq`.
* **Finite convex hulls of measures**:
  `Optimization.measureConvexHull`, `Optimization.measureConvexHull_def`,
  `Optimization.mem_measureConvexHull_iff`, `Optimization.subset_measureConvexHull`,
  `Optimization.measureConvexHull_mono`, `Optimization.measureConvexHull_nonempty`,
  `Optimization.measureConvexHull_isProbabilityMeasure`,
  `Optimization.integrable_fin_sum_ofReal_smul`,
  `Optimization.integral_measureConvexHull`,
  `Optimization.measureConvexHull_eq_self`.
* **Portmanteau upper semicontinuity**:
  `Optimization.upperSemicontinuous_integral_of_bounded_usc`.
* **Shapiro--Kleywegt stochastic minimax duality**:
  `Optimization.shapiro_kleywegt_exists_saddle_measure`,
  `Optimization.shapiro_kleywegt_minimax_ereal_eq`,
  `Optimization.shapiro_kleywegt_minimax_eq`,
  `Optimization.shapiro_kleywegt_minimax_eq_of_convex`.
* **Non-vacuity and sharpness witnesses**:
  `Optimization.kneser_minimax_witness`,
  `Optimization.shapiro_kleywegt_nonconvex_gap_witness`.
-/

public section

noncomputable section

open Set Topology Filter MeasureTheory
open scoped BigOperators

namespace Optimization

/-! ### 1. Abstract Kneser--Fan minimax theorem -/

section KneserFan

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

omit [TopologicalSpace E] in
/-- Finite intersection step for Kneser--Fan minimax via finite-dimensional Hahn--Banach
separation in `EuclideanSpace ℝ (Fin k)`. -/
private lemma kneser_finite_strict_sublevel
    {X : Set E} {Y : Set F} {Φ : E → F → ℝ} {c : ℝ}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hΦ_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ Φ x y))
    (hY_conc : ∀ (k : ℕ) (y : Fin k → F) (w : Fin k → ℝ),
      (∀ j, y j ∈ Y) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ y₀ ∈ Y, ∀ x ∈ X, ∑ j, w j * Φ x (y j) ≤ Φ x y₀)
    (hstrict : ∀ y ∈ Y, ∃ x ∈ X, Φ x y < c)
    {k : ℕ} (hk : 0 < k) (y : Fin k → F) (hy : ∀ j, y j ∈ Y) :
    ∃ x ∈ X, ∀ j, Φ x (y j) < c := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let A : Set (EuclideanSpace ℝ (Fin k)) := {u | ∃ x ∈ X, ∀ j, Φ x (y j) - c < u.ofLp j}
  have hA_ne : A.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX_ne
    refine ⟨(EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ Φ x₀ (y j) - c + 1), x₀, hx₀, fun j ↦ ?_⟩
    change Φ x₀ (y j) - c < Φ x₀ (y j) - c + 1; linarith
  have hA_conv : Convex ℝ A := by
    rintro u₁ ⟨x₁, hx₁, hu₁⟩ u₂ ⟨x₂, hx₂, hu₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hX_conv hx₁ hx₂ ha hb hab, fun j ↦ ?_⟩
    have hconv_j := (hΦ_conv (y j) (hy j)).2 hx₁ hx₂ ha hb hab
    simp only [smul_eq_mul] at hconv_j
    have hlt : a * (Φ x₁ (y j) - c) + b * (Φ x₂ (y j) - c) < a * u₁.ofLp j + b * u₂.ofLp j := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hu₂ j
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu₁ j) ha_pos)
          (mul_le_mul_of_nonneg_left (hu₂ j).le hb)
    have hlin : a * (Φ x₁ (y j) - c) + b * (Φ x₂ (y j) - c) =
        a * Φ x₁ (y j) + b * Φ x₂ (y j) - c := by linear_combination -c * hab
    change Φ (a • x₁ + b • x₂) (y j) - c < a * u₁.ofLp j + b * u₂.ofLp j
    linarith
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro u ⟨x, hx, hu⟩
    set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ u.ofLp j - (Φ x (y j) - c))
    have hε_pos : 0 < ε := by
      obtain ⟨j₀, -, hj₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ u.ofLp j - (Φ x (y j) - c))
      rw [show ε = u.ofLp j₀ - (Φ x (y j₀) - c) from hj₀]
      linarith [hu j₀]
    refine ⟨ε, hε_pos, fun v hv ↦ ⟨x, hx, fun j ↦ ?_⟩⟩
    have hdist : |v.ofLp j - u.ofLp j| < ε := by
      have hle : ‖v.ofLp j - u.ofLp j‖ ≤ ‖v - u‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (v - u) j
      rw [Real.norm_eq_abs] at hle
      exact hle.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    have hε_le := Finset.inf'_le (fun i ↦ u.ofLp i - (Φ x (y i) - c)) (Finset.mem_univ j)
    linarith [(abs_lt.mp hdist).1]
  by_contra h0_not
  have h0_notA : (0 : EuclideanSpace ℝ (Fin k)) ∉ A := by
    rintro ⟨x, hx, hlt⟩
    exact h0_not ⟨x, hx, fun j ↦ by have hj : Φ x (y j) - c < 0 := hlt j; linarith⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hA_conv hA_open h0_notA
  have hf_pos : ∀ u ∈ A, 0 < f u := fun u hu ↦ by simpa using hf u hu
  let w : Fin k → ℝ := fun j ↦ f (EuclideanSpace.single j (1 : ℝ))
  have hf_sum : ∀ u : EuclideanSpace ℝ (Fin k), f u = ∑ j, w j * u.ofLp j := fun u ↦ by
    have hu_eq : u = ∑ j : Fin k, u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hu_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨u₀, hu₀⟩ := hA_ne
  have hw_nn : ∀ j, 0 ≤ w j := by
    intro j; by_contra hj; push Not at hj
    obtain ⟨x₀, hx₀, hx₀_lt⟩ := hu₀
    set t : ℝ := (|f u₀| + 1) / (-w j)
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    have hmem : u₀ + t • EuclideanSpace.single j (1 : ℝ) ∈ A := ⟨x₀, hx₀, fun i ↦ by
      have hcoord : (u₀ + t • EuclideanSpace.single j (1 : ℝ)).ofLp i =
          u₀.ofLp i + t * (if i = j then (1 : ℝ) else 0) := by simp [eq_comm]
      rw [hcoord]; split_ifs <;> linarith [hx₀_lt i]⟩
    have hpos := hf_pos _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hpos
    have hmul : t * w j = -(|f u₀| + 1) := by dsimp only [t]; have := hj.ne; field_simp
    linarith [le_abs_self (f u₀)]
  have hsum_pos : 0 < ∑ j, w j := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hw_nn j) fun hzero ↦ ?_
    have hall0 : ∀ j, w j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hw_nn i)).mp hzero.symm j (Finset.mem_univ j)
    linarith [hf_pos u₀ hu₀, show f u₀ = 0 by rw [hf_sum u₀]; simp [hall0]]
  let w' : Fin k → ℝ := fun j ↦ w j / ∑ i, w i
  have hw'_nn : ∀ j, 0 ≤ w' j := fun j ↦ div_nonneg (hw_nn j) hsum_pos.le
  have hw'_sum : ∑ j, w' j = 1 := by simp only [w', ← Finset.sum_div]; exact div_self hsum_pos.ne'
  have hcomb_ge : ∀ x ∈ X, c ≤ ∑ j, w' j * Φ x (y j) := by
    intro x hx; by_contra hlt; push Not at hlt
    set δ : ℝ := (c - ∑ j, w' j * Φ x (y j)) / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    let u : EuclideanSpace ℝ (Fin k) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j ↦ Φ x (y j) - c + δ)
    have huA : u ∈ A := ⟨x, hx, fun j ↦ by change Φ x (y j) - c < Φ x (y j) - c + δ; linarith⟩
    have hdiv : 0 < (∑ j, w j * u.ofLp j) / ∑ i, w i :=
      div_pos (hf_sum u ▸ hf_pos u huA) hsum_pos
    have hrew : (∑ j, w j * u.ofLp j) / ∑ i, w i = (∑ j, w' j * Φ x (y j)) - c + δ := by
      rw [Finset.sum_div]
      have h1 : ∀ j, w j * u.ofLp j / ∑ i, w i = w' j * (Φ x (y j) - c + δ) := fun j ↦ by
        dsimp only [w', u]; change w j * (Φ x (y j) - c + δ) / ∑ i, w i = _; ring
      simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hw'_sum, one_mul]
    rw [hrew] at hdiv; dsimp only [δ] at hdiv; linarith
  obtain ⟨y₀, hy₀Y, hy₀_ge⟩ := hY_conc k y w' hy hw'_nn hw'_sum
  obtain ⟨x₁, hx₁X, hx₁_lt⟩ := hstrict y₀ hy₀Y
  linarith [hcomb_ge x₁ hx₁X, hy₀_ge x₁ hx₁X]

/-- **Kneser--Fan threshold quantifier-swap equivalence**: for a nonempty compact convex set
`X ⊆ E`, a family `Φ : E → F → ℝ` that is convex and lower semicontinuous in `x ∈ X` for each
`y ∈ Y`, and a set `Y ⊆ F` closed under finite concave-like combinations of `Φ · y`, a threshold
`c : ℝ` is achievable pointwise for each `y ∈ Y` if and only if a single `x ∈ X` achieves it
simultaneously for all `y ∈ Y`. -/
theorem forall_exists_le_iff_exists_forall_le_kneser
    {X : Set E} {Y : Set F} {Φ : E → F → ℝ} {c : ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hΦ_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ Φ x y))
    (hΦ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Φ x y) X)
    (hY_conc : ∀ (k : ℕ) (y : Fin k → F) (w : Fin k → ℝ),
      (∀ j, y j ∈ Y) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ y₀ ∈ Y, ∀ x ∈ X, ∑ j, w j * Φ x (y j) ≤ Φ x y₀) :
    (∀ y ∈ Y, ∃ x ∈ X, Φ x y ≤ c) ↔ (∃ x ∈ X, ∀ y ∈ Y, Φ x y ≤ c) := by
  constructor
  · intro hall
    have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
    let ι := Y × ℕ
    let K : ι → Set X := fun p ↦ {x : X | Φ x.1 p.1.1 ≤ c + 1 / ((p.2 : ℝ) + 1)}
    have hK_closed : ∀ p : ι, IsClosed (K p) := fun p ↦ by
      have hlsc_sub : LowerSemicontinuous (fun x : X ↦ Φ x.1 p.1.1) := fun x r hr ↦
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          continuous_subtype_val.continuousAt (Eventually.of_forall fun z ↦ z.2)).eventually
          (hΦ_lsc p.1.1 p.1.2 x.1 x.2 r hr)
      rw [← isOpen_compl_iff]
      have hcompl : (K p)ᶜ = (fun x : X ↦ Φ x.1 p.1.1) ⁻¹' Ioi (c + 1 / ((p.2 : ℝ) + 1)) := by
        ext x; simp [K]
      rw [hcompl]; exact hlsc_sub.isOpen_preimage _
    have hne : (⋂ p : ι, K p).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subfamily_closed K hK_closed
        (by simp [hempty] : Disjoint (Set.univ : Set X) (⋂ p : ι, K p))
      by_cases hs_ne : s.Nonempty
      · set N : ℕ := s.sup' hs_ne Prod.snd
        set c' : ℝ := c + 1 / ((N : ℝ) + 1)
        have hc_lt : c < c' := by
          dsimp only [c']; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
        have hstrict : ∀ y ∈ Y, ∃ x ∈ X, Φ x y < c' := fun y hy ↦
          let ⟨x, hx, hle⟩ := hall y hy; ⟨x, hx, lt_of_le_of_lt hle hc_lt⟩
        let e : Fin s.card ≃ s := s.equivFin.symm
        obtain ⟨x, hxX, hx_lt⟩ := kneser_finite_strict_sublevel hX_ne hX_conv hΦ_conv hY_conc
          hstrict (Finset.card_pos.mpr hs_ne) (fun j ↦ (e j).1.1.1) (fun j ↦ (e j).1.1.2)
        have hx_mem : (⟨x, hxX⟩ : X) ∈ ⋂ p ∈ s, K p := Set.mem_iInter₂.mpr fun p hp ↦ by
          set j : Fin s.card := e.symm ⟨p, hp⟩
          have hlt_j : Φ x p.1.1 < c' := (by simp [j] : (e j).1.1.1 = p.1.1) ▸ hx_lt j
          have hle_nat : (p.2 : ℝ) + 1 ≤ (N : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Finset.le_sup' Prod.snd hp) 1
          have hc'_le : c' ≤ c + 1 / ((p.2 : ℝ) + 1) := by
            dsimp only [c']; linarith [one_div_le_one_div_of_le (by positivity) hle_nat]
          exact (hlt_j.trans_le hc'_le).le
        exact Set.disjoint_left.mp hs (Set.mem_univ _) hx_mem
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne; subst hs_ne
        obtain ⟨x₀, hx₀⟩ := hX_ne
        exact Set.disjoint_left.mp hs (Set.mem_univ (⟨x₀, hx₀⟩ : X)) (by simp)
    obtain ⟨⟨x₀, hx₀⟩, hx₀_mem⟩ := hne
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hmem_n : Φ x₀ y ≤ c + 1 / ((n : ℝ) + 1) := Set.mem_iInter.mp hx₀_mem (⟨y, hy⟩, n)
    linarith
  · rintro ⟨x, hx, hall⟩ y hy; exact ⟨x, hx, hall y hy⟩

omit [AddCommMonoid E] [Module ℝ E] in
private lemma kneser_bddBelow_inner {X : Set E} {Φ : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {y : F} (hlsc : LowerSemicontinuousOn (fun x ↦ Φ x y) X) :
    BddBelow ((fun x ↦ Φ x y) '' X) := by
  obtain ⟨x_min, _, hmin⟩ := hlsc.exists_isMinOn hX_ne hX_comp
  exact ⟨Φ x_min y, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩

omit [AddCommMonoid E] [Module ℝ E] in
private lemma kneser_bddAbove_sInf {X : Set E} {Y : Set F} {Φ : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hΦ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Φ x y) X)
    (hbdd : ∀ x ∈ X, BddAbove ((fun y ↦ Φ x y) '' Y)) :
    BddAbove ((fun y ↦ sInf ((fun x ↦ Φ x y) '' X)) '' Y) := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨M, hM⟩ := hbdd x₀ hx₀
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (csInf_le (kneser_bddBelow_inner ⟨x₀, hx₀⟩ hX_comp (hΦ_lsc y hy)) ⟨x₀, hx₀, rfl⟩).trans
    (hM ⟨y, hy, rfl⟩)

/-- **Kneser--Fan minimax attainment**: under the hypotheses of Kneser--Fan minimax duality,
there exists `x₀ ∈ X` such that `Φ x₀ y` is bounded above by the maximin value
`sup_{y ∈ Y} inf_{x ∈ X} Φ x y` for every `y ∈ Y`. -/
theorem exists_minimax_attainment_kneser
    {X : Set E} {Y : Set F} {Φ : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hΦ_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ Φ x y))
    (hΦ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Φ x y) X)
    (hY_conc : ∀ (k : ℕ) (y : Fin k → F) (w : Fin k → ℝ),
      (∀ j, y j ∈ Y) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ y₀ ∈ Y, ∀ x ∈ X, ∑ j, w j * Φ x (y j) ≤ Φ x y₀)
    (hbdd : ∀ x ∈ X, BddAbove ((fun y ↦ Φ x y) '' Y)) :
    ∃ x₀ ∈ X, ∀ y ∈ Y, Φ x₀ y ≤ sSup ((fun y ↦ sInf ((fun x ↦ Φ x y) '' X)) '' Y) := by
  rw [← forall_exists_le_iff_exists_forall_le_kneser hX_ne hX_comp hX_conv hΦ_conv hΦ_lsc hY_conc]
  intro y hy
  obtain ⟨x_y, hx_y, hmin_y⟩ := (hΦ_lsc y hy).exists_isMinOn hX_ne hX_comp
  have hleast : IsLeast ((fun x ↦ Φ x y) '' X) (Φ x_y y) :=
    ⟨⟨x_y, hx_y, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin_y hx⟩
  refine ⟨x_y, hx_y, ?_⟩
  rw [← hleast.csInf_eq]
  exact le_csSup (kneser_bddAbove_sInf hX_ne hX_comp hΦ_lsc hbdd) ⟨y, hy, rfl⟩

/-- **Kneser--Fan optimal minimizer**: there exists `x₀ ∈ X` minimizing `x ↦ sup_{y ∈ Y} Φ x y`
over `X` whose worst-case value equals the maximin value `sup_{y ∈ Y} inf_{x ∈ X} Φ x y`. -/
theorem exists_isMinOn_sSup_eq_sSup_sInf
    {X : Set E} {Y : Set F} {Φ : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty)
    (hΦ_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ Φ x y))
    (hΦ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Φ x y) X)
    (hY_conc : ∀ (k : ℕ) (y : Fin k → F) (w : Fin k → ℝ),
      (∀ j, y j ∈ Y) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ y₀ ∈ Y, ∀ x ∈ X, ∑ j, w j * Φ x (y j) ≤ Φ x y₀)
    (hbdd : ∀ x ∈ X, BddAbove ((fun y ↦ Φ x y) '' Y)) :
    ∃ x₀ ∈ X, IsMinOn (fun x ↦ sSup ((fun y ↦ Φ x y) '' Y)) X x₀ ∧
      sSup ((fun y ↦ Φ x₀ y) '' Y) = sSup ((fun y ↦ sInf ((fun x ↦ Φ x y) '' X)) '' Y) := by
  set v : ℝ := sSup ((fun y ↦ sInf ((fun x ↦ Φ x y) '' X)) '' Y)
  have hweak : ∀ x ∈ X, v ≤ sSup ((fun y ↦ Φ x y) '' Y) := fun x hx ↦
    csSup_le (hY_ne.image _) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (csInf_le (kneser_bddBelow_inner hX_ne hX_comp (hΦ_lsc y hy)) ⟨x, hx, rfl⟩).trans
        (le_csSup (hbdd x hx) ⟨y, hy, rfl⟩))
  obtain ⟨x₀, hx₀, hx₀_le⟩ :=
    exists_minimax_attainment_kneser hX_ne hX_comp hX_conv hΦ_conv hΦ_lsc hY_conc hbdd
  have heq : sSup ((fun y ↦ Φ x₀ y) '' Y) = v := le_antisymm
    (csSup_le (hY_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀_le y hy)) (hweak x₀ hx₀)
  refine ⟨x₀, hx₀, fun x hx ↦ ?_, heq⟩
  change sSup ((fun y ↦ Φ x₀ y) '' Y) ≤ sSup ((fun y ↦ Φ x y) '' Y)
  rw [heq]; exact hweak x hx

/-- **Kneser--Fan minimax equality**: for a nonempty compact convex set `X ⊆ E` and a nonempty
convex-closed family `Y ⊆ F` (with no vector-space or topological assumptions on `F`),
`inf_{x ∈ X} sup_{y ∈ Y} Φ x y = sup_{y ∈ Y} inf_{x ∈ X} Φ x y`. -/
theorem kneser_minimax_eq
    {X : Set E} {Y : Set F} {Φ : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty)
    (hΦ_conv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ Φ x y))
    (hΦ_lsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ Φ x y) X)
    (hY_conc : ∀ (k : ℕ) (y : Fin k → F) (w : Fin k → ℝ),
      (∀ j, y j ∈ Y) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ y₀ ∈ Y, ∀ x ∈ X, ∑ j, w j * Φ x (y j) ≤ Φ x y₀)
    (hbdd : ∀ x ∈ X, BddAbove ((fun y ↦ Φ x y) '' Y)) :
    sInf ((fun x ↦ sSup ((fun y ↦ Φ x y) '' Y)) '' X) =
      sSup ((fun y ↦ sInf ((fun x ↦ Φ x y) '' X)) '' Y) := by
  obtain ⟨x₀, hx₀, hmin, heq⟩ :=
    exists_isMinOn_sSup_eq_sSup_sInf hX_ne hX_comp hX_conv hY_ne hΦ_conv hΦ_lsc hY_conc hbdd
  have hleast : IsLeast ((fun x ↦ sSup ((fun y ↦ Φ x y) '' Y)) '' X)
      (sSup ((fun y ↦ Φ x₀ y) '' Y)) :=
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  rw [hleast.csInf_eq, heq]

end KneserFan

/-! ### 2. Finite convex hulls of measures -/

section MeasureConvexHull

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite convex hull of a set `A` of measures: all finite convex combinations
`∑ j : Fin k, ENNReal.ofReal (w j) • μ j` with `μ j ∈ A`, `0 ≤ w j`, and `∑ j, w j = 1`. -/
def measureConvexHull (A : Set (Measure Ω)) : Set (Measure Ω) :=
  {P | ∃ (k : ℕ) (μ : Fin k → Measure Ω) (w : Fin k → ℝ),
    (∀ j, μ j ∈ A) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
    P = ∑ j, ENNReal.ofReal (w j) • μ j}

/-- Definitional unfolding of `Optimization.measureConvexHull`. -/
theorem measureConvexHull_def (A : Set (Measure Ω)) :
    measureConvexHull A =
      {P | ∃ (k : ℕ) (μ : Fin k → Measure Ω) (w : Fin k → ℝ),
        (∀ j, μ j ∈ A) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        P = ∑ j, ENNReal.ofReal (w j) • μ j} := by
  rfl

/-- Membership characterization for `Optimization.measureConvexHull`. -/
@[simp]
theorem mem_measureConvexHull_iff {A : Set (Measure Ω)} {P : Measure Ω} :
    P ∈ measureConvexHull A ↔
      ∃ (k : ℕ) (μ : Fin k → Measure Ω) (w : Fin k → ℝ),
        (∀ j, μ j ∈ A) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        P = ∑ j, ENNReal.ofReal (w j) • μ j := by
  rfl

/-- Every set of measures is contained in its measure convex hull. -/
theorem subset_measureConvexHull (A : Set (Measure Ω)) : A ⊆ measureConvexHull A := fun μ hμ ↦
  ⟨1, fun _ ↦ μ, fun _ ↦ 1, fun _ ↦ hμ, fun _ ↦ zero_le_one, by simp, by simp⟩

/-- Monotonicity of `Optimization.measureConvexHull`. -/
theorem measureConvexHull_mono {A B : Set (Measure Ω)} (hAB : A ⊆ B) :
    measureConvexHull A ⊆ measureConvexHull B := by
  rintro P ⟨k, μ, w, hμ, hw, hsum, rfl⟩
  exact ⟨k, μ, w, fun j ↦ hAB (hμ j), hw, hsum, rfl⟩

/-- The measure convex hull of a nonempty set of measures is nonempty. -/
theorem measureConvexHull_nonempty {A : Set (Measure Ω)} (hA : A.Nonempty) :
    (measureConvexHull A).Nonempty :=
  hA.mono (subset_measureConvexHull A)

private lemma finset_sum_measure_apply {ι : Type*} (s : Finset ι) (ν : ι → Measure Ω)
    (t : Set Ω) : (∑ j ∈ s, ν j) t = ∑ j ∈ s, ν j t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Finite convex combinations of probability measures are probability measures. -/
theorem measureConvexHull_isProbabilityMeasure {A : Set (Measure Ω)}
    (hprob : ∀ μ ∈ A, IsProbabilityMeasure μ) {P : Measure Ω} (hP : P ∈ measureConvexHull A) :
    IsProbabilityMeasure P := by
  obtain ⟨k, μ, w, hμ, hw, hsum, rfl⟩ := hP
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  have hterm : ∀ j : Fin k, (ENNReal.ofReal (w j) • μ j) Set.univ = ENNReal.ofReal (w j) :=
    fun j ↦ by have : IsProbabilityMeasure (μ j) := hprob (μ j) (hμ j); simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw j), hsum, ENNReal.ofReal_one]

private lemma integrable_finset_sum_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) {μ : ι → Measure Ω} {w : ι → ℝ} {f : Ω → E}
    (hint : ∀ j ∈ s, Integrable f (μ j)) :
    Integrable f (∑ j ∈ s, ENNReal.ofReal (w j) • μ j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hint a (Finset.mem_insert_self a s)).smul_measure ENNReal.ofReal_ne_top).add_measure
      (ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))

/-- Integrability with respect to a finite nonnegative combination of measures. -/
theorem integrable_fin_sum_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} {μ : Fin k → Measure Ω} {w : Fin k → ℝ} {f : Ω → E}
    (hint : ∀ j, Integrable f (μ j)) :
    Integrable f (∑ j, ENNReal.ofReal (w j) • μ j) :=
  integrable_finset_sum_ofReal_smul Finset.univ (fun j _ ↦ hint j)

/-- Linearity of the Bochner integral with respect to finite convex combinations of measures. -/
theorem integral_measureConvexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {μ : Fin k → Measure Ω} {w : Fin k → ℝ}
    (hw : ∀ j, 0 ≤ w j) {f : Ω → E} (hint : ∀ j, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j, ENNReal.ofReal (w j) • μ j) = ∑ j, w j • ∫ x, f x ∂(μ j) := by
  have haux : ∀ s : Finset (Fin k),
      ∫ x, f x ∂(∑ j ∈ s, ENNReal.ofReal (w j) • μ j) = ∑ j ∈ s, w j • ∫ x, f x ∂(μ j) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure ((hint a).smul_measure ENNReal.ofReal_ne_top)
          (integrable_finset_sum_ofReal_smul s fun j _ ↦ hint j),
        integral_smul_measure, ENNReal.toReal_ofReal (hw a), ih]
  exact haux Finset.univ

/-- If a set of measures is closed under finite convex combinations, its measure convex hull
equals itself. -/
theorem measureConvexHull_eq_self {A : Set (Measure Ω)}
    (hclosed : ∀ (k : ℕ) (μ : Fin k → Measure Ω) (w : Fin k → ℝ),
      (∀ j, μ j ∈ A) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      (∑ j, ENNReal.ofReal (w j) • μ j) ∈ A) :
    measureConvexHull A = A :=
  Set.Subset.antisymm (by rintro P ⟨k, μ, w, hμ, hw, hsum, rfl⟩; exact hclosed k μ w hμ hw hsum)
    (subset_measureConvexHull A)

end MeasureConvexHull

/-! ### 3. Portmanteau upper semicontinuity for bounded upper semicontinuous integrands -/

section PortmanteauUSC

/-- **Portmanteau upper semicontinuity**: if `g : Ω → ℝ` is upper semicontinuous and bounded on
a pseudometric Borel space `Ω`, then the expectation functional
`P ↦ ∫ x, g x ∂(P : Measure Ω)` is upper semicontinuous on `ProbabilityMeasure Ω` (with the
topology of weak convergence). -/
theorem upperSemicontinuous_integral_of_bounded_usc
    {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {g : Ω → ℝ} (hg_usc : UpperSemicontinuous g) (hg_bdd : ∃ M : ℝ, ∀ x : Ω, |g x| ≤ M) :
    UpperSemicontinuous (fun P : ProbabilityMeasure Ω ↦ ∫ x, g x ∂(P : Measure Ω)) := by
  rcases isEmpty_or_nonempty Ω with hEmpty | hNonempty
  · intro P y _; exact absurd P.prop.measure_univ (by simp [Set.univ_eq_empty_iff.mpr hEmpty])
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (g hNonempty.some)).trans (hM hNonempty.some)
  let gn : ℕ → Ω → ℝ := fun n x ↦ sSup (Set.range fun y : Ω ↦ g y - ((n : ℝ) + 1) * dist x y)
  have hrange_bdd : ∀ (n : ℕ) (x : Ω),
      BddAbove (Set.range fun y : Ω ↦ g y - ((n : ℝ) + 1) * dist x y) := fun n x ↦
    ⟨M, by rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hM y)).2,
      show (0 : ℝ) ≤ ((n : ℝ) + 1) * dist x y by positivity]⟩
  have hgn_ge : ∀ n x, g x ≤ gn n x := fun n x ↦ le_csSup (hrange_bdd n x) ⟨x, by simp⟩
  have hgn_le : ∀ n x, gn n x ≤ M := fun n x ↦ csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hM y)).2,
      show (0 : ℝ) ≤ ((n : ℝ) + 1) * dist x y by positivity])
  have hgn_abs : ∀ n x, |gn n x| ≤ M := fun n x ↦
    abs_le.mpr ⟨((abs_le.mp (hM x)).1).trans (hgn_ge n x), hgn_le n x⟩
  have hgn_lip : ∀ n x x', |gn n x - gn n x'| ≤ ((n : ℝ) + 1) * dist x x' := by
    have hstep : ∀ n x x', gn n x ≤ gn n x' + ((n : ℝ) + 1) * dist x x' := fun n x x' ↦
      csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨y, rfl⟩
        have htri : dist x' y ≤ dist x x' + dist x y := by
          simpa [dist_comm] using dist_triangle x' x y
        have hle_y := le_csSup (hrange_bdd n x') ⟨y, rfl⟩
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity])
    intro n x x'
    have h1 := hstep n x x'; have h2 := hstep n x' x; rw [dist_comm x' x] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgn_cont : ∀ n, Continuous (gn n) := fun n ↦ Metric.continuous_iff.mpr fun x ε hε ↦ by
    refine ⟨ε / ((n : ℝ) + 1), by positivity, fun x' hx' ↦ ?_⟩
    rw [Real.dist_eq]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc |gn n x' - gn n x| ≤ ((n : ℝ) + 1) * dist x' x := hgn_lip n x' x
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left hx' hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have hgn_tendsto : ∀ x, Tendsto (fun n ↦ gn n x) atTop (𝓝 (g x)) := fun x ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨r, hr_pos, hr_lt⟩ :=
      Metric.eventually_nhds_iff.mp (hg_usc x (g x + ε / 2) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * M / r)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgn_upper : gn n x ≤ g x + ε / 2 := csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨y, rfl⟩
      by_cases hy : dist y x < r
      · linarith [hr_lt hy, show (0 : ℝ) ≤ ((n : ℝ) + 1) * dist x y by positivity]
      · push Not at hy; rw [dist_comm] at hy
        have hn_ge : 2 * M / r ≤ (n : ℝ) + 1 := by
          have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hmul : 2 * M ≤ ((n : ℝ) + 1) * dist x y :=
          (show 2 * M = (2 * M / r) * r by field_simp) ▸
            mul_le_mul hn_ge hy hr_pos.le (by positivity)
        linarith [(abs_le.mp (hM y)).2, (abs_le.mp (hM x)).1])
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgn_ge n x))]; linarith
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable (fun n ↦ (hgn_cont n).measurable)
      (tendsto_pi_nhds.mpr hgn_tendsto)
  let bn : ℕ → BoundedContinuousFunction Ω ℝ := fun n ↦
    BoundedContinuousFunction.mkOfBound ⟨gn n, hgn_cont n⟩ (2 * M) fun x y ↦ by
      change |gn n x - gn n y| ≤ 2 * M
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hgn_abs n x)).1, (abs_le.mp (hgn_abs n x)).2,
        (abs_le.mp (hgn_abs n y)).1, (abs_le.mp (hgn_abs n y)).2]
  have hint_le : ∀ (P : ProbabilityMeasure Ω) (n : ℕ),
      ∫ x, g x ∂(P : Measure Ω) ≤ ∫ x, bn n x ∂(P : Measure Ω) := fun P n ↦
    integral_mono
      (Integrable.of_bound hg_meas.aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x))
      (Integrable.of_bound (hgn_cont n).aestronglyMeasurable M
        (Eventually.of_forall fun x ↦ by simpa [bn, Real.norm_eq_abs] using hgn_abs n x))
      (fun x ↦ hgn_ge n x)
  have hint_tendsto : ∀ P : ProbabilityMeasure Ω,
      Tendsto (fun n ↦ ∫ x, bn n x ∂(P : Measure Ω)) atTop (𝓝 (∫ x, g x ∂(P : Measure Ω))) :=
    fun P ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hgn_cont n).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ Eventually.of_forall fun x ↦ by simpa [bn, Real.norm_eq_abs] using hgn_abs n x)
      (Eventually.of_forall hgn_tendsto)
  intro P y hy
  obtain ⟨n, hn⟩ := ((hint_tendsto P).eventually (Iio_mem_nhds hy)).exists
  have hcont_n := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (bn n)
  have hnhds : ∀ᶠ (Q : ProbabilityMeasure Ω) in 𝓝 P, ∫ x, bn n x ∂(Q : Measure Ω) < y :=
    hcont_n.continuousAt.eventually (Iio_mem_nhds hn)
  exact hnhds.mono fun Q hQ ↦ lt_of_le_of_lt (hint_le Q n) hQ

end PortmanteauUSC

/-! ### 4. Shapiro--Kleywegt stochastic minimax theorem -/

section ShapiroKleywegt

private lemma neBot_comap_inf_of_clusterPt {α β : Type*} [TopologicalSpace β]
    {f : α → β} {l : Filter α} {b : β} (hcl : ClusterPt b (Filter.map f l)) :
    (Filter.comap f (𝓝 b) ⊓ l).NeBot := by
  rw [Filter.inf_neBot_iff]
  rintro s hs t ht
  obtain ⟨W, hW, hWs⟩ := Filter.mem_comap.mp hs
  have hmap : f '' t ∈ Filter.map f l :=
    Filter.mem_map.mpr (Filter.mem_of_superset ht (Set.subset_preimage_image f t))
  have hmem := Filter.inter_mem (Filter.mem_inf_of_left hW) (Filter.mem_inf_of_right hmap)
  obtain ⟨_, hyW, a, hat, rfl⟩ := hcl.nonempty_of_mem hmem
  exact ⟨a, hWs hyW, hat⟩

private lemma nonempty_of_prob_nonempty {Ξ : Type*} [MeasurableSpace Ξ]
    {A : Set (ProbabilityMeasure Ξ)} (hA : A.Nonempty) : Nonempty Ξ := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  exact absurd hA.some.prop.measure_univ (by simp [Set.univ_eq_empty_iff.mpr hEmpty])

private lemma scaled_step_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ (r / 2) / (‖y - x‖ + 1)) :
    x + t • (y - x) ∈ Metric.ball x r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
  have h1 : t * ‖y - x‖ ≤ (r / 2) * (‖y - x‖ / (‖y - x‖ + 1)) := by
    calc t * ‖y - x‖ ≤ ((r / 2) / (‖y - x‖ + 1)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = (r / 2) * (‖y - x‖ / (‖y - x‖ + 1)) := by ring
  have h2 : ‖y - x‖ / (‖y - x‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r / 2)]

private lemma convexOn_integral {E Ξ : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace Ξ] {V : Set E} {φ : E → Ξ → ℝ} {μ : Measure Ξ}
    (hV : Convex ℝ V) (hφ_conv : ∀ ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hφ_int : ∀ t ∈ V, Integrable (φ t) μ) :
    ConvexOn ℝ V (fun t ↦ ∫ ξ, φ t ξ ∂μ) := by
  refine ⟨hV, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle : ∀ ξ, φ (a • x + b • y) ξ ≤ a * φ x ξ + b * φ y ξ := fun ξ ↦ by
    simpa [smul_eq_mul] using (hφ_conv ξ).2 hx hy ha hb hab
  calc ∫ ξ, φ (a • x + b • y) ξ ∂μ
      ≤ ∫ ξ, (a * φ x ξ + b * φ y ξ) ∂μ :=
        integral_mono (hφ_int _ (hV hx hy ha hb hab))
          (((hφ_int x hx).const_mul a).add ((hφ_int y hy).const_mul b)) hle
    _ = (∫ ξ, a * φ x ξ ∂μ) + ∫ ξ, b * φ y ξ ∂μ :=
        integral_add ((hφ_int x hx).const_mul a) ((hφ_int y hy).const_mul b)
    _ = a • (∫ ξ, φ x ξ ∂μ) + b • (∫ ξ, φ y ξ ∂μ) := by
        rw [integral_const_mul, integral_const_mul, smul_eq_mul, smul_eq_mul]

private lemma continuous_integral_of_bounded_continuous {Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {g : Ω → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ x : Ω, |g x| ≤ M) :
    Continuous (fun P : ProbabilityMeasure Ω ↦ ∫ x, g x ∂(P : Measure Ω)) := by
  obtain ⟨M, hM⟩ := hg_bdd
  let b : BoundedContinuousFunction Ω ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨g, hg_cont⟩ (2 * M) fun x y ↦ by
      change |g x - g y| ≤ 2 * M
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hM x)).1, (abs_le.mp (hM x)).2,
        (abs_le.mp (hM y)).1, (abs_le.mp (hM y)).2]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction b

private lemma abs_integral_le_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {g : Ω → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂(P : Measure Ω)| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := (P : Measure Ω)) (f := g) (C := M)
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  simpa [Real.norm_eq_abs] using h

private lemma exists_max_tBar {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] {A : Set (ProbabilityMeasure Ξ)} {g : Ξ → ℝ}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ ξ, |g ξ| ≤ M) :
    ∃ P₀ ∈ A, (∫ ξ, g ξ ∂(P₀ : Measure Ξ)) =
        sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g ξ ∂(P : Measure Ξ)) '' A) ∧
      ∀ P ∈ A, ∫ ξ, g ξ ∂(P : Measure Ξ) ≤
        sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g ξ ∂(P : Measure Ξ)) '' A) := by
  have hcont := continuous_integral_of_bounded_continuous hg_cont hg_bdd
  obtain ⟨P₀, hP₀A, hP₀max⟩ := hA_comp.exists_isMaxOn hA_ne hcont.continuousOn
  have hgr : IsGreatest ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, g ξ ∂(P : Measure Ξ)) '' A)
      (∫ ξ, g ξ ∂(P₀ : Measure Ξ)) :=
    ⟨⟨P₀, hP₀A, rfl⟩, by rintro _ ⟨P, hP, rfl⟩; exact hP₀max hP⟩
  exact ⟨P₀, hP₀A, hgr.csSup_eq.symm, fun P hP ↦ hgr.csSup_eq ▸ hP₀max hP⟩

private lemma integral_le_of_mem_measureConvexHull {Ξ : Type*} [MeasurableSpace Ξ]
    {A : Set (ProbabilityMeasure Ξ)} {g : Ξ → ℝ} {v : ℝ}
    (hint : ∀ P ∈ A, Integrable g (P : Measure Ξ))
    (hle : ∀ P ∈ A, ∫ ξ, g ξ ∂(P : Measure Ξ) ≤ v)
    {P : Measure Ξ}
    (hP : P ∈ measureConvexHull ((fun Q : ProbabilityMeasure Ξ ↦ (Q : Measure Ξ)) '' A)) :
    ∫ ξ, g ξ ∂P ≤ v := by
  obtain ⟨k, μ, w, hμ, hw, hsum, rfl⟩ := hP
  choose Q hQA hQeq using hμ
  rw [integral_measureConvexHull hw (fun j ↦ hQeq j ▸ hint (Q j) (hQA j))]
  calc ∑ j, w j • ∫ ξ, g ξ ∂(μ j)
      = ∑ j, w j * ∫ ξ, g ξ ∂(Q j : Measure Ξ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hQeq j, smul_eq_mul]
    _ ≤ ∑ j, w j * v := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hle (Q j) (hQA j)) (hw j)
    _ = v := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Dual-cone separation in a finite-dimensional real normed space. -/
private lemma exists_mem_convexHull_dualCone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} {tBar : E} {S : Set (StrongDual ℝ E)}
    (hT_conv : Convex ℝ T) (htBar_T : tBar ∈ T)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (hdir : ∀ t ∈ T, ∃ ℓ ∈ S, 0 ≤ ℓ (t - tBar)) :
    ∃ ℓ ∈ convexHull ℝ S, ∀ t ∈ T, 0 ≤ ℓ (t - tBar) := by
  let K : Set (StrongDual ℝ E) := convexHull ℝ S
  let C : Set (StrongDual ℝ E) := {u | ∀ t ∈ T, 0 ≤ u (t - tBar)}
  have hC_conv : Convex ℝ C := fun u₁ hu₁ u₂ hu₂ a b ha hb _ t ht ↦
    add_nonneg (mul_nonneg ha (hu₁ t ht)) (mul_nonneg hb (hu₂ t ht))
  have hC_closed : IsClosed C := by
    have hC_eq : C = ⋂ t ∈ T, {u : StrongDual ℝ E | 0 ≤ u (t - tBar)} := by ext u; simp [C]
    rw [hC_eq]
    exact isClosed_biInter fun t _ ↦
      isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ (t - tBar)).continuous
  by_contra hnot
  have hdisj : Disjoint K C := Set.disjoint_left.mpr fun ℓ hℓK hℓC ↦ hnot ⟨ℓ, hℓK, hℓC⟩
  obtain ⟨Ψ, a, b, hΨK, hab, hΨC⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ S) hS_comp.convexHull hC_conv
      hC_closed hdisj
  let e₁ : StrongDual ℝ E ≃ₗ[ℝ] Module.Dual ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm
  let Ψ' : Module.Dual ℝ (Module.Dual ℝ E) := Ψ.toLinearMap.comp e₁.symm.toLinearMap
  let d : E := (Module.evalEquiv ℝ E).symm Ψ'
  have hΨ_eval : ∀ ℓ : StrongDual ℝ E, Ψ ℓ = ℓ d := fun ℓ ↦ by
    have h1 : (Module.evalEquiv ℝ E d) (e₁ ℓ) = Ψ' (e₁ ℓ) := by simp [d]
    have h2 : (Module.evalEquiv ℝ E d) (e₁ ℓ) = ℓ d := by simp [Module.evalEquiv_apply, e₁]
    have h3 : Ψ' (e₁ ℓ) = Ψ ℓ := by simp [Ψ']
    linarith
  have ha_neg : a < 0 := by
    have hb0 := hΨC 0 (fun t _ ↦ by simp); simp at hb0; linarith
  have hd_S : ∀ ℓ ∈ S, ℓ d < a := fun ℓ hℓ ↦
    hΨ_eval ℓ ▸ hΨK ℓ (subset_convexHull ℝ S hℓ)
  have hd_C : ∀ u ∈ C, 0 ≤ u d := by
    intro u hu; by_contra hneg; push Not at hneg
    set lam : ℝ := (|b| + 1) / (-u d)
    have hlam_pos : 0 < lam := div_pos (by positivity) (by linarith)
    have hgt : b < (lam • u) d :=
      hΨ_eval (lam • u) ▸ hΨC (lam • u) (fun t ht ↦ mul_nonneg hlam_pos.le (hu t ht))
    have hmul : (lam • u) d = -(|b| + 1) := by
      change lam * u d = -(|b| + 1); dsimp only [lam]; have := hneg.ne; field_simp
    linarith [neg_abs_le b]
  let D : Set E := {x | ∃ lam : ℝ, 0 ≤ lam ∧ ∃ t ∈ T, x = lam • (t - tBar)}
  have hD_conv : Convex ℝ D := by
    rintro _ ⟨lam₁, hlam₁, t₁, ht₁, rfl⟩ _ ⟨lam₂, hlam₂, t₂, ht₂, rfl⟩ α β hα hβ _
    set μ : ℝ := α * lam₁ + β * lam₂
    have hμ_nn : 0 ≤ μ := add_nonneg (mul_nonneg hα hlam₁) (mul_nonneg hβ hlam₂)
    rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
    · have h1 : α * lam₁ = 0 := by linarith [mul_nonneg hα hlam₁, mul_nonneg hβ hlam₂]
      have h2 : β * lam₂ = 0 := by linarith
      refine ⟨0, le_rfl, tBar, htBar_T, ?_⟩
      rw [smul_smul, smul_smul, h1, h2]; simp
    · let t : E := ((α * lam₁) / μ) • t₁ + ((β * lam₂) / μ) • t₂
      have htT : t ∈ T := hT_conv ht₁ ht₂ (div_nonneg (mul_nonneg hα hlam₁) hμ_pos.le)
        (div_nonneg (mul_nonneg hβ hlam₂) hμ_pos.le) (by rw [← add_div, div_self hμ_pos.ne'])
      refine ⟨μ, hμ_pos.le, t, htT, ?_⟩
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      calc α • lam₁ • (t₁ - tBar) + β • lam₂ • (t₂ - tBar)
          = (α * lam₁) • t₁ + (β * lam₂) • t₂ - (α * lam₁ + β * lam₂) • tBar := by
              rw [smul_smul, smul_smul, smul_sub, smul_sub, add_smul]; abel
        _ = μ • (((α * lam₁) / μ) • t₁ + ((β * lam₂) / μ) • t₂ - tBar) := by
              rw [smul_sub, smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ hμ_ne, mul_div_cancel₀ _ hμ_ne]
  have hd_cl : d ∈ closure D := by
    by_contra hd_not
    obtain ⟨f, c, hfD, hfd⟩ :=
      geometric_hahn_banach_closed_point hD_conv.closure isClosed_closure hd_not
    have hc_pos : 0 < c := by
      have := hfD 0 (subset_closure ⟨0, le_rfl, tBar, htBar_T, by simp⟩); simpa using this
    have hwC : (-f : StrongDual ℝ E) ∈ C := by
      intro t ht; by_contra hlt; push Not at hlt
      have hf_pos : 0 < f (t - tBar) := by change -f (t - tBar) < 0 at hlt; linarith
      set lam : ℝ := (c + 1) / f (t - tBar)
      have hlt_c := hfD _ (subset_closure ⟨lam, div_nonneg (by linarith) hf_pos.le, t, ht, rfl⟩)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ (c + 1) hf_pos.ne'] at hlt_c
      linarith
    have hw_neg : (-f : StrongDual ℝ E) d < 0 := by change -f d < 0; linarith
    linarith [hd_C (-f) hwC]
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E) |>.mp
    hS_comp.isBounded
  set R' : ℝ := max R 0
  have hS_norm : ∀ ℓ ∈ S, ‖ℓ‖ ≤ R' := fun ℓ hℓ ↦ by
    have hle : ‖ℓ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hℓ
    exact hle.trans (le_max_left R 0)
  set ε : ℝ := (-a) / (R' + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨_, ⟨lam, hlam_nn, t, htT, rfl⟩, hdd'⟩ := Metric.mem_closure_iff.mp hd_cl ε hε_pos
  have hS_lt : ∀ ℓ ∈ S, ℓ (lam • (t - tBar)) < 0 := by
    intro ℓ hℓ
    have h1 : ℓ (lam • (t - tBar)) = ℓ d + ℓ (lam • (t - tBar) - d) := by
      rw [← map_add, add_sub_cancel]
    have h2 : ℓ (lam • (t - tBar) - d) ≤ ‖ℓ‖ * ‖lam • (t - tBar) - d‖ :=
      (le_abs_self _).trans (ℓ.le_opNorm _)
    have hnorm : ‖lam • (t - tBar) - d‖ < ε := by simpa [dist_eq_norm, norm_sub_rev] using hdd'
    have h3 : ‖ℓ‖ * ‖lam • (t - tBar) - d‖ ≤ R' * ε :=
      mul_le_mul (hS_norm ℓ hℓ) hnorm.le (norm_nonneg _) (le_max_right R 0)
    have h4 : a + R' * ε < 0 := by
      have hR1 : (0 : ℝ) < R' + 1 := by positivity
      rw [show a + R' * ε = a / (R' + 1) by dsimp only [ε]; field_simp; ring]
      exact div_neg_of_neg_of_pos ha_neg hR1
    linarith [hd_S ℓ hℓ]
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn fun h0 ↦ by
    obtain ⟨ℓ₀, hℓ₀⟩ := hS_ne
    have := hS_lt ℓ₀ hℓ₀; rw [← h0, zero_smul, map_zero] at this; exact lt_irrefl 0 this
  obtain ⟨ℓstar, hℓstarS, hℓstar_nn⟩ := hdir t htT
  have hlt0 := hS_lt ℓstar hℓstarS; rw [map_smul, smul_eq_mul] at hlt0; nlinarith

section MainShapiroKleywegt

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
  {A : Set (ProbabilityMeasure Ξ)} {T V : Set E} {φ : E → Ξ → ℝ} {tBar : E}

omit [FiniteDimensional ℝ E] in
/-- Active-direction Danskin lemma for weakly compact ambiguity sets. -/
private lemma shapiro_kleywegt_active_dirDeriv {U : Set E}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hT_conv : Convex ℝ T) (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hconv_P : ∀ P ∈ A, ConvexOn ℝ V (fun z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU_nhds : U ∈ 𝓝 tBar)
    (hU_prop : ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hcont_tBar : Continuous (fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ tBar ξ ∂(P : Measure Ξ)))
    (hv_le : ∀ P ∈ A, ∫ ξ, φ tBar ξ ∂(P : Measure Ξ) ≤
      sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ tBar ξ ∂(P : Measure Ξ)) '' A))
    {t : E} (ht : t ∈ T) :
    let Fp : ProbabilityMeasure Ξ → E → ℝ := fun P z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)
    let v : ℝ := sSup ((fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) '' A)
    ∃ P ∈ A, Fp P tBar = v ∧ 0 ≤ TauCeti.rightDirDerivOn (Fp P) V tBar (t - tBar) := by
  intro Fp v
  obtain ⟨M₀, hM₀⟩ := (hU_prop tBar (mem_of_mem_nhds hU_nhds)).2
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_interior.mem_nhds htBar_int) hU_nhds)
  let d : E := t - tBar
  set c : ℝ := min 1 ((r / 2) / (‖d‖ + 1))
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
  let s : ℕ → ℝ := fun k ↦ c / ((k : ℝ) + 1)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ div_pos hc_pos (by positivity)
  have hs_le_c : ∀ k, s k ≤ c := fun k ↦
    div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hz_T : ∀ k, tBar + s k • d ∈ T := fun k ↦ by
    have heq : tBar + s k • d = (1 - s k) • tBar + s k • t := by
      dsimp only [d]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact hT_conv htBar_T ht (by linarith [hs_le_c k, min_le_left 1 ((r / 2) / (‖d‖ + 1))])
      (hs_pos k).le (by ring)
  have hz_VU : ∀ k, tBar + s k • d ∈ interior V ∩ U := fun k ↦
    hr_sub (scaled_step_mem_ball hr_pos (hs_pos k).le ((hs_le_c k).trans (min_le_right _ _)))
  have hPk_ex : ∀ k : ℕ, ∃ P ∈ A, v ≤ Fp P (tBar + s k • d) := fun k ↦ by
    have hU_k := hU_prop (tBar + s k • d) (hz_VU k).2
    have husc_k := upperSemicontinuous_integral_of_bounded_usc hU_k.1 hU_k.2
    obtain ⟨Pk, hPkA, hPk_max⟩ := (husc_k.upperSemicontinuousOn A).exists_isMaxOn hA_ne hA_comp
    have hgr : IsGreatest ((fun P : ProbabilityMeasure Ξ ↦ Fp P (tBar + s k • d)) '' A)
        (Fp Pk (tBar + s k • d)) :=
      ⟨⟨Pk, hPkA, rfl⟩, by rintro _ ⟨P, hP, rfl⟩; exact hPk_max hP⟩
    exact ⟨Pk, hPkA, hgr.csSup_eq ▸ hmin (hz_T k)⟩
  choose Pk hPkA hPk_ge using hPk_ex
  have hconv_step : ∀ m k, m ≤ k →
      v ≤ (1 - s k / s m) * Fp (Pk k) tBar + (s k / s m) * Fp (Pk k) (tBar + s m • d) := by
    intro m k hmk
    set lam : ℝ := s k / s m
    have hlam_pos : 0 < lam := div_pos (hs_pos k) (hs_pos m)
    have hsm_ge : s k ≤ s m := div_le_div_of_nonneg_left hc_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmk 1)
    have hlam_le : lam ≤ 1 := (div_le_one (hs_pos m)).mpr hsm_ge
    have hcomb : tBar + s k • d = (1 - lam) • tBar + lam • (tBar + s m • d) := by
      have hlam_mul : lam * s m = s k := div_mul_cancel₀ (s k) (hs_pos m).ne'
      rw [smul_add, sub_smul, one_smul, smul_smul, hlam_mul]; abel
    have hc_ineq := (hconv_P (Pk k) (hPkA k)).2 (interior_subset htBar_int)
      (interior_subset (hz_VU m).1) (by linarith : 0 ≤ 1 - lam) hlam_pos.le (by ring)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hc_ineq
    exact (hPk_ge k).trans hc_ineq
  have hPk_ge_m : ∀ m k, m ≤ k → v ≤ Fp (Pk k) (tBar + s m • d) := fun m k hmk ↦ by
    have hstep := hconv_step m k hmk
    have hlam_pos : 0 < s k / s m := div_pos (hs_pos k) (hs_pos m)
    have hlam_le : s k / s m ≤ 1 := (div_le_one (hs_pos m)).mpr
      (div_le_div_of_nonneg_left hc_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmk 1))
    have hle_v := mul_le_mul_of_nonneg_left (hv_le (Pk k) (hPkA k))
      (by linarith : 0 ≤ 1 - s k / s m)
    exact le_of_mul_le_mul_left (by linarith) hlam_pos
  obtain ⟨Pstar, hPstarA, hcl⟩ :=
    hA_comp (f := Filter.map Pk atTop)
      (Filter.tendsto_principal.mpr (Eventually.of_forall hPkA))
  let G : Filter ℕ := Filter.comap Pk (𝓝 Pstar) ⊓ atTop
  have hG_ne : G.NeBot := neBot_comap_inf_of_clusterPt hcl
  have hPk_tendsto : Tendsto Pk G (𝓝 Pstar) := Filter.tendsto_comap.mono_left inf_le_left
  have hPstar_v : Fp Pstar tBar = v := by
    obtain ⟨M₁, hM₁⟩ := (hU_prop (tBar + s 0 • d) (hz_VU 0).2).2
    have htend_v : Tendsto (fun k ↦ Fp (Pk k) tBar) atTop (𝓝 v) := by
      have hlow : ∀ k : ℕ, v - (1 / ((k : ℝ) + 1)) * (M₁ + M₀) ≤ Fp (Pk k) tBar := fun k ↦ by
        have hstep := hconv_step 0 k (Nat.zero_le k)
        have hratio : s k / s 0 = 1 / ((k : ℝ) + 1) := by
          simp only [s, Nat.cast_zero, zero_add, div_one]; have := hc_pos.ne'; field_simp
        rw [hratio] at hstep
        have hM1_le := (le_abs_self _).trans (abs_integral_le_of_prob (Pk k) hM₁)
        have hM0_ge := (abs_le.mp (abs_integral_le_of_prob (Pk k) hM₀)).1
        nlinarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
      have hlow_t : Tendsto (fun k : ℕ ↦ v - (1 / ((k : ℝ) + 1)) * (M₁ + M₀)) atTop (𝓝 v) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub (hinv.mul tendsto_const_nhds)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t tendsto_const_nhds hlow
        (fun k ↦ hv_le (Pk k) (hPkA k))
    exact tendsto_nhds_unique (hcont_tBar.continuousAt.tendsto.comp hPk_tendsto)
      (htend_v.comp (Filter.tendsto_id.mono_left inf_le_right))
  have hPstar_ge_m : ∀ m : ℕ, v ≤ Fp Pstar (tBar + s m • d) := by
    intro m; by_contra hlt; push Not at hlt
    have hU_m := hU_prop (tBar + s m • d) (hz_VU m).2
    have hev_lt : ∀ᶠ k in G, Fp (Pk k) (tBar + s m • d) < v :=
      hPk_tendsto.eventually (upperSemicontinuous_integral_of_bounded_usc hU_m.1 hU_m.2 Pstar v hlt)
    have hev_ge : ∀ᶠ k in G, v ≤ Fp (Pk k) (tBar + s m • d) :=
      (Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ hPk_ge_m m k hk⟩).filter_mono inf_le_right
    obtain ⟨k, hkl, hkg⟩ := (hev_lt.and hev_ge).exists
    linarith
  refine ⟨Pstar, hPstarA, hPstar_v, ?_⟩
  rw [TauCeti.rightDirDerivOn_def]
  refine le_csInf ⟨_, ⟨s 0, ⟨hs_pos 0, interior_subset (hz_VU 0).1⟩, rfl⟩⟩ ?_
  rintro _ ⟨τ, ⟨hτ_pos, hτV⟩, rfl⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (c / τ)
  have hsm_le : s m ≤ τ := by
    dsimp only [s]; rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hτ_pos).mp hm]
  have hsec := TauCeti.secant_mono_forward (hconv_P Pstar hPstarA) (interior_subset htBar_int)
    (hs_pos m) hsm_le hτV
  exact (div_nonneg (by linarith [hPstar_ge_m m, hPstar_v]) (hs_pos m).le).trans hsec

/-- Compactness of the union of subdifferentials at `tBar` over active maximizers `A*`. -/
private lemma isCompact_biUnion_active_subdiff {U : Set E} [DecidablePred (· ∈ V)]
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hV_conv : Convex ℝ V) (htBar_int : tBar ∈ interior V)
    (hconv_P : ∀ P ∈ A, ConvexOn ℝ V (fun z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)))
    (hU_nhds : U ∈ 𝓝 tBar)
    (hU_prop : ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hcont_tBar : Continuous (fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ tBar ξ ∂(P : Measure Ξ))) :
    let Fp : ProbabilityMeasure Ξ → E → ℝ := fun P z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)
    let v : ℝ := sSup ((fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) '' A)
    let Astar : Set (ProbabilityMeasure Ξ) := {P ∈ A | Fp P tBar = v}
    let subdiff : ProbabilityMeasure Ξ → Set (StrongDual ℝ E) := fun P ↦
      TauCeti.subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ V then (Fp P z : EReal) else ⊤) tBar
    (⋃ P ∈ Astar, subdiff P).Nonempty ∧ IsCompact (⋃ P ∈ Astar, subdiff P) := by
  intro Fp v Astar subdiff
  have hAstar_ne : Astar.Nonempty := by
    obtain ⟨P₀, hP₀A, hP₀max⟩ := hA_comp.exists_isMaxOn hA_ne hcont_tBar.continuousOn
    have hgr : IsGreatest ((fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) '' A) (Fp P₀ tBar) :=
      ⟨⟨P₀, hP₀A, rfl⟩, by rintro _ ⟨P, hP, rfl⟩; exact hP₀max hP⟩
    exact ⟨P₀, hP₀A, hgr.csSup_eq.symm⟩
  have hAstar_comp : IsCompact Astar := by
    have heq : Astar = A ∩ (fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) ⁻¹' {v} := by
      ext P; simp [Astar]
    rw [heq]; exact hA_comp.inter_right (isClosed_singleton.preimage hcont_tBar)
  have hS_ne : (⋃ P ∈ Astar, subdiff P).Nonempty := by
    obtain ⟨P₀, hP₀⟩ := hAstar_ne
    have hcont_P₀ : ContinuousAt (Fp P₀) tBar :=
      ((hconv_P P₀ hP₀.1).subset interior_subset hV_conv.interior).continuousOn isOpen_interior
        |>.continuousAt (isOpen_interior.mem_nhds htBar_int)
    obtain ⟨ℓ, hℓ⟩ := TauCeti.nonempty_subdifferential_ite (hconv_P P₀ hP₀.1) htBar_int hcont_P₀
    exact ⟨ℓ, Set.mem_iUnion₂.mpr ⟨P₀, hP₀, hℓ⟩⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_interior.mem_nhds htBar_int) hU_nhds)
  have hS_bdd : Bornology.IsBounded (⋃ P ∈ Astar, subdiff P) := by
    let d : ℕ := Module.finrank ℝ E
    let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
    set δ : ℝ := (r / 2) / (1 + ∑ i : Fin d, ‖b i‖)
    have hden_pos : 0 < 1 + ∑ i : Fin d, ‖b i‖ := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ ↦ norm_nonneg (b i)]
    have hδ_pos : 0 < δ := div_pos (by positivity) hden_pos
    have hδ_norm : ∀ i : Fin d, δ * ‖b i‖ < r := fun i ↦ by
      have hle : ‖b i‖ ≤ ∑ j : Fin d, ‖b j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ i)
      have hdiv : ‖b i‖ / (1 + ∑ j : Fin d, ‖b j‖) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      calc δ * ‖b i‖ = (r / 2) * (‖b i‖ / (1 + ∑ j : Fin d, ‖b j‖)) := by dsimp only [δ]; ring
        _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ < r := by linarith
    have hball_pos : ∀ i : Fin d, tBar + δ • b i ∈ interior V ∩ U := fun i ↦ hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]; exact hδ_norm i
    have hball_neg : ∀ i : Fin d, tBar - δ • b i ∈ interior V ∩ U := fun i ↦ hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ_pos.le]; exact hδ_norm i
    choose Mpos hMpos using fun i : Fin d ↦ (hU_prop _ (hball_pos i).2).2
    choose Mneg hMneg using fun i : Fin d ↦ (hU_prop _ (hball_neg i).2).2
    let C : Fin d → ℝ := fun i ↦ max 0 (max (Mpos i - v) (Mneg i - v) / δ)
    let efun : E →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
    rw [Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)]
    refine ⟨(∑ i : Fin d, C i) * ‖efun‖, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨P, hP, hℓP⟩ := Set.mem_iUnion₂.mp hℓ
    have hsub := (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip
      (interior_subset htBar_int)).mp hℓP
    have hbi_bound : ∀ i : Fin d, |ℓ (b i)| ≤ C i := fun i ↦ by
      have hp := hsub (tBar + δ • b i) (interior_subset (hball_pos i).1)
      have hm := hsub (tBar - δ • b i) (interior_subset (hball_neg i).1)
      have hp' : v + δ * ℓ (b i) ≤ Mpos i := by
        have h1 := (le_abs_self _).trans (abs_integral_le_of_prob P (hMpos i))
        have h2 : (topDualPairing ℝ E).flip (tBar + δ • b i - tBar) ℓ = δ * ℓ (b i) := by
          simp [topDualPairing]
        rw [hP.2, h2] at hp; linarith
      have hm' : v - δ * ℓ (b i) ≤ Mneg i := by
        have h1 := (le_abs_self _).trans (abs_integral_le_of_prob P (hMneg i))
        have h2 : (topDualPairing ℝ E).flip (tBar - δ • b i - tBar) ℓ = -(δ * ℓ (b i)) := by
          simp [topDualPairing]
        rw [hP.2, h2] at hm; linarith
      have habs : |ℓ (b i)| ≤ max (Mpos i - v) (Mneg i - v) / δ := by
        rw [abs_le, le_div_iff₀ hδ_pos, neg_le_iff_add_nonneg]
        refine ⟨?_, by nlinarith [le_max_left (Mpos i - v) (Mneg i - v)]⟩
        have hneg_le : -(ℓ (b i)) ≤ max (Mpos i - v) (Mneg i - v) / δ := by
          rw [le_div_iff₀ hδ_pos]; nlinarith [le_max_right (Mpos i - v) (Mneg i - v)]
        linarith
      exact habs.trans (le_max_right _ _)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound ℓ
      (mul_nonneg (Finset.sum_nonneg fun i _ ↦ le_max_left _ _) (norm_nonneg efun)) fun x ↦ ?_
    have hx_eq : x = ∑ i : Fin d, efun x i • b i := by simp [efun, b.sum_repr x]
    calc ‖ℓ x‖ = |ℓ (∑ i : Fin d, efun x i • b i)| := by
          conv_lhs => rw [hx_eq]
          rw [Real.norm_eq_abs]
      _ = |∑ i : Fin d, efun x i * ℓ (b i)| := by
          rw [map_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin d, |efun x i * ℓ (b i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, (‖efun‖ * ‖x‖) * C i := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          have hcoord : |efun x i| ≤ ‖efun‖ * ‖x‖ :=
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm (efun x) i).trans (efun.le_opNorm x)
          exact mul_le_mul hcoord (hbi_bound i) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (∑ i : Fin d, C i) * ‖efun‖ * ‖x‖ := by rw [← Finset.mul_sum]; ring
  have hS_closed : IsClosed (⋃ P ∈ Astar, subdiff P) := by
    set S := ⋃ P ∈ Astar, subdiff P
    rw [← closure_subset_iff_isClosed]
    intro ℓ hℓ_cl
    have hF_ne : (𝓝 ℓ ⊓ 𝓟 S).NeBot := mem_closure_iff_clusterPt.mp hℓ_cl
    let 𝓕' : Filter S := Filter.comap Subtype.val (𝓝 ℓ ⊓ 𝓟 S)
    have hF'_ne : 𝓕'.NeBot := Filter.comap_neBot_iff.mpr fun {t} ht ↦ by
      obtain ⟨w, hwt, hwS⟩ := hF_ne.nonempty_of_mem
        (Filter.inter_mem ht (Filter.mem_inf_of_right (Filter.mem_principal_self S)))
      exact ⟨⟨w, hwS⟩, hwt⟩
    have hsel_ex : ∀ u : S, ∃ P ∈ Astar, u.1 ∈ subdiff P := fun u ↦ by
      obtain ⟨P, hP, hsub⟩ := Set.mem_iUnion₂.mp u.2; exact ⟨P, hP, hsub⟩
    choose sel hselA hselSub using hsel_ex
    obtain ⟨Pstar, hPstarA, hcl⟩ :=
      hAstar_comp (f := Filter.map sel 𝓕')
        (Filter.tendsto_principal.mpr (Eventually.of_forall hselA))
    let 𝓖 : Filter S := Filter.comap sel (𝓝 Pstar) ⊓ 𝓕'
    have hG_ne : 𝓖.NeBot := neBot_comap_inf_of_clusterPt hcl
    have htend_val : Tendsto (fun u : S ↦ u.1) 𝓖 (𝓝 ℓ) :=
      (Filter.tendsto_comap.mono_right inf_le_left).mono_left inf_le_right
    have htend_sel : Tendsto sel 𝓖 (𝓝 Pstar) := Filter.tendsto_comap.mono_left inf_le_left
    have hlocal : ∀ z ∈ interior V ∩ U, v + ℓ (z - tBar) ≤ Fp Pstar z := by
      intro z hz; by_contra hlt; push Not at hlt
      set α : ℝ := (Fp Pstar z + (v + ℓ (z - tBar))) / 2
      have husc_z :=
        upperSemicontinuous_integral_of_bounded_usc (hU_prop z hz.2).1 (hU_prop z hz.2).2
      have hev1 : ∀ᶠ u in 𝓖, Fp (sel u) z < α :=
        htend_sel.eventually (husc_z Pstar α (by dsimp only [α]; linarith))
      have hcont_ev : Continuous (fun f : StrongDual ℝ E ↦ v + f (z - tBar)) :=
        continuous_const.add (ContinuousLinearMap.apply ℝ ℝ (z - tBar)).continuous
      have hev2 : ∀ᶠ u in 𝓖, α < v + u.1 (z - tBar) :=
        (hcont_ev.continuousAt.tendsto.comp htend_val).eventually
          (Ioi_mem_nhds (by dsimp only [α]; linarith))
      obtain ⟨u, hu1, hu2⟩ := (hev1.and hev2).exists
      have hsub_u := (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip
        (interior_subset htBar_int)).mp (hselSub u) z (interior_subset hz.1)
      have hpair : (topDualPairing ℝ E).flip (z - tBar) u.1 = u.1 (z - tBar) := rfl
      rw [(hselA u).2, hpair] at hsub_u; linarith
    refine Set.mem_iUnion₂.mpr ⟨Pstar, hPstarA, ?_⟩
    rw [TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip (interior_subset htBar_int)]
    intro z hzV
    change Fp Pstar tBar + ℓ (z - tBar) ≤ Fp Pstar z
    rw [hPstarA.2]
    set lam : ℝ := min 1 ((r / 2) / (‖z - tBar‖ + 1))
    have hlam_pos : 0 < lam := lt_min zero_lt_one (div_pos (by positivity) (by positivity))
    have hlam_le : lam ≤ 1 := min_le_left _ _
    let zlam : E := tBar + lam • (z - tBar)
    have hzlam_eq : zlam = (1 - lam) • tBar + lam • z := by
      dsimp only [zlam]; rw [sub_smul, one_smul, smul_sub]; abel
    have hloc := hlocal zlam (hr_sub (scaled_step_mem_ball hr_pos hlam_pos.le (min_le_right _ _)))
    rw [show zlam - tBar = lam • (z - tBar) by simp [zlam], map_smul, smul_eq_mul] at hloc
    have hconv_z := (hconv_P Pstar hPstarA.1).2 (interior_subset htBar_int) hzV
      (by linarith : 0 ≤ 1 - lam) hlam_pos.le (by ring)
    rw [← hzlam_eq, smul_eq_mul, smul_eq_mul] at hconv_z
    change Fp Pstar zlam ≤ (1 - lam) * Fp Pstar tBar + lam * Fp Pstar z at hconv_z
    rw [hPstarA.2] at hconv_z
    exact le_of_mul_le_mul_left (by linarith) hlam_pos
  exact ⟨hS_ne, Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd⟩

/-- **Shapiro--Kleywegt saddle-measure attainment**: under the regularity hypotheses of the
Shapiro--Kleywegt stochastic minimax theorem on a finite-dimensional real normed space `E` and
weakly compact ambiguity set `A ⊆ ProbabilityMeasure Ξ`, there exists a finite convex combination
`Pstar ∈ measureConvexHull A` whose expectation at `tBar` equals the optimal minimax value
`v = sup_{P ∈ A} ∫ φ tBar ξ dP` and satisfies `v ≤ ∫ φ t ξ dPstar` for every `t ∈ T`. -/
theorem shapiro_kleywegt_exists_saddle_measure
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hT_conv : Convex ℝ T) (hTV : T ⊆ V)
    (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hφ_int : ∀ t ∈ V, ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU : ∃ U ∈ 𝓝 tBar,
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hφ_cont : Continuous (φ tBar)) :
    ∃ Pstar ∈ measureConvexHull ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A),
      (∀ t ∈ T, sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ tBar ξ ∂(P : Measure Ξ)) '' A) ≤
        ∫ ξ, φ t ξ ∂Pstar) ∧
      ∫ ξ, φ tBar ξ ∂Pstar =
        sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ tBar ξ ∂(P : Measure Ξ)) '' A) := by
  classical
  obtain ⟨U, hU_nhds, hU_prop⟩ := hU
  let Fp : ProbabilityMeasure Ξ → E → ℝ := fun P z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)
  let v : ℝ := sSup ((fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) '' A)
  let Astar : Set (ProbabilityMeasure Ξ) := {P ∈ A | Fp P tBar = v}
  let subdiff : ProbabilityMeasure Ξ → Set (StrongDual ℝ E) := fun P ↦
    TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ if z ∈ V then (Fp P z : EReal) else ⊤) tBar
  let S : Set (StrongDual ℝ E) := ⋃ P ∈ Astar, subdiff P
  have hV_conv : Convex ℝ V := (hφ_conv (nonempty_of_prob_nonempty hA_ne).some).1
  have hconv_P : ∀ P ∈ A, ConvexOn ℝ V (Fp P) := fun P hP ↦
    convexOn_integral hV_conv hφ_conv (fun z hz ↦ hφ_int z hz P hP)
  have hM₀ := (hU_prop tBar (mem_of_mem_nhds hU_nhds)).2
  have hcont_tBar : Continuous (fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) :=
    continuous_integral_of_bounded_continuous hφ_cont hM₀
  obtain ⟨_, _, _, hv_le⟩ := exists_max_tBar hA_ne hA_comp hφ_cont hM₀
  obtain ⟨hS_ne, hS_comp⟩ := isCompact_biUnion_active_subdiff hA_ne hA_comp hV_conv htBar_int
    hconv_P hU_nhds hU_prop hcont_tBar
  have hdir : ∀ t ∈ T, ∃ ℓ ∈ S, 0 ≤ ℓ (t - tBar) := fun t ht ↦ by
    obtain ⟨P, hPA, hPv, hdd⟩ := shapiro_kleywegt_active_dirDeriv hA_ne hA_comp hT_conv htBar_T
      htBar_int hconv_P hmin hU_nhds hU_prop hcont_tBar hv_le ht
    have hcont_P : ContinuousAt (Fp P) tBar :=
      ((hconv_P P hPA).subset interior_subset hV_conv.interior).continuousOn isOpen_interior
        |>.continuousAt (isOpen_interior.mem_nhds htBar_int)
    obtain ⟨ℓ, hℓP, hℓ_eq⟩ := (TauCeti.isGreatest_eval_subdifferential_ite
      (hconv_P P hPA) htBar_int hcont_P (t - tBar)).1
    dsimp only at hℓ_eq
    exact ⟨ℓ, Set.mem_iUnion₂.mpr ⟨P, ⟨hPA, hPv⟩, hℓP⟩, hℓ_eq ▸ hdd⟩
  obtain ⟨ℓ, hℓ_hull, hℓ_C⟩ :=
    exists_mem_convexHull_dualCone hT_conv htBar_T hS_ne hS_comp hdir
  obtain ⟨ι, hfin, w, g, hw_nn, hw_sum, hgS, hℓ_eq⟩ :=
    mem_convexHull_iff_exists_fintype.mp hℓ_hull
  let k : ℕ := Fintype.card ι
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let wk : Fin k → ℝ := fun j ↦ w (e j)
  let gk : Fin k → StrongDual ℝ E := fun j ↦ g (e j)
  have hwk_nn : ∀ j, 0 ≤ wk j := fun j ↦ hw_nn (e j)
  have hwk_sum : ∑ j, wk j = 1 := by simpa [wk] using (Equiv.sum_comp e w).trans hw_sum
  have hgk_S : ∀ j, ∃ P ∈ Astar, gk j ∈ subdiff P := fun j ↦ by
    obtain ⟨P, hP, hsub⟩ := Set.mem_iUnion₂.mp (hgS (e j)); exact ⟨P, hP, hsub⟩
  choose Pk hPkA hgk_sub using hgk_S
  let Pstar : Measure Ξ := ∑ j : Fin k, ENNReal.ofReal (wk j) • (Pk j : Measure Ξ)
  have hPstar_mem : Pstar ∈ measureConvexHull
      ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A) :=
    ⟨k, fun j ↦ (Pk j : Measure Ξ), wk, fun j ↦ ⟨Pk j, (hPkA j).1, rfl⟩, hwk_nn, hwk_sum, rfl⟩
  have hℓ_sum : ∀ x : E, ℓ x = ∑ j : Fin k, wk j * gk j x := fun x ↦ by
    rw [← hℓ_eq, FunLike.coe_sum, Finset.sum_apply]
    simpa [wk, gk] using (Equiv.sum_comp e (fun i ↦ w i * g i x)).symm
  refine ⟨Pstar, hPstar_mem, fun t ht ↦ ?_, ?_⟩
  · rw [integral_measureConvexHull hwk_nn (fun j ↦ hφ_int t (hTV ht) (Pk j) (hPkA j).1)]
    have hterm : ∀ j, wk j * (v + gk j (t - tBar)) ≤ wk j * Fp (Pk j) t := fun j ↦ by
      have hsub := (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip
        (interior_subset htBar_int)).mp (hgk_sub j) t (hTV ht)
      have hpair : (topDualPairing ℝ E).flip (t - tBar) (gk j) = gk j (t - tBar) := rfl
      rw [(hPkA j).2, hpair] at hsub
      exact mul_le_mul_of_nonneg_left hsub (hwk_nn j)
    calc v = (∑ j, wk j) * v + 0 := by rw [hwk_sum, one_mul, add_zero]
      _ ≤ (∑ j, wk j) * v + ℓ (t - tBar) := add_le_add_right (hℓ_C t ht) _
      _ = ∑ j, wk j * (v + gk j (t - tBar)) := by
          rw [hℓ_sum (t - tBar), Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j, wk j * Fp (Pk j) t := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ∑ j, wk j • ∫ ξ, φ t ξ ∂(Pk j : Measure Ξ) := by simp [Fp, smul_eq_mul]
  · rw [integral_measureConvexHull hwk_nn
      (fun j ↦ hφ_int tBar (interior_subset htBar_int) (Pk j) (hPkA j).1)]
    simp_rw [smul_eq_mul, show ∀ j, ∫ ξ, φ tBar ξ ∂(Pk j : Measure Ξ) = v from fun j ↦ (hPkA j).2]
    rw [← Finset.sum_mul, hwk_sum, one_mul]

/-- **Unconditional `EReal` Shapiro--Kleywegt minimax equality**: without any lower-boundedness
assumption on individual expectations `t ↦ ∫ φ t ξ dP` over `T`, exact minimax duality holds in
`EReal` after passing to `measureConvexHull A` on the right-hand side. -/
theorem shapiro_kleywegt_minimax_ereal_eq
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hT_conv : Convex ℝ T) (hTV : T ⊆ V)
    (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hφ_int : ∀ t ∈ V, ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU : ∃ U ∈ 𝓝 tBar,
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hφ_cont : Continuous (φ tBar)) :
    (⨅ t ∈ T, ⨆ P ∈ A, ((∫ ξ, φ t ξ ∂(P : Measure Ξ) : ℝ) : EReal)) =
      ⨆ P ∈ measureConvexHull ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A),
        ⨅ t ∈ T, ((∫ ξ, φ t ξ ∂P : ℝ) : EReal) := by
  let Fp : ProbabilityMeasure Ξ → E → ℝ := fun P z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)
  let v : ℝ := sSup ((fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) '' A)
  obtain ⟨U, hU_nhds, hU_prop⟩ := hU
  obtain ⟨P₀, hP₀A, _, hv_le⟩ :=
    exists_max_tBar hA_ne hA_comp hφ_cont (hU_prop tBar (mem_of_mem_nhds hU_nhds)).2
  have hLHS : (⨅ t ∈ T, ⨆ P ∈ A, ((Fp P t : ℝ) : EReal)) = (v : EReal) := by
    refine le_antisymm (iInf₂_le_of_le tBar htBar_T
      (iSup₂_le fun P hP ↦ EReal.coe_le_coe_iff.mpr (hv_le P hP))) (le_iInf₂ fun t ht ↦ ?_)
    by_cases hbdd : BddAbove ((fun P : ProbabilityMeasure Ξ ↦ Fp P t) '' A)
    · refine (EReal.coe_le_coe_iff.mpr (hmin ht)).trans ?_
      set u : EReal := ⨆ P ∈ A, ((Fp P t : ℝ) : EReal)
      induction hu : u using EReal.rec with
      | bot =>
        have hle : ((Fp P₀ t : ℝ) : EReal) ≤ ⊥ := hu ▸ le_iSup₂_of_le P₀ hP₀A le_rfl
        exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot _)
      | top => exact le_top
      | coe r =>
        refine EReal.coe_le_coe_iff.mpr (csSup_le (hA_ne.image _) ?_)
        rintro _ ⟨P, hP, rfl⟩
        exact EReal.coe_le_coe_iff.mp (hu ▸ le_iSup₂_of_le P hP le_rfl)
    · have htop : (⨆ P ∈ A, ((Fp P t : ℝ) : EReal)) = ⊤ := by
        rw [eq_top_iff, top_le_iff, iSup_eq_top]
        intro b hb
        induction b using EReal.rec with
        | bot => exact ⟨P₀, by simp only [hP₀A, iSup_pos]; exact EReal.bot_lt_coe _⟩
        | coe r =>
          rw [bddAbove_def] at hbdd; push Not at hbdd
          obtain ⟨_, ⟨P, hPA, rfl⟩, hgt⟩ := hbdd r
          exact ⟨P, by simp only [hPA, iSup_pos]; exact EReal.coe_lt_coe_iff.mpr hgt⟩
        | top => exact absurd hb (lt_irrefl _)
      rw [htop]; exact le_top
  obtain ⟨Pstar, hPstar_mem, hPstar_ge, _⟩ :=
    shapiro_kleywegt_exists_saddle_measure hA_ne hA_comp hT_conv hTV htBar_T htBar_int hφ_int
      hφ_conv hmin ⟨U, hU_nhds, hU_prop⟩ hφ_cont
  have hRHS : (⨆ P ∈ measureConvexHull ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A),
      ⨅ t ∈ T, ((∫ ξ, φ t ξ ∂P : ℝ) : EReal)) = (v : EReal) :=
    le_antisymm
      (iSup₂_le fun P hP ↦ iInf₂_le_of_le tBar htBar_T (EReal.coe_le_coe_iff.mpr
        (integral_le_of_mem_measureConvexHull (hφ_int tBar (interior_subset htBar_int)) hv_le hP)))
      (le_iSup₂_of_le Pstar hPstar_mem
        (le_iInf₂ fun t ht ↦ EReal.coe_le_coe_iff.mpr (hPstar_ge t ht)))
  rw [hLHS, hRHS]

/-- **Shapiro--Kleywegt (2002) Theorem 2.1 (repaired real-valued stochastic minimax equality)**:
under lower boundedness of the individual expected objectives `t ↦ ∫ φ t ξ dP` over `T`, the
minimax value equals the maximin value over the finite measure convex hull `measureConvexHull A`. -/
theorem shapiro_kleywegt_minimax_eq
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hT_conv : Convex ℝ T) (hTV : T ⊆ V)
    (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hφ_int : ∀ t ∈ V, ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hbdd_below : ∀ P ∈ A, BddBelow ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU : ∃ U ∈ 𝓝 tBar,
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hφ_cont : Continuous (φ tBar)) :
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) '' T) =
      sSup ((fun P : Measure Ξ ↦ sInf ((fun t ↦ ∫ ξ, φ t ξ ∂P) '' T)) ''
        measureConvexHull ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A)) := by
  let Fp : ProbabilityMeasure Ξ → E → ℝ := fun P z ↦ ∫ ξ, φ z ξ ∂(P : Measure Ξ)
  let v : ℝ := sSup ((fun P : ProbabilityMeasure Ξ ↦ Fp P tBar) '' A)
  let Ameas : Set (Measure Ξ) := (fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A
  obtain ⟨U, hU_nhds, hU_prop⟩ := hU
  obtain ⟨_, _, _, hv_le⟩ :=
    exists_max_tBar hA_ne hA_comp hφ_cont (hU_prop tBar (mem_of_mem_nhds hU_nhds)).2
  have hLHS : sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ Fp P t) '' A)) '' T) = v :=
    IsLeast.csInf_eq ⟨⟨tBar, htBar_T, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hmin ht⟩
  have hle_v : ∀ P ∈ measureConvexHull Ameas, sInf ((fun t ↦ ∫ ξ, φ t ξ ∂P) '' T) ≤ v := by
    intro P hP
    obtain ⟨k, μ, w, hμ, hw, hsum, rfl⟩ := hP
    choose Q hQA hQeq using hμ
    have hbb_Q : ∀ j, ∃ m : ℝ, ∀ t ∈ T, m ≤ Fp (Q j) t := fun j ↦ by
      obtain ⟨m, hm⟩ := hbdd_below (Q j) (hQA j)
      exact ⟨m, fun t ht ↦ hm ⟨t, ht, rfl⟩⟩
    choose m hm using hbb_Q
    have hbb_P : BddBelow ((fun t ↦ ∫ ξ, φ t ξ ∂(∑ j, ENNReal.ofReal (w j) • μ j)) '' T) := by
      refine ⟨∑ j, w j * m j, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [integral_measureConvexHull hw (fun j ↦ by
        rw [← hQeq j]; exact hφ_int t (hTV ht) (Q j) (hQA j))]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [← hQeq j, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hm j t ht) (hw j)
    exact (csInf_le hbb_P ⟨tBar, htBar_T, rfl⟩).trans
      (integral_le_of_mem_measureConvexHull (hφ_int tBar (interior_subset htBar_int)) hv_le
        ⟨k, μ, w, fun j ↦ ⟨Q j, hQA j, hQeq j⟩, hw, hsum, rfl⟩)
  obtain ⟨Pstar, hPstar_mem, hPstar_ge, hPstar_eq⟩ :=
    shapiro_kleywegt_exists_saddle_measure hA_ne hA_comp hT_conv hTV htBar_T htBar_int hφ_int
      hφ_conv hmin ⟨U, hU_nhds, hU_prop⟩ hφ_cont
  have hRHS_le := csSup_le ((measureConvexHull_nonempty (hA_ne.image _)).image _)
    (by rintro _ ⟨P, hP, rfl⟩; exact hle_v P hP)
  have hRHS_ge : v ≤ sSup ((fun P : Measure Ξ ↦ sInf ((fun t ↦ ∫ ξ, φ t ξ ∂P) '' T)) ''
      measureConvexHull Ameas) := by
    have hleast_star : IsLeast ((fun t ↦ ∫ ξ, φ t ξ ∂Pstar) '' T) v :=
      ⟨⟨tBar, htBar_T, hPstar_eq⟩, by rintro _ ⟨t, ht, rfl⟩; exact hPstar_ge t ht⟩
    rw [← hleast_star.csInf_eq]
    exact le_csSup ⟨v, by rintro _ ⟨P, hP, rfl⟩; exact hle_v P hP⟩ ⟨Pstar, hPstar_mem, rfl⟩
  rw [hLHS]; exact (le_antisymm hRHS_le hRHS_ge).symm

/-- **Convex Shapiro--Kleywegt minimax equality**: when the weakly compact ambiguity set
`A ⊆ ProbabilityMeasure Ξ` is closed under finite convex combinations, no convexification is
needed on the right-hand side. -/
theorem shapiro_kleywegt_minimax_eq_of_convex
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hA_conv : ∀ (k : ℕ) (P : Fin k → ProbabilityMeasure Ξ) (w : Fin k → ℝ),
      (∀ j, P j ∈ A) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ Q ∈ A, (Q : Measure Ξ) = ∑ j, ENNReal.ofReal (w j) • (P j : Measure Ξ))
    (hT_conv : Convex ℝ T) (hTV : T ⊆ V)
    (htBar_T : tBar ∈ T) (htBar_int : tBar ∈ interior V)
    (hφ_int : ∀ t ∈ V, ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ))
    (hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ V (fun t ↦ φ t ξ))
    (hbdd_below : ∀ P ∈ A, BddBelow ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T))
    (hmin : IsMinOn
      (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T tBar)
    (hU : ∃ U ∈ 𝓝 tBar,
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M)
    (hφ_cont : Continuous (φ tBar)) :
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) '' T) =
      sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T)) ''
        A) := by
  rw [shapiro_kleywegt_minimax_eq hA_ne hA_comp hT_conv hTV htBar_T htBar_int hφ_int hφ_conv
    hbdd_below hmin hU hφ_cont]
  have hhull_eq :
      measureConvexHull ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A) =
        (fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A := by
    refine measureConvexHull_eq_self fun k μ w hμ hw hsum ↦ ?_
    choose P hPA hPeq using hμ
    obtain ⟨Q, hQA, hQeq⟩ := hA_conv k P w hPA hw hsum
    exact ⟨Q, hQA, hQeq.trans (Finset.sum_congr rfl fun j _ ↦ by dsimp only at hPeq; rw [hPeq j])⟩
  rw [hhull_eq, Set.image_image]

end MainShapiroKleywegt

end ShapiroKleywegt

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Nontrivial Kneser--Fan minimax witness on a measure family**: taking compact convex
`X = [0, 1]` and the probability-measure family `Y = {P : Measure Bool | IsProbabilityMeasure P}`
(carrying neither a vector-space nor a topological structure) with
`Φ x P = ∫ b, (if b then x else 1 - x) ∂P`, Kneser--Fan minimax equality holds with common value
`1 / 2`. -/
theorem kneser_minimax_witness :
    let X : Set ℝ := Set.Icc 0 1
    let Y : Set (Measure Bool) := {P | IsProbabilityMeasure P}
    let Φ : ℝ → Measure Bool → ℝ := fun x P ↦ ∫ b, (if b then x else 1 - x) ∂P
    sInf ((fun x ↦ sSup ((fun P ↦ Φ x P) '' Y)) '' X) = 1 / 2 ∧
      sSup ((fun P ↦ sInf ((fun x ↦ Φ x P) '' X)) '' Y) = 1 / 2 := by
  intro X Y Φ
  have hX_ne : X.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hY_ne : Y.Nonempty := ⟨Measure.dirac true, inferInstance⟩
  have hΦ_eval : ∀ (x : ℝ) (P : Measure Bool), IsProbabilityMeasure P →
      Φ x P = P.real {true} * x + P.real {false} * (1 - x) := fun x P _ ↦ by
    dsimp only [Φ]
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  have hΦ_conv : ∀ P ∈ Y, ConvexOn ℝ X (fun x ↦ Φ x P) := fun P hP ↦ by
    have heq : (fun x ↦ Φ x P) = fun x ↦ (P.real {true} - P.real {false}) * x + P.real {false} := by
      ext x; rw [hΦ_eval x P hP]; ring
    rw [heq]
    exact ((LinearMap.mul ℝ ℝ (P.real {true} - P.real {false})).convexOn (convex_Icc 0 1)).add
      (convexOn_const _ (convex_Icc 0 1))
  have hΦ_lsc : ∀ P ∈ Y, LowerSemicontinuousOn (fun x ↦ Φ x P) X := fun P hP ↦ by
    have heq : (fun x ↦ Φ x P) = fun x ↦ (P.real {true} - P.real {false}) * x + P.real {false} := by
      ext x; rw [hΦ_eval x P hP]; ring
    rw [heq]
    have hc : Continuous (fun x : ℝ ↦ (P.real {true} - P.real {false}) * x + P.real {false}) :=
      (continuous_const.mul continuous_id).add continuous_const
    exact hc.continuousOn.lowerSemicontinuousOn
  have hY_conc : ∀ (k : ℕ) (P : Fin k → Measure Bool) (w : Fin k → ℝ),
      (∀ j, P j ∈ Y) → (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      ∃ P₀ ∈ Y, ∀ x ∈ X, ∑ j, w j * Φ x (P j) ≤ Φ x P₀ := by
    intro k P w hP hw hsum
    let P₀ : Measure Bool := ∑ j, ENNReal.ofReal (w j) • P j
    have hP₀Y : P₀ ∈ Y := measureConvexHull_isProbabilityMeasure (fun μ hμ ↦ hμ)
      ⟨k, P, w, hP, hw, hsum, rfl⟩
    refine ⟨P₀, hP₀Y, fun x _ ↦ ?_⟩
    dsimp only [Φ, P₀]
    rw [integral_measureConvexHull hw (fun j ↦ by
      have : IsProbabilityMeasure (P j) := hP j
      exact Integrable.of_finite)]
    simp [smul_eq_mul]
  have hbdd : ∀ x ∈ X, BddAbove ((fun P ↦ Φ x P) '' Y) := fun x hx ↦ ⟨1, by
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP
    have hle : ∀ b : Bool, |if b then x else 1 - x| ≤ 1 := fun b ↦ by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, abs_le] <;>
        constructor <;> linarith [hx.1, hx.2]
    exact (le_abs_self _).trans (abs_integral_le_of_prob ⟨P, hP⟩ hle)⟩
  have hminimax :=
    kneser_minimax_eq hX_ne isCompact_Icc (convex_Icc 0 1) hY_ne hΦ_conv hΦ_lsc hY_conc hbdd
  have hval : sInf ((fun x ↦ sSup ((fun P ↦ Φ x P) '' Y)) '' X) = 1 / 2 := by
    have hsup_eq : ∀ x ∈ X, sSup ((fun P ↦ Φ x P) '' Y) = max x (1 - x) := fun x hx ↦ by
      refine le_antisymm (csSup_le (hY_ne.image _) ?_) (max_le ?_ ?_)
      · rintro _ ⟨P, hP, rfl⟩
        have : IsProbabilityMeasure P := hP
        have hsum_prob : P.real {true} + P.real {false} = 1 := by
          have hu : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
          rw [← measureReal_union (by simp) (MeasurableSet.singleton false), hu,
            Measure.real, measure_univ, ENNReal.toReal_one]
        dsimp only; rw [hΦ_eval x P hP]
        have ht0 : 0 ≤ P.real {true} := measureReal_nonneg
        have hf0 : 0 ≤ P.real {false} := measureReal_nonneg
        nlinarith [le_max_left x (1 - x), le_max_right x (1 - x)]
      · calc x = Φ x (Measure.dirac true) := by simp [Φ]
          _ ≤ sSup ((fun P ↦ Φ x P) '' Y) :=
            le_csSup (hbdd x hx) ⟨Measure.dirac true, inferInstance, rfl⟩
      · calc 1 - x = Φ x (Measure.dirac false) := by simp [Φ]
          _ ≤ sSup ((fun P ↦ Φ x P) '' Y) :=
            le_csSup (hbdd x hx) ⟨Measure.dirac false, inferInstance, rfl⟩
    have hleast : IsLeast ((fun x ↦ sSup ((fun P ↦ Φ x P) '' Y)) '' X) (1 / 2) := by
      refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
      · dsimp only; rw [hsup_eq (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
      · rintro _ ⟨x, hx, rfl⟩
        dsimp only; rw [hsup_eq x hx]
        linarith [le_max_left x (1 - x), le_max_right x (1 - x)]
    exact hleast.csInf_eq
  exact ⟨hval, hminimax.symm.trans hval⟩

/-- **Shapiro--Kleywegt non-vacuity and nonconvexity-gap witness**: for `Ξ = [0, 1]`,
`A = {δ₀, δ₁}` (nonempty and weakly compact, but nonconvex), `T = [-1, 1]`, and
`φ t ξ = t (1 - 2 ξ)`, every hypothesis of `shapiro_kleywegt_minimax_eq` holds at `tBar = 0`,
the minimax value is `0`, the unconvexified maximin value over `A` exhibits a strict duality gap
`-1 < 0`, and convexifying to `measureConvexHull A` closes the gap to `0`. -/
theorem shapiro_kleywegt_nonconvex_gap_witness :
    let Ξ := Set.Icc (0 : ℝ) 1
    let p₀ : ProbabilityMeasure Ξ := ⟨Measure.dirac ⟨0, by norm_num, by norm_num⟩, inferInstance⟩
    let p₁ : ProbabilityMeasure Ξ := ⟨Measure.dirac ⟨1, by norm_num, by norm_num⟩, inferInstance⟩
    let A : Set (ProbabilityMeasure Ξ) := {p₀, p₁}
    let T : Set ℝ := Set.Icc (-1 : ℝ) 1
    let φ : ℝ → Ξ → ℝ := fun t ξ ↦ t * (1 - 2 * (ξ : ℝ))
    sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) '' T) =
        0 ∧
      sSup ((fun P : ProbabilityMeasure Ξ ↦ sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T)) ''
          A) = -1 ∧
      sSup ((fun P : Measure Ξ ↦ sInf ((fun t ↦ ∫ ξ, φ t ξ ∂P) '' T)) ''
          measureConvexHull ((fun P : ProbabilityMeasure Ξ ↦ (P : Measure Ξ)) '' A)) = 0 := by
  intro Ξ p₀ p₁ A T φ
  have hint0 : ∀ t : ℝ, ∫ ξ, φ t ξ ∂(p₀ : Measure Ξ) = t := fun t ↦ by
    change ∫ ξ, φ t ξ ∂Measure.dirac ⟨0, by norm_num, by norm_num⟩ = t
    rw [integral_dirac]; simp [φ]
  have hint1 : ∀ t : ℝ, ∫ ξ, φ t ξ ∂(p₁ : Measure Ξ) = -t := fun t ↦ by
    change ∫ ξ, φ t ξ ∂Measure.dirac ⟨1, by norm_num, by norm_num⟩ = -t
    rw [integral_dirac]; dsimp only [φ]; ring
  have hsupA : ∀ t : ℝ,
      sSup ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A) = |t| := fun t ↦ by
    have himg : ((fun P : ProbabilityMeasure Ξ ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A) = {t, -t} := by
      ext r; simp [A, hint0, hint1, eq_comm]
    rw [himg, csSup_pair, abs_eq_max_neg]
  have hLHS : sInf ((fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦
      ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) '' T) = 0 := by
    refine IsLeast.csInf_eq ⟨⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · dsimp only; rw [hsupA]; simp
    · rintro _ ⟨t, _, rfl⟩; dsimp only; rw [hsupA]; exact abs_nonneg t
  have hinf0 : sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(p₀ : Measure Ξ)) '' T) = -1 := by
    refine IsLeast.csInf_eq ⟨⟨-1, ⟨le_rfl, by norm_num⟩, hint0 (-1)⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hint0]; exact ht.1
  have hinf1 : sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(p₁ : Measure Ξ)) '' T) = -1 := by
    refine IsLeast.csInf_eq ⟨⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
    · dsimp only; rw [hint1]
    · rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hint1]; linarith [ht.2]
  have hgap : sSup ((fun P : ProbabilityMeasure Ξ ↦
      sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T)) '' A) = -1 := by
    have himg : ((fun P : ProbabilityMeasure Ξ ↦
        sInf ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T)) '' A) = {-1, -1} := by
      ext r; simp [A, hinf0, hinf1]
    rw [himg, csSup_pair, max_self]
  have hA_ne : A.Nonempty := ⟨p₀, by simp [A]⟩
  have hA_comp : IsCompact A := (Set.toFinite A).isCompact
  have hφ_bdd : ∀ t : ℝ, ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M := fun t ↦
    ⟨|t|, fun ξ ↦ by
      dsimp only [φ]; rw [abs_mul]
      have hle : |1 - 2 * (ξ : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ξ.2.1, ξ.2.2]
      simpa using mul_le_mul_of_nonneg_left hle (abs_nonneg t)⟩
  have hφ_cont_all : ∀ t : ℝ, Continuous (φ t) := fun t ↦
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hφ_int : ∀ t ∈ (Set.univ : Set ℝ), ∀ P ∈ A, Integrable (φ t) (P : Measure Ξ) := by
    intro t _ P _
    obtain ⟨M, hM⟩ := hφ_bdd t
    exact Integrable.of_bound (hφ_cont_all t).aestronglyMeasurable M
      (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hM ξ)
  have hφ_conv : ∀ ξ : Ξ, ConvexOn ℝ Set.univ (fun t ↦ φ t ξ) := fun ξ ↦ by
    have heq : (fun t ↦ φ t ξ) = fun t ↦ (1 - 2 * (ξ : ℝ)) * t := by ext t; dsimp only [φ]; ring
    rw [heq]
    exact (LinearMap.mul ℝ ℝ (1 - 2 * (ξ : ℝ))).convexOn convex_univ
  have hbdd_below : ∀ P ∈ A, BddBelow ((fun t ↦ ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' T) := by
    rintro P (rfl | rfl)
    · refine ⟨-1, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hint0]; exact ht.1
    · refine ⟨-1, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hint1]; linarith [ht.2]
  have hmin : IsMinOn (fun t ↦ sSup ((fun P : ProbabilityMeasure Ξ ↦
      ∫ ξ, φ t ξ ∂(P : Measure Ξ)) '' A)) T 0 := fun t _ ↦ by
    change sSup _ ≤ sSup _; rw [hsupA 0, hsupA t, abs_zero]; exact abs_nonneg t
  have hU : ∃ U ∈ 𝓝 (0 : ℝ),
      ∀ t ∈ U, UpperSemicontinuous (φ t) ∧ ∃ M : ℝ, ∀ ξ : Ξ, |φ t ξ| ≤ M :=
    ⟨Set.univ, Filter.univ_mem, fun t _ ↦ ⟨(hφ_cont_all t).upperSemicontinuous, hφ_bdd t⟩⟩
  have hEq := shapiro_kleywegt_minimax_eq hA_ne hA_comp (convex_Icc (-1) 1) (Set.subset_univ T)
    ⟨by norm_num, by norm_num⟩ (by simp) hφ_int hφ_conv hbdd_below hmin hU (hφ_cont_all 0)
  exact ⟨hLHS, hgap, hEq.symm.trans hLHS⟩

end Witnesses

end Optimization

end
