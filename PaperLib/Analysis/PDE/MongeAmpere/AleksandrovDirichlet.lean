/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import PaperLib.Analysis.PDE.MongeAmpere.DiscreteMongeAmpere
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Aleksandrov Monge–Ampère Dirichlet Existence and Uniqueness

This module proves existence and uniqueness of convex Aleksandrov solutions to the homogeneous
Monge–Ampère Dirichlet problem
`MA(h) = ν` in `Ω`, `h = 0` on `frontier Ω`,
for any finite Borel measure `ν` supported on a bounded open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`)
admitting uniform quadratic outer supporting hyperplanes, and in particular on every bounded
uniformly convex `C^k` domain (`PaperLib.PDE.IsUniformlyConvexDomainOfClass k Ω`).

All results are proved under standard Lean axioms, building on discrete Aleksandrov existence in
`PaperLib.Analysis.PDE.MongeAmpere.DiscreteMongeAmpere`, the Aleksandrov maximum principle, the
comparison principle, and weak continuity of the Aleksandrov Monge–Ampère measure.

## Main results

* `PaperLib.PDE.exists_aleksandrov_dirichlet_zero_of_compact_support`: exact zero-boundary
  Aleksandrov Dirichlet existence for any finite Borel measure supported on a compact subset
  `K ⊆ Ω`.
* `PaperLib.PDE.exists_aleksandrov_dirichlet_zero`: exact zero-boundary Aleksandrov Dirichlet
  existence for any finite Borel measure supported on a bounded open convex domain `Ω` admitting
  uniform quadratic outer supporting hyperplanes.
* `PaperLib.PDE.exists_aleksandrov_dirichlet_zero_of_isUniformlyConvex`: exact zero-boundary
  Aleksandrov Dirichlet existence for any finite Borel measure supported on a bounded uniformly
  convex `C^k` domain `IsUniformlyConvexDomainOfClass k Ω`.
* `PaperLib.PDE.eqOn_closure_of_mongeAmpereMeasure_eq_of_eqOn_frontier`: uniqueness on `closure Ω`
  for convex continuous Aleksandrov Dirichlet solutions with equal boundary data and equal
  Monge–Ampère measures.

## References

* I. J. Bakelman, *Convex Analysis and Nonlinear Geometric Elliptic Equations*, Springer, 1994,
  `doi:10.1007/978-3-642-69881-1`, `ISBN 978-3-642-69883-5`.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, `doi:10.4171/170`, `ISBN 978-3-03719-170-5`.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, Progress in Nonlinear Differential Equations and
  Their Applications **44**, Birkhäuser Boston, 2001, `doi:10.1007/978-1-4612-0195-3`,
  `ISBN 978-0-8176-4177-1`.

## Tags

Monge–Ampère equation, Aleksandrov solution, Dirichlet problem, uniformly convex domain
-/

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Compactly supported Borel measures -/

/-- **Aleksandrov Dirichlet existence for compactly supported measures.**
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be a bounded open convex set admitting uniform quadratic outer supporting
hyperplanes at every boundary point, and let `ν` be a finite Borel measure supported on a compact
subset `K ⊆ Ω`. Then there exists a convex function `h ∈ C(closure Ω)` vanishing on `frontier Ω`,
nonpositive on `closure Ω`, and satisfying `MA(h) = ν`. -/
public theorem exists_aleksandrov_dirichlet_zero_of_compact_support {n : ℕ} (hn : 1 ≤ n)
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hKc : IsCompact K) (hK_sub : K ⊆ Ω)
    {c G : ℝ} (hc : 0 < c) (hG : 0 ≤ G)
    {ν_fr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_fr : ∀ p ∈ frontier Ω, ‖ν_fr p‖ ≤ G ∧
      ∀ y ∈ closure Ω, ⟪ν_fr p, y - p⟫_ℝ ≤ -(c / 2) * ‖y - p‖ ^ 2)
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν_compl : ν Kᶜ = 0) (hν_top : ν univ ≠ ⊤) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure Ω) h ∧
      ContinuousOn h (closure Ω) ∧
      (∀ z ∈ frontier Ω, h z = 0) ∧
      (∀ y ∈ closure Ω, h y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (h y : EReal) else ⊤) = ν := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν_top⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨fun _ ↦ 0, convexOn_const 0 hΩc.closure, continuousOn_const, fun _ _ ↦ rfl,
      fun _ _ ↦ le_rfl, ?_⟩
    rw [TauCeti.mongeAmpereMeasure_ite_const volume 0]
    ext s _
    simp only [FunLike.coe_zero, Pi.zero_apply]
    have h0 : ν univ = 0 := by simpa using hν_compl
    exact (measure_mono_null (subset_univ s) h0).symm
  have hΩ_ne : Ω.Nonempty := hK_ne.mono hK_sub
  -- Positive separation between compact `K` and closed `frontier Ω`.
  obtain ⟨d_K, hd_K_pos, hd_K_sub⟩ := hKc.exists_cthickening_subset_open hΩo hK_sub
  have hK_dist : ∀ y ∈ K, ∀ p ∈ frontier Ω, d_K ≤ ‖y - p‖ := fun y hy p hp ↦ by
    by_contra hlt
    push Not at hlt
    have hp_ct : p ∈ cthickening d_K K :=
      mem_cthickening_of_dist_le p y d_K K hy (by rw [dist_eq_norm, norm_sub_rev]; exact hlt.le)
    exact hp.2 (hΩo.interior_eq.symm ▸ hd_K_sub hp_ct)
  -- For each `k : ℕ`, build a discrete approximation `ν_k` of `ν` on `K` with mesh `< 2/(k+1)`
  -- and solve `MA(h_k) = ν_k`.
  have hex_approx : ∀ k : ℕ, ∃ (h_k : EuclideanSpace ℝ (Fin n) → ℝ)
      (ν_k : Measure (EuclideanSpace ℝ (Fin n))),
      ConvexOn ℝ (closure Ω) h_k ∧
      ContinuousOn h_k (closure Ω) ∧
      (∀ z ∈ frontier Ω, h_k z = 0) ∧
      (∀ y ∈ closure Ω, h_k y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (h_k y : EReal) else ⊤) = ν_k ∧
      ν_k Ω = ν univ ∧
      (∀ M : ℝ, 0 ≤ M → (∀ y ∈ closure Ω, -M ≤ h_k y) →
        ∀ p ∈ frontier Ω, ∀ y ∈ closure Ω,
          -(M / ((c / 2) * d_K ^ 2)) * G * ‖y - p‖ ≤ h_k y) ∧
      (∀ F U : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet F → MeasurableSet U →
        (∀ y ∈ F, ball y (2 / ((k : ℝ) + 1)) ⊆ U) → ν_k F ≤ ν U) ∧
      (∀ F U : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet F → MeasurableSet U →
        (∀ y ∈ F, ball y (2 / ((k : ℝ) + 1)) ⊆ U) → ν F ≤ ν_k U) := fun k ↦ by
    classical
    set rk : ℝ := 1 / ((k : ℝ) + 1)
    have hrk_pos : 0 < rk := by positivity
    have hcov : K ⊆ ⋃ z : K, ball z.1 rk := fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self hrk_pos⟩
    obtain ⟨T, hT_cov⟩ := hKc.elim_finite_subcover (fun z : K ↦ ball z.1 rk)
      (fun _ ↦ isOpen_ball) hcov
    let eT := T.equivFin
    let M0 : ℕ := T.card
    let zc : Fin M0 → EuclideanSpace ℝ (Fin n) := fun i ↦ (eT.symm i : K).1
    let E : Fin M0 → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
      (K ∩ ball (zc i) rk) \ ⋃ (j : Fin M0) (_ : j < i), ball (zc j) rk
    have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
      (hKc.isClosed.measurableSet.inter isOpen_ball.measurableSet).diff
        (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ isOpen_ball.measurableSet)
    have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.disjoint_left.2 fun y (hyi : y ∈ E i) (hyj : y ∈ E j) ↦
          hyj.2 (mem_iUnion₂.mpr ⟨i, hlt, hyi.1.2⟩)
      · exact Set.disjoint_left.2 fun y (hyi : y ∈ E i) (hyj : y ∈ E j) ↦
          hyi.2 (mem_iUnion₂.mpr ⟨j, hgt, hyj.1.2⟩)
    have hE_union : (⋃ i : Fin M0, E i) = K := by
      refine Subset.antisymm (iUnion_subset fun i ↦ sdiff_subset.trans inter_subset_left) ?_
      intro y hy
      have hex : ∃ i : Fin M0, y ∈ ball (zc i) rk := by
        obtain ⟨z, hzT, hyz⟩ := mem_iUnion₂.mp (hT_cov hy)
        refine ⟨eT ⟨z, hzT⟩, ?_⟩
        simpa [zc] using hyz
      let i₀ : Fin M0 := ⟨Nat.find (show ∃ m : ℕ, ∃ hm : m < M0, y ∈ ball (zc ⟨m, hm⟩) rk from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩),
        (Nat.find_spec (show ∃ m : ℕ, ∃ hm : m < M0, y ∈ ball (zc ⟨m, hm⟩) rk from
          let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)).1⟩
      refine mem_iUnion.mpr ⟨i₀, ⟨hy, (Nat.find_spec
        (show ∃ m : ℕ, ∃ hm : m < M0, y ∈ ball (zc ⟨m, hm⟩) rk from
          let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩)).2⟩, ?_⟩
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      intro j hji hyj
      exact Nat.find_min (show ∃ m : ℕ, ∃ hm : m < M0, y ∈ ball (zc ⟨m, hm⟩) rk from
        let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩) hji ⟨j.2, hyj⟩
    have hE_diam : ∀ i, ∀ y₁ ∈ E i, ∀ y₂ ∈ E i, dist y₁ y₂ < 2 / ((k : ℝ) + 1) :=
      fun i y₁ hy₁ y₂ hy₂ ↦ by
        have h1 : dist y₁ (zc i) < rk := mem_ball.mp hy₁.1.2
        have h2 : dist y₂ (zc i) < rk := mem_ball.mp hy₂.1.2
        have htri := dist_triangle_right y₁ y₂ (zc i)
        have hrk2 : 2 * rk = 2 / ((k : ℝ) + 1) := by simp only [rk]; ring
        linarith
    let Ipos : Finset (Fin M0) := Finset.univ.filter fun i ↦ 0 < ν (E i)
    let eI := Ipos.equivFin
    let m' : ℕ := Ipos.card
    have hE_ne : ∀ j : Fin m', (E (eI.symm j).1).Nonempty := fun j ↦ by
      have hpos : 0 < ν (E (eI.symm j).1) := (Finset.mem_filter.mp (eI.symm j).2).2
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    let xpt : Fin m' → EuclideanSpace ℝ (Fin n) := fun j ↦ (hE_ne j).some
    have hxpt_E : ∀ j, xpt j ∈ E (eI.symm j).1 := fun j ↦ (hE_ne j).some_mem
    have hxpt_K : ∀ j, xpt j ∈ K := fun j ↦ (hxpt_E j).1.1
    have hxpt_inj : Function.Injective xpt := fun j₁ j₂ heq ↦ by
      by_contra hne
      have hne' : (eI.symm j₁).1 ≠ (eI.symm j₂).1 := fun h ↦
        hne (eI.symm.injective (Subtype.ext h))
      exact Set.disjoint_left.1 (hE_disj hne') (hxpt_E j₁) (heq ▸ hxpt_E j₂)
    let wt : Fin m' → ℝ := fun j ↦ (ν (E (eI.symm j).1)).toReal
    have hwt_pos : ∀ j, 0 < wt j := fun j ↦
      ENNReal.toReal_pos ((Finset.mem_filter.mp (eI.symm j).2).2).ne'
        (ne_top_of_le_ne_top hν_top (measure_mono (subset_univ _)))
    have hwt_coe : ∀ j, ENNReal.ofReal (wt j) = ν (E (eI.symm j).1) := fun j ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hν_top (measure_mono (subset_univ _)))
    obtain ⟨h_k, hh_conv, hh_cont, hh_fr, hh_np, hh_MA, hh_bar⟩ :=
      TauCeti.PDE.exists_discrete_mongeAmpere_solution hn hΩo hΩc hΩb hc hG hν_fr hxpt_inj
        (fun j ↦ hK_sub (hxpt_K j)) hwt_pos hd_K_pos
        (fun j p hp ↦ hK_dist (xpt j) (hxpt_K j) p hp)
    let ν_k : Measure (EuclideanSpace ℝ (Fin n)) :=
      ∑ j : Fin m', ENNReal.ofReal (wt j) • Measure.dirac (xpt j)
    have hνk_eval : ∀ s : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet s →
        ν_k s = ∑ j : Fin m', if xpt j ∈ s then ν (E (eI.symm j).1) else 0 := fun s hs ↦ by
      simp only [ν_k, sum_apply, smul_apply, Measure.dirac_apply' _ hs,
        smul_eq_mul, indicator, Pi.one_apply, mul_ite, mul_one, mul_zero, hwt_coe]
    have hν_total : ∑ j : Fin m', ν (E (eI.symm j).1) = ν univ := by
      have h1 : ∑ j : Fin m', ν (E (eI.symm j).1) = ∑ i ∈ Ipos, ν (E i) := by
        rw [← Finset.sum_attach Ipos]
        exact Equiv.sum_comp eI.symm (fun i : Ipos ↦ ν (E i.1))
      have h2 : ∑ i ∈ Ipos, ν (E i) = ∑ i : Fin M0, ν (E i) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ 0 < ν (E i)) Finset.univ)]
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          nonpos_iff_eq_zero] at hi
        exact hi
      have h3 : ∑ i : Fin M0, ν (E i) = ν K := by
        rw [← hE_union, measure_iUnion hE_disj hE_meas, tsum_fintype]
      have h4 : ν K = ν univ := by
        have := measure_inter_add_sdiff (μ := ν) univ hKc.isClosed.measurableSet
        rw [univ_inter, ← compl_eq_univ_sdiff, hν_compl, add_zero] at this
        exact this
      rw [h1, h2, h3, h4]
    refine ⟨h_k, ν_k, hh_conv, hh_cont, hh_fr, hh_np, hh_MA, ?_, hh_bar, ?_, ?_⟩
    · rw [hνk_eval Ω hΩo.measurableSet]
      simp only [fun j ↦ hK_sub (hxpt_K j), ite_true]
      exact hν_total
    · intro F U hFm _ hball
      rw [hνk_eval F hFm]
      let J : Finset (Fin m') := Finset.univ.filter fun j ↦ xpt j ∈ F
      rw [← Finset.sum_filter]
      have hdisjJ : PairwiseDisjoint (J : Set (Fin m')) (fun j ↦ E (eI.symm j).1) :=
        fun j₁ _ j₂ _ hne ↦ hE_disj fun heq ↦ hne (eI.symm.injective (Subtype.ext heq))
      rw [← measure_biUnion_finset hdisjJ (fun j _ ↦ hE_meas _)]
      refine measure_mono (iUnion₂_subset fun j hj y hy ↦ ?_)
      have hxF : xpt j ∈ F := (Finset.mem_filter.mp hj).2
      exact hball (xpt j) hxF (mem_ball.mpr (hE_diam _ y hy (xpt j) (hxpt_E j)))
    · intro F U _ hUm hball
      rw [hνk_eval U hUm]
      have hFK : ν F = ν (F ∩ K) := by
        have h0 : ν (F \ K) = 0 := measure_mono_null (fun y hy ↦ hy.2) hν_compl
        rw [← measure_inter_add_sdiff F hKc.isClosed.measurableSet, h0, add_zero]
      have hsub : F ∩ K ⊆ (⋃ j ∈ Finset.univ.filter (fun j ↦ xpt j ∈ U), E (eI.symm j).1) ∪
          ⋃ i ∈ Finset.univ.filter (fun i : Fin M0 ↦ ν (E i) = 0), E i := by
        rintro y ⟨hyF, hyK⟩
        rw [← hE_union] at hyK
        obtain ⟨i, hyi⟩ := mem_iUnion.mp hyK
        by_cases h0 : ν (E i) = 0
        · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, hyi⟩)
        · have hiP : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_iff_ne_zero.mpr h0⟩
          set j : Fin m' := eI ⟨i, hiP⟩
          have hj_eq : (eI.symm j).1 = i := congrArg Subtype.val (eI.symm_apply_apply ⟨i, hiP⟩)
          have hyj : y ∈ E (eI.symm j).1 := hj_eq.symm ▸ hyi
          have hxU : xpt j ∈ U := hball y hyF (mem_ball.mpr (hE_diam _ (xpt j) (hxpt_E j) y hyj))
          exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩, hyj⟩)
      have hnull_zero : ν (⋃ i ∈ Finset.univ.filter (fun i : Fin M0 ↦ ν (E i) = 0), E i) = 0 :=
        measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr
          fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hdisjU : PairwiseDisjoint ((Finset.univ.filter fun j ↦ xpt j ∈ U) : Set (Fin m'))
          (fun j ↦ E (eI.symm j).1) :=
        fun j₁ _ j₂ _ hne ↦ hE_disj fun heq ↦ hne (eI.symm.injective (Subtype.ext heq))
      calc ν F = ν (F ∩ K) := hFK
        _ ≤ ν ((⋃ j ∈ Finset.univ.filter (fun j ↦ xpt j ∈ U), E (eI.symm j).1) ∪
              ⋃ i ∈ Finset.univ.filter (fun i : Fin M0 ↦ ν (E i) = 0), E i) := measure_mono hsub
        _ ≤ ν (⋃ j ∈ Finset.univ.filter (fun j ↦ xpt j ∈ U), E (eI.symm j).1) +
              ν (⋃ i ∈ Finset.univ.filter (fun i : Fin M0 ↦ ν (E i) = 0), E i) :=
            measure_union_le _ _
        _ = ∑ j ∈ Finset.univ.filter (fun j ↦ xpt j ∈ U), ν (E (eI.symm j).1) := by
            rw [hnull_zero, add_zero,
              measure_biUnion_finset hdisjU (fun j _ ↦ hE_meas _)]
        _ = ∑ j : Fin m', if xpt j ∈ U then ν (E (eI.symm j).1) else 0 := Finset.sum_filter _ _
  choose hk νk hkc hkcont hkfr hknp hkMA hktot hkbar hνk_ub hνk_lb using hex_approx
  -- Uniform lower bound `-M₀ ≤ hk k ≤ 0` from the Aleksandrov maximum principle.
  have hB_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set D_S := diam Ω
  set C_abp : ℝ := (2 : ℝ) ^ (n + 1) * (D_S ^ (n - 1) * D_S) * (ν univ).toReal /
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  set M₀ : ℝ := (max C_abp 0) ^ ((n : ℝ)⁻¹)
  have hM₀_nn : 0 ≤ M₀ := Real.rpow_nonneg (le_max_right _ _) _
  have hk_lb : ∀ k, ∀ y ∈ closure Ω, -M₀ ≤ hk k y := fun k y hy ↦ by
    by_cases hyS : y ∈ Ω
    · have habp := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure volume
        hΩo hΩb ((hkc k).subset subset_closure hΩc) (hkcont k)
        (fun z hz ↦ (hkfr k z hz).ge) hyS
      rw [finrank_euclideanSpace_fin, hkMA k, hktot k] at habp
      have hinf_le : infDist y Ωᶜ ≤ D_S := by
        obtain ⟨z, hz_fr⟩ := TauCeti.PDE.exists_ray_mem_frontier hΩo hΩb hΩc hyS
          (show EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ≠ 0 from fun h0 ↦ by
            have : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) :
              EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
            simp at this)
        have hz_c : y + z • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈ Ωᶜ :=
          fun hmem ↦ hz_fr.2.1.2 (hΩo.interior_eq.symm ▸ hmem)
        have h1 := infDist_le_dist_of_mem (x := y) hz_c
        have h2 := dist_le_diam_of_mem hΩb.closure (subset_closure hyS)
          (frontier_subset_closure hz_fr.2.1)
        rw [diam_closure] at h2
        exact h1.trans h2
      have hge0 : 0 ≤ -hk k y := by linarith [hknp k y hy]
      have htoReal : (-hk k y) ^ n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤
          (2 : ℝ) ^ (n + 1) * (D_S ^ (n - 1) * D_S) * (ν univ).toReal := by
        have hrhs_ne_top : (2 : ℝ≥0∞) ^ (n + 1) *
            ENNReal.ofReal (D_S ^ (n - 1) * infDist y Ωᶜ) * ν univ ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
            ENNReal.ofReal_ne_top) hν_top
        have htr := ENNReal.toReal_mono hrhs_ne_top habp
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hge0,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _)
            infDist_nonneg)] at htr
        have hmono_inf : (2 : ℝ) ^ (n + 1) * (D_S ^ (n - 1) * infDist y Ωᶜ) * (ν univ).toReal ≤
            (2 : ℝ) ^ (n + 1) * (D_S ^ (n - 1) * D_S) * (ν univ).toReal := by
          gcongr
        exact htr.trans hmono_inf
      have hpow_le : (-hk k y) ^ n ≤ max C_abp 0 := by
        have h1 : (-hk k y) ^ n ≤ C_abp := by
          rw [show C_abp = (2 : ℝ) ^ (n + 1) * (D_S ^ (n - 1) * D_S) * (ν univ).toReal /
            (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal from rfl,
            le_div_iff₀ hB_pos]
          exact htoReal
        exact h1.trans (le_max_left _ _)
      have hle_M₀ : -hk k y ≤ M₀ := by
        have h1 := Real.rpow_le_rpow (pow_nonneg hge0 n) hpow_le
          (show 0 ≤ (n : ℝ)⁻¹ by positivity)
        rwa [Real.pow_rpow_inv_natCast hge0 (by omega)] at h1
      linarith
    · have hy_fr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyS⟩
      rw [hkfr k y hy_fr]; linarith
  -- Extract a pointwise convergent subsequence on a countable dense subset of `Ω`.
  have _ : Nonempty Ω := hΩ_ne.to_subtype
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ (TopologicalSpace.denseSeq Ω j : _)
  have hd_mem : ∀ j, d j ∈ Ω := fun j ↦ (TopologicalSpace.denseSeq Ω j).2
  have hd_dense : ∀ x ∈ Ω, ∀ δ > 0, ∃ j, dist (d j) x < δ := fun x hx δ hδ ↦ by
    let U : Set Ω := {z : Ω | dist (z : EuclideanSpace ℝ (Fin n)) x < δ}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq Ω).exists_mem_open hU_open
      ⟨⟨x, hx⟩, by simpa [U] using hδ⟩
    exact ⟨j, hj⟩
  have hpi_comp : IsCompact (Set.pi Set.univ fun _ : ℕ ↦ Icc (-M₀) (0 : ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨L, -, φ, hφ_mono, hφ_tend⟩ := hpi_comp.isSeqCompact
    (x := fun k j ↦ hk k (d j))
    (fun k j _ ↦ ⟨hk_lb k (d j) (subset_closure (hd_mem j)),
      hknp k (d j) (subset_closure (hd_mem j))⟩)
  have hφ_pt_d : ∀ j, Tendsto (fun m ↦ hk (φ m) (d j)) atTop (𝓝 (L j)) :=
    fun j ↦ (tendsto_pi_nhds.mp hφ_tend) j
  -- Upgrade to pointwise convergence on all of `Ω` via uniform local Lipschitzness.
  have hφ_cauchy : ∀ x ∈ Ω, CauchySeq (fun m ↦ hk (φ m) x) := fun x hx ↦ by
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩo x hx
    set r : ℝ := R / 5
    have hr_pos : 0 < r := by positivity
    have hball4 : closedBall x (4 * r) ⊆ Ω := fun z hz ↦ by
      apply hR_sub; rw [mem_ball]; rw [mem_closedBall] at hz
      have hr_eq : r = R / 5 := rfl; linarith
    set Lip : ℝ := (0 - (-M₀)) / (2 * r)
    have hLip_nn : 0 ≤ Lip := div_nonneg (by linarith) (by positivity)
    have h4eq : 2 * (2 * r) = 4 * r := by ring
    have hlip : ∀ m, ∀ y ∈ closedBall x (2 * r), ∀ z ∈ closedBall x (2 * r),
        |hk (φ m) y - hk (φ m) z| ≤ Lip * ‖y - z‖ := fun m ↦
      TauCeti.PDE.convexOn_lipschitz_on_closedBall ((hkc (φ m)).subset subset_closure hΩc)
        (r := 2 * r) (by positivity) (by simpa [h4eq] using hball4)
        (fun z hz ↦ ⟨hk_lb (φ m) z (subset_closure (hball4 (by simpa [h4eq] using hz))),
          hknp (φ m) z (subset_closure (hball4 (by simpa [h4eq] using hz)))⟩)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set δ : ℝ := min r (ε / (3 * (Lip + 1)))
    have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
    have hLδ_lt : Lip * δ < ε / 3 := by
      have h1 : δ ≤ ε / (3 * (Lip + 1)) := min_le_right _ _
      have h2 : Lip * δ ≤ Lip * (ε / (3 * (Lip + 1))) := mul_le_mul_of_nonneg_left h1 hLip_nn
      have h3 : Lip * (ε / (3 * (Lip + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact lt_of_le_of_lt h2 h3
    obtain ⟨j, hj⟩ := hd_dense x hx δ hδ_pos
    have hdj_ball : d j ∈ closedBall x (2 * r) := by
      rw [mem_closedBall]; linarith [min_le_left r (ε / (3 * (Lip + 1)))]
    have hx_ball : x ∈ closedBall x (2 * r) := mem_closedBall_self (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hφ_pt_d j).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |hk (φ m₁) x - hk (φ m₁) (d j)| < ε / 3 := by
      have := hlip m₁ x hx_ball (d j) hdj_ball
      have hn1 : ‖x - d j‖ < δ := by rwa [← dist_eq_norm, dist_comm]
      have := mul_le_mul_of_nonneg_left hn1.le hLip_nn
      linarith
    have h2 : |hk (φ m₂) (d j) - hk (φ m₂) x| < ε / 3 := by
      have := hlip m₂ (d j) hdj_ball x hx_ball
      have hn2 : ‖d j - x‖ < δ := by rwa [← dist_eq_norm]
      have := mul_le_mul_of_nonneg_left hn2.le hLip_nn
      linarith
    have h3 : |hk (φ m₁) (d j) - hk (φ m₂) (d j)| < ε / 3 := by
      simpa [Real.dist_eq] using hN m₁ hm₁ m₂ hm₂
    have htri := abs_sub_le (hk (φ m₁) x) (hk (φ m₁) (d j)) (hk (φ m₂) x)
    have htri2 := abs_sub_le (hk (φ m₁) (d j)) (hk (φ m₂) (d j)) (hk (φ m₂) x)
    linarith
  let h_K : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if x ∈ Ω then limUnder atTop (fun m ↦ hk (φ m) x) else 0
  have hhK_pt : ∀ x ∈ Ω, Tendsto (fun m ↦ hk (φ m) x) atTop (𝓝 (h_K x)) := fun x hx ↦ by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hφ_cauchy x hx)
    simp only [h_K, hx, ite_true]
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hhK_fr : ∀ z ∈ frontier Ω, h_K z = 0 := fun z hz ↦ by
    have hns : z ∉ Ω := fun hm ↦ hz.2 (hΩo.interior_eq.symm ▸ hm)
    simp [h_K, hns]
  have hhK_np : ∀ y ∈ closure Ω, h_K y ≤ 0 := fun y hy ↦ by
    by_cases hyS : y ∈ Ω
    · exact le_of_tendsto (hhK_pt y hyS) (Eventually.of_forall fun m ↦ hknp (φ m) y hy)
    · simp [h_K, hyS]
  have hhK_bar : ∀ p ∈ frontier Ω, ∀ y ∈ closure Ω,
      -(M₀ / ((c / 2) * d_K ^ 2)) * G * ‖y - p‖ ≤ h_K y := fun p hp y hy ↦ by
    by_cases hyS : y ∈ Ω
    · exact ge_of_tendsto (hhK_pt y hyS)
        (Eventually.of_forall fun m ↦ hkbar (φ m) M₀ hM₀_nn (hk_lb (φ m)) p hp y hy)
    · simp only [h_K, hyS, ite_false]
      have hnn : 0 ≤ (M₀ / ((c / 2) * d_K ^ 2)) * G * ‖y - p‖ := by positivity
      linarith
  have hhK_conv_Ω : ConvexOn ℝ Ω h_K :=
    TauCeti.convexOn_of_tendsto
      (Eventually.of_forall fun m ↦ (hkc (φ m)).subset subset_closure hΩc) hhK_pt
  have hhK_cont : ContinuousOn h_K (closure Ω) := fun p hp ↦ by
    by_cases hpS : p ∈ Ω
    · exact ((hhK_conv_Ω.continuousOn hΩo).continuousAt (hΩo.mem_nhds hpS)).continuousWithinAt
    · have hp_fr : p ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hp, hpS⟩
      rw [ContinuousWithinAt, hhK_fr p hp_fr]
      have hlim_lo : Tendsto (fun y ↦ -(M₀ / ((c / 2) * d_K ^ 2)) * G * ‖y - p‖)
          (𝓝[closure Ω] p) (𝓝 0) := by
        have hc_f : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            -(M₀ / ((c / 2) * d_K ^ 2)) * G * ‖y - p‖) := by fun_prop
        simpa using (hc_f.continuousWithinAt (s := closure Ω) (x := p)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy; exact hhK_bar p hp_fr y hy
      · filter_upwards [self_mem_nhdsWithin] with y hy; exact hhK_np y hy
  have hhK_conv_cl : ConvexOn ℝ (closure Ω) h_K := by
    refine ⟨hΩc.closure, fun x hx y hy a b ha hb hab ↦ ?_⟩
    obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
    have hcomb_lim := (hsx_lim.const_smul a).add (hsy_lim.const_smul b)
    have hzu := (hhK_cont.continuousWithinAt (hΩc.closure hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcomb_lim
        (Eventually.of_forall fun k ↦ subset_closure (hΩc (hsx_mem k) (hsy_mem k) ha hb hab)))
    have hxu := (hhK_cont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
    have hyu := (hhK_cont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
        (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
    exact le_of_tendsto_of_tendsto hzu ((hxu.const_mul a).add (hyu.const_mul b))
      (Eventually.of_forall fun k ↦ hhK_conv_Ω.2 (hsx_mem k) (hsy_mem k) ha hb hab)
  have hhK_tend : TendstoLocallyUniformlyOn (fun m ↦ hk (φ m)) h_K atTop Ω :=
    TauCeti.PDE.tendstoLocallyUniformlyOn_of_pointwise_convexOn_bdd hΩo
      (fun m ↦ (hkc (φ m)).subset subset_closure hΩc)
      (fun m z hz ↦ ⟨hk_lb (φ m) z (subset_closure hz), hknp (φ m) z (subset_closure hz)⟩)
      hhK_pt
  -- Prove `MA(h_K) = ν` via weak convergence on open sets.
  set μh := TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (h_K y : EReal) else ⊤)
  have hμh_le_ν_open : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ Ω → μh U ≤ ν U :=
    fun U hUo hUS ↦ by
      rcases U.eq_empty_or_nonempty with rfl | _
      · simp
      let W : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
        fun j ↦ U ∩ {y | 1 / ((j : ℝ) + 1) < infDist y Uᶜ}
      have hW_mono : Monotone W := fun j₁ j₂ hj y hy ↦
        ⟨hy.1, lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (show (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hj 1)) hy.2⟩
      have hW_open : ∀ j, IsOpen (W j) := fun j ↦
        hUo.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ))
      have hW_union : (⋃ j, W j) = U := by
        refine Subset.antisymm (iUnion_subset fun j ↦ inter_subset_left) fun y hy ↦ ?_
        have hUc_ne : Uᶜ.Nonempty := nonempty_compl.2 fun hUuniv ↦
          NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) (hUuniv ▸ hΩb.subset hUS)
        have hd_pos : 0 < infDist y Uᶜ :=
          (hUo.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h ↦ h hy)
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd_pos
        exact mem_iUnion.mpr ⟨j, hy, hj⟩
      rw [← hW_union, hW_mono.measure_iUnion]
      refine iSup_le fun j ↦ ?_
      have hWcl_sub : closure (W j) ⊆ U := fun y hy ↦ by
        by_contra hyU
        have h1 : 1 / ((j : ℝ) + 1) ≤ infDist y Uᶜ :=
          closure_lt_subset_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
            (closure_mono inter_subset_right hy)
        rw [infDist_zero_of_mem hyU] at h1
        have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith
      have hWcl_comp : IsCompact (closure (W j)) :=
        (hΩb.subset (inter_subset_left.trans hUS)).isCompact_closure
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hWcl_comp.exists_cthickening_subset_open hUo hWcl_sub
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
      have hliminf := TauCeti.mongeAmpereMeasure_le_liminf (μ := volume) (ν := volume)
        Measure.AbsolutelyContinuous.rfl hΩo
        (Eventually.of_forall fun m ↦ (hkc (φ m)).subset subset_closure hΩc)
        hhK_tend (hW_open j) (inter_subset_left.trans hUS)
      have hle_ev : ∀ᶠ m in atTop,
          TauCeti.mongeAmpereMeasure volume
            (fun y ↦ if y ∈ Ω then (hk (φ m) y : EReal) else ⊤) (W j) ≤ ν U := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [hkMA (φ m)]
        refine (measure_mono subset_closure).trans (hνk_ub (φ m) (closure (W j)) U
          isClosed_closure.measurableSet hUo.measurableSet fun y hy z hz ↦ ?_)
        apply hδ_sub
        refine mem_cthickening_of_dist_le z y δ (closure (W j)) hy ?_
        have h1 : dist z y < 2 / ((φ m : ℝ) + 1) := mem_ball.mp hz
        have hφ_ge : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
        have h2 : 2 / ((φ m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h3 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
          nlinarith
        linarith
      refine hliminf.trans (liminf_le_of_le (by isBoundedDefault) fun c' hc' ↦ ?_)
      obtain ⟨m, hcm, hmle⟩ := (hc'.and hle_ev).exists
      exact hcm.trans (hW_union.symm ▸ hmle)
  have hν_le_μh_open : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ Ω → ν U ≤ μh U :=
    fun U hUo hUS ↦ by
      have hU_ne_top : ν U ≠ ⊤ := ne_top_of_le_ne_top hν_top (measure_mono (subset_univ U))
      rw [hUo.measurableSet.measure_eq_iSup_isCompact_of_ne_top hU_ne_top]
      refine iSup₂_le fun F hFU ↦ iSup_le fun hFc ↦ ?_
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hFc.exists_cthickening_subset_open hUo hFU
      set F' : Set (EuclideanSpace ℝ (Fin n)) := cthickening (δ / 2) F
      have hF'_sub : F' ⊆ U := (cthickening_mono (by linarith) F).trans hδ_sub
      have hF'_comp : IsCompact F' :=
        (hΩb.subset (hF'_sub.trans hUS)).isCompact_closure.of_isClosed_subset isClosed_cthickening
          subset_closure
      obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
      have hlimsup := TauCeti.limsup_mongeAmpereMeasure_le (μ := volume) (ν := volume)
        Measure.AbsolutelyContinuous.rfl hΩo
        (Eventually.of_forall fun m ↦ (hkc (φ m)).subset subset_closure hΩc)
        hhK_tend hF'_comp (hF'_sub.trans hUS)
      have hle_ev : ∀ᶠ m in atTop,
          ν F ≤ TauCeti.mongeAmpereMeasure volume
            (fun y ↦ if y ∈ Ω then (hk (φ m) y : EReal) else ⊤) F' := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [hkMA (φ m)]
        refine hνk_lb (φ m) F F' hFc.isClosed.measurableSet isClosed_cthickening.measurableSet
          fun y hy z hz ↦ ?_
        refine mem_cthickening_of_dist_le z y (δ / 2) F hy ?_
        have h1 : dist z y < 2 / ((φ m : ℝ) + 1) := mem_ball.mp hz
        have hφ_ge : (N : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
        have h2 : 2 / ((φ m : ℝ) + 1) < δ / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have h3 : 4 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
          nlinarith
        linarith
      exact (le_limsup_of_frequently_le hle_ev.frequently (by isBoundedDefault)).trans
        (hlimsup.trans (measure_mono hF'_sub))
  have hμh_compl : μh Ωᶜ = 0 := TauCeti.PDE.mongeAmpereMeasure_ite_compl hΩo hhK_conv_Ω
  have hν_Ω_compl : ν Ωᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hK_sub) hν_compl
  have hμh_fin : IsFiniteMeasure μh := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    have huniv : μh univ = μh Ω := by
      have h1 := measure_inter_add_sdiff (μ := μh) univ hΩo.measurableSet
      rw [univ_inter, ← compl_eq_univ_sdiff, hμh_compl, add_zero] at h1
      exact h1.symm
    rw [huniv]
    exact ne_top_of_le_ne_top hν_top
      ((hμh_le_ν_open Ω hΩo Subset.rfl).trans (measure_mono (subset_univ Ω)))
  refine ⟨h_K, hhK_conv_cl, hhK_cont, hhK_fr, hhK_np, ?_⟩
  exact TauCeti.PDE.measure_eq_of_eq_on_open_subset hΩo hμh_compl hν_Ω_compl
    (fun U hUo hUS ↦ le_antisymm (hμh_le_ν_open U hUo hUS) (hν_le_μh_open U hUo hUS))

/-! ### General finite Borel measures and uniformly convex domains -/

/-- **Aleksandrov Dirichlet existence for arbitrary finite Borel measures.**
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be a bounded open convex domain admitting uniform quadratic outer
supporting hyperplanes at every boundary point, and let `ν` be any finite Borel measure supported
on `Ω` (`ν Ωᶜ = 0`, `ν univ ≠ ⊤`). Then there exists a convex function `h ∈ C(closure Ω)` vanishing
on `frontier Ω`, nonpositive on `closure Ω`, and satisfying `MA(h) = ν`. -/
public theorem exists_aleksandrov_dirichlet_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {c G : ℝ} (hc : 0 < c) (hG : 0 ≤ G)
    {ν_fr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hν_fr : ∀ p ∈ frontier Ω, ‖ν_fr p‖ ≤ G ∧
      ∀ y ∈ closure Ω, ⟪ν_fr p, y - p⟫_ℝ ≤ -(c / 2) * ‖y - p‖ ^ 2)
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν_compl : ν Ωᶜ = 0) (hν_top : ν univ ≠ ⊤) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure Ω) h ∧
      ContinuousOn h (closure Ω) ∧
      (∀ z ∈ frontier Ω, h z = 0) ∧
      (∀ y ∈ closure Ω, h y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (h y : EReal) else ⊤) = ν := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have _ : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν_top⟩
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · refine ⟨fun _ ↦ 0, convexOn_const 0 hΩc.closure, continuousOn_const, fun _ _ ↦ rfl,
      fun _ _ ↦ le_rfl, ?_⟩
    rw [TauCeti.mongeAmpereMeasure_ite_const volume 0]
    ext s _
    simp only [FunLike.coe_zero, Pi.zero_apply]
    have h0 : ν univ = 0 := by simpa using hν_compl
    exact (measure_mono_null (subset_univ s) h0).symm
  -- Compact exhaustion `K m := {x ∈ closure Ω | 1 / (m + 1) ≤ infDist x Ωᶜ} ⊆ Ω`.
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ closure Ω ∩ {x | 1 / ((m : ℝ) + 1) ≤ infDist x Ωᶜ}
  have hK_closed : ∀ m, IsClosed (K m) := fun m ↦
    isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ))
  have hK_comp : ∀ m, IsCompact (K m) := fun m ↦
    hΩb.isCompact_closure.of_isClosed_subset (hK_closed m) inter_subset_left
  have hK_sub : ∀ m, K m ⊆ Ω := fun m x hx ↦ by
    by_contra hxΩ
    have h0 : infDist x Ωᶜ = 0 := infDist_zero_of_mem hxΩ
    have h1 : 1 / ((m : ℝ) + 1) ≤ 0 := h0 ▸ hx.2
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hK_mono : Monotone K := fun m₁ m₂ hm x hx ↦
    ⟨hx.1, (one_div_le_one_div_of_le (show (0 : ℝ) < (m₁ : ℝ) + 1 by positivity)
      (show (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hm 1)).trans hx.2⟩
  -- Solve `MA(h_m) = ν.restrict (K m)` for every `m`.
  have hex_hm : ∀ m : ℕ, ∃ hm : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure Ω) hm ∧
      ContinuousOn hm (closure Ω) ∧
      (∀ z ∈ frontier Ω, hm z = 0) ∧
      (∀ y ∈ closure Ω, hm y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (hm y : EReal) else ⊤) =
        ν.restrict (K m) := fun m ↦ by
    have hcompl : (ν.restrict (K m)) (K m)ᶜ = 0 := by
      rw [Measure.restrict_apply (hK_comp m).isClosed.isOpen_compl.measurableSet,
        compl_inter_self, measure_empty]
    have hfin : (ν.restrict (K m)) univ ≠ ⊤ :=
      ne_top_of_le_ne_top hν_top (Measure.restrict_apply_le (K m) univ)
    exact exists_aleksandrov_dirichlet_zero_of_compact_support hn hΩo hΩc hΩb
      (hK_comp m) (hK_sub m) hc hG hν_fr hcompl hfin
  choose hm hmc hmcont hmfr hmnp hmMA using hex_hm
  -- Antitonicity `hm m₂ ≤ hm m₁` for `m₁ ≤ m₂` via the comparison principle.
  have hhm_anti : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ x ∈ closure Ω, hm m₂ x ≤ hm m₁ x :=
    fun m₁ m₂ hle x hx ↦ by
      by_cases hxΩ : x ∈ Ω
      · refine TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb
          ((hmc m₁).subset subset_closure hΩc) ((hmc m₂).subset subset_closure hΩc)
          (hmcont m₁) (hmcont m₂) ?_ ?_ hxΩ
        · rw [hmMA m₁, hmMA m₂]
          exact Measure.restrict_mono (hK_mono hle) le_rfl
        · intro z hz; rw [hmfr m₁ z hz, hmfr m₂ z hz]
      · have hx_fr : x ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩
        rw [hmfr m₁ x hx_fr, hmfr m₂ x hx_fr]
  -- Uniform `C^{0, 1/n}` boundary modulus and global lower bound via Aleksandrov maximum principle.
  have hB_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set D := diam Ω
  set C₀ : ℝ := (2 : ℝ) ^ (n + 1) * D ^ (n - 1) * (ν univ).toReal /
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hC₀_nn : 0 ≤ C₀ := by
    have hD_nn : 0 ≤ D := diam_nonneg
    positivity
  have hhm_mod : ∀ m, ∀ y ∈ closure Ω, -(C₀ * infDist y Ωᶜ) ^ ((n : ℝ)⁻¹) ≤ hm m y :=
    fun m y hy ↦ by
      by_cases hyΩ : y ∈ Ω
      · have habp := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure volume
          hΩo hΩb ((hmc m).subset subset_closure hΩc) (hmcont m)
          (fun z hz ↦ (hmfr m z hz).ge) hyΩ
        rw [finrank_euclideanSpace_fin, hmMA m] at habp
        have hmass : (ν.restrict (K m)) Ω ≤ ν univ :=
          (Measure.restrict_apply_le (K m) Ω).trans (measure_mono (subset_univ Ω))
        have habp' : ENNReal.ofReal (-hm m y) ^ n *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
            (2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal (D ^ (n - 1) * infDist y Ωᶜ) * ν univ :=
          habp.trans (mul_le_mul_right hmass _)
        have hrhs_ne_top : (2 : ℝ≥0∞) ^ (n + 1) *
            ENNReal.ofReal (D ^ (n - 1) * infDist y Ωᶜ) * ν univ ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
            ENNReal.ofReal_ne_top) hν_top
        have hge0 : 0 ≤ -hm m y := by linarith [hmnp m y hy]
        have htr := ENNReal.toReal_mono hrhs_ne_top habp'
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hge0,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _)
            infDist_nonneg)] at htr
        have hpow_le : (-hm m y) ^ n ≤ C₀ * infDist y Ωᶜ := by
          have hCeq : C₀ * infDist y Ωᶜ =
              (2 : ℝ) ^ (n + 1) * (D ^ (n - 1) * infDist y Ωᶜ) * (ν univ).toReal /
                (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
            simp only [C₀]; ring
          rw [hCeq, le_div_iff₀ hB_pos]
          exact htr
        have hle := Real.rpow_le_rpow (pow_nonneg hge0 n) hpow_le
          (show 0 ≤ (n : ℝ)⁻¹ by positivity)
        rw [Real.pow_rpow_inv_natCast hge0 (by omega)] at hle
        linarith
      · have hy_fr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
        rw [hmfr m y hy_fr, infDist_zero_of_mem hyΩ, mul_zero, Real.zero_rpow (by positivity),
          neg_zero]
  set M_lb : ℝ := (C₀ * D) ^ ((n : ℝ)⁻¹)
  have hhm_lb : ∀ m, ∀ y ∈ closure Ω, -M_lb ≤ hm m y := fun m y hy ↦ by
    have hinf_le : infDist y Ωᶜ ≤ D := by
      by_cases hyΩ : y ∈ Ω
      · obtain ⟨z, hz_fr⟩ := TauCeti.PDE.exists_ray_mem_frontier hΩo hΩb hΩc hyΩ
          (show EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ≠ 0 from fun h0 ↦ by
            have : (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) :
              EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
            simp at this)
        have hz_c : y + z • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) ∈ Ωᶜ :=
          fun hmem ↦ hz_fr.2.1.2 (hΩo.interior_eq.symm ▸ hmem)
        have h1 := infDist_le_dist_of_mem (x := y) hz_c
        have h2 := dist_le_diam_of_mem hΩb.closure (subset_closure hyΩ)
          (frontier_subset_closure hz_fr.2.1)
        rw [diam_closure] at h2
        exact h1.trans h2
      · rw [infDist_zero_of_mem hyΩ]; exact diam_nonneg
    have h1 : (C₀ * infDist y Ωᶜ) ^ ((n : ℝ)⁻¹) ≤ M_lb :=
      Real.rpow_le_rpow (mul_nonneg hC₀_nn infDist_nonneg)
        (mul_le_mul_of_nonneg_left hinf_le hC₀_nn) (by positivity)
    linarith [hhm_mod m y hy]
  -- Pointwise limit `h x := ⨅ m, hm m x`.
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⨅ m : ℕ, hm m x
  have hh_pt : ∀ x ∈ closure Ω, Tendsto (fun m ↦ hm m x) atTop (𝓝 (h x)) := fun x hx ↦
    tendsto_atTop_ciInf (fun _ _ hle ↦ hhm_anti _ _ hle x hx)
      ⟨-M_lb, by rintro _ ⟨m, rfl⟩; exact hhm_lb m x hx⟩
  have hh_np : ∀ y ∈ closure Ω, h y ≤ 0 := fun y hy ↦
    le_of_tendsto (hh_pt y hy) (Eventually.of_forall fun m ↦ hmnp m y hy)
  have hh_mod : ∀ y ∈ closure Ω, -(C₀ * infDist y Ωᶜ) ^ ((n : ℝ)⁻¹) ≤ h y := fun y hy ↦
    ge_of_tendsto (hh_pt y hy) (Eventually.of_forall fun m ↦ hhm_mod m y hy)
  have hh_fr : ∀ z ∈ frontier Ω, h z = 0 := fun z hz ↦ by
    have hzΩ : z ∉ Ω := fun hmem ↦ hz.2 (hΩo.interior_eq.symm ▸ hmem)
    have hlo := hh_mod z (frontier_subset_closure hz)
    rw [infDist_zero_of_mem hzΩ, mul_zero, Real.zero_rpow (by positivity), neg_zero] at hlo
    exact le_antisymm (hh_np z (frontier_subset_closure hz)) hlo
  have hh_conv_cl : ConvexOn ℝ (closure Ω) h :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall hmc) hh_pt
  have hh_conv_Ω : ConvexOn ℝ Ω h := hh_conv_cl.subset subset_closure hΩc
  have hh_cont : ContinuousOn h (closure Ω) := fun p hp ↦ by
    by_cases hpΩ : p ∈ Ω
    · exact ((hh_conv_Ω.continuousOn hΩo).continuousAt (hΩo.mem_nhds hpΩ)).continuousWithinAt
    · have hp_fr : p ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hp, hpΩ⟩
      rw [ContinuousWithinAt, hh_fr p hp_fr]
      have hmod_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
          -(C₀ * infDist y Ωᶜ) ^ ((n : ℝ)⁻¹)) :=
        ((continuous_const.mul (Metric.continuous_infDist_pt Ωᶜ)).rpow_const
          (fun _ ↦ Or.inr (by positivity))).neg
      have hlim_lo : Tendsto (fun y ↦ -(C₀ * infDist y Ωᶜ) ^ ((n : ℝ)⁻¹))
          (𝓝[closure Ω] p) (𝓝 0) := by
        have hval : -(C₀ * infDist p Ωᶜ) ^ ((n : ℝ)⁻¹) = 0 := by
          rw [infDist_zero_of_mem hpΩ, mul_zero, Real.zero_rpow (by positivity), neg_zero]
        simpa [hval] using (hmod_cont.continuousWithinAt (s := closure Ω) (x := p)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy; exact hh_mod y hy
      · filter_upwards [self_mem_nhdsWithin] with y hy; exact hh_np y hy
  -- Locally uniform convergence `hm → h` on `Ω`.
  have hh_tend : TendstoLocallyUniformlyOn hm h atTop Ω :=
    TauCeti.PDE.tendstoLocallyUniformlyOn_of_pointwise_convexOn_bdd hΩo
      (fun m ↦ (hmc m).subset subset_closure hΩc)
      (fun m z hz ↦ ⟨hhm_lb m z (subset_closure hz), hmnp m z (subset_closure hz)⟩)
      (fun z hz ↦ hh_pt z (subset_closure hz))
  -- Exact measure identity `MA(h) = ν`.
  set μh := TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤)
  have hμh_le_ν : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ Ω → μh U ≤ ν U :=
    fun U hUo hUΩ ↦ by
      have hliminf := TauCeti.mongeAmpereMeasure_le_liminf (μ := volume) (ν := volume)
        Measure.AbsolutelyContinuous.rfl hΩo
        (Eventually.of_forall fun m ↦ (hmc m).subset subset_closure hΩc) hh_tend hUo hUΩ
      refine hliminf.trans (liminf_le_of_le (by isBoundedDefault) fun c' hc' ↦ ?_)
      obtain ⟨m, hcm⟩ := hc'.exists
      exact hcm.trans (by rw [hmMA m]; exact Measure.restrict_apply_le (K m) U)
  have hΩc_ne : Ωᶜ.Nonempty := nonempty_compl.2 fun hΩuniv ↦
    NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) (hΩuniv ▸ hΩb)
  have hν_le_μh : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U ⊆ Ω → ν U ≤ μh U :=
    fun U hUo hUΩ ↦ by
      have hU_ne_top : ν U ≠ ⊤ := ne_top_of_le_ne_top hν_top (measure_mono (subset_univ U))
      rw [hUo.measurableSet.measure_eq_iSup_isCompact_of_ne_top hU_ne_top]
      refine iSup₂_le fun F hFU ↦ iSup_le fun hFc ↦ ?_
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hFc.exists_cthickening_subset_open hΩo (hFU.trans hUΩ)
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ_pos
      have hF_sub_K : ∀ m ≥ m₀, F ⊆ K m := fun m hge z hz ↦ by
        refine ⟨subset_closure (hUΩ (hFU hz)), ?_⟩
        have hδ_le : δ ≤ infDist z Ωᶜ := by
          refine (Metric.le_infDist hΩc_ne).2 fun w hw ↦ ?_
          by_contra hlt
          push Not at hlt
          have hw_ct : w ∈ cthickening δ F :=
            mem_cthickening_of_dist_le w z δ F hz (by rw [dist_comm]; exact hlt.le)
          exact hw (hδ_sub hw_ct)
        have hle_m : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
        exact hle_m.trans (hm₀.le.trans hδ_le)
      have hlimsup := TauCeti.limsup_mongeAmpereMeasure_le (μ := volume) (ν := volume)
        Measure.AbsolutelyContinuous.rfl hΩo
        (Eventually.of_forall fun m ↦ (hmc m).subset subset_closure hΩc)
        hh_tend hFc (hFU.trans hUΩ)
      have hle_ev : ∀ᶠ m in atTop,
          ν F ≤ TauCeti.mongeAmpereMeasure volume
            (fun x ↦ if x ∈ Ω then (hm m x : EReal) else ⊤) F := by
        rw [Filter.eventually_atTop]
        refine ⟨m₀, fun m hge ↦ ?_⟩
        rw [hmMA m, Measure.restrict_apply (μ := ν) hFc.isClosed.measurableSet,
          inter_eq_left.2 (hF_sub_K m hge)]
      exact (le_limsup_of_frequently_le hle_ev.frequently (by isBoundedDefault)).trans
        (hlimsup.trans (measure_mono hFU))
  have hμh_compl : μh Ωᶜ = 0 := TauCeti.PDE.mongeAmpereMeasure_ite_compl hΩo hh_conv_Ω
  have hμh_fin : IsFiniteMeasure μh := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    have huniv : μh univ = μh Ω := by
      have h1 := measure_inter_add_sdiff (μ := μh) univ hΩo.measurableSet
      rw [univ_inter, ← compl_eq_univ_sdiff, hμh_compl, add_zero] at h1
      exact h1.symm
    rw [huniv]
    exact ne_top_of_le_ne_top hν_top
      ((hμh_le_ν Ω hΩo Subset.rfl).trans (measure_mono (subset_univ Ω)))
  refine ⟨h, hh_conv_cl, hh_cont, hh_fr, hh_np, ?_⟩
  exact TauCeti.PDE.measure_eq_of_eq_on_open_subset hΩo hμh_compl hν_compl
    (fun U hUo hUΩ ↦ le_antisymm (hμh_le_ν U hUo hUΩ) (hν_le_μh U hUo hUΩ))

/-- Every uniformly convex `C^k` domain admits uniform quadratic outer supporting hyperplanes
defined by the gradient of its defining function. -/
private lemma exists_quadratic_outer_barrier_of_isUniformlyConvex {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass k Ω) :
    ∃ (c G : ℝ) (ν_fr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < c ∧ 0 ≤ G ∧
      ∀ p ∈ frontier Ω, ‖ν_fr p‖ ≤ G ∧
        ∀ y ∈ closure Ω, ⟪ν_fr p, y - p⟫_ℝ ≤ -(c / 2) * ‖y - p‖ ^ 2 := by
  obtain ⟨_, hΩo, hΩb, _, hΩc, W, ρ, c, hWo, hclW, hρ2, _, hc, hmem, hfr, hhess⟩ :=
    (isUniformlyConvexDomainOfClass_iff k Ω).mp hΩ
  have hgrad_cd : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ ρ) W := hρ2.fderiv_of_isOpen hWo le_rfl
    have heq : ∇ ρ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘ fderiv ℝ ρ := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd
  have hgrad_cont : ContinuousOn (∇ ρ) (closure Ω) := hgrad_cd.continuousOn.mono hclW
  obtain ⟨G₀, hG₀⟩ :=
    (hΩb.isCompact_closure.image_of_continuousOn hgrad_cont.norm).isBounded.subset_closedBall
      (0 : ℝ)
  refine ⟨c, max G₀ 0, ∇ ρ, hc, le_max_right _ _, fun p hp ↦ ⟨?_, ?_⟩⟩
  · have hm : ‖∇ ρ p‖ ∈ closedBall (0 : ℝ) G₀ := hG₀ ⟨p, frontier_subset_closure hp, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_left _ _)
  · intro y hy
    set v : EuclideanSpace ℝ (Fin n) := y - p
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ p + t • v
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := fun t ht ↦ by
      have hconv : γ t ∈ closure Ω := by
        have h1 : (1 - t) • p + t • y = γ t := by
          simp only [γ, v, sub_smul, one_smul, smul_sub]
          abel
        rw [← h1]
        exact hΩc.closure (frontier_subset_closure hp) hy (by linarith [ht.2]) ht.1 (by ring)
      exact hclW hconv
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
      rw [one_smul] at h1
      exact h1.const_add p
    let φ : ℝ → ℝ := fun t ↦ ρ (γ t) - ρ p - ⟪∇ ρ p, v⟫_ℝ * t - (c / 2) * ‖v‖ ^ 2 * t ^ 2
    let ψ : ℝ → ℝ := fun t ↦ ⟪∇ ρ (γ t), v⟫_ℝ - ⟪∇ ρ p, v⟫_ℝ - c * ‖v‖ ^ 2 * t
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
      have hρ_diff : DifferentiableAt ℝ ρ (γ t) :=
        (hρ2.contDiffAt (hWo.mem_nhds (hγ_mem t ht))).differentiableAt two_ne_zero
      have hcomp : HasDerivAt (fun s ↦ ρ (γ s)) ⟪∇ ρ (γ t), v⟫_ℝ t := by
        simpa [Function.comp_def] using hρ_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t
          (hγ_deriv t)
      have hlin : HasDerivAt (fun s : ℝ ↦ ⟪∇ ρ p, v⟫_ℝ * s) (⟪∇ ρ p, v⟫_ℝ * 1) t :=
        (hasDerivAt_id t).const_mul _
      have hquad : HasDerivAt (fun s : ℝ ↦ (c / 2) * ‖v‖ ^ 2 * s ^ 2)
          ((c / 2) * ‖v‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul _
      convert ((hcomp.sub_const (ρ p)).sub hlin).sub hquad using 1
      simp only [ψ]; ring
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (⟪fderiv ℝ (∇ ρ) (γ t) v, v⟫_ℝ - c * ‖v‖ ^ 2) t := fun t ht ↦ by
      have hg_diff : DifferentiableAt ℝ (∇ ρ) (γ t) :=
        (hgrad_cd.contDiffAt (hWo.mem_nhds (hγ_mem t ht))).differentiableAt one_ne_zero
      have hcomp : HasDerivAt (fun s ↦ ∇ ρ (γ s)) (fderiv ℝ (∇ ρ) (γ t) v) t := by
        simpa [Function.comp_def] using hg_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hinner : HasDerivAt (fun s ↦ ⟪∇ ρ (γ s), v⟫_ℝ) ⟪fderiv ℝ (∇ ρ) (γ t) v, v⟫_ℝ t := by
        have hlin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
        simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hlin
      have hlin : HasDerivAt (fun s : ℝ ↦ c * ‖v‖ ^ 2 * s) (c * ‖v‖ ^ 2 * 1) t :=
        (hasDerivAt_id t).const_mul _
      convert (hinner.sub_const ⟪∇ ρ p, v⟫_ℝ).sub hlin using 1
      ring
    have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem_t : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hψ_deriv t hmem_t).deriv]
        linarith [hhess (γ t) (hγ_mem t hmem_t) v]
    have hψ_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ψ t := fun t ht ↦ by
      have h0 : ψ 0 = 0 := by simp [ψ, γ]
      rw [← h0]
      exact hψ_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
    have hφ_mono : MonotoneOn φ (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem_t : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hφ_deriv t hmem_t).deriv]
        exact hψ_nn t hmem_t
    have hφ0 : φ 0 = 0 := by simp [φ, γ]
    have hφ1 : 0 ≤ φ 1 := hφ0 ▸ hφ_mono (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one
    have hγ1 : γ 1 = y := by simp [γ, v]
    have hρp : ρ p = 0 := (hfr p hp).1
    have hρy : ρ y ≤ 0 := by
      by_cases hyΩ : y ∈ Ω
      · exact ((hmem y (hclW hy)).mp hyΩ).le
      · exact (hfr y (hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩)).1.le
    simp only [φ, hγ1, hρp, sub_zero, mul_one, one_pow] at hφ1
    linarith

/-- **Aleksandrov Dirichlet existence on uniformly convex `C^k` domains.**
For every bounded uniformly convex `C^k` domain `Ω ⊆ ℝⁿ` (`IsUniformlyConvexDomainOfClass k Ω`)
and every finite Borel measure `ν` supported on `Ω` (`ν Ωᶜ = 0`, `ν univ ≠ ⊤`), there exists a
convex function `h ∈ C(closure Ω)` vanishing on `frontier Ω`, nonpositive on `closure Ω`, and
satisfying `MA(h) = ν`. -/
public theorem exists_aleksandrov_dirichlet_zero_of_isUniformlyConvex {n : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩ : IsUniformlyConvexDomainOfClass k Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν_compl : ν Ωᶜ = 0) (hν_top : ν univ ≠ ⊤) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (closure Ω) h ∧
      ContinuousOn h (closure Ω) ∧
      (∀ z ∈ frontier Ω, h z = 0) ∧
      (∀ y ∈ closure Ω, h y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume (fun y ↦ if y ∈ Ω then (h y : EReal) else ⊤) = ν := by
  obtain ⟨c, G, ν_fr, hc, hG, hν_fr⟩ := exists_quadratic_outer_barrier_of_isUniformlyConvex hΩ
  exact exists_aleksandrov_dirichlet_zero hΩ.dim_pos hΩ.isOpen hΩ.convex hΩ.isBounded
    hc hG hν_fr hν_compl hν_top

/-! ### Uniqueness of Aleksandrov Dirichlet solutions -/

/-- **Uniqueness of Aleksandrov Monge–Ampère Dirichlet solutions.**
Two convex functions `u, v` on a bounded open convex set `Ω ⊆ ℝⁿ` (`n ≥ 1`) that are continuous on
`closure Ω`, agree on `frontier Ω`, and have the same Aleksandrov Monge–Ampère measure coincide on
`closure Ω`. -/
public theorem eqOn_closure_of_mongeAmpereMeasure_eq_of_eqOn_frontier {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_conv : ConvexOn ℝ Ω u) (hv_conv : ConvexOn ℝ Ω v)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hfr : Set.EqOn u v (frontier Ω))
    (hMA : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤)) :
    Set.EqOn u v (closure Ω) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact le_antisymm
      (TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb
        hv_conv hu_conv hv_cont hu_cont hMA.ge (fun z hz ↦ (hfr hz).le) hxΩ)
      (TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb
        hu_conv hv_conv hu_cont hv_cont hMA.le (fun z hz ↦ (hfr hz).ge) hxΩ)
  · exact hfr (hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)

/-! ### Non-vacuity check -/

example [DecidablePred (· ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1)] :
    ∃ h : EuclideanSpace ℝ (Fin 1) → ℝ,
      ConvexOn ℝ (closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) h ∧
      ContinuousOn h (closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∧
      (∀ z ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 1)) 1), h z = 0) ∧
      (∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1), h y ≤ 0) ∧
      TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 then (h y : EReal) else ⊤) =
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hΩ : IsUniformlyConvexDomainOfClass 2 (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isUniformlyConvexDomainOfClass_ball (n := 1) (k := 2) zero_lt_one 0 one_pos
  have hcompl : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
      (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply isOpen_ball.isClosed_compl.measurableSet, compl_inter_self,
      measure_empty]
  have htop : (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) univ ≠ ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top.ne
  exact exists_aleksandrov_dirichlet_zero_of_isUniformlyConvex hΩ hcompl htop

end PaperLib.PDE
