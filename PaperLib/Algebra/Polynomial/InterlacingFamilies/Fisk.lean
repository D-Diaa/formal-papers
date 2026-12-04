/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Polynomial.InterlacingFamilies.Interlacing

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Dedieu–Fell–Chudnovsky–Seymour–Fisk Convexity Criterion

This module proves the **Dedieu–Fell–Chudnovsky–Seymour–Fisk convexity theorem** characterizing
common interlacings of real polynomials via real-rootedness of convex combinations, proved entirely
under standard Lean axioms.

## Main results

* `PaperLib.Polynomial.splits_of_strict_sign_changes`: a degree-`n` real polynomial strictly
  alternating in sign at `n + 1` points splits over `ℝ`.
* `PaperLib.Polynomial.HaveCommonInterlacing.splits_convex`: every convex combination of a family
  with a common interlacing splits over `ℝ`.
* `PaperLib.Polynomial.haveCommonInterlacing_iff_convex_splits`: a finite family of degree-`n`
  polynomials with positive leading coefficients has a common interlacing if and only if every
  convex combination splits over `ℝ`.

## References

* S. Fisk, *Polynomials, roots, and interlacing*, `doi:10.48550/arxiv.math/0612833`.
* M. Chudnovsky and P. Seymour, *The roots of the independence polynomial of a clawfree graph*,
  Journal of Combinatorial Theory, Series B 97 (2006), 350--357,
  `doi:10.1016/j.jctb.2006.06.001`.
* H. Fell, *On the zeros of convex combinations of polynomials*, Pacific Journal of Mathematics
  89 (1980), 43--50, `doi:10.2140/pjm.1980.89.43`.
* A. Marcus, D. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison-Singer problem*, Annals of Mathematics 182 (2015), 327--350,
  `doi:10.4007/annals.2015.182.1.8`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  `doi:10.1093/oso/9780198534938.001.0001`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  `doi:10.1090/surv/003`.
-/

public section

open scoped Finset
open _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### 1. Dedieu–Fell–Chudnovsky–Seymour–Fisk Convexity Criterion -/

section FiskConvexity

private lemma roots_map_ofReal_eq_of_splits {f : ℝ[X]} (hs : f.Splits) :
    f.roots.map (algebraMap ℝ ℂ) = (f.map (algebraMap ℝ ℂ)).roots := by
  let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hcard_R : f.roots.card = f.natDegree := _root_.Polynomial.splits_iff_card_roots.mp hs
  have hsub : f.roots.map (algebraMap ℝ ℂ) ≤ fC.roots := by
    rw [Multiset.le_iff_count]; intro w
    by_cases hw : w.im = 0
    · have hw_eq : (algebraMap ℝ ℂ) w.re = w := Complex.ext rfl (by simpa using hw.symm)
      rw [← hw_eq, Multiset.count_map_eq_count' _ _ hinj,
        _root_.Polynomial.count_roots, _root_.Polynomial.count_roots]
      exact (_root_.Polynomial.eq_rootMultiplicity_map hinj w.re).le
    · rw [Multiset.count_eq_zero.mpr fun hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨r, _, rfl⟩
        exact hw (by simp)]
      exact Nat.zero_le _
  exact Multiset.eq_of_le_of_card_le hsub (by
    rw [Multiset.card_map, hcard_R]
    simpa [fC, _root_.Polynomial.natDegree_map_eq_of_injective hinj] using
      _root_.Polynomial.card_roots' fC)

private lemma hurwitz_ball_eval {g : ℂ[X]} (hg : g ≠ 0) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {F : ℂ × ℝ → ℂ} (hF_cont : Continuous F) (hF0 : ∀ z, F (z, 0) = g.eval z)
    (hF_diff : ∀ ε : ℝ, 0 < ε → Differentiable ℂ fun z ↦ F (z, ε))
    (hF_ne : ∀ ε : ℝ, 0 < ε → ∀ z ∈ Metric.closedBall z₀ r, F (z, ε) ≠ 0) :
    g.eval z₀ ≠ 0 := by
  intro hz₀
  let S : Finset ℝ := (g.roots.toFinset.erase z₀).image fun w ↦ ‖w - z₀‖
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ w ∈ Metric.sphere z₀ ρ, g.eval w ≠ 0 := by
    by_cases hS : S.Nonempty
    · have hm_pos : 0 < S.min' hS := by
        rcases Finset.mem_image.mp (S.min'_mem hS) with ⟨u, hu, heq⟩
        rw [← heq]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1)
      refine ⟨min r (S.min' hS / 2), lt_min hr (half_pos hm_pos), min_le_left _ _,
        fun w hw hgw ↦ ?_⟩
      have hdist : ‖w - z₀‖ = min r (S.min' hS / 2) := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hwne : w ≠ z₀ := fun h ↦ by
        rw [h, sub_self, norm_zero] at hdist; linarith [lt_min hr (half_pos hm_pos)]
      have hle := S.min'_le _ (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
        ⟨hwne, Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hg).mpr hgw)⟩, rfl⟩)
      linarith [min_le_right r (S.min' hS / 2)]
    · refine ⟨r, hr, le_rfl, fun w hw hgw ↦ ?_⟩
      have hwne : w ≠ z₀ := fun h ↦ by rw [h, Metric.mem_sphere, dist_self] at hw; linarith
      exact hS ⟨‖w - z₀‖, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
        ⟨hwne, Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hg).mpr hgw)⟩, rfl⟩⟩
  rcases hρ_ex with ⟨ρ, hρ_pos, hρ_le, hρ_ne⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    ⟨z₀ + (ρ : ℂ), by simp [abs_of_pos hρ_pos]⟩ g.continuous.norm.continuousOn
  set M : ℝ := ‖g.eval w₀‖
  have hM_pos : 0 < M := norm_pos_iff.mpr (hρ_ne w₀ hw₀_mem)
  have hK : IsCompact (Metric.closedBall z₀ ρ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ ρ).prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (M / 2) (half_pos hM_pos)
  set ε : ℝ := min (η / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hη_pos) zero_lt_one
  have hclose : ∀ z ∈ Metric.closedBall z₀ ρ, ‖F (z, ε) - g.eval z‖ < M / 2 := fun z hz ↦ by
    have hdist : dist (z, ε) (z, (0 : ℝ)) < η := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hε_pos, max_lt_iff]
      exact ⟨hη_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)⟩
    have := hη (z, ε) ⟨hz, hε_pos.le, min_le_right _ _⟩ (z, 0) ⟨hz, le_rfl, zero_le_one⟩ hdist
    rwa [dist_eq_norm, hF0 z] at this
  have hdiff : DiffContOnCl ℂ (fun z ↦ (F (z, ε))⁻¹) (Metric.ball z₀ ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hρ_pos.ne']
    exact fun z hz ↦ ((hF_diff ε hε_pos z).inv
      (hF_ne ε hε_pos z (Metric.closedBall_subset_closedBall hρ_le hz))).differentiableWithinAt
  have hbound : ∀ z ∈ frontier (Metric.ball z₀ ρ), ‖(F (z, ε))⁻¹‖ ≤ (M / 2)⁻¹ := fun z hz ↦ by
    rw [frontier_ball z₀ hρ_pos.ne'] at hz
    have htri : ‖g.eval z‖ ≤ ‖F (z, ε)‖ + ‖F (z, ε) - g.eval z‖ := by
      have h1 := norm_add_le (F (z, ε)) (g.eval z - F (z, ε))
      rw [add_sub_cancel, norm_sub_rev] at h1
      exact h1
    have hge : M ≤ ‖g.eval z‖ := hw₀_min hz
    have hlt := hclose z (Metric.sphere_subset_closedBall hz)
    have hposF : M / 2 < ‖F (z, ε)‖ := by linarith
    rw [norm_inv]
    exact (inv_le_inv₀ (lt_trans (half_pos hM_pos) hposF) (half_pos hM_pos)).mpr hposF.le
  have hle_center := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hdiff hbound (subset_closure (Metric.mem_ball_self hρ_pos))
  have hc0 : ‖F (z₀, ε)‖ < M / 2 := by
    simpa [hz₀] using hclose z₀ (Metric.mem_closedBall_self hρ_pos.le)
  have hpos0 : 0 < ‖F (z₀, ε)‖ :=
    norm_pos_iff.mpr (hF_ne ε hε_pos z₀ (Metric.mem_closedBall_self hr.le))
  rw [norm_inv] at hle_center
  have := (inv_le_inv₀ hpos0 (half_pos hM_pos)).mp hle_center
  linarith

private lemma splits_real_of_eval_map_ne_zero_upper {q : ℝ[X]} (hq : q ≠ 0)
    (hupper : ∀ z : ℂ, 0 < z.im → (q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    q.Splits := by
  let qC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hqC_ne : qC ≠ 0 := _root_.Polynomial.map_ne_zero hq
  have hall_real : ∀ w ∈ qC.roots, w.im = 0 := fun w hw ↦ by
    have hev : qC.eval w = 0 := (_root_.Polynomial.mem_roots hqC_ne).mp hw
    by_contra him
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have hconj : qC.eval (starRingEnd ℂ w) = 0 := by
        have hmap := _root_.Polynomial.hom_eval₂ q (algebraMap ℝ ℂ) (starRingEnd ℂ) w
        rw [show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ by ext r; simp] at hmap
        rw [show qC = q.map (algebraMap ℝ ℂ) from rfl, _root_.Polynomial.eval_map] at hev ⊢
        rw [← hmap, hev, map_zero]
      exact hupper (starRingEnd ℂ w) (by simp [hneg]) hconj
    · exact hupper w hpos hev
  rw [_root_.Polynomial.splits_iff_card_roots]
  have hCcard : qC.roots.card = q.natDegree := by
    have h1 := _root_.Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits qC)
    rwa [_root_.Polynomial.natDegree_map_eq_of_injective hinj] at h1
  have hR_le : qC.roots.map Complex.re ≤ q.roots := by
    rw [Multiset.le_iff_count]; intro r; rw [Multiset.count_map]
    have hfilt : Multiset.filter (fun w : ℂ ↦ r = w.re) qC.roots =
        Multiset.filter (fun w : ℂ ↦ (r : ℂ) = w) qC.roots :=
      Multiset.filter_congr fun w hw ↦
        ⟨fun hr ↦ Complex.ext (by simpa using hr) (by simp [hall_real w hw]),
         fun hw' ↦ by rw [← hw']; simp⟩
    rw [hfilt, show (Multiset.filter (fun w : ℂ ↦ (r : ℂ) = w) qC.roots).card =
        Multiset.count (r : ℂ) qC.roots by simp [Multiset.count_eq_card_filter_eq, eq_comm],
      _root_.Polynomial.count_roots, _root_.Polynomial.count_roots]
    have hrm := (_root_.Polynomial.eq_rootMultiplicity_map hinj r (p := q)).symm
    simpa [qC] using hrm.le
  exact le_antisymm (_root_.Polynomial.card_roots' q)
    (calc q.natDegree = (qC.roots.map Complex.re).card := by rw [Multiset.card_map, hCcard]
      _ ≤ q.roots.card := Multiset.card_le_card hR_le)

/-- A degree-`n` polynomial strictly alternating in sign at `n + 1` points splits over `ℝ`. -/
lemma splits_of_strict_sign_changes {q : ℝ[X]} {n : ℕ}
    (hdeg : q.degree = (n : WithBot ℕ)) {γ : Fin (n + 1) → ℝ} (hγ : StrictMono γ)
    (hsign : ∀ j : Fin (n + 1), 0 < (-1 : ℝ) ^ (n - j.1) * q.eval (γ j)) :
    q.Splits := by
  have hq_nd := (natDegree_eq_of_degree_eq_natCast hdeg).1
  have hq_ne := (natDegree_eq_of_degree_eq_natCast hdeg).2
  by_cases hn : n = 0
  · subst hn
    rw [_root_.Polynomial.splits_iff_card_roots, hq_nd]
    exact Nat.eq_zero_of_le_zero ((_root_.Polynomial.card_roots' q).trans_eq hq_nd)
  · have hex_root : ∀ k : Fin n, ∃ r ∈ Set.Ioo (γ k.castSucc) (γ k.succ), q.IsRoot r := fun k ↦ by
      have hab : γ k.castSucc < γ k.succ := hγ k.castSucc_lt_succ
      have hs1 := hsign k.castSucc
      have hs2 := hsign k.succ
      simp only [Fin.val_castSucc, Fin.val_succ] at hs1 hs2
      have hmul_neg : q.eval (γ k.castSucc) * q.eval (γ k.succ) < 0 := by
        have hprod := mul_pos hs1 hs2
        have hpow : (-1 : ℝ) ^ (n - k.1) * (-1 : ℝ) ^ (n - (k.1 + 1)) = -1 := by
          rw [← pow_add, show n - k.1 + (n - (k.1 + 1)) = 2 * (n - k.1 - 1) + 1 by omega,
            pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        nlinarith [show ((-1 : ℝ) ^ (n - k.1) * q.eval (γ k.castSucc)) *
          ((-1 : ℝ) ^ (n - (k.1 + 1)) * q.eval (γ k.succ)) =
          ((-1 : ℝ) ^ (n - k.1) * (-1 : ℝ) ^ (n - (k.1 + 1))) *
          (q.eval (γ k.castSucc) * q.eval (γ k.succ)) by ring]
      rcases lt_trichotomy (q.eval (γ k.castSucc)) 0 with hneg1 | h0 | hpos1
      · have hpos2 : 0 < q.eval (γ k.succ) := by nlinarith
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hab.le q.continuous.continuousOn
          ⟨hneg1.le, hpos2.le⟩
        refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 (fun h ↦ by rw [← h] at hr_eq; linarith),
          lt_of_le_of_ne hr_mem.2 (fun h ↦ by rw [h] at hr_eq; linarith)⟩, hr_eq⟩
      · rw [h0, zero_mul] at hmul_neg
        exact (lt_irrefl 0 hmul_neg).elim
      · have hneg2 : q.eval (γ k.succ) < 0 := by nlinarith
        obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hab.le q.continuous.continuousOn
          ⟨hneg2.le, hpos1.le⟩
        refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 (fun h ↦ by rw [← h] at hr_eq; linarith),
          lt_of_le_of_ne hr_mem.2 (fun h ↦ by rw [h] at hr_eq; linarith)⟩, hr_eq⟩
    choose r hr_mem hr_root using hex_root
    have hr_inj : Function.Injective r := fun a b hab ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : γ a.succ ≤ γ b.castSucc :=
          hγ.monotone (Fin.le_def.mpr (by simp; omega))
        linarith [(hr_mem a).2, (hr_mem b).1]
      · have hle : γ b.succ ≤ γ a.castSucc :=
          hγ.monotone (Fin.le_def.mpr (by simp; omega))
        linarith [(hr_mem b).2, (hr_mem a).1]
    have hsub : Finset.univ.image r ⊆ q.roots.toFinset := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hq_ne).mpr (hr_root k))
    have hcard_ge : n ≤ q.roots.card := calc
      n = (Finset.univ.image r).card := by
          rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
    rw [_root_.Polynomial.splits_iff_card_roots]
    exact le_antisymm (_root_.Polynomial.card_roots' q) (hq_nd ▸ hcard_ge)

private lemma splits_perturbed_convex {ι : Type*} [Fintype ι]
    {n : ℕ} {f : ι → ℝ[X]}
    (hreg : ∀ i, (f i).Splits ∧ 0 < (f i).leadingCoeff ∧ (f i).degree = (n : WithBot ℕ))
    {α : Fin (n + 1) → ℝ} (hα_mono : Monotone α)
    (hα : ∀ i (r : Fin n),
      α r.castSucc ≤ sortedRoot (f i) (n := n) r ∧ sortedRoot (f i) (n := n) r ≤ α r.succ)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hex_pos : ∃ i : ι, 0 < lam i)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ i : ι, C (lam i) *
      (C (f i).leadingCoeff *
        ∏ r : Fin n, (X - C (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1))))).Splits ∧
    (∑ i : ι, C (lam i) *
      (C (f i).leadingCoeff *
        ∏ r : Fin n, (X - C (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1))))) ≠ 0 := by
  let f_eps (ε' : ℝ) (i : ι) : ℝ[X] :=
    C (f i).leadingCoeff *
      ∏ r : Fin n, (X - C (sortedRoot (f i) (n := n) r + ε' * ((r.1 : ℝ) + 1)))
  let q_eps (ε' : ℝ) : ℝ[X] := ∑ i : ι, C (lam i) * f_eps ε' i
  change (q_eps ε).Splits ∧ q_eps ε ≠ 0
  let γ : Fin (n + 1) → ℝ := fun j ↦ α j + ε * ((j.1 : ℝ) + 1 / 2)
  have hγ_strict : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
    have hstep := hα_mono k.castSucc_le_succ
    have hk_lt : (k.1 : ℝ) + 1 / 2 < (k.succ.1 : ℝ) + 1 / 2 := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
    have hmul := mul_lt_mul_of_pos_left hk_lt hε
    dsimp only [γ, Fin.val_castSucc]
    linarith
  have hdeg_feps : ∀ i, (f_eps ε i).degree = (n : WithBot ℕ) ∧
      (f_eps ε i).leadingCoeff = (f i).leadingCoeff := fun i ↦ by
    let lin_r (r : Fin n) : ℝ[X] :=
      X - C (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1))
    have hm_prod : (∏ r : Fin n, lin_r r).Monic :=
      monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _
    have hd_prod : (∏ r : Fin n, lin_r r).degree = (n : WithBot ℕ) := by
      rw [degree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _]
      have hdeg_one : ∀ r ∈ (Finset.univ : Finset (Fin n)), (lin_r r).degree = 1 :=
        fun r _ ↦ _root_.Polynomial.degree_X_sub_C _
      rw [Finset.sum_congr rfl hdeg_one]
      simp
    refine ⟨?_, ?_⟩
    · change (C (f i).leadingCoeff * ∏ r : Fin n, lin_r r).degree = (n : WithBot ℕ)
      rw [_root_.Polynomial.degree_C_mul (hreg i).2.1.ne', hd_prod]
    · change (C (f i).leadingCoeff * ∏ r : Fin n, lin_r r).leadingCoeff = (f i).leadingCoeff
      rw [_root_.Polynomial.leadingCoeff_mul, _root_.Polynomial.leadingCoeff_C,
        hm_prod.leadingCoeff, mul_one]
  obtain ⟨hdeg_qe, _, _⟩ := degree_and_leadingCoeff_sum_pos
    (fun i ↦ (hdeg_feps i).1) (fun i ↦ by rw [(hdeg_feps i).2]; exact (hreg i).2.1) hlam hex_pos
  refine ⟨splits_of_strict_sign_changes hdeg_qe hγ_strict fun j ↦ ?_,
    (natDegree_eq_of_degree_eq_natCast hdeg_qe).2⟩
  have hterm_pos : ∀ i : ι, 0 < (-1 : ℝ) ^ (n - j.1) * (f_eps ε i).eval (γ j) := fun i ↦ by
    have heval_fe : (f_eps ε i).eval (γ j) = (f i).leadingCoeff *
        ∏ r : Fin n, (γ j - (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1))) := by
      simp [f_eps, _root_.Polynomial.eval_prod]
    rw [heval_fe, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (n - j.1)), mul_assoc]
    refine mul_pos (hreg i).2.1 ?_
    have hsign_factor : ∀ r : Fin n,
        0 < (if r.1 < j.1 then (1 : ℝ) else -1) *
          (γ j - (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1))) := fun r ↦ by
      by_cases hrj : r.1 < j.1
      · simp only [hrj, ↓reduceIte, one_mul, sub_pos, γ]
        have hsr_le : sortedRoot (f i) (n := n) r ≤ α r.succ := (hα i r).2
        have hα_le : α r.succ ≤ α j := hα_mono (Fin.le_def.mpr (by dsimp; omega))
        have hr_lt : (r.1 : ℝ) + 1 < (j.1 : ℝ) + 1 / 2 := by
          have hc : ((r.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hrj
          push_cast at hc; linarith
        linarith [mul_lt_mul_of_pos_left hr_lt hε]
      · simp only [hrj, ↓reduceIte, neg_one_mul, Left.neg_pos_iff, sub_neg, γ]
        have hj_le_r : j.1 ≤ r.1 := not_lt.mp hrj
        have hsr_ge : α r.castSucc ≤ sortedRoot (f i) (n := n) r := (hα i r).1
        have hα_le : α j ≤ α r.castSucc := hα_mono (Fin.le_def.mpr hj_le_r)
        have hj_lt : (j.1 : ℝ) + 1 / 2 < (r.1 : ℝ) + 1 := by
          have hc : (j.1 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_le.mpr hj_le_r
          linarith
        linarith [mul_lt_mul_of_pos_left hj_lt hε]
    have hprod_pos : 0 < ∏ r : Fin n,
        (if r.1 < j.1 then (1 : ℝ) else -1) *
          (γ j - (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1))) :=
      Finset.prod_pos fun r _ ↦ hsign_factor r
    rw [Finset.prod_mul_distrib] at hprod_pos
    have hsigns : (∏ r : Fin n, if r.1 < j.1 then (1 : ℝ) else -1) = (-1 : ℝ) ^ (n - j.1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have h1 : (Finset.univ.filter fun r : Fin n ↦ r.1 < j.1).card = j.1 := by
        have hbij : (Finset.univ.filter fun r : Fin n ↦ r.1 < j.1).card =
            (Finset.univ : Finset (Fin j.1)).card :=
          Finset.card_bij (fun r hr ↦ (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin j.1))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg (fun z : Fin _ ↦ z.1) h))
            (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (Nat.lt_succ_iff.mp j.2)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
        simpa using hbij
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun r : Fin n ↦ r.1 < j.1)
      rw [Finset.card_univ, Fintype.card_fin, h1] at h2
      omega
    rwa [hsigns] at hprod_pos
  rcases hex_pos with ⟨i₀, hi₀⟩
  have hsum_eval : (-1 : ℝ) ^ (n - j.1) * (q_eps ε).eval (γ j) =
      ∑ i : ι, lam i * ((-1 : ℝ) ^ (n - j.1) * (f_eps ε i).eval (γ j)) := by
    dsimp only [q_eps]
    rw [← _root_.Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [_root_.Polynomial.coe_evalRingHom, eval_mul, eval_C]
    ring
  rw [hsum_eval]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hlam i) (hterm_pos i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hterm_pos i₀)⟩

/-- Forward direction of Fisk's theorem: if `f : ι → ℝ[X]` has a common interlacing, then every
convex combination `∑ i, C (lam i) * f i` splits over `ℝ`. -/
theorem HaveCommonInterlacing.splits_convex {ι : Type*} [Fintype ι]
    {n : ℕ} {f : ι → ℝ[X]} (hf : HaveCommonInterlacing n f)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : ι, lam i = 1) :
    (∑ i : ι, C (lam i) * f i).Splits := by
  have hex_pos : ∃ i : ι, 0 < lam i := by
    by_contra hall
    push Not at hall
    have : ∑ i : ι, lam i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hlam i)
    linarith
  obtain ⟨hdeg_q, _, _⟩ := degree_and_leadingCoeff_sum_pos
    (fun i ↦ (hf.1 i).2.2) (fun i ↦ (hf.1 i).2.1) hlam hex_pos
  have hq_nd := (natDegree_eq_of_degree_eq_natCast hdeg_q).1
  by_cases hn : n = 0
  · subst hn
    rw [_root_.Polynomial.splits_iff_card_roots, hq_nd]
    exact Nat.eq_zero_of_le_zero ((_root_.Polynomial.card_roots' _).trans_eq hq_nd)
  · rcases hf with ⟨hreg, α, hα_mono, hα⟩
    set q : ℝ[X] := ∑ i : ι, C (lam i) * f i
    have hq_ne : q ≠ 0 := (natDegree_eq_of_degree_eq_natCast hdeg_q).2
    let f_eps (ε : ℝ) (i : ι) : ℝ[X] :=
      C (f i).leadingCoeff *
        ∏ r : Fin n, (X - C (sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1)))
    let q_eps (ε : ℝ) : ℝ[X] := ∑ i : ι, C (lam i) * f_eps ε i
    have hq_eps_splits : ∀ ε : ℝ, 0 < ε → (q_eps ε).Splits ∧ (q_eps ε) ≠ 0 :=
      fun ε hε ↦ splits_perturbed_convex hreg hα_mono hα hlam hex_pos hε
    refine splits_real_of_eval_map_ne_zero_upper hq_ne fun z₀ hz₀ ↦ ?_
    let F : ℂ × ℝ → ℂ := fun p_arg ↦ ((q_eps p_arg.2).map (algebraMap ℝ ℂ)).eval p_arg.1
    have hF_formula : ∀ z : ℂ, ∀ ε : ℝ, F (z, ε) =
        ∑ i : ι, (lam i : ℂ) * ((f i).leadingCoeff : ℂ) *
          ∏ r : Fin n, (z - ((sortedRoot (f i) (n := n) r + ε * ((r.1 : ℝ) + 1) : ℝ) : ℂ)) := by
      intro z ε
      dsimp only [F, q_eps, f_eps]
      rw [_root_.Polynomial.map_sum, ← _root_.Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [_root_.Polynomial.coe_evalRingHom, _root_.Polynomial.map_mul,
        _root_.Polynomial.map_C, _root_.Polynomial.map_prod, _root_.Polynomial.map_sub,
        _root_.Polynomial.map_X, eval_mul, eval_C, _root_.Polynomial.eval_prod, eval_sub,
        eval_X, Complex.coe_algebraMap, mul_assoc]
    have hF_cont : Continuous F := by
      have heq : F = fun p_arg : ℂ × ℝ ↦
          ∑ i : ι, (lam i : ℂ) * ((f i).leadingCoeff : ℂ) *
            ∏ r : Fin n, (p_arg.1 -
              ((sortedRoot (f i) (n := n) r + p_arg.2 * ((r.1 : ℝ) + 1) : ℝ) : ℂ)) :=
        _root_.funext fun p_arg ↦ hF_formula p_arg.1 p_arg.2
      rw [heq]
      have hprod_cont : ∀ (i : ι) (s : Finset (Fin n)), Continuous (fun p_arg : ℂ × ℝ ↦
          ∏ r ∈ s, (p_arg.1 -
            ((sortedRoot (f i) (n := n) r + p_arg.2 * ((r.1 : ℝ) + 1) : ℝ) : ℂ))) := by
        intro i s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert r s hrs ih =>
          simp only [Finset.prod_insert hrs]
          exact (continuous_fst.sub (Complex.continuous_ofReal.comp
            (continuous_const.add (continuous_snd.mul continuous_const)))).mul ih
      have hsum_cont : ∀ s : Finset ι, Continuous (fun p_arg : ℂ × ℝ ↦
          ∑ i ∈ s, (lam i : ℂ) * ((f i).leadingCoeff : ℂ) *
            ∏ r : Fin n, (p_arg.1 -
              ((sortedRoot (f i) (n := n) r + p_arg.2 * ((r.1 : ℝ) + 1) : ℝ) : ℂ))) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i s his ih =>
          simp only [Finset.sum_insert his]
          exact ((continuous_const.mul continuous_const).mul (hprod_cont i _)).add ih
      exact hsum_cont Finset.univ
    have hF0 : ∀ z : ℂ, F (z, 0) = (q.map (algebraMap ℝ ℂ)).eval z := fun z ↦ by
      have hf0 : ∀ i, f_eps 0 i = f i := fun i ↦ by
        simpa [f_eps] using (eq_leadingCoeff_mul_prod_sortedRoot (hreg i).1 (hreg i).2.2).symm
      simp [F, q_eps, q, hf0]
    have hF_diff : ∀ ε : ℝ, 0 < ε → Differentiable ℂ fun z ↦ F (z, ε) := fun ε _ ↦
      ((q_eps ε).map (algebraMap ℝ ℂ)).differentiable
    have hF_ne : ∀ ε : ℝ, 0 < ε → ∀ z ∈ Metric.closedBall z₀ (z₀.im / 2), F (z, ε) ≠ 0 :=
      fun ε hε z hz h0 ↦ by
        obtain ⟨hsp, hne_qe⟩ := hq_eps_splits ε hε
        have him_pos : 0 < z.im := by
          have hdist : ‖z - z₀‖ ≤ z₀.im / 2 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          have him := le_trans (by simpa using Complex.abs_im_le_norm (z - z₀)) hdist
          linarith [(abs_le.mp him).1]
        have hmem_C : z ∈ ((q_eps ε).map (algebraMap ℝ ℂ)).roots :=
          (_root_.Polynomial.mem_roots (_root_.Polynomial.map_ne_zero hne_qe)).mpr h0
        rw [← roots_map_ofReal_eq_of_splits hsp] at hmem_C
        rcases Multiset.mem_map.mp hmem_C with ⟨r, _, rfl⟩
        simp at him_pos
    exact hurwitz_ball_eval (_root_.Polynomial.map_ne_zero hq_ne) (half_pos hz₀)
      hF_cont hF0 hF_diff hF_ne

private lemma analyticOrderNatAt_eval_poly {p : ℂ[X]} (hp : p ≠ 0) (a : ℂ) :
    analyticOrderNatAt (fun t ↦ p.eval t) a = p.rootMultiplicity a := by
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have ha : analyticOrderAt (fun t ↦ p.eval t) a = (p.rootMultiplicity a : ENat) :=
    ((AnalyticOnNhd.eval_polynomial p) a (Set.mem_univ _)).analyticOrderAt_eq_natCast.2
      ⟨fun t ↦ q.eval t, (AnalyticOnNhd.eval_polynomial q) a (Set.mem_univ _),
        fun h ↦ hq (dvd_iff_isRoot.2 h), .of_forall fun t ↦ by
          conv_lhs => rw [hpq]
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul]⟩
  simp [analyticOrderNatAt, ha]

private lemma multiset_card_filter_le_of_imp {α : Type*} (s : Multiset α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) :
    (s.filter P).card ≤ (s.filter Q).card := by
  classical
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun a ↦ ?_)
  by_cases ha : P a <;> simp [Multiset.count_filter, ha, h a]

private lemma finsum_ball_eq_card_roots_filter_lt {f : ℝ[X]} (hf : f ≠ 0) (hs : f.Splits)
    {R b : ℝ} (hbound : ∀ r ∈ f.roots, -R < r) :
    (∑ᶠ z ∈ Metric.ball (((b - R) / 2 : ℝ) : ℂ) ((b + R) / 2),
      analyticOrderNatAt (fun w ↦ (f.map (algebraMap ℝ ℂ)).eval w) z) =
      (f.roots.filter (· < b)).card := by
  classical
  let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hfC_ne : fC ≠ 0 := _root_.Polynomial.map_ne_zero hf
  let c₀ : ℂ := ((b - R) / 2 : ℝ)
  let r₀ : ℝ := (b + R) / 2
  have hreal_mem_ball : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball c₀ r₀ ↔ -R < x ∧ x < b := fun x ↦ by
    rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - c₀ = ((x - (b - R) / 2 : ℝ) : ℂ) by
      simp [c₀], Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> intro h <;> constructor <;> dsimp [r₀] at * <;> linarith
  have heq_roots := roots_map_ofReal_eq_of_splits hs
  let S : Finset ℝ := f.roots.toFinset.filter (· < b)
  let SC : Finset ℂ := S.map ⟨algebraMap ℝ ℂ, hinj⟩
  let indFn : ℂ → ℕ :=
    (Metric.ball c₀ r₀).indicator (analyticOrderNatAt fun w ↦ fC.eval w)
  have hsupp : Function.support indFn ⊆ (SC : Set ℂ) := by
    intro z hz
    rw [Function.mem_support] at hz
    by_cases hzb : z ∈ Metric.ball c₀ r₀
    · simp only [indFn, Set.indicator_of_mem hzb] at hz
      rw [analyticOrderNatAt_eval_poly hfC_ne z] at hz
      have hmemC : z ∈ fC.roots :=
        (_root_.Polynomial.mem_roots hfC_ne).mpr
          ((_root_.Polynomial.rootMultiplicity_pos hfC_ne).mp (Nat.pos_of_ne_zero hz))
      rw [← heq_roots] at hmemC
      rcases Multiset.mem_map.mp hmemC with ⟨x, hx_mem, rfl⟩
      have hx_lt : x < b := ((hreal_mem_ball x).mp hzb).2
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x,
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx_mem, hx_lt⟩, rfl⟩)
    · simp [indFn, Set.indicator_of_notMem hzb] at hz
  rw [finsum_mem_def]
  change (∑ᶠ z, indFn z) = (f.roots.filter (· < b)).card
  rw [finsum_eq_sum_of_support_subset indFn hsupp, Finset.sum_map]
  have hsum_S : (∑ x ∈ S, indFn ((algebraMap ℝ ℂ) x)) = ∑ x ∈ S, Multiset.count x f.roots := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hx_root, hx_lt⟩ := Finset.mem_filter.mp hx
    have hx_gt : -R < x := hbound x (Multiset.mem_toFinset.mp hx_root)
    have hmem_x : ((x : ℝ) : ℂ) ∈ Metric.ball c₀ r₀ := (hreal_mem_ball x).mpr ⟨hx_gt, hx_lt⟩
    change indFn (x : ℂ) = Multiset.count x f.roots
    simp only [indFn, Set.indicator_of_mem hmem_x, analyticOrderNatAt_eval_poly hfC_ne,
      _root_.Polynomial.count_roots]
    exact (_root_.Polynomial.eq_rootMultiplicity_map hinj x).symm
  simp only [Function.Embedding.coeFn_mk]
  rw [hsum_S]
  have hcard_filt : (f.roots.filter (· < b)).card = ∑ x ∈ S, Multiset.count x f.roots := by
    rw [← Multiset.toFinset_sum_count_eq (f.roots.filter (· < b))]
    have hto : (f.roots.filter (· < b)).toFinset = S := by ext x; simp [S]
    rw [hto]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [(Finset.mem_filter.mp hx).2]
  exact hcard_filt.symm

private lemma sphere_eval_ne_zero_of_splits {f : ℝ[X]} (hf : f ≠ 0) (hs : f.Splits)
    {R b : ℝ} (hbound : ∀ r ∈ f.roots, -R < r) (hfb : f.eval b ≠ 0) :
    ∀ z ∈ Metric.sphere (((b - R) / 2 : ℝ) : ℂ) ((b + R) / 2),
      (f.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
  have hfC_ne : fC ≠ 0 := _root_.Polynomial.map_ne_zero hf
  have heq_roots := roots_map_ofReal_eq_of_splits hs
  intro z hz h0
  have hmemC : z ∈ fC.roots := (_root_.Polynomial.mem_roots hfC_ne).mpr h0
  rw [← heq_roots] at hmemC
  rcases Multiset.mem_map.mp hmemC with ⟨x, hx_mem, rfl⟩
  rw [Metric.mem_sphere, dist_eq_norm, show ((algebraMap ℝ ℂ) x) - ((b - R) / 2 : ℝ) =
      ((x - (b - R) / 2 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs] at hz
  rcases abs_cases (x - (b - R) / 2) with ⟨_, _⟩ | ⟨_, _⟩
  · have hxb : x = b := by linarith
    subst hxb
    exact hfb ((_root_.Polynomial.mem_roots hf).mp hx_mem)
  · have hxR : x = -R := by linarith
    have := hbound x hx_mem
    linarith

private lemma segPoly_ne_zero {p q : ℝ[X]} {n : ℕ}
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (C (1 - t) * p + C t * q).degree = (n : WithBot ℕ) ∧
      (C (1 - t) * p + C t * q).leadingCoeff = (1 - t) * p.leadingCoeff + t * q.leadingCoeff ∧
      C (1 - t) * p + C t * q ≠ 0 := by
  let w : Fin 2 → ℝ := ![1 - t, t]
  let fp : Fin 2 → ℝ[X] := ![p, q]
  have hsum_ft : C (1 - t) * p + C t * q = ∑ i : Fin 2, C (w i) * fp i := by
    simp [w, fp, Fin.sum_univ_two]
  have hw_pos : ∃ i : Fin 2, 0 < w i := by
    by_cases ht_half : t ≤ 1 / 2
    · exact ⟨0, by simp [w]; linarith⟩
    · exact ⟨1, by simp [w]; linarith⟩
  obtain ⟨hdeg_t, hlc_t, _⟩ := degree_and_leadingCoeff_sum_pos (n := n) (f := fp) (w := w)
    (fun i ↦ by
      fin_cases i
      · exact hp_deg
      · exact hq_deg)
    (fun i ↦ by
      fin_cases i
      · exact hp_lc
      · exact hq_lc)
    (fun i ↦ by fin_cases i <;> simp [w] <;> linarith [ht.1, ht.2])
    hw_pos
  rw [← hsum_ft] at hdeg_t hlc_t
  rw [Fin.sum_univ_two] at hlc_t
  exact ⟨hdeg_t, hlc_t, (natDegree_eq_of_degree_eq_natCast hdeg_t).2⟩

private lemma locally_constant_root_count {p q : ℝ[X]} {n : ℕ}
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    (hsp : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p + C t * q).Splits)
    {R b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (C (1 - t) * p + C t * q).roots, -R < r)
    (hneq_b : (C (1 - t₀) * p + C t₀ * q).eval b ≠ 0) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
      ((C (1 - t) * p + C t * q).roots.filter (· < b)).card =
        ((C (1 - t₀) * p + C t₀ * q).roots.filter (· < b)).card := by
  let ft (t : ℝ) : ℝ[X] := C (1 - t) * p + C t * q
  have hft_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ft t ≠ 0 :=
    fun t ht ↦ (segPoly_ne_zero hp_deg hq_deg hp_lc hq_lc ht).2.2
  let c₀ : ℂ := ((b - R) / 2 : ℝ)
  let r₀ : ℝ := (b + R) / 2
  let F : ℝ → ℂ → ℂ := fun t z ↦ ((ft t).map (algebraMap ℝ ℂ)).eval z
  have hg_an : AnalyticOnNhd ℂ (F t₀) (Metric.closedBall c₀ r₀) :=
    fun z _ ↦ (AnalyticOnNhd.eval_polynomial _) z (Set.mem_univ _)
  have hF_an : ∀ᶠ t in nhds t₀, AnalyticOnNhd ℂ (F t) (Metric.closedBall c₀ r₀) :=
    Filter.Eventually.of_forall fun t z _ ↦
      (AnalyticOnNhd.eval_polynomial _) z (Set.mem_univ _)
  have hconv : TendstoUniformlyOn F (F t₀) (nhds t₀) (Metric.sphere c₀ r₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let diffPoly : ℂ[X] := (q - p).map (algebraMap ℝ ℂ)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Metric.sphere c₀ r₀, ‖diffPoly.eval z‖ ≤ M := by
      by_cases hne : (Metric.sphere c₀ r₀).Nonempty
      · obtain ⟨z₁, hz₁, hz₁_max⟩ := (isCompact_sphere c₀ r₀).exists_isMaxOn hne
          diffPoly.continuous.norm.continuousOn
        exact ⟨max 1 ‖diffPoly.eval z₁‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
          fun z hz ↦ le_trans (hz₁_max hz) (le_max_right _ _)⟩
      · exact ⟨1, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
    refine Metric.eventually_nhds_iff.mpr ⟨ε / M, div_pos hε hM.1, fun t ht z hz ↦ ?_⟩
    rw [Real.dist_eq] at ht
    have hdiff_eq : F t₀ z - F t z = ((t₀ - t : ℝ) : ℂ) * diffPoly.eval z := by
      simp only [F, ft, diffPoly, _root_.Polynomial.map_add, _root_.Polynomial.map_sub,
        _root_.Polynomial.map_mul, _root_.Polynomial.map_C, _root_.Polynomial.eval_add,
        _root_.Polynomial.eval_sub, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
        Complex.coe_algebraMap, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [dist_eq_norm, hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc |t - t₀| * ‖diffPoly.eval z‖
        ≤ |t - t₀| * M := mul_le_mul_of_nonneg_left (hM.2 z hz) (abs_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right ht hM.1
      _ = ε := div_mul_cancel₀ ε hM.1.ne'
  have hne_sph := sphere_eval_ne_zero_of_splits (hft_ne t₀ ht₀) (hsp t₀ ht₀)
    (hbound t₀ ht₀) hneq_b
  have hev := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hg_an hF_an hconv hne_sph
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have h1 := hδ hdist
  rwa [finsum_ball_eq_card_roots_filter_lt (hft_ne t ht) (hsp t ht) (hbound t ht),
    finsum_ball_eq_card_roots_filter_lt (hft_ne t₀ ht₀) (hsp t₀ ht₀) (hbound t₀ ht₀)] at h1

private lemma uniform_lower_root_bound {p q : ℝ[X]} {n : ℕ}
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff) (c : ℝ) :
    ∃ R : ℝ, |c| + 1 < R ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (C (1 - t) * p + C t * q).roots, -R < r := by
  let m_lc : ℝ := min p.leadingCoeff q.leadingCoeff
  have hm_pos : 0 < m_lc := lt_min hp_lc hq_lc
  let B_sum : ℝ := ∑ k ∈ Finset.range n, (|p.coeff k| + |q.coeff k|)
  let R : ℝ := max (|c| + 2) (1 + B_sum / m_lc + 1)
  refine ⟨R, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun t ht r hr ↦ ?_⟩
  let ft : ℝ[X] := C (1 - t) * p + C t * q
  obtain ⟨hdeg_t, hlc_eq, hft_ne⟩ := segPoly_ne_zero hp_deg hq_deg hp_lc hq_lc ht
  have hnd : ft.natDegree = n := (natDegree_eq_of_degree_eq_natCast hdeg_t).1
  have hlc_ge : m_lc ≤ ft.leadingCoeff := by
    rw [hlc_eq]
    have h1 : m_lc ≤ p.leadingCoeff := min_le_left _ _
    have h2 : m_lc ≤ q.leadingCoeff := min_le_right _ _
    nlinarith [ht.1, ht.2]
  have hev0 : ft.eval r = 0 := (_root_.Polynomial.mem_roots hft_ne).mp hr
  by_contra hle
  push Not at hle
  have hr_abs : 1 + B_sum / m_lc + 1 ≤ |r| := by
    have : 1 + B_sum / m_lc + 1 ≤ R := le_max_right _ _
    have hr_neg : r < 0 := by
      have : 0 < 1 + B_sum / m_lc + 1 := by positivity
      linarith
    rw [abs_of_neg hr_neg]; linarith
  have hr_gt1 : 1 < |r| := by
    have : 0 ≤ B_sum / m_lc := div_nonneg
      (Finset.sum_nonneg fun k _ ↦ by positivity) hm_pos.le
    linarith
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    have hC := _root_.Polynomial.eq_C_of_natDegree_eq_zero (hnd.trans h0)
    have hlc0 : ft.leadingCoeff = ft.coeff 0 := by rw [← _root_.Polynomial.coeff_natDegree, hnd, h0]
    rw [hC, eval_C, ← hlc0] at hev0
    linarith
  rw [_root_.Polynomial.eval_eq_sum_range, hnd, Finset.sum_range_succ] at hev0
  have hlead_eq : ft.coeff n * r ^ n = -(∑ k ∈ Finset.range n, ft.coeff k * r ^ k) := by linarith
  have hlead_abs : m_lc * |r| ^ n ≤ |∑ k ∈ Finset.range n, ft.coeff k * r ^ k| := by
    calc m_lc * |r| ^ n
        ≤ ft.leadingCoeff * |r| ^ n :=
          mul_le_mul_of_nonneg_right hlc_ge (pow_nonneg (abs_nonneg r) n)
      _ = |ft.coeff n * r ^ n| := by
          rw [abs_mul, abs_pow, ← hnd, _root_.Polynomial.coeff_natDegree,
            abs_of_pos (lt_of_lt_of_le hm_pos hlc_ge)]
      _ = |-(∑ k ∈ Finset.range n, ft.coeff k * r ^ k)| := by rw [hlead_eq]
      _ = |∑ k ∈ Finset.range n, ft.coeff k * r ^ k| := abs_neg _
  have htail_le : |∑ k ∈ Finset.range n, ft.coeff k * r ^ k| ≤ B_sum * |r| ^ (n - 1) := by
    calc |∑ k ∈ Finset.range n, ft.coeff k * r ^ k|
        ≤ ∑ k ∈ Finset.range n, |ft.coeff k * r ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, (|p.coeff k| + |q.coeff k|) * |r| ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_pow]
          have hcoeff_le : |ft.coeff k| ≤ |p.coeff k| + |q.coeff k| := by
            simp only [ft, coeff_add, coeff_C_mul]
            calc |(1 - t) * p.coeff k + t * q.coeff k|
                ≤ |(1 - t) * p.coeff k| + |t * q.coeff k| := abs_add_le _ _
              _ = (1 - t) * |p.coeff k| + t * |q.coeff k| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
              _ ≤ 1 * |p.coeff k| + 1 * |q.coeff k| := by
                  nlinarith [abs_nonneg (p.coeff k), abs_nonneg (q.coeff k), ht.1, ht.2]
              _ = |p.coeff k| + |q.coeff k| := by ring
          have hpow_le : |r| ^ k ≤ |r| ^ (n - 1) :=
            pow_le_pow_right₀ hr_gt1.le (by have := Finset.mem_range.mp hk; omega)
          exact mul_le_mul hcoeff_le hpow_le (pow_nonneg (abs_nonneg r) k) (by positivity)
      _ = B_sum * |r| ^ (n - 1) := (Finset.sum_mul _ _ _).symm
  have hpow_split : |r| ^ n = |r| * |r| ^ (n - 1) := by
    conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
  have hpos_pow : 0 < |r| ^ (n - 1) := pow_pos (by linarith) _
  have hdiv : m_lc * |r| ≤ B_sum := by
    have hcomb := le_trans hlead_abs htail_le
    rw [hpow_split] at hcomb
    nlinarith
  have : |r| ≤ B_sum / m_lc := (le_div_iff₀ hm_pos).mpr (by linarith)
  linarith

private lemma pairwise_interlace_common_root_step {n : ℕ} (hn2 : 2 ≤ n) {p q : ℝ[X]}
    (hp_sp : p.Splits) (hq_sp : q.Splits)
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p + C t * q).Splits)
    {r : ℝ} (hpr : p.IsRoot r) (hqr : q.IsRoot r)
    (ih : ∀ m < n, 1 ≤ m → ∀ {p' q' : ℝ[X]},
      p'.Splits → q'.Splits → 0 < p'.leadingCoeff → 0 < q'.leadingCoeff →
      p'.degree = (m : WithBot ℕ) → q'.degree = (m : WithBot ℕ) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p' + C t * q').Splits) →
      ∀ x : ℝ, (q'.roots.filter (· ≤ x)).card ≤ (p'.roots.filter (· ≤ x)).card + 1) :
    ∀ x : ℝ, (q.roots.filter (· ≤ x)).card ≤ (p.roots.filter (· ≤ x)).card + 1 := by
  obtain ⟨p₁, hp_eq⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hpr
  obtain ⟨q₁, hq_eq⟩ := _root_.Polynomial.dvd_iff_isRoot.mpr hqr
  have hp₁_ne : p₁ ≠ 0 := fun h0 ↦
    (natDegree_eq_of_degree_eq_natCast hp_deg).2 (by simp [hp_eq, h0])
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦
    (natDegree_eq_of_degree_eq_natCast hq_deg).2 (by simp [hq_eq, h0])
  have hp₁_deg : p₁.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    have h := hp_deg
    rw [hp_eq, _root_.Polynomial.degree_mul, _root_.Polynomial.degree_X_sub_C] at h
    cases hdp : p₁.degree with
    | bot => exact (hp₁_ne (_root_.Polynomial.degree_eq_bot.mp hdp)).elim
    | coe m =>
      rw [hdp] at h
      have hm : 1 + m = n := WithBot.coe_injective h
      exact congrArg (fun k : ℕ ↦ (k : WithBot ℕ)) (by omega)
  have hq₁_deg : q₁.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
    have h := hq_deg
    rw [hq_eq, _root_.Polynomial.degree_mul, _root_.Polynomial.degree_X_sub_C] at h
    cases hdq : q₁.degree with
    | bot => exact (hq₁_ne (_root_.Polynomial.degree_eq_bot.mp hdq)).elim
    | coe m =>
      rw [hdq] at h
      have hm : 1 + m = n := WithBot.coe_injective h
      exact congrArg (fun k : ℕ ↦ (k : WithBot ℕ)) (by omega)
  have hp₁_lc : 0 < p₁.leadingCoeff := by
    have h := hp_lc
    rwa [hp_eq, _root_.Polynomial.leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at h
  have hq₁_lc : 0 < q₁.leadingCoeff := by
    have h := hq_lc
    rwa [hq_eq, _root_.Polynomial.leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at h
  have hp₁_sp : p₁.Splits :=
    hp_sp.of_dvd (hp_eq ▸ (natDegree_eq_of_degree_eq_natCast hp_deg).2)
      ⟨X - C r, by rw [hp_eq, mul_comm]⟩
  have hq₁_sp : q₁.Splits :=
    hq_sp.of_dvd (hq_eq ▸ (natDegree_eq_of_degree_eq_natCast hq_deg).2)
      ⟨X - C r, by rw [hq_eq, mul_comm]⟩
  have hseg₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p₁ + C t * q₁).Splits := fun t ht ↦ by
    have hfac : C (1 - t) * p + C t * q = (X - C r) * (C (1 - t) * p₁ + C t * q₁) := by
      rw [hp_eq, hq_eq]; ring
    have hne_comb := (segPoly_ne_zero hp_deg hq_deg hp_lc hq_lc ht).2.2
    exact (hseg t ht).of_dvd hne_comb ⟨X - C r, by rw [hfac, mul_comm]⟩
  have hih := ih (n - 1) (by omega) (by omega) hp₁_sp hq₁_sp hp₁_lc hq₁_lc
    hp₁_deg hq₁_deg hseg₁
  intro x
  have hr_p : p.roots = r ::ₘ p₁.roots := by
    have hm : (X - C r) * p₁ ≠ 0 :=
      hp_eq ▸ (natDegree_eq_of_degree_eq_natCast hp_deg).2
    rw [hp_eq, _root_.Polynomial.roots_mul hm, _root_.Polynomial.roots_X_sub_C,
      Multiset.singleton_add]
  have hr_q : q.roots = r ::ₘ q₁.roots := by
    have hm : (X - C r) * q₁ ≠ 0 :=
      hq_eq ▸ (natDegree_eq_of_degree_eq_natCast hq_deg).2
    rw [hq_eq, _root_.Polynomial.roots_mul hm, _root_.Polynomial.roots_X_sub_C,
      Multiset.singleton_add]
  rw [hr_p, hr_q, Multiset.filter_cons, Multiset.filter_cons]
  have := hih x
  split_ifs <;> simp <;> omega

private lemma wronskian_ne_zero_of_no_common_root {n : ℕ} (hn2 : 2 ≤ n) {p q : ℝ[X]}
    (hp_sp : p.Splits) (hp_deg : p.degree = (n : WithBot ℕ))
    (hcommon : ∀ r : ℝ, p.IsRoot r → ¬ q.IsRoot r) :
    p * q.derivative - p.derivative * q ≠ 0 := by
  let W : ℝ[X] := p * q.derivative - p.derivative * q
  change W ≠ 0
  let r₀ : ℝ := sortedRoot p (n := n) ⟨0, by omega⟩
  have hpr₀ : p.IsRoot r₀ := isRoot_sortedRoot hp_sp hp_deg ⟨0, by omega⟩
  have hqr₀ : ¬ q.IsRoot r₀ := hcommon r₀ hpr₀
  have hp_ne : p ≠ 0 := (natDegree_eq_of_degree_eq_natCast hp_deg).2
  set k := p.rootMultiplicity r₀
  have hk_pos : 1 ≤ k :=
    Nat.succ_le_of_lt ((_root_.Polynomial.rootMultiplicity_pos hp_ne).mpr hpr₀)
  obtain ⟨u, hp_fac, hu_ndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp_ne r₀
  have hu_eval : u.eval r₀ ≠ 0 := fun h0 ↦ hu_ndvd (_root_.Polynomial.dvd_iff_isRoot.mpr h0)
  intro hW0
  have hdvd_pq' : (X - C r₀) ^ k ∣ p * q.derivative := by
    rw [hp_fac]; exact ⟨u * q.derivative, by ring⟩
  have hdvd_p'q : (X - C r₀) ^ k ∣ p.derivative * q := by
    have : p.derivative * q = p * q.derivative - W := by simp [W]
    rw [this, hW0, sub_zero]; exact hdvd_pq'
  have hp_deriv : p.derivative =
      C (k : ℝ) * (X - C r₀) ^ (k - 1) * u + (X - C r₀) ^ k * u.derivative := by
    conv_lhs => rw [hp_fac]
    rw [_root_.Polynomial.derivative_mul]
    have hpow_d : ((X - C r₀) ^ k).derivative = C (k : ℝ) * (X - C r₀) ^ (k - 1) := by
      rw [_root_.Polynomial.derivative_pow, _root_.Polynomial.derivative_sub,
        _root_.Polynomial.derivative_X, _root_.Polynomial.derivative_C, sub_zero, mul_one]
    rw [hpow_d, mul_assoc]
  rw [hp_deriv, add_mul] at hdvd_p'q
  have hdvd_first : (X - C r₀) ^ k ∣ C (k : ℝ) * (X - C r₀) ^ (k - 1) * u * q :=
    (dvd_add_left ⟨u.derivative * q, by ring⟩).mp hdvd_p'q
  rcases hdvd_first with ⟨v, hv⟩
  have hpow_k : (X - C r₀) ^ k = (X - C r₀) ^ (k - 1) * (X - C r₀) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_add, pow_one]
  have hcancel : C (k : ℝ) * u * q = (X - C r₀) * v := by
    apply mul_left_cancel₀ (pow_ne_zero (k - 1) (_root_.Polynomial.X_sub_C_ne_zero r₀))
    calc (X - C r₀) ^ (k - 1) * (C (k : ℝ) * u * q)
        = C (k : ℝ) * (X - C r₀) ^ (k - 1) * u * q := by ring
      _ = (X - C r₀) ^ k * v := hv
      _ = (X - C r₀) ^ (k - 1) * ((X - C r₀) * v) := by rw [hpow_k, mul_assoc]
  have hev := congrArg (_root_.Polynomial.eval r₀) hcancel
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul] at hev
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  exact hqr₀ ((mul_eq_zero.mp hev).resolve_left (mul_ne_zero hk_ne hu_eval))

private lemma constant_root_count_on_subinterval {n : ℕ} {p q : ℝ[X]}
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p + C t * q).Splits)
    {R c : ℝ} (hR_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ (C (1 - t) * p + C t * q).roots, -R < r)
    (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hne_on : ∀ t ∈ Set.Icc a b, (C (1 - t) * p + C t * q).eval c ≠ 0) :
    (((C (1 - a) * p + C a * q).roots).filter (· < c)).card =
      (((C (1 - b) * p + C b * q).roots).filter (· < c)).card := by
  let ft (t : ℝ) : ℝ[X] := C (1 - t) * p + C t * q
  let Nc (t : ℝ) : ℕ := ((ft t).roots.filter (· < c)).card
  change Nc a = Nc b
  let S_eq : Set ℝ := {t ∈ Set.Icc a b | Nc t = Nc a}
  have hopen_S : IsOpen ((Subtype.val : Set.Icc a b → ℝ) ⁻¹' S_eq) := by
    rw [Metric.isOpen_iff]
    rintro ⟨t, ht_ab⟩ htS
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht_ab.1, le_trans ht_ab.2 hb1⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := locally_constant_root_count hp_deg hq_deg hp_lc hq_lc
      hseg ht01 hR_bound (hne_on t ht_ab)
    refine ⟨δ, hδ_pos, fun ⟨t', ht'_ab⟩ hdist ↦ ?_⟩
    have ht'01 : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht'_ab.1, le_trans ht'_ab.2 hb1⟩
    have hdist' : |t' - t| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    exact ⟨ht'_ab, (hδ t' ht'01 hdist').trans htS.2⟩
  have hclosed_S : IsClosed ((Subtype.val : Set.Icc a b → ℝ) ⁻¹' S_eq) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro ⟨t, ht_ab⟩ ht_not
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht_ab.1, le_trans ht_ab.2 hb1⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := locally_constant_root_count hp_deg hq_deg hp_lc hq_lc
      hseg ht01 hR_bound (hne_on t ht_ab)
    refine ⟨δ, hδ_pos, fun ⟨t', ht'_ab⟩ hdist ht'S ↦ ht_not ?_⟩
    have ht'01 : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht'_ab.1, le_trans ht'_ab.2 hb1⟩
    have hdist' : |t' - t| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    exact ⟨ht_ab, (hδ t' ht'01 hdist').symm.trans ht'S.2⟩
  obtain ⟨u, hu_open, hu_eq⟩ := isOpen_induced_iff.mp hopen_S
  obtain ⟨v, hv_open, hv_eq⟩ := isOpen_induced_iff.mp hclosed_S.isOpen_compl
  by_contra hne_ab
  have ha_u : a ∈ Set.Icc a b ∩ u := by
    refine ⟨⟨le_rfl, hab⟩, ?_⟩
    have hmem : (⟨a, ⟨le_rfl, hab⟩⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' S_eq :=
      ⟨⟨le_rfl, hab⟩, rfl⟩
    rwa [← hu_eq] at hmem
  have hb_v : b ∈ Set.Icc a b ∩ v := by
    refine ⟨⟨hab, le_rfl⟩, ?_⟩
    have hmem : (⟨b, ⟨hab, le_rfl⟩⟩ : Set.Icc a b) ∈ (Subtype.val ⁻¹' S_eq)ᶜ :=
      fun hbS ↦ hne_ab hbS.2.symm
    rwa [← hv_eq] at hmem
  have hcov : Set.Icc a b ⊆ u ∪ v := fun t ht ↦ by
    by_cases htS : (⟨t, ht⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' S_eq
    · rw [← hu_eq] at htS; exact Or.inl htS
    · have htS' : (⟨t, ht⟩ : Set.Icc a b) ∈ (Subtype.val ⁻¹' S_eq)ᶜ := htS
      rw [← hv_eq] at htS'; exact Or.inr htS'
  obtain ⟨x, hx_ab, hxu, hxv⟩ :=
    (isConnected_Icc hab).isPreconnected u v hu_open hv_open hcov ⟨a, ha_u⟩ ⟨b, hb_v⟩
  have hx1 : (⟨x, hx_ab⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' S_eq := by
    rwa [← hu_eq]
  have hx2 : (⟨x, hx_ab⟩ : Set.Icc a b) ∈ (Subtype.val ⁻¹' S_eq)ᶜ := by
    rwa [← hv_eq]
  exact hx2 hx1

private lemma crossing_simple_root_and_uniqueness {n : ℕ} {p q : ℝ[X]}
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    {c : ℝ} (hpc_ne : p.eval c ≠ 0) (hqc_ne : q.eval c ≠ 0)
    (hWc_ne : (p * q.derivative - p.derivative * q).eval c ≠ 0)
    {t_star : ℝ} (ht_star : t_star ∈ Set.Icc (0 : ℝ) 1)
    (hft_c0 : (C (1 - t_star) * p + C t_star * q).eval c = 0) :
    0 < t_star ∧ t_star < 1 ∧
      (∀ t, (C (1 - t) * p + C t * q).eval c = 0 → t = t_star) ∧
      Multiset.count c (C (1 - t_star) * p + C t_star * q).roots = 1 := by
  let W : ℝ[X] := p * q.derivative - p.derivative * q
  let ft (t : ℝ) : ℝ[X] := C (1 - t) * p + C t * q
  have ht_gt0 : 0 < t_star := lt_of_le_of_ne ht_star.1 fun h0 ↦ by
    rw [← h0] at hft_c0; simp [hpc_ne] at hft_c0
  have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_star.2 fun h1 ↦ by
    rw [h1] at hft_c0; simp [hqc_ne] at hft_c0
  have hpq_diff : q.eval c ≠ p.eval c := fun heq ↦ by
    have : (ft t_star).eval c = p.eval c := by
      simp only [ft, eval_add, eval_mul, eval_C, heq]; ring
    exact hpc_ne (this ▸ hft_c0)
  have huniq_zero : ∀ t, (ft t).eval c = 0 → t = t_star := fun t ht0 ↦ by
    have h1 : (1 - t) * p.eval c + t * q.eval c = 0 := by simpa [ft] using ht0
    have h2 : (1 - t_star) * p.eval c + t_star * q.eval c = 0 := by simpa [ft] using hft_c0
    have : (t - t_star) * (q.eval c - p.eval c) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hpq_diff))
  have hderiv_ne : (ft t_star).derivative.eval c ≠ 0 := fun hd0 ↦ by
    have h1 : (1 - t_star) * p.eval c + t_star * q.eval c = 0 := by simpa [ft] using hft_c0
    have h2 : (1 - t_star) * p.derivative.eval c + t_star * q.derivative.eval c = 0 := by
      simpa [ft] using hd0
    have hW_eq : t_star * (p.eval c * q.derivative.eval c -
        p.derivative.eval c * q.eval c) = 0 :=
      calc t_star * (p.eval c * q.derivative.eval c - p.derivative.eval c * q.eval c)
          = p.eval c * ((1 - t_star) * p.derivative.eval c + t_star * q.derivative.eval c) -
              p.derivative.eval c * ((1 - t_star) * p.eval c + t_star * q.eval c) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hWev : W.eval c = p.eval c * q.derivative.eval c -
        p.derivative.eval c * q.eval c := by simp [W]
    exact hWc_ne (hWev.trans ((mul_eq_zero.mp hW_eq).resolve_left ht_gt0.ne'))
  have hft_star_ne := (segPoly_ne_zero hp_deg hq_deg hp_lc hq_lc ht_star).2.2
  have hmult1 : Multiset.count c (ft t_star).roots = 1 := by
    rw [_root_.Polynomial.count_roots]
    have hpos_m : 0 < (ft t_star).rootMultiplicity c :=
      (_root_.Polynomial.rootMultiplicity_pos hft_star_ne).mpr hft_c0
    by_contra hne1
    have hge2 : 2 ≤ (ft t_star).rootMultiplicity c := by omega
    obtain ⟨u, hfac, _⟩ :=
      (ft t_star).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hft_star_ne c
    have hpow2 : (X - C c) ^ 2 ∣ ft t_star :=
      dvd_trans (pow_dvd_pow (X - C c) hge2) ⟨u, hfac⟩
    rcases hpow2 with ⟨v, hv⟩
    have hd : (ft t_star).derivative.eval c = 0 := by
      rw [hv, _root_.Polynomial.derivative_mul, sq, _root_.Polynomial.derivative_mul,
        _root_.Polynomial.derivative_sub, _root_.Polynomial.derivative_X,
        _root_.Polynomial.derivative_C, sub_zero]
      simp
    exact hderiv_ne hd
  exact ⟨ht_gt0, ht_lt1, huniq_zero, hmult1⟩

private lemma crossing_root_count_contradiction {n j : ℕ} {p q : ℝ[X]}
    (hp_deg : p.degree = (n : WithBot ℕ)) (hq_deg : q.degree = (n : WithBot ℕ))
    (hp_lc : 0 < p.leadingCoeff) (hq_lc : 0 < q.leadingCoeff)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p + C t * q).Splits)
    {R c : ℝ} (hc_gt_negR : -R < c)
    (hR_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (C (1 - t) * p + C t * q).roots, -R < r)
    (hNc0_le : (((C (1 - (0 : ℝ)) * p + C (0 : ℝ) * q).roots).filter (· < c)).card ≤ j)
    (hNc1_ge : j + 2 ≤ (((C (1 - (1 : ℝ)) * p + C (1 : ℝ) * q).roots).filter (· < c)).card)
    {t_star : ℝ} (ht_star : t_star ∈ Set.Icc (0 : ℝ) 1)
    (hft_c0 : (C (1 - t_star) * p + C t_star * q).eval c = 0)
    (ht_gt0 : 0 < t_star) (ht_lt1 : t_star < 1)
    (huniq_zero : ∀ t, (C (1 - t) * p + C t * q).eval c = 0 → t = t_star)
    (hmult1 : Multiset.count c (C (1 - t_star) * p + C t_star * q).roots = 1) : False := by
  let ft (t : ℝ) : ℝ[X] := C (1 - t) * p + C t * q
  let Nc (t : ℝ) : ℕ := ((ft t).roots.filter (· < c)).card
  change Nc 0 ≤ j at hNc0_le
  change j + 2 ≤ Nc 1 at hNc1_ge
  change Multiset.count c (ft t_star).roots = 1 at hmult1
  have hft_star_ne := (segPoly_ne_zero hp_deg hq_deg hp_lc hq_lc ht_star).2.2
  have hconst_subinterval : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ Set.Icc a b, (ft t).eval c ≠ 0) → Nc a = Nc b :=
    constant_root_count_on_subinterval hp_deg hq_deg hp_lc hq_lc hseg hR_bound
  let other : Finset ℝ := (ft t_star).roots.toFinset.erase c
  have hex_eta : ∃ η : ℝ, 0 < η ∧ η < (c + R) / 2 ∧ η < 1 ∧
      ∀ r ∈ other, η < |r - c| := by
    by_cases hoth : other.Nonempty
    · let dists := other.image fun r ↦ |r - c|
      have hd_ne : dists.Nonempty := hoth.image _
      have hd_pos : 0 < dists.min' hd_ne := by
        rcases Finset.mem_image.mp (dists.min'_mem hd_ne) with ⟨r, hr, heq⟩
        rw [← heq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hr).1)
      refine ⟨min (min ((c + R) / 4) (1 / 2)) (dists.min' hd_ne / 2),
        lt_min (lt_min (by linarith) (by norm_num)) (half_pos hd_pos),
        lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith)),
        lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)),
        fun r hr ↦ ?_⟩
      have hle := dists.min'_le _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      linarith [min_le_right (min ((c + R) / 4) (1 / 2)) (dists.min' hd_ne / 2)]
    · exact ⟨min ((c + R) / 4) (1 / 2), lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num),
        fun r hr ↦ (hoth ⟨r, hr⟩).elim⟩
  rcases hex_eta with ⟨η, hη_pos, hη_R, hη_1, hη_sep⟩
  have hbound_shift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ (ft t).roots, -(R + 1) < r := fun t ht r hr ↦ by
    have := hR_bound t ht r hr; linarith
  have hne_minus : (ft t_star).eval (c - η) ≠ 0 := fun h0 ↦ by
    have hmem : c - η ∈ (ft t_star).roots :=
      (_root_.Polynomial.mem_roots hft_star_ne).mpr h0
    have hmem_oth : c - η ∈ other :=
      Finset.mem_erase.mpr ⟨by linarith, Multiset.mem_toFinset.mpr hmem⟩
    have := hη_sep (c - η) hmem_oth
    rw [show c - η - c = -η by ring, abs_neg, abs_of_pos hη_pos] at this
    linarith
  have hne_plus : (ft t_star).eval (c + η) ≠ 0 := fun h0 ↦ by
    have hmem : c + η ∈ (ft t_star).roots :=
      (_root_.Polynomial.mem_roots hft_star_ne).mpr h0
    have hmem_oth : c + η ∈ other :=
      Finset.mem_erase.mpr ⟨by linarith, Multiset.mem_toFinset.mpr hmem⟩
    have := hη_sep (c + η) hmem_oth
    rw [show c + η - c = η by ring, abs_of_pos hη_pos] at this
    linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := locally_constant_root_count hp_deg hq_deg hp_lc hq_lc
    hseg ht_star (R := R + 1) (b := c - η) hbound_shift hne_minus
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := locally_constant_root_count hp_deg hq_deg hp_lc hq_lc
    hseg ht_star (R := R + 1) (b := c + η) hbound_shift hne_plus
  set δ := min (min δ₁ δ₂) (min (t_star / 2) ((1 - t_star) / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos)
    (lt_min (by linarith) (by linarith))
  let t₁ := t_star - δ / 2
  let t₂ := t_star + δ / 2
  have ht₁_01 : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
    have : δ ≤ t_star / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    exact ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have ht₂_01 : t₂ ∈ Set.Icc (0 : ℝ) 1 := by
    have : δ ≤ (1 - t_star) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩
  have hNc_t1 : Nc 0 = Nc t₁ := hconst_subinterval 0 t₁ le_rfl ht₁_01.1 ht₁_01.2
    fun t ht h0 ↦ by
      have := huniq_zero t h0
      have : δ ≤ t_star / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp [t₁] at ht; linarith [ht.2]
  have hNc_t2 : Nc t₂ = Nc 1 := hconst_subinterval t₂ 1 ht₂_01.1 ht₂_01.2 le_rfl
    fun t ht h0 ↦ by
      have := huniq_zero t h0
      dsimp [t₂] at ht; linarith [ht.1]
  have hminus_eq : ((ft t₁).roots.filter (· < c - η)).card =
      ((ft t_star).roots.filter (· < c - η)).card :=
    hδ₁ t₁ ht₁_01 (by
      have : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
      rw [show t₁ - t_star = -(δ / 2) by dsimp [t₁]; ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      linarith)
  have hplus_eq : ((ft t₂).roots.filter (· < c + η)).card =
      ((ft t_star).roots.filter (· < c + η)).card :=
    hδ₂ t₂ ht₂_01 (by
      have : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
      rw [show t₂ - t_star = δ / 2 by dsimp [t₂]; ring, abs_of_pos (half_pos hδ_pos)]
      linarith)
  have hgap_star : ((ft t_star).roots.filter (· < c + η)).card =
      ((ft t_star).roots.filter (· < c - η)).card + 1 := by
    rw [← Multiset.toFinset_sum_count_eq ((ft t_star).roots.filter (· < c + η)),
      ← Multiset.toFinset_sum_count_eq ((ft t_star).roots.filter (· < c - η))]
    have hset_eq : ((ft t_star).roots.filter (· < c + η)).toFinset =
        insert c ((ft t_star).roots.filter (· < c - η)).toFinset := by
      ext r
      simp only [Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hr_mem, hr_lt⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hrc : r = c
        · exact Or.inl hrc
        · right
          refine ⟨hr_mem, ?_⟩
          have hsep := hη_sep r (Finset.mem_erase.mpr ⟨hrc,
            Multiset.mem_toFinset.mpr hr_mem⟩)
          rcases abs_cases (r - c) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · rcases h with rfl | ⟨hr_mem, hr_lt⟩
        · exact ⟨(_root_.Polynomial.mem_roots hft_star_ne).mpr hft_c0, by linarith⟩
        · exact ⟨hr_mem, by linarith⟩
    have hc_notin : c ∉ ((ft t_star).roots.filter (· < c - η)).toFinset := by
      simp [show ¬ c < c - η by linarith]
    have hc_cnt : Multiset.count c ((ft t_star).roots.filter (· < c + η)) = 1 := by
      simp [show c < c + η by linarith, hmult1]
    rw [hset_eq, Finset.sum_insert hc_notin, hc_cnt, add_comm 1]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Multiset.mem_toFinset, Multiset.mem_filter] at hr
    simp [show r < c + η by linarith [hr.2], hr.2]
  have hle_t1 : ((ft t₁).roots.filter (· < c - η)).card ≤ Nc t₁ :=
    multiset_card_filter_le_of_imp (ft t₁).roots fun _ hr ↦ by linarith
  have hle_t2 : Nc t₂ ≤ ((ft t₂).roots.filter (· < c + η)).card :=
    multiset_card_filter_le_of_imp (ft t₂).roots fun _ hr ↦ by linarith
  omega

private lemma pairwise_interlace_of_segment_splits :
    ∀ n : ℕ, 1 ≤ n → ∀ {p q : ℝ[X]},
      p.Splits → q.Splits →
      0 < p.leadingCoeff → 0 < q.leadingCoeff →
      p.degree = (n : WithBot ℕ) → q.degree = (n : WithBot ℕ) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * p + C t * q).Splits) →
      ∀ x : ℝ, (q.roots.filter (· ≤ x)).card ≤ (p.roots.filter (· ≤ x)).card + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn p q hp_sp hq_sp hp_lc hq_lc hp_deg hq_deg hseg
    by_cases hn1 : n = 1
    · subst hn1; intro x
      have hcard_q : q.roots.card = 1 := by
        rw [_root_.Polynomial.splits_iff_card_roots.mp hq_sp,
          (natDegree_eq_of_degree_eq_natCast hq_deg).1]
      have hle1 : (q.roots.filter (· ≤ x)).card ≤ 1 :=
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq hcard_q
      omega
    · have hn2 : 2 ≤ n := by omega
      by_cases hcommon : ∃ r : ℝ, p.IsRoot r ∧ q.IsRoot r
      · rcases hcommon with ⟨r, hpr, hqr⟩
        exact pairwise_interlace_common_root_step hn2 hp_sp hq_sp hp_lc hq_lc
          hp_deg hq_deg hseg hpr hqr ih
      · push Not at hcommon
        by_contra hnot_all
        push Not at hnot_all
        have hnot_pair : ¬ ∀ (j : ℕ) (hj : j + 1 < n),
            sortedRoot p (n := n) ⟨j, by omega⟩ ≤ sortedRoot q (n := n) ⟨j + 1, hj⟩ := by
          intro hpair
          rcases hnot_all with ⟨x₀, hx₀⟩
          set m := (q.roots.filter (· ≤ x₀)).card
          have hm2 : 2 ≤ m := by omega
          have hm_le : m ≤ n :=
            (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
              ((_root_.Polynomial.splits_iff_card_roots.mp hq_sp).trans
                (natDegree_eq_of_degree_eq_natCast hq_deg).1)
          have hq_le : sortedRoot q (n := n) ⟨m - 1, by omega⟩ ≤ x₀ :=
            (le_card_filter_roots_le_iff hq_sp hq_deg ⟨m - 1, by omega⟩ x₀).mp (by dsimp; omega)
          have hidx_eq : (⟨m - 2 + 1, by omega⟩ : Fin n) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [← hidx_eq] at hq_le
          have hp_le : sortedRoot p (n := n) ⟨m - 2, by omega⟩ ≤ x₀ :=
            le_trans (hpair (m - 2) (by omega)) hq_le
          have hp_cnt := (le_card_filter_roots_le_iff hp_sp hp_deg ⟨m - 2, by omega⟩ x₀).mpr hp_le
          dsimp at hp_cnt
          omega
        push Not at hnot_pair
        rcases hnot_pair with ⟨j, hj, hlt_roots⟩
        set γ₁ := sortedRoot q (n := n) ⟨j + 1, hj⟩
        set β₀ := sortedRoot p (n := n) ⟨j, by omega⟩
        let W : ℝ[X] := p * q.derivative - p.derivative * q
        have hW_ne : W ≠ 0 := wronskian_ne_zero_of_no_common_root hn2 hp_sp hp_deg hcommon
        let bad : Finset ℝ := p.roots.toFinset ∪ q.roots.toFinset ∪ W.roots.toFinset
        have hex_c : ∃ c ∈ Set.Ioo γ₁ β₀, c ∉ bad := by
          by_contra hall
          push Not at hall
          have hinf : (Set.Ioo γ₁ β₀).Infinite := Set.Ioo_infinite hlt_roots
          exact hinf (bad.finite_toSet.subset fun x hx ↦ hall x hx)
        rcases hex_c with ⟨c, ⟨hγ_lt_c, hc_lt_β⟩, hc_not_bad⟩
        have hpc_ne : p.eval c ≠ 0 := fun h0 ↦ hc_not_bad (Finset.mem_union_left _
          (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
            ((_root_.Polynomial.mem_roots (natDegree_eq_of_degree_eq_natCast hp_deg).2).mpr h0))))
        have hqc_ne : q.eval c ≠ 0 := fun h0 ↦ hc_not_bad (Finset.mem_union_left _
          (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
            ((_root_.Polynomial.mem_roots (natDegree_eq_of_degree_eq_natCast hq_deg).2).mpr h0))))
        have hWc_ne : W.eval c ≠ 0 := fun h0 ↦ hc_not_bad (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hW_ne).mpr h0)))
        obtain ⟨R, hR_gt, hR_bound⟩ := uniform_lower_root_bound hp_deg hq_deg hp_lc hq_lc c
        have hc_gt_negR : -R < c := by have := neg_le_abs c; linarith
        let ft (t : ℝ) : ℝ[X] := C (1 - t) * p + C t * q
        let Nc (t : ℝ) : ℕ := ((ft t).roots.filter (· < c)).card
        have hNc0_le : Nc 0 ≤ j := by
          have hft0 : ft 0 = p := by simp [ft]
          dsimp [Nc]; rw [hft0]
          have hle : (p.roots.filter (· < c)).card ≤ (p.roots.filter (· ≤ c)).card :=
            multiset_card_filter_le_of_imp p.roots fun _ h ↦ h.le
          by_contra hgt
          have hj1 : j + 1 ≤ (p.roots.filter (· ≤ c)).card := by omega
          have := (le_card_filter_roots_le_iff hp_sp hp_deg ⟨j, by omega⟩ c).mp hj1
          linarith
        have hNc1_ge : j + 2 ≤ Nc 1 := by
          have hft1 : ft 1 = q := by simp [ft]
          dsimp [Nc]; rw [hft1]
          have heq_filt : q.roots.filter (· < c) = q.roots.filter (· ≤ c) :=
            Multiset.filter_congr fun r hr ↦
              ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h fun hrc ↦
                hqc_ne (hrc ▸ (_root_.Polynomial.mem_roots
                  (natDegree_eq_of_degree_eq_natCast hq_deg).2).mp hr)⟩
          rw [heq_filt]
          exact (le_card_filter_roots_le_iff hq_sp hq_deg ⟨j + 1, hj⟩ c).mpr hγ_lt_c.le
        have hconst_subinterval : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
            (∀ t ∈ Set.Icc a b, (ft t).eval c ≠ 0) → Nc a = Nc b :=
          constant_root_count_on_subinterval hp_deg hq_deg hp_lc hq_lc hseg hR_bound
        by_cases hex_zero : ∃ t ∈ Set.Icc (0 : ℝ) 1, (ft t).eval c = 0
        · rcases hex_zero with ⟨t_star, ht_star, hft_c0⟩
          obtain ⟨ht_gt0, ht_lt1, huniq_zero, hmult1⟩ :=
            crossing_simple_root_and_uniqueness hp_deg hq_deg hp_lc hq_lc
              hpc_ne hqc_ne hWc_ne ht_star hft_c0
          exact crossing_root_count_contradiction hp_deg hq_deg hp_lc hq_lc hseg
            hc_gt_negR hR_bound hNc0_le hNc1_ge ht_star hft_c0
            ht_gt0 ht_lt1 huniq_zero hmult1
        · push Not at hex_zero
          have heq01 : Nc 0 = Nc 1 := hconst_subinterval 0 1 le_rfl zero_le_one le_rfl hex_zero
          omega

/-- **Dedieu–Fell–Chudnovsky–Seymour–Fisk Convexity Criterion**: a finite family
`f : ι → ℝ[X]` of polynomials of common degree `n` with positive leading coefficients has a common
interlacing if and only if every convex combination `∑ i, C (lam i) * f i` splits over `ℝ`. -/
theorem haveCommonInterlacing_iff_convex_splits {ι : Type*} [Fintype ι]
    {n : ℕ} {f : ι → ℝ[X]} (hdeg : ∀ i, (f i).degree = (n : WithBot ℕ))
    (hlc : ∀ i, 0 < (f i).leadingCoeff) :
    HaveCommonInterlacing n f ↔
      ∀ lam : ι → ℝ, (∀ i, 0 ≤ lam i) → ∑ i : ι, lam i = 1 →
        (∑ i : ι, C (lam i) * f i).Splits := by
  classical
  refine ⟨fun hf lam hlam hsum ↦ hf.splits_convex hlam hsum, fun hconv ↦ ?_⟩
  have hsp_each : ∀ i : ι, (f i).Splits := fun i₀ ↦ by
    have h := hconv (fun i ↦ if i = i₀ then 1 else 0)
      (fun i ↦ by split_ifs <;> norm_num) (by simp)
    simpa using h
  rw [haveCommonInterlacing_iff_pairwise_sortedRoot_le]
  refine ⟨fun i ↦ ⟨hsp_each i, hlc i, hdeg i⟩, fun a b j hj ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  by_cases hab : a = b
  · subst hab
    exact sortedRoot_monotone (hsp_each a) (hdeg a) (Fin.le_def.mpr (by dsimp; omega))
  · have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f a + C t * f b).Splits := fun t ht ↦ by
      let lam : ι → ℝ := fun i ↦ if i = a then 1 - t else if i = b then t else 0
      have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ by
        dsimp [lam]; split_ifs <;> linarith [ht.1, ht.2]
      have hlam_sum : ∑ i : ι, lam i = 1 := by
        have hsub : ({a, b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [lam, hi.1, hi.2]), Finset.sum_pair hab]
        simp [lam, Ne.symm hab]
      have hsum_eq : (∑ i : ι, C (lam i) * f i) = C (1 - t) * f a + C t * f b := by
        have hsub : ({a, b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [lam, hi.1, hi.2]), Finset.sum_pair hab]
        simp [lam, Ne.symm hab]
      simpa [hsum_eq] using hconv lam hlam_nn hlam_sum
    have hcnt := pairwise_interlace_of_segment_splits n hn1 (hsp_each a) (hsp_each b)
      (hlc a) (hlc b) (hdeg a) (hdeg b) hseg (sortedRoot (f b) (n := n) ⟨j + 1, hj⟩)
    have hge_b : j + 2 ≤ ((f b).roots.filter (· ≤ sortedRoot (f b) (n := n) ⟨j + 1, hj⟩)).card :=
      (le_card_filter_roots_le_iff (hsp_each b) (hdeg b) ⟨j + 1, hj⟩ _).mpr le_rfl
    have hge_a : j + 1 ≤ ((f a).roots.filter (· ≤ sortedRoot (f b) (n := n) ⟨j + 1, hj⟩)).card :=
      by omega
    exact (le_card_filter_roots_le_iff (hsp_each a) (hdeg a) ⟨j, by omega⟩ _).mp hge_a

end FiskConvexity

end PaperLib.Polynomial
