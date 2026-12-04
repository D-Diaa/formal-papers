module

public import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
public import PaperLib.Optimization.SumOfSquares.UnivariatePreordering

import PaperLib.ModelTheory.OMinimality.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Kuhlmann–Marshall–Schwartz Nichtnegativstellensatz and Univariate SOS Exactness

This module establishes the **Kuhlmann–Marshall–Schwartz Nichtnegativstellensatz** for univariate
polynomials nonnegative on compact basic closed semialgebraic subsets of $\mathbb{R}$, together
with univariate sum-of-squares optimization exactness under simple-root and pairwise coprimality
hypotheses:

1. **Semialgebraic and o-minimal structure of `uniClosedSet ps qs`**:
   `isSemialgebraic_uniClosedSet`, `isFiniteUnionOfPointsAndIntervals_uniClosedSet`,
   `finite_frontier_uniClosedSet`, and the one-sided neighborhood dichotomy at boundary points
   without isolated points (`exists_side_of_mem_frontier`).
2. **Kuhlmann–Marshall–Schwartz Nichtnegativstellensatz**:
   for `ps : List ℝ[X]` cutting out a compact set `S = uniClosedSet ps []` with no isolated points,
   `exists_mem_uniPreorderingCone_of_endpoint_simple` and
   `mem_iUnion_uniPreorderingCone_iff_endpoint_simple` prove that every polynomial nonnegative on
   `S` belongs to `⋃ k ≥ 1, uniPreorderingCone ps [] k` if and only if every boundary point
   $a \in \mathrm{frontier}\,S$ is a simple root of some $p \in ps$.
3. **Univariate SOS hierarchy exactness**:
   assuming `IsCompact (uniClosedSet ps qs)`, simple real roots on `ps`, pairwise absence of
   common real roots among distinct generators in `ps`, and either empty/zero equalities or a
   nonzero equality polynomial with simple real roots,
   `exists_sub_C_mem_uniPreorderingCone_of_simple`,
   `uniPreorderingLowerBound_eq_uniPolyInf_of_simple`, and
   `uniPreorderingSup_eq_uniPolyInf_of_simple` establish finite-order attainment of $\rho^\star$.
4. **Multi-interval and endpoint sharpness witnesses**:
   `disjoint_intervals_mem_iUnion_uniPreorderingCone` verifies membership on the two-interval
   compact set $[0, 1] \cup [2, 3]$, while `not_mem_iUnion_uniPreorderingCone_double_endpoint`
   shows necessity of the simple-endpoint condition on `[(1 + X) * (1 - X) ^ 3]`.

## Main declarations

- `Optimization.SumOfSquares.isSemialgebraic_uniClosedSet`,
  `Optimization.SumOfSquares.isFiniteUnionOfPointsAndIntervals_uniClosedSet`,
  `Optimization.SumOfSquares.finite_frontier_uniClosedSet`,
  `Optimization.SumOfSquares.exists_side_of_mem_frontier`.
- `Optimization.SumOfSquares.exists_mem_uniPreorderingCone_of_endpoint_simple`,
  `Optimization.SumOfSquares.mem_iUnion_uniPreorderingCone_iff_endpoint_simple`.
- `Optimization.SumOfSquares.uniClosedSet_no_isolated_of_pairwise`,
  `Optimization.SumOfSquares.uniPolyInf_le_eval`,
  `Optimization.SumOfSquares.exists_eval_eq_uniPolyInf`,
  `Optimization.SumOfSquares.uniPreorderingLowerBound_le_uniPolyInf`,
  `Optimization.SumOfSquares.exists_sub_C_mem_uniPreorderingCone_of_simple`,
  `Optimization.SumOfSquares.uniPreorderingLowerBound_eq_uniPolyInf_of_simple`,
  `Optimization.SumOfSquares.uniPreorderingSup_eq_uniPolyInf_of_simple`.
- `Optimization.SumOfSquares.disjoint_intervals_mem_iUnion_uniPreorderingCone`,
  `Optimization.SumOfSquares.not_mem_iUnion_uniPreorderingCone_double_endpoint`.
-/

@[expose] public section

namespace Optimization.SumOfSquares

open Polynomial Set Filter
open scoped Topology

section OMinimalFrontier

/-- The lift of `uniClosedSet ps qs` to `Fin 1 → ℝ` is semialgebraic. -/
theorem isSemialgebraic_uniClosedSet (ps qs : List ℝ[X]) :
    TauCeti.IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ uniClosedSet ps qs} := by
  have heq : {x : Fin 1 → ℝ | x 0 ∈ uniClosedSet ps qs} =
      (⋂ i : Fin ps.length, {x : Fin 1 → ℝ | 0 ≤ MvPolynomial.eval x (polyToMv1 ps[i])}) ∩
        (⋂ j : Fin qs.length, {x : Fin 1 → ℝ | MvPolynomial.eval x (polyToMv1 qs[j]) = 0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_uniClosedSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      eval_polyToMv1]
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨fun i ↦ hp ps[i] (List.getElem_mem _), fun j ↦ hq qs[j] (List.getElem_mem _)⟩
    · rintro ⟨hp, hq⟩
      refine ⟨fun p hpm ↦ ?_, fun q hqm ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
        exact hp ⟨i, hi⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
        exact hq ⟨j, hj⟩
  rw [heq]
  exact (TauCeti.IsSemialgebraic.iInter fun i ↦
      TauCeti.isSemialgebraic_eval_nonneg (polyToMv1 ps[i])).inter
    (TauCeti.IsSemialgebraic.iInter fun j ↦
      TauCeti.isSemialgebraic_eval_eq_zero (polyToMv1 qs[j]))

/-- Every `uniClosedSet ps qs` is a finite union of points and open intervals in $\mathbb{R}$. -/
theorem isFiniteUnionOfPointsAndIntervals_uniClosedSet (ps qs : List ℝ[X]) :
    (uniClosedSet ps qs).IsFiniteUnionOfPointsAndIntervals :=
  IsRealClosed.isSemialgebraic_fin_one_iff_isFiniteUnionOfPointsAndIntervals.mp
    (isSemialgebraic_uniClosedSet ps qs)

/-- The topological frontier of `uniClosedSet ps qs` is finite. -/
theorem finite_frontier_uniClosedSet (ps qs : List ℝ[X]) :
    (frontier (uniClosedSet ps qs)).Finite :=
  (isFiniteUnionOfPointsAndIntervals_uniClosedSet ps qs).finite_frontier

/-- At any frontier point `a` of a closed finite union of points and intervals `S` having no
isolated points, `S` contains a one-sided interval of length `δ > 0` and misses the opposite
open interval of length `δ`. -/
theorem exists_side_of_mem_frontier {S : Set ℝ} (hclosed : IsClosed S)
    (hfin : (frontier S).Finite)
    (hno : ∀ x ∈ S, ∀ ε > 0, ∃ y ∈ S, y ≠ x ∧ |y - x| < ε)
    {a : ℝ} (ha : a ∈ frontier S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ t : ℝ, 0 ≤ σ * (t - a) → σ * (t - a) ≤ δ → t ∈ S) ∧
      (∀ t ∈ S, |t - a| < δ → 0 ≤ σ * (t - a)) := by
  classical
  have haS : a ∈ S := hclosed.frontier_subset ha
  have ha_not_int : a ∉ interior S := ha.2
  let F : Finset ℝ := hfin.toFinset.erase a
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ frontier S, x ≠ a → δ₀ ≤ |x - a| := by
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨1, one_pos, fun x hx hxa ↦ False.elim ?_⟩
      have hxF : x ∈ F := Finset.mem_erase.mpr ⟨hxa, hfin.mem_toFinset.mpr hx⟩
      simp [hF] at hxF
    · refine ⟨F.inf' hF (fun x ↦ |x - a|), (Finset.lt_inf'_iff hF).mpr fun x hx ↦ ?_,
        fun x hx hxa ↦ Finset.inf'_le (fun y ↦ |y - a|)
          (Finset.mem_erase.mpr ⟨hxa, hfin.mem_toFinset.mpr hx⟩)⟩
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
  have hside : ∀ {I : Set ℝ}, IsPreconnected I → (∀ t ∈ I, t ≠ a ∧ |t - a| < δ₀) →
      I ⊆ interior S ∨ I ⊆ Sᶜ := by
    intro I hI hI_dist
    have hsub : I ⊆ interior S ∪ (closure S)ᶜ := by
      intro t ht
      have ht_fr : t ∉ frontier S := fun hfr ↦ by
        obtain ⟨hne, hlt⟩ := hI_dist t ht
        linarith [hδ₀_le t hfr hne]
      rw [frontier, Set.mem_sdiff, not_and, not_not] at ht_fr
      by_cases hcl : t ∈ closure S
      · exact Or.inl (ht_fr hcl)
      · exact Or.inr hcl
    rcases hI.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (Disjoint.mono_left (interior_subset.trans subset_closure) disjoint_compl_right)
        hsub with hL | hR
    · exact Or.inl hL
    · rw [hclosed.closure_eq] at hR
      exact Or.inr hR
  have hR_side := hside (isPreconnected_Ioo (a := a) (b := a + δ₀)) fun t ht ↦
    ⟨ht.1.ne', by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]⟩
  have hL_side := hside (isPreconnected_Ioo (a := a - δ₀) (b := a)) fun t ht ↦
    ⟨ht.2.ne, by rw [abs_of_neg (sub_neg.mpr ht.2)]; linarith [ht.1]⟩
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt : δ < δ₀ := half_lt_self hδ₀_pos
  rcases hR_side with hR_int | hR_out <;> rcases hL_side with hL_int | hL_out
  · exfalso
    have hball : Set.Ioo (a - δ₀) (a + δ₀) ⊆ S := by
      intro t ht
      rcases lt_trichotomy t a with hta | rfl | hat
      · exact interior_subset (hL_int ⟨ht.1, hta⟩)
      · exact haS
      · exact interior_subset (hR_int ⟨hat, ht.2⟩)
    exact ha_not_int (interior_maximal hball isOpen_Ioo ⟨by linarith, by linarith⟩)
  · refine ⟨δ, hδ_pos, 1, Or.inl rfl, fun t ht0 htδ ↦ ?_, fun t htS ht_abs ↦ ?_⟩
    · rw [one_mul] at ht0 htδ
      rcases eq_or_lt_of_le ht0 with hta | hat
      · rwa [sub_eq_zero.mp hta.symm]
      · exact interior_subset (hR_int ⟨by linarith, by linarith⟩)
    · rw [one_mul]
      by_contra hlt
      push Not at hlt
      have ht_Ioo : t ∈ Set.Ioo (a - δ₀) a := ⟨by linarith [neg_abs_le (t - a)], by linarith⟩
      exact hL_out ht_Ioo htS
  · refine ⟨δ, hδ_pos, -1, Or.inr rfl, fun t ht0 htδ ↦ ?_, fun t htS ht_abs ↦ ?_⟩
    · rcases eq_or_lt_of_le ht0 with hta | hat
      · have : t = a := by linarith
        rwa [this]
      · exact interior_subset (hL_int ⟨by linarith, by linarith⟩)
    · by_contra hlt
      push Not at hlt
      have ht_Ioo : t ∈ Set.Ioo a (a + δ₀) := ⟨by linarith, by linarith [le_abs_self (t - a)]⟩
      exact hR_out ht_Ioo htS
  · exfalso
    obtain ⟨y, hyS, hya, hy_abs⟩ := hno a haS δ hδ_pos
    rcases lt_or_gt_of_ne hya with hlt | hgt
    · exact hL_out ⟨by linarith [neg_abs_le (y - a)], hlt⟩ hyS
    · exact hR_out ⟨hgt, by linarith [le_abs_self (y - a)]⟩ hyS

end OMinimalFrontier

section PolynomialZeroHelpers

private lemma eval_nonneg_of_isSumSq {s : ℝ[X]} (hs : IsSumSq s) (t : ℝ) : 0 ≤ s.eval t := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => rw [eval_add, eval_mul]; exact add_nonneg (mul_self_nonneg _) ih

private lemma div_X_sub_C_sq_of_isSumSq {s : ℝ[X]} (hs : IsSumSq s) (a : ℝ) (hsa : s.eval a = 0) :
    (X - C a) ^ 2 ∣ s := by
  induction hs with
  | zero => simp
  | @sq_add p q hq ih =>
    have hp_sq : p.eval a ^ 2 + q.eval a = 0 := by simpa [eval_add, eval_mul, sq] using hsa
    have hq_ge : 0 ≤ q.eval a := eval_nonneg_of_isSumSq hq a
    have hp0 : p.eval a = 0 := by nlinarith [sq_nonneg (p.eval a)]
    have hq0 : q.eval a = 0 := by nlinarith [sq_nonneg (p.eval a)]
    have hp_dvd : X - C a ∣ p := Polynomial.dvd_iff_isRoot.mpr hp0
    have hp2_dvd : (X - C a) ^ 2 ∣ p * p := by
      rw [← sq]
      exact pow_dvd_pow_of_dvd hp_dvd 2
    exact dvd_add hp2_dvd (ih hq0)

private lemma div_X_sub_C_sq_nonneg_of_no_isolated {S : Set ℝ}
    (hno : ∀ x ∈ S, ∀ ε > 0, ∃ y ∈ S, y ≠ x ∧ |y - x| < ε)
    {h h' : ℝ[X]} {z : ℝ} (hfac : h = (X - C z) ^ 2 * h')
    (hnn : ∀ t ∈ S, 0 ≤ h.eval t) : ∀ t ∈ S, 0 ≤ h'.eval t := by
  intro t htS
  by_cases htz : t = z
  · subst htz
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt h'.continuous continuous_const) t hlt
    obtain ⟨y, hyS, hyt, hy_abs⟩ := hno t htS δ hδ_pos
    have hy_ball : y ∈ Metric.ball t δ := by rwa [Metric.mem_ball, Real.dist_eq]
    have hy_neg : h'.eval y < 0 := hδ hy_ball
    have hy_sq : 0 < (y - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hyt)
    have hhy := hnn y hyS
    rw [hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hhy
    linarith [mul_neg_of_pos_of_neg hy_sq hy_neg]
  · have hht := hnn t htS
    rw [hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hht
    exact nonneg_of_mul_nonneg_right hht (sq_pos_of_ne_zero (sub_ne_zero.mpr htz))

private lemma interior_root_sq_dvd {S : Set ℝ} {z : ℝ} (hz : z ∈ interior S) {h : ℝ[X]}
    (hnn : ∀ t ∈ S, 0 ≤ h.eval t) (hz0 : h.eval z = 0) : (X - C z) ^ 2 ∣ h := by
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hz0
  have hr0 : r.eval z = 0 := by
    by_contra hne
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨η, hη_pos, hη⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt r.continuous continuous_const) z hlt
      let ε : ℝ := min (δ / 2) (η / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hη_pos)
      have hzε_S : z + ε ∈ S := hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      have hzε_neg : r.eval (z + ε) < 0 := hη (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hη_pos))
      have hh := hnn (z + ε) hzε_S
      rw [hr, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hh
      linarith [mul_neg_of_pos_of_neg hε_pos hzε_neg]
    · obtain ⟨η, hη_pos, hη⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const r.continuous) z hgt
      let ε : ℝ := min (δ / 2) (η / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hη_pos)
      have hzε_S : z - ε ∈ S := hδ_ball (by
        rw [Metric.mem_ball, Real.dist_eq, show z - ε - z = -ε by ring, abs_neg,
          abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      have hzε_pos : 0 < r.eval (z - ε) := hη (by
        rw [Metric.mem_ball, Real.dist_eq, show z - ε - z = -ε by ring, abs_neg,
          abs_of_pos hε_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hη_pos))
      have hh := hnn (z - ε) hzε_S
      rw [hr, eval_mul, eval_sub, eval_X, eval_C, show z - ε - z = -ε by ring] at hh
      linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) hzε_pos]
  obtain ⟨r', hr'⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
  exact ⟨r', by rw [hr, hr', sq]; ring⟩

private lemma exists_sq_mul_simple_roots_on {S : Set ℝ}
    (hno : ∀ x ∈ S, ∀ ε > 0, ∃ y ∈ S, y ≠ x ∧ |y - x| < ε) :
    ∀ (n : ℕ) (h : ℝ[X]), h.natDegree = n → h ≠ 0 → (∀ t ∈ S, 0 ≤ h.eval t) →
      ∃ (m h₀ : ℝ[X]), IsSquare m ∧ h₀ ≠ 0 ∧ h = m * h₀ ∧ (∀ t ∈ S, 0 ≤ h₀.eval t) ∧
        (∀ z ∈ S, h₀.eval z = 0 → h₀.rootMultiplicity z = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h hn hne hnn
    by_cases hsq : ∃ z ∈ S, (X - C z) ^ 2 ∣ h
    · rcases hsq with ⟨z, _, ⟨h₁, hfac⟩⟩
      have h₁_ne : h₁ ≠ 0 := fun h0 ↦ hne (by simp [hfac, h0])
      have hdeg2 : ((X - C z) ^ 2).natDegree = 2 := by
        rw [natDegree_pow, natDegree_X_sub_C]
      have h₁_deg : h₁.natDegree + 2 = n := by
        have hm := natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero z)) h₁_ne
        rw [← hfac, hn, hdeg2, add_comm] at hm
        exact hm.symm
      have h₁_nn := div_X_sub_C_sq_nonneg_of_no_isolated hno hfac hnn
      obtain ⟨m₁, h₀, ⟨s, rfl⟩, h₀_ne, h₁_eq, h₀_nn, h₀_simp⟩ :=
        ih h₁.natDegree (by omega) h₁ rfl h₁_ne h₁_nn
      refine ⟨((X - C z) * s) ^ 2, h₀, ⟨(X - C z) * s, sq _⟩, h₀_ne, ?_, h₀_nn, h₀_simp⟩
      rw [hfac, h₁_eq]
      ring
    · push Not at hsq
      refine ⟨1, h, ⟨1, by ring⟩, hne, (one_mul h).symm, hnn, fun z hz hhz ↦ ?_⟩
      have hge1 : 1 ≤ h.rootMultiplicity z := by
        rw [Polynomial.le_rootMultiplicity_iff hne, pow_one]
        exact Polynomial.dvd_iff_isRoot.mpr hhz
      have hle1 : h.rootMultiplicity z ≤ 1 :=
        (Polynomial.rootMultiplicity_le_iff hne z 1).mpr (hsq z hz)
      omega

private lemma eval_mul_side_pos {S : Set ℝ} {z δ σ : ℝ} (hδ : 0 < δ)
    (hσ_sq : σ = 1 ∨ σ = -1)
    (hS_in : ∀ t : ℝ, 0 ≤ σ * (t - z) → σ * (t - z) ≤ δ → t ∈ S)
    {p q : ℝ[X]} (hp_nn : ∀ t ∈ S, 0 ≤ p.eval t)
    (hp_fac : p = (X - C z) * q) (hq_ne : q.eval z ≠ 0) :
    0 < σ * q.eval z := by
  have hσ2 : σ * σ = 1 := by rcases hσ_sq with rfl | rfl <;> norm_num
  have hge : 0 ≤ σ * q.eval z := by
    by_contra hlt
    push Not at hlt
    have hcont : Continuous (fun s : ℝ ↦ σ * q.eval (z + σ * s)) :=
      continuous_const.mul
        (q.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))
    obtain ⟨η, hη_pos, hη⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt hcont continuous_const) 0 (by simpa using hlt)
    let s : ℝ := min (δ / 2) (η / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hη_pos)
    have hs_mem : z + σ * s ∈ S := by
      refine hS_in (z + σ * s) ?_ ?_
      · rw [add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]; exact hs_pos.le
      · rw [add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
        exact (min_le_left _ _).trans (by linarith)
    have hs_neg : σ * q.eval (z + σ * s) < 0 := hη (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hη_pos))
    have hps := hp_nn (z + σ * s) hs_mem
    rw [hp_fac, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hps
    have heq : (σ * s) * q.eval (z + σ * s) = s * (σ * q.eval (z + σ * s)) := by ring
    rw [heq] at hps
    linarith [mul_neg_of_pos_of_neg hs_pos hs_neg]
  have hne : σ * q.eval z ≠ 0 := mul_ne_zero (by rcases hσ_sq with rfl | rfl <;> norm_num) hq_ne
  exact lt_of_le_of_ne hge hne.symm

end PolynomialZeroHelpers

section KuhlmannMarshallSchwartzTheorem

private lemma exists_mem_uniPreorderingCone_of_endpoint_simple_aux {ps : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps []))
    (hno : ∀ a ∈ uniClosedSet ps [], ∀ ε > 0, ∃ t ∈ uniClosedSet ps [], t ≠ a ∧ |t - a| < ε)
    (hend : ∀ a ∈ frontier (uniClosedSet ps []), ∃ p ∈ ps, (X - C a) ∣ p ∧ ¬ (X - C a) ^ 2 ∣ p) :
    ∀ (n : ℕ) (T : Finset ℝ) (h₀ : ℝ[X]), h₀ ≠ 0 →
      (∀ t ∈ uniClosedSet ps [], 0 ≤ h₀.eval t) →
      (∀ z ∈ uniClosedSet ps [], h₀.eval z = 0 → h₀.rootMultiplicity z = 1) →
      T.card = n → (∀ z ∈ uniClosedSet ps [], h₀.eval z = 0 → z ∈ T) →
      ∃ K : ℕ, h₀ ∈ uniPreorderingCone ps [] K := by
  classical
  let S : Set ℝ := uniClosedSet ps []
  have hclosed : IsClosed S := isClosed_uniClosedSet ps []
  have hfin : (frontier S).Finite := finite_frontier_uniClosedSet ps []
  obtain ⟨M_bd, hM_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, |t| ≤ M := by
    rcases S.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun t ht ↦ False.elim (by rw [hemp] at ht; exact ht)⟩
    · obtain ⟨hi, hhi⟩ := hcomp.bddAbove
      obtain ⟨lo, hlo⟩ := hcomp.bddBelow
      refine ⟨max |hi| |lo| + 1, by positivity, fun t ht ↦ ?_⟩
      exact abs_le.mpr ⟨by linarith [neg_abs_le lo, le_max_right |hi| |lo|, hlo ht],
        by linarith [le_abs_self hi, le_max_left |hi| |lo|, hhi ht]⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T h₀ h₀_ne h₀_nn h₀_simp hcard hT_sub
    let Z : Finset ℝ := h₀.roots.toFinset.filter (· ∈ S)
    have hZ_sub_T : Z ⊆ T := fun y hy ↦ hT_sub y (Finset.mem_filter.mp hy).2
      ((Polynomial.mem_roots h₀_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1))
    rcases Z.eq_empty_or_nonempty with hZ_emp | ⟨z, hzZ⟩
    · have h₀_pos : ∀ t ∈ S, 0 < h₀.eval t := fun t htS ↦ by
        refine lt_of_le_of_ne (h₀_nn t htS) (fun heq ↦ ?_)
        have htZ : t ∈ Z := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h₀_ne).mpr heq.symm), htS⟩
        simp [hZ_emp] at htZ
      obtain ⟨K, hK⟩ := mem_uniPreorderingCone_of_isCompact_of_forall_pos hcomp h₀_pos
      exact ⟨K, hK K le_rfl⟩
    have hzS : z ∈ S := (Finset.mem_filter.mp hzZ).2
    have hz0 : h₀.eval z = 0 :=
      (Polynomial.mem_roots h₀_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hzZ).1)
    have hz_mult : h₀.rootMultiplicity z = 1 := h₀_simp z hzS hz0
    have hz_not_int : z ∉ interior S := fun hint ↦ by
      have hdvd : (X - C z) ^ 2 ∣ h₀ := interior_root_sq_dvd hint h₀_nn hz0
      have h2 := (Polynomial.le_rootMultiplicity_iff h₀_ne).mpr hdvd
      omega
    have hz_fr : z ∈ frontier S := ⟨subset_closure hzS, hz_not_int⟩
    obtain ⟨p_z, hpz_mem, hpz_dvd, hpz_ndvd⟩ := hend z hz_fr
    obtain ⟨B, hB_fac⟩ := hpz_dvd.trans (dvd_refl p_z) |> fun _ ↦
      Polynomial.dvd_iff_isRoot.mpr hz0
    obtain ⟨q_z, hq_fac⟩ := hpz_dvd
    have hB_ne : B.eval z ≠ 0 := fun hBz ↦ by
      obtain ⟨B', hB'⟩ := Polynomial.dvd_iff_isRoot.mpr hBz
      have h2 : 2 ≤ h₀.rootMultiplicity z := (Polynomial.le_rootMultiplicity_iff h₀_ne).mpr
        ⟨B', by rw [hB_fac, hB', sq]; ring⟩
      omega
    have hq_ne : q_z.eval z ≠ 0 := fun hqz ↦ by
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqz
      exact hpz_ndvd ⟨q', by rw [hq_fac, hq', sq]; ring⟩
    obtain ⟨δ, hδ_pos, σ, hσ_sq, hS_in, hS_side⟩ :=
      exists_side_of_mem_frontier hclosed hfin hno hz_fr
    have hpz_nn : ∀ t ∈ S, 0 ≤ p_z.eval t := fun t htS ↦ htS.1 p_z hpz_mem
    have hσB_pos : 0 < σ * B.eval z :=
      eval_mul_side_pos hδ_pos hσ_sq hS_in h₀_nn hB_fac hB_ne
    have hσq_pos : 0 < σ * q_z.eval z :=
      eval_mul_side_pos hδ_pos hσ_sq hS_in hpz_nn hq_fac hq_ne
    have hσ2 : σ * σ = 1 := by rcases hσ_sq with rfl | rfl <;> norm_num
    have hBq_pos : 0 < B.eval z / q_z.eval z := by
      have hrew : B.eval z / q_z.eval z = (σ * B.eval z) / (σ * q_z.eval z) := by
        have hσne : σ ≠ 0 := by rcases hσ_sq with rfl | rfl <;> norm_num
        field_simp [hσne]
      rw [hrew]
      exact div_pos hσB_pos hσq_pos
    let V : Finset ℝ := Z.erase z
    let Q₀ : ℝ[X] := ∏ y ∈ V, (X - C y)
    have hQ₀_ne : Q₀.eval z ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro y hy
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
    let c : ℝ := Real.sqrt (B.eval z / q_z.eval z) / Q₀.eval z
    let A : ℝ[X] := (C c * Q₀) ^ 2 * q_z
    have hAB_eq : A.eval z = B.eval z := by
      dsimp [A, c]
      rw [eval_mul, eval_pow, eval_mul, eval_C, div_mul_cancel₀ _ hQ₀_ne,
        Real.sq_sqrt hBq_pos.le, div_mul_cancel₀ _ hq_ne]
    have hAB_sub : (A - B).eval z = 0 := by rw [eval_sub, hAB_eq, sub_self]
    obtain ⟨E, hE_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hAB_sub
    have hσA_pos : 0 < σ * A.eval z := by rwa [hAB_eq]
    let C₀ : ℝ := (|E.eval z| + 1) / (2 * (σ * A.eval z))
    let L : ℝ[X] := 1 - C (C₀ * σ) * (X - C z)
    let G_err : ℝ[X] := E - C (2 * C₀ * σ) * A + C (C₀ ^ 2) * (X - C z) * A
    have hD_fac : L ^ 2 * A - B = (X - C z) * G_err := by
      have hL_sq : L ^ 2 = 1 - C (2 * C₀ * σ) * (X - C z) + C (C₀ ^ 2) * (X - C z) ^ 2 := by
        dsimp [L]
        calc
          (1 - C (C₀ * σ) * (X - C z)) ^ 2
              = 1 - (C (2 : ℝ) * C (C₀ * σ)) * (X - C z) +
                  (C (C₀ * σ)) ^ 2 * (X - C z) ^ 2 := by
                rw [map_ofNat]; ring
          _ = 1 - C (2 * C₀ * σ) * (X - C z) + C (C₀ ^ 2) * (X - C z) ^ 2 := by
                rw [← C.map_mul, ← C.map_pow, show (C₀ * σ) ^ 2 = C₀ ^ 2 * (σ * σ) by ring,
                  hσ2, mul_one, show 2 * (C₀ * σ) = 2 * C₀ * σ by ring]
      calc
        L ^ 2 * A - B = (A - B) + (L ^ 2 - 1) * A := by ring
        _ = (X - C z) * E + (-C (2 * C₀ * σ) * (X - C z) + C (C₀ ^ 2) * (X - C z) ^ 2) * A := by
              rw [hE_fac, hL_sq]; ring
        _ = (X - C z) * (E - C (2 * C₀ * σ) * A + C (C₀ ^ 2) * (X - C z) * A) := by ring
    have hG_at_z : G_err.eval z ≤ -1 := by
      dsimp [G_err]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, sub_self, mul_zero, zero_mul,
        add_zero]
      have hterm : 2 * C₀ * σ * A.eval z = |E.eval z| + 1 := by
        dsimp [C₀]
        have hmul : 2 * ((|E.eval z| + 1) / (2 * (σ * A.eval z))) * σ * A.eval z =
            (|E.eval z| + 1) * ((2 * (σ * A.eval z)) / (2 * (σ * A.eval z))) := by ring
        rw [hmul, div_self (by positivity), mul_one]
      rw [hterm]
      linarith [le_abs_self (E.eval z)]
    obtain ⟨δ_G, hδG_pos, hδG⟩ := Metric.isOpen_iff.mp
      (isOpen_lt G_err.continuous continuous_const) z (by linarith : G_err.eval z < -(1 / 2))
    let δ₁ : ℝ := min (min δ δ_G) 1
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ_pos hδG_pos) one_pos
    have hδ₁_le_δ : δ₁ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₁_le_δG : δ₁ ≤ δ_G := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₁_le_one : δ₁ ≤ 1 := min_le_right _ _
    let R : ℝ := 2 * (M_bd + |z| + 1)
    have hR_pos : 0 < R := mul_pos two_pos (by linarith [hM_bd.1, abs_nonneg z])
    have h_abs_sub_lt : ∀ t ∈ S, |t - z| ≤ R / 2 - 1 := fun t htS ↦ by
      have := abs_sub t z
      have := hM_bd.2 t htS
      dsimp [R]; linarith
    let P_poly : ℝ[X] := 1 - (C (1 / R) * (X - C z)) ^ 2
    have hP_eval (t : ℝ) : P_poly.eval t = 1 - ((t - z) / R) ^ 2 := by
      dsimp [P_poly]
      simp only [eval_sub, eval_one, eval_pow, eval_mul, eval_C, eval_X]
      ring
    have hP_z : P_poly.eval z = 1 := by rw [hP_eval]; simp
    have hP_bounds : ∀ t ∈ S, 0 ≤ P_poly.eval t ∧ P_poly.eval t ≤ 1 := fun t htS ↦ by
      rw [hP_eval]
      have hle : |t - z| ≤ R / 2 := (h_abs_sub_lt t htS).trans (by linarith)
      have hdiv : ((t - z) / R) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hR_pos), ← sq_abs (t - z)]
        have hsq : |t - z| ^ 2 ≤ (R / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (t - z)]) hle
        linarith
      exact ⟨by linarith, by linarith [sq_nonneg ((t - z) / R)]⟩
    let q_cut : ℝ := 1 - (δ₁ / R) ^ 2
    have hq_cut_nonneg : 0 ≤ q_cut := by
      dsimp [q_cut]
      have h1 : δ₁ / R ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hR_pos two_pos]
        dsimp [R]
        linarith [hδ₁_le_one, hM_bd.1, abs_nonneg z]
      have h2 : (δ₁ / R) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith [div_pos hδ₁_pos hR_pos]) h1
      linarith
    have hq_cut_lt_one : q_cut < 1 := by
      dsimp [q_cut]
      linarith [sq_pos_of_pos (div_pos hδ₁_pos hR_pos)]
    have hP_off_ball : ∀ t ∈ S \ Metric.ball z δ₁, P_poly.eval t ≤ q_cut := fun t ⟨_, hnb⟩ ↦ by
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnb
      rw [hP_eval]
      dsimp [q_cut]
      have hsq : (δ₁ / R) ^ 2 ≤ ((t - z) / R) ^ 2 := by
        rw [div_pow, div_pow, ← sq_abs (t - z)]
        exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (t - z)]) hnb)
          (sq_nonneg R)
      linarith
    have hQ₀_dvd : Q₀ ∣ h₀ := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit) fun y hy ↦ ?_
      refine Polynomial.dvd_iff_isRoot.mpr ?_
      exact (Polynomial.mem_roots h₀_ne).mp (Multiset.mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1)
    obtain ⟨h_rem, hh_rem⟩ := hQ₀_dvd
    have h_rem_ne : ∀ t ∈ S \ Metric.ball z δ₁, h_rem.eval t ≠ 0 := by
      intro t ⟨htS, htnb⟩ hrt0
      have htz : t ≠ z := fun heq ↦ htnb (heq ▸ Metric.mem_ball_self hδ₁_pos)
      have hh0 : h₀.eval t = 0 := by rw [hh_rem, eval_mul, hrt0, mul_zero]
      have htZ : t ∈ Z := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h₀_ne).mpr hh0), htS⟩
      have htV : t ∈ V := Finset.mem_erase.mpr ⟨htz, htZ⟩
      have hsq_dvd : (X - C t) ^ 2 ∣ h₀ := by
        rw [hh_rem, sq]
        exact mul_dvd_mul (Finset.dvd_prod_of_mem _ htV) (Polynomial.dvd_iff_isRoot.mpr hrt0)
      have hmult : 2 ≤ h₀.rootMultiplicity t :=
        (Polynomial.le_rootMultiplicity_iff h₀_ne).mpr hsq_dvd
      have := h₀_simp t htS hh0
      omega
    let K_out : Set ℝ := S \ Metric.ball z δ₁
    have hK_compact : IsCompact K_out := hcomp.diff Metric.isOpen_ball
    let F_num : ℝ[X] := (L * C c) ^ 2 * Q₀ * p_z
    obtain ⟨m_min, hm_pos, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ K_out, m ≤ |h_rem.eval t| :=
      hK_compact.exists_forall_le' (h_rem.continuous.abs.continuousOn) fun t ht ↦
        abs_pos.mpr (h_rem_ne t ht)
    obtain ⟨M_max, hM_pos, hM_le⟩ : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ K_out, |F_num.eval t| ≤ M := by
      rcases K_out.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨1, one_pos, fun t ht ↦ False.elim (by rw [hKe] at ht; exact ht)⟩
      · obtain ⟨t₀, _, ht₀_max⟩ :=
          hK_compact.exists_isMaxOn hKne F_num.continuous.abs.continuousOn
        refine ⟨|F_num.eval t₀| + 1, by positivity, fun t ht ↦ ?_⟩
        exact (ht₀_max ht).trans (by linarith)
    have hq2_nonneg : 0 ≤ q_cut ^ 2 := sq_nonneg q_cut
    have hq2_lt_one : q_cut ^ 2 < 1 := by
      have : q_cut * q_cut < 1 * 1 :=
        mul_lt_mul' hq_cut_lt_one.le hq_cut_lt_one hq_cut_nonneg zero_lt_one
      simpa [sq] using this
    have htend : Filter.Tendsto (fun N : ℕ ↦ (q_cut ^ 2) ^ N * (M_max / m_min))
        Filter.atTop (nhds (0 * (M_max / m_min))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nonneg hq2_lt_one).mul tendsto_const_nhds
    rw [zero_mul] at htend
    obtain ⟨N, hN_lt⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hN : (q_cut ^ 2) ^ N * (M_max / m_min) ≤ 1 / 2 := hN_lt.le
    let s_z : ℝ[X] := P_poly ^ N * (L * C c * Q₀)
    let h₁ : ℝ[X] := h₀ - s_z ^ 2 * p_z
    have hh₁_dvd : (X - C z) ^ 2 ∣ h₁ := by
      let W : ℝ[X] := B - (P_poly ^ N * L * C c * Q₀) ^ 2 * q_z
      have hW_eq : W = B - (P_poly ^ N * L) ^ 2 * A := by dsimp [W, A]; ring
      have hW_eval : W.eval z = 0 := by
        have hLz : L.eval z = 1 := by simp [L]
        rw [hW_eq, eval_sub, eval_mul, eval_pow, eval_mul, eval_pow, hP_z, one_pow, hLz,
          one_mul, one_pow, one_mul, hAB_eq, sub_self]
      obtain ⟨W', hW'⟩ := Polynomial.dvd_iff_isRoot.mpr hW_eval
      refine ⟨W', ?_⟩
      calc
        h₁ = (X - C z) * W := by
              dsimp [h₁, W, s_z]; rw [hB_fac, hq_fac]; ring
        _ = (X - C z) ^ 2 * W' := by rw [hW', sq]; ring
    obtain ⟨h₂, hh₂_fac⟩ := hh₁_dvd
    have hh₂_ball : ∀ t ∈ S ∩ Metric.ball z δ₁, t ≠ z → 1 / 2 ≤ h₂.eval t := by
      intro t ⟨htS, htb⟩ htz
      have ht_ballG : t ∈ Metric.ball z δ_G := by
        rw [Metric.mem_ball, Real.dist_eq] at htb ⊢
        exact htb.trans_le hδ₁_le_δG
      have hG_neg : G_err.eval t ≤ -(1 / 2) := (hδG ht_ballG).le
      have hσ_sign : 0 ≤ σ * (t - z) := by
        rw [Metric.mem_ball, Real.dist_eq] at htb
        exact hS_side t htS (htb.trans_le hδ₁_le_δ)
      have hP_bd := hP_bounds t htS
      have hPN_sq : ((P_poly ^ N).eval t) ^ 2 ≤ 1 := by
        rw [eval_pow]
        have hp_le1 : (P_poly.eval t) ^ N ≤ 1 := pow_le_one₀ hP_bd.1 hP_bd.2
        have hp_nn : 0 ≤ (P_poly.eval t) ^ N := pow_nonneg hP_bd.1 N
        nlinarith
      have hsz_le : (s_z.eval t) ^ 2 * p_z.eval t ≤ ((L * C c * Q₀).eval t) ^ 2 * p_z.eval t := by
        have heq : (s_z.eval t) ^ 2 * p_z.eval t =
            ((P_poly ^ N).eval t) ^ 2 * (((L * C c * Q₀).eval t) ^ 2 * p_z.eval t) := by
          dsimp [s_z]; rw [eval_mul, mul_pow]; ring
        rw [heq]
        exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (hpz_nn t htS)) hPN_sq
      have hdiff_eq : h₀.eval t - ((L * C c * Q₀).eval t) ^ 2 * p_z.eval t =
          -(t - z) ^ 2 * G_err.eval t := by
        have hpoly : h₀ - (L * C c * Q₀) ^ 2 * p_z = -(X - C z) ^ 2 * G_err := by
          calc
            h₀ - (L * C c * Q₀) ^ 2 * p_z
                = (X - C z) * (B - L ^ 2 * ((C c * Q₀) ^ 2 * q_z)) := by
                  rw [hB_fac, hq_fac]; ring
            _ = -(X - C z) * (L ^ 2 * A - B) := by dsimp [A]; ring
            _ = -(X - C z) ^ 2 * G_err := by rw [hD_fac, sq]; ring
        have hev := congrArg (Polynomial.eval t) hpoly
        simpa [eval_sub, eval_mul, eval_pow, eval_neg, eval_X, eval_C] using hev
      have hh₁_ge : (1 / 2 : ℝ) * (t - z) ^ 2 ≤ h₁.eval t := by
        have h1 : h₁.eval t = h₀.eval t - (s_z.eval t) ^ 2 * p_z.eval t := by
          dsimp [h₁]; simp [eval_sub, eval_mul, eval_pow]
        have h2 : (1 / 2 : ℝ) * (t - z) ^ 2 ≤ -(t - z) ^ 2 * G_err.eval t := by
          nlinarith [sq_nonneg (t - z)]
        linarith
      rw [hh₂_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hh₁_ge
      have hsq_pos : 0 < (t - z) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htz)
      nlinarith
    have hh₂_at_z : 1 / 2 ≤ h₂.eval z := by
      by_contra hlt
      push Not at hlt
      obtain ⟨η, hη_pos, hη⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt h₂.continuous continuous_const) z hlt
      obtain ⟨y, hyS, hyz, hy_abs⟩ := hno z hzS (min δ₁ η) (lt_min hδ₁_pos hη_pos)
      have hy_ball1 : y ∈ Metric.ball z δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hy_abs.trans_le (min_le_left _ _)
      have hy_ball2 : y ∈ Metric.ball z η := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hy_abs.trans_le (min_le_right _ _)
      have hy_lt : h₂.eval y < 1 / 2 := hη hy_ball2
      linarith [hh₂_ball y ⟨hyS, hy_ball1⟩ hyz]
    have hh₂_out : ∀ t ∈ K_out, (1 / 2) * h₀.eval t ≤ h₁.eval t := by
      intro t htK
      have hP_bd := hP_bounds t htK.1
      have hP_le : P_poly.eval t ≤ q_cut := hP_off_ball t htK
      have hPN2 : ((P_poly ^ N).eval t) ^ 2 ≤ (q_cut ^ 2) ^ N := by
        rw [eval_pow, ← pow_mul, mul_comm N 2, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (sq_le_sq' (by linarith [hP_bd.1, hq_cut_nonneg]) hP_le) N
      have hF_bd : |(F_num.eval t)| ≤ M_max := hM_le t htK
      have hm_bd : m_min ≤ |h_rem.eval t| := hm_le t htK
      have hsz_nn : 0 ≤ (s_z.eval t) ^ 2 * p_z.eval t :=
        mul_nonneg (sq_nonneg _) (hpz_nn t htK.1)
      have hsz_abs : (s_z.eval t) ^ 2 * p_z.eval t =
          ((P_poly ^ N).eval t) ^ 2 * |F_num.eval t| * |Q₀.eval t| := by
        have h1 : (s_z.eval t) ^ 2 * p_z.eval t =
            ((P_poly ^ N).eval t) ^ 2 * (F_num.eval t * Q₀.eval t) := by
          dsimp [s_z, F_num]
          simp only [eval_mul, eval_pow]
          ring
        rw [← abs_of_nonneg hsz_nn, h1, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg _), mul_assoc]
      have hh₀_abs : h₀.eval t = |h_rem.eval t| * |Q₀.eval t| := by
        rw [← abs_of_nonneg (h₀_nn t htK.1), hh_rem, eval_mul, abs_mul, mul_comm]
      have hbound : ((P_poly ^ N).eval t) ^ 2 * |F_num.eval t| ≤ (1 / 2) * m_min := by
        have h1 : ((P_poly ^ N).eval t) ^ 2 * |F_num.eval t| ≤ (q_cut ^ 2) ^ N * M_max :=
          mul_le_mul hPN2 hF_bd (abs_nonneg _) (pow_nonneg hq2_nonneg N)
        have h2 : (q_cut ^ 2) ^ N * M_max ≤ (1 / 2) * m_min := by
          have := mul_le_mul_of_nonneg_right hN hm_pos.le
          rw [mul_assoc, div_mul_cancel₀ _ hm_pos.ne'] at this
          exact this
        exact h1.trans h2
      have hsz_le_half : (s_z.eval t) ^ 2 * p_z.eval t ≤ (1 / 2) * h₀.eval t := by
        rw [hsz_abs, hh₀_abs, mul_assoc]
        calc
          ((P_poly ^ N).eval t) ^ 2 * (|F_num.eval t| * |Q₀.eval t|)
              = (((P_poly ^ N).eval t) ^ 2 * |F_num.eval t|) * |Q₀.eval t| := by ring
          _ ≤ ((1 / 2) * m_min) * |Q₀.eval t| :=
                mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
          _ ≤ ((1 / 2) * |h_rem.eval t|) * |Q₀.eval t| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_bd (by norm_num))
                  (abs_nonneg _)
          _ = (1 / 2) * (|h_rem.eval t| * |Q₀.eval t|) := by ring
      have h1 : h₁.eval t = h₀.eval t - (s_z.eval t) ^ 2 * p_z.eval t := by
        dsimp [h₁]; simp [eval_sub, eval_mul, eval_pow]
      linarith
    have hh₂_nn : ∀ t ∈ S, 0 ≤ h₂.eval t := by
      intro t htS
      by_cases htb : t ∈ Metric.ball z δ₁
      · by_cases htz : t = z
        · subst htz; linarith
        · linarith [hh₂_ball t ⟨htS, htb⟩ htz]
      · have h1 := hh₂_out t ⟨htS, htb⟩
        have h0 := h₀_nn t htS
        rw [hh₂_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
        have htz : t ≠ z := fun heq ↦ htb (heq ▸ Metric.mem_ball_self hδ₁_pos)
        exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr htz))
    have hh₂_ne : h₂ ≠ 0 := fun h0 ↦ by simp [h0] at hh₂_at_z; norm_num at hh₂_at_z
    obtain ⟨m₂, h₃, ⟨u₂, rfl⟩, h₃_ne, hh₂_eq, h₃_nn, h₃_simp⟩ :=
      exists_sq_mul_simple_roots_on hno h₂.natDegree h₂ rfl hh₂_ne hh₂_nn
    let Z₃ : Finset ℝ := h₃.roots.toFinset.filter (· ∈ S)
    have hZ₃_sub : Z₃ ⊆ V := by
      intro y hy
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).2
      have hy₃ : h₃.eval y = 0 :=
        (Polynomial.mem_roots h₃_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hy).1)
      have hy₂ : h₂.eval y = 0 := by rw [hh₂_eq, eval_mul, hy₃, mul_zero]
      have hy_not_ball : y ∉ Metric.ball z δ₁ := fun hyb ↦ by
        by_cases hyz : y = z
        · subst hyz; linarith
        · linarith [hh₂_ball y ⟨hyS, hyb⟩ hyz]
      have hyz : y ≠ z := fun heq ↦ hy_not_ball (heq ▸ Metric.mem_ball_self hδ₁_pos)
      have hy₁ : h₁.eval y = 0 := by rw [hh₂_fac, eval_mul, hy₂, mul_zero]
      have hy_out := hh₂_out y ⟨hyS, hy_not_ball⟩
      have hy₀ : h₀.eval y = 0 := le_antisymm (by linarith) (h₀_nn y hyS)
      exact Finset.mem_erase.mpr ⟨hyz, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h₀_ne).mpr hy₀), hyS⟩⟩
    have hZ₃_lt : Z₃.card < n := by
      have hV_lt : V.card < Z.card := Finset.card_erase_lt_of_mem hzZ
      exact (Finset.card_le_card hZ₃_sub).trans_lt
        (hV_lt.trans_le ((Finset.card_le_card hZ_sub_T).trans_eq hcard))
    obtain ⟨K₃, hK₃⟩ := ih Z₃.card hZ₃_lt Z₃ h₃ h₃_ne h₃_nn h₃_simp rfl
      (fun y hy hy0 ↦ Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h₃_ne).mpr hy0), hy⟩)
    obtain ⟨K_p, hK_p⟩ := exists_mem_uniPreorderingCone_of_mem_ps (qs := []) hpz_mem
    have hsq_p : s_z ^ 2 * p_z ∈ uniPreorderingCone ps [] (K_p + s_z.natDegree) :=
      mul_sq_mem_uniPreorderingCone s_z hK_p
    have hsq_h₃ : ((X - C z) * u₂) ^ 2 * h₃ ∈
        uniPreorderingCone ps [] (K₃ + ((X - C z) * u₂).natDegree) :=
      mul_sq_mem_uniPreorderingCone ((X - C z) * u₂) hK₃
    have hcomb : h₀ = s_z ^ 2 * p_z + ((X - C z) * u₂) ^ 2 * h₃ := by
      calc
        h₀ = s_z ^ 2 * p_z + h₁ := by dsimp [h₁]; ring
        _ = s_z ^ 2 * p_z + (X - C z) ^ 2 * (u₂ ^ 2 * h₃) := by rw [hh₂_fac, hh₂_eq, sq u₂]
        _ = s_z ^ 2 * p_z + ((X - C z) * u₂) ^ 2 * h₃ := by ring
    refine ⟨max (K_p + s_z.natDegree) (K₃ + ((X - C z) * u₂).natDegree), ?_⟩
    rw [hcomb]
    exact add_mem_uniPreorderingCone
      (uniPreorderingCone_mono ps [] (le_max_left _ _) hsq_p)
      (uniPreorderingCone_mono ps [] (le_max_right _ _) hsq_h₃)

/-- **Kuhlmann–Marshall–Schwartz Nichtnegativstellensatz (sufficiency)**: if
`S = uniClosedSet ps []` is compact with no isolated points and every boundary point
`a ∈ frontier S` is a simple root of some `p ∈ ps`, then every polynomial `h` nonnegative on `S`
belongs to `uniPreorderingCone ps [] k` for all sufficiently large `k`. -/
theorem exists_mem_uniPreorderingCone_of_endpoint_simple {ps : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps []))
    (hno : ∀ a ∈ uniClosedSet ps [], ∀ ε > 0, ∃ t ∈ uniClosedSet ps [], t ≠ a ∧ |t - a| < ε)
    (hend : ∀ a ∈ frontier (uniClosedSet ps []), ∃ p ∈ ps, (X - C a) ∣ p ∧ ¬ (X - C a) ^ 2 ∣ p)
    {h : ℝ[X]} (hnn : ∀ t ∈ uniClosedSet ps [], 0 ≤ h.eval t) :
    ∃ K : ℕ, ∀ k ≥ K, h ∈ uniPreorderingCone ps [] k := by
  classical
  by_cases h0 : h = 0
  · subst h0
    exact ⟨0, fun k _ ↦ zero_mem_uniPreorderingCone ps [] k⟩
  obtain ⟨m, h₀, ⟨u, rfl⟩, h₀_ne, hh_eq, h₀_nn, h₀_simp⟩ :=
    exists_sq_mul_simple_roots_on hno h.natDegree h rfl h0 hnn
  let T₀ : Finset ℝ := h₀.roots.toFinset.filter (· ∈ uniClosedSet ps [])
  obtain ⟨K₀, hK₀⟩ := exists_mem_uniPreorderingCone_of_endpoint_simple_aux hcomp hno hend
    T₀.card T₀ h₀ h₀_ne h₀_nn h₀_simp rfl
    (fun z hz hz0 ↦ Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h₀_ne).mpr hz0), hz⟩)
  have hm_h₀ : u ^ 2 * h₀ ∈ uniPreorderingCone ps [] (K₀ + u.natDegree) :=
    mul_sq_mem_uniPreorderingCone u hK₀
  rw [sq u, ← hh_eq] at hm_h₀
  exact ⟨K₀ + u.natDegree, fun k hk ↦ uniPreorderingCone_mono ps [] hk hm_h₀⟩

private lemma exists_witness_of_frontier_point {S : Set ℝ} (hcomp : IsCompact S)
    (hfin : (frontier S).Finite)
    (hno : ∀ a ∈ S, ∀ ε > 0, ∃ t ∈ S, t ≠ a ∧ |t - a| < ε)
    {a : ℝ} (ha : a ∈ frontier S) :
    ∃ h : ℝ[X], (∀ t ∈ S, 0 ≤ h.eval t) ∧ (X - C a) ∣ h ∧ ¬ (X - C a) ^ 2 ∣ h := by
  obtain ⟨δ, hδ_pos, σ, hσ_sq, hS_in, hS_side⟩ :=
    exists_side_of_mem_frontier hcomp.isClosed hfin hno ha
  obtain ⟨M_bd, hM_pos, hM_bd⟩ : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ S, |t| ≤ M := by
    rcases S.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun t ht ↦ False.elim (by rw [hemp] at ht; exact ht)⟩
    · obtain ⟨hi, hhi⟩ := hcomp.bddAbove
      obtain ⟨lo, hlo⟩ := hcomp.bddBelow
      exact ⟨max |hi| |lo| + 1, by positivity, fun t ht ↦
        abs_le.mpr ⟨by linarith [neg_abs_le lo, le_max_right |hi| |lo|, hlo ht],
          by linarith [le_abs_self hi, le_max_left |hi| |lo|, hhi ht]⟩⟩
  let R : ℝ := max M_bd (|a| + δ + 1)
  have hS_Icc : S ⊆ Set.Icc (-R) R := fun t htS ↦ by
    have := hM_bd t htS
    exact ⟨by linarith [neg_abs_le t, le_max_left M_bd (|a| + δ + 1)],
      by linarith [le_abs_self t, le_max_left M_bd (|a| + δ + 1)]⟩
  let ψ : ℝ → ℝ := fun t ↦ max (-1) (min 1 (1 + 2 * (σ * (t - a)) / δ))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min
      (continuous_const.add ((continuous_const.mul (continuous_const.mul
        (continuous_id.sub continuous_const))).div_const δ)))
  have hR_le : -R ≤ R := by
    dsimp [R]
    linarith [le_max_left M_bd (|a| + δ + 1), hM_pos]
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-R) R ψ hψ_cont.continuousOn (1 / 2)
    (by norm_num)
  have hq_pos : ∀ t ∈ S, 0 ≤ σ * (t - a) → 1 / 2 < q.eval t := fun t htS hge ↦ by
    have hψ_t : ψ t = 1 := by
      dsimp [ψ]
      have h1 : 1 ≤ 1 + 2 * (σ * (t - a)) / δ := by
        linarith [div_nonneg (mul_nonneg two_pos.le hge) hδ_pos.le]
      rw [min_eq_left h1, max_eq_right (by norm_num)]
    have hqt := hq t (hS_Icc htS)
    rw [hψ_t] at hqt
    linarith [neg_abs_le (q.eval t - 1)]
  have hq_neg : ∀ t ∈ S, σ * (t - a) < 0 → q.eval t < -(1 / 2) := fun t htS hlt ↦ by
    have hnot : ¬ |t - a| < δ := fun hlt_abs ↦ hlt.not_ge (hS_side t htS hlt_abs)
    have hle_neg : σ * (t - a) ≤ -δ := by
      rw [not_lt] at hnot
      rcases hσ_sq with rfl | rfl
      · rw [one_mul] at hlt ⊢; rw [abs_of_neg hlt] at hnot; linarith
      · have hta : 0 < t - a := by linarith
        rw [abs_of_pos hta] at hnot; linarith
    have hψ_t : ψ t = -1 := by
      dsimp [ψ]
      have h1 : 1 + 2 * (σ * (t - a)) / δ ≤ -1 := by
        have hmul : 2 * (σ * (t - a)) ≤ -2 * δ := by linarith
        have hdiv : 2 * (σ * (t - a)) / δ ≤ -2 := by
          rw [div_le_iff₀ hδ_pos]; linarith
        linarith
      rw [min_eq_right (h1.trans (by norm_num)), max_eq_left h1]
    have hqt := hq t (hS_Icc htS)
    rw [hψ_t] at hqt
    linarith [le_abs_self (q.eval t - (-1))]
  have haS : a ∈ S := hcomp.isClosed.frontier_subset ha
  have hqa : 1 / 2 < q.eval a := hq_pos a haS (by simp)
  refine ⟨C σ * (X - C a) * q, fun t htS ↦ ?_, ⟨C σ * q, by ring⟩, fun hdvd ↦ ?_⟩
  · rw [eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C]
    rcases le_or_gt 0 (σ * (t - a)) with hge | hlt
    · exact mul_nonneg hge ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hq_pos t htS hge).le)
    · exact mul_nonneg_of_nonpos_of_nonpos hlt.le
        ((hq_neg t htS hlt).le.trans (by norm_num))
  · obtain ⟨r, hr⟩ := hdvd
    have hdiv : C σ * q = (X - C a) * r := by
      have heq : (X - C a) * (C σ * q - (X - C a) * r) = 0 := by
        calc
          (X - C a) * (C σ * q - (X - C a) * r) = C σ * (X - C a) * q - (X - C a) ^ 2 * r := by
            rw [sq]; ring
          _ = 0 := sub_eq_zero.mpr hr
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (X_sub_C_ne_zero a))
    have hev := congrArg (Polynomial.eval a) hdiv
    simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul] at hev
    have hσne : σ ≠ 0 := by rcases hσ_sq with rfl | rfl <;> norm_num
    linarith [(mul_eq_zero.mp hev).resolve_left hσne]

/-- **Kuhlmann–Marshall–Schwartz Nichtnegativstellensatz (full equivalence)**: for a finite list
`ps : List ℝ[X]` such that `S = uniClosedSet ps []` is compact with no isolated points,
`{h : ℝ[X] | ∀ t ∈ S, 0 ≤ h.eval t} = ⋃ k ≥ 1, uniPreorderingCone ps [] k` if and only if every
boundary point `a ∈ frontier S` is a simple root of some `p ∈ ps`. -/
theorem mem_iUnion_uniPreorderingCone_iff_endpoint_simple (ps : List ℝ[X])
    (hcomp : IsCompact (uniClosedSet ps []))
    (hno : ∀ a ∈ uniClosedSet ps [], ∀ ε > 0, ∃ t ∈ uniClosedSet ps [], t ≠ a ∧ |t - a| < ε) :
    (∀ h : ℝ[X], (∀ t ∈ uniClosedSet ps [], 0 ≤ h.eval t) ↔
      ∃ k ≥ 1, h ∈ uniPreorderingCone ps [] k) ↔
    (∀ a ∈ frontier (uniClosedSet ps []), ∃ p ∈ ps, (X - C a) ∣ p ∧ ¬ (X - C a) ^ 2 ∣ p) := by
  classical
  constructor
  · intro heqv a ha
    have hfin := finite_frontier_uniClosedSet ps []
    obtain ⟨h, hnn, hdvd, hndvd⟩ := exists_witness_of_frontier_point hcomp hfin hno ha
    obtain ⟨k, _, hmem⟩ := (heqv h).mp hnn
    rw [mem_uniPreorderingCone_iff] at hmem
    rcases hmem with ⟨σ, ψ, hσ, _, heq⟩
    have hψ0 : (∑ j : Fin ([] : List ℝ[X]).length, ψ j * ([] : List ℝ[X])[j]) = 0 := by simp
    rw [hψ0, add_zero] at heq
    have hnot_all_dvd : ¬ ∀ α : Fin ps.length → Bool, (X - C a) ^ 2 ∣ σ α * listProdBool ps α := by
      intro hall
      exact hndvd (heq ▸ Finset.dvd_sum fun α _ ↦ hall α)
    push Not at hnot_all_dvd
    obtain ⟨α, hα_ndvd⟩ := hnot_all_dvd
    have haS : a ∈ uniClosedSet ps [] := hcomp.isClosed.frontier_subset ha
    have hha0 : h.eval a = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
    have hterm_nn : ∀ β : Fin ps.length → Bool, 0 ≤ (σ β * listProdBool ps β).eval a := fun β ↦ by
      rw [eval_mul]
      exact mul_nonneg (eval_nonneg_of_isSumSq (hσ β).1 a) (eval_listProdBool_nonneg β haS)
    have heval_sum : (∑ β : Fin ps.length → Bool, (σ β * listProdBool ps β).eval a) = 0 := by
      have hev := congrArg (fun p : ℝ[X] ↦ evalRingHom a p) heq
      rw [map_sum] at hev
      simp only [coe_evalRingHom, hha0] at hev
      exact hev.symm
    have hterm0 : (σ α * listProdBool ps α).eval a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ hterm_nn β).mp heval_sum α (Finset.mem_univ α)
    have hσα_ne : (σ α).eval a ≠ 0 := fun h0 ↦
      hα_ndvd (dvd_mul_of_dvd_left (div_X_sub_C_sq_of_isSumSq (hσ α).1 a h0) _)
    rw [eval_mul] at hterm0
    have hprod0 : (listProdBool ps α).eval a = 0 := (mul_eq_zero.mp hterm0).resolve_left hσα_ne
    have hprod_ndvd : ¬ (X - C a) ^ 2 ∣ listProdBool ps α := fun hdvd_p ↦
      hα_ndvd (dvd_mul_of_dvd_right hdvd_p _)
    rw [eval_listProdBool, Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨i, _, hi0⟩ := hprod0
    have hαi : α i = true := by
      cases hbool : α i
      · rw [hbool] at hi0; simp at hi0
      · rfl
    rw [hαi] at hi0
    simp only [↓reduceIte] at hi0
    have hpi_dvd : X - C a ∣ ps[i] := Polynomial.dvd_iff_isRoot.mpr hi0
    refine ⟨ps[i], List.getElem_mem _, hpi_dvd, fun hps2 ↦ hprod_ndvd ?_⟩
    rw [listProdBool_def]
    calc
      (X - C a) ^ 2 ∣ if α i then ps[i] else 1 := by simp only [hαi, ↓reduceIte]; exact hps2
      _ ∣ ∏ j : Fin ps.length, if α j then ps[j] else 1 :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  · intro hend h
    constructor
    · intro hnn
      obtain ⟨K, hK⟩ := exists_mem_uniPreorderingCone_of_endpoint_simple hcomp hno hend hnn
      exact ⟨max K 1, le_max_right K 1, hK (max K 1) (le_max_left K 1)⟩
    · rintro ⟨k, _, hk⟩ t ht
      exact eval_nonneg_of_mem_uniPreorderingCone hk ht

end KuhlmannMarshallSchwartzTheorem

section UnivariateSOSExactness

private lemma exists_pos_ball_of_forall_pos (a : ℝ) (fs : Finset ℝ[X])
    (hfs : ∀ p ∈ fs, 0 < p.eval a) :
    ∃ δ > 0, ∀ p ∈ fs, ∀ t : ℝ, |t - a| < δ → 0 < p.eval t := by
  classical
  induction fs using Finset.induction with
  | empty => exact ⟨1, one_pos, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert p s hps ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ih fun q hq ↦ hfs q (Finset.mem_insert_of_mem hq)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp
      (isOpen_lt continuous_const p.continuous) a (hfs p (Finset.mem_insert_self p s))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun q hq t ht ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hδ₂ (by rw [Metric.mem_ball, Real.dist_eq]; exact ht.trans_le (min_le_right _ _))
    · exact hδ₁ q hqs t (ht.trans_le (min_le_left _ _))

/-- If every `p ∈ ps` has only simple real roots and distinct polynomials in `ps` have no common
real root, then `S = uniClosedSet ps []` has no isolated points and every boundary point
`a ∈ frontier S` is a simple root of some `p ∈ ps`. -/
theorem uniClosedSet_no_isolated_of_pairwise {ps : List ℝ[X]}
    (hp_simp : ∀ p ∈ ps, p ≠ 0 ∧ ∀ r : ℝ, p.rootMultiplicity r ≤ 1)
    (hp_cop : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ → ∀ r : ℝ, ¬ (p₁.eval r = 0 ∧ p₂.eval r = 0)) :
    (∀ a ∈ uniClosedSet ps [], ∀ ε > 0, ∃ t ∈ uniClosedSet ps [], t ≠ a ∧ |t - a| < ε) ∧
    (∀ a ∈ frontier (uniClosedSet ps []), ∃ p ∈ ps, (X - C a) ∣ p ∧ ¬ (X - C a) ^ 2 ∣ p) := by
  classical
  constructor
  · intro a haS ε hε_pos
    by_cases hroot : ∃ p₀ ∈ ps, p₀.eval a = 0
    · obtain ⟨p₀, hp₀_mem, hp₀_eval⟩ := hroot
      have hp₀_ne : p₀ ≠ 0 := (hp_simp p₀ hp₀_mem).1
      have hp₀_mult : p₀.rootMultiplicity a ≤ 1 := (hp_simp p₀ hp₀_mem).2 a
      obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hp₀_eval
      have hq₀_ne : q₀.eval a ≠ 0 := fun hqz ↦ by
        obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqz
        have h2 : 2 ≤ p₀.rootMultiplicity a := (Polynomial.le_rootMultiplicity_iff hp₀_ne).mpr
          ⟨q', by rw [hq₀, hq', sq]; ring⟩
        omega
      let ps_other : Finset ℝ[X] := ps.toFinset.erase p₀
      obtain ⟨δ_other, hδ_other_pos, hδ_other⟩ := exists_pos_ball_of_forall_pos a ps_other
        fun p hp ↦ lt_of_le_of_ne (haS.1 p (List.mem_toFinset.mp (Finset.mem_of_mem_erase hp)))
          fun heq ↦ hp_cop p₀ hp₀_mem p (List.mem_toFinset.mp (Finset.mem_of_mem_erase hp))
            (Finset.ne_of_mem_erase hp).symm a ⟨hp₀_eval, heq.symm⟩
      rcases lt_or_gt_of_ne hq₀_ne with hq_neg | hq_pos
      · obtain ⟨δ_q, hδq_pos, hδq⟩ :=
          Metric.isOpen_iff.mp (isOpen_lt q₀.continuous continuous_const) a hq_neg
        let r : ℝ := min (min δ_q δ_other) ε / 2
        have hr_pos : 0 < r := half_pos (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)
        refine ⟨a - r, ⟨fun p hp ↦ ?_, fun _ hq ↦ by cases hq⟩, by linarith, by
          rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr_pos]
          exact (half_lt_self (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)).trans_le
            (min_le_right _ _)⟩
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          rw [hq₀, eval_mul, eval_sub, eval_X, eval_C, show a - r - a = -r by ring]
          have hqr : q₀.eval (a - r) < 0 := hδq (by
            rw [Metric.mem_ball, Real.dist_eq, show a - r - a = -r by ring, abs_neg,
              abs_of_pos hr_pos]
            exact (half_lt_self (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          exact mul_nonneg_of_nonpos_of_nonpos (neg_lt_zero.mpr hr_pos).le hqr.le
        · exact (hδ_other p (Finset.mem_erase.mpr ⟨hpp₀, List.mem_toFinset.mpr hp⟩) (a - r) (by
            rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr_pos]
            exact (half_lt_self (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)).trans_le
              ((min_le_left _ _).trans (min_le_right _ _)))).le
      · obtain ⟨δ_q, hδq_pos, hδq⟩ :=
          Metric.isOpen_iff.mp (isOpen_lt continuous_const q₀.continuous) a hq_pos
        let r : ℝ := min (min δ_q δ_other) ε / 2
        have hr_pos : 0 < r := half_pos (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)
        refine ⟨a + r, ⟨fun p hp ↦ ?_, fun _ hq ↦ by cases hq⟩, by linarith, by
          rw [add_sub_cancel_left, abs_of_pos hr_pos]
          exact (half_lt_self (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)).trans_le
            (min_le_right _ _)⟩
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          rw [hq₀, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left]
          have hqr : 0 < q₀.eval (a + r) := hδq (by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
            exact (half_lt_self (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          exact mul_nonneg hr_pos.le hqr.le
        · exact (hδ_other p (Finset.mem_erase.mpr ⟨hpp₀, List.mem_toFinset.mpr hp⟩) (a + r) (by
            rw [add_sub_cancel_left, abs_of_pos hr_pos]
            exact (half_lt_self (lt_min (lt_min hδq_pos hδ_other_pos) hε_pos)).trans_le
              ((min_le_left _ _).trans (min_le_right _ _)))).le
    · push Not at hroot
      obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_ball_of_forall_pos a ps.toFinset
        fun p hp ↦ lt_of_le_of_ne (haS.1 p (List.mem_toFinset.mp hp))
          (Ne.symm (hroot p (List.mem_toFinset.mp hp)))
      let r : ℝ := min δ ε / 2
      have hr_pos : 0 < r := half_pos (lt_min hδ_pos hε_pos)
      refine ⟨a + r, ⟨fun p hp ↦ (hδ p (List.mem_toFinset.mpr hp) (a + r) (by
        rw [add_sub_cancel_left, abs_of_pos hr_pos]
        exact (half_lt_self (lt_min hδ_pos hε_pos)).trans_le (min_le_left _ _))).le,
        fun _ hq ↦ by cases hq⟩, by linarith, by
          rw [add_sub_cancel_left, abs_of_pos hr_pos]
          exact (half_lt_self (lt_min hδ_pos hε_pos)).trans_le (min_le_right _ _)⟩
  · intro a ha
    have haS : a ∈ uniClosedSet ps [] := (isClosed_uniClosedSet ps []).frontier_subset ha
    by_contra hnone
    push Not at hnone
    have hpos : ∀ p ∈ ps, 0 < p.eval a := fun p hp ↦ by
      refine lt_of_le_of_ne (haS.1 p hp) (fun heq ↦ ?_)
      have hdvd := Polynomial.dvd_iff_isRoot.mpr heq.symm
      have hsq : (X - C a) ^ 2 ∣ p := hnone p hp hdvd
      have h2 := (Polynomial.le_rootMultiplicity_iff (hp_simp p hp).1).mpr hsq
      have := (hp_simp p hp).2 a
      omega
    have hU_open : IsOpen (⋂ p : {p // p ∈ ps}, {t : ℝ | 0 < p.1.eval t}) :=
      isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const p.1.continuous
    have ha_int : a ∈ interior (uniClosedSet ps []) := by
      refine interior_maximal (fun t ht ↦ mem_uniClosedSet_iff.mpr
        ⟨fun p hp ↦ ?_, fun _ hq ↦ by cases hq⟩) hU_open
        (Set.mem_iInter.mpr fun p ↦ hpos p.1 p.2)
      have hp_mem : t ∈ {x : ℝ | 0 < p.eval x} := Set.mem_iInter.mp ht ⟨p, hp⟩
      exact hp_mem.le
    exact ha.2 ha_int

private lemma uniPreorderingCone_qs_zero_eq (ps qs : List ℝ[X]) (hqs : ∀ q ∈ qs, q = 0) (k : ℕ) :
    uniPreorderingCone ps qs k = uniPreorderingCone ps [] k := by
  ext f
  simp only [mem_uniPreorderingCone_iff, List.length_nil, Fin.forall_fin_zero, Fin.sum_univ_zero,
    add_zero, true_and]
  constructor
  · rintro ⟨σ, ψ, hσ, _, rfl⟩
    refine ⟨σ, Fin.elim0, hσ, ?_⟩
    have h0 : (∑ j : Fin qs.length, ψ j * qs[j]) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hqs qs[j] (List.getElem_mem _), mul_zero]
    rw [h0, add_zero]
  · rintro ⟨σ, _, hσ, rfl⟩
    refine ⟨σ, fun _ ↦ 0, hσ, fun _ ↦ by simp, ?_⟩
    simp

/-- On a compact `uniClosedSet ps qs`, `uniPolyInf g ps qs ≤ g.eval t` for every
`t ∈ uniClosedSet ps qs`. -/
theorem uniPolyInf_le_eval (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) {t : ℝ} (ht : t ∈ uniClosedSet ps qs) :
    uniPolyInf g ps qs ≤ g.eval t := by
  rw [uniPolyInf_def]
  exact csInf_le (hcomp.image g.continuous).bddBelow ⟨t, ht, rfl⟩

/-- On a nonempty compact `uniClosedSet ps qs`, `g` attains `uniPolyInf g ps qs`. -/
theorem exists_eval_eq_uniPolyInf (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) (hne : (uniClosedSet ps qs).Nonempty) :
    ∃ t ∈ uniClosedSet ps qs, g.eval t = uniPolyInf g ps qs := by
  obtain ⟨t₀, ht₀, hmin⟩ := hcomp.exists_isMinOn hne g.continuous.continuousOn
  refine ⟨t₀, ht₀, le_antisymm ?_ (uniPolyInf_le_eval g hcomp ht₀)⟩
  rw [uniPolyInf_def]
  exact le_csInf (hne.image g.eval) fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hmin ht

/-- On a nonempty compact `uniClosedSet ps qs`, `uniPreorderingSup g ps qs k ≤ uniPolyInf g ps qs`
for every order `k`. -/
theorem uniPreorderingSup_le_uniPolyInf (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) (hne : (uniClosedSet ps qs).Nonempty) (k : ℕ) :
    uniPreorderingSup g ps qs k ≤ (uniPolyInf g ps qs : EReal) := by
  rw [uniPreorderingSup_def]
  refine sSup_le ?_
  rintro x ⟨lam, rfl, hmem⟩
  rw [EReal.coe_le_coe_iff]
  obtain ⟨t₀, ht₀, heq⟩ := exists_eval_eq_uniPolyInf g hcomp hne
  have hnn := eval_nonneg_of_mem_uniPreorderingCone hmem ht₀
  rw [eval_sub, eval_C, heq] at hnn
  linarith

/-- On a nonempty compact `uniClosedSet ps qs`, any order `k` whose SOS certificate set
`{lam : ℝ | g - C lam ∈ uniPreorderingCone ps qs k}` is nonempty satisfies
`uniPreorderingLowerBound g ps qs k ≤ uniPolyInf g ps qs`. -/
theorem uniPreorderingLowerBound_le_uniPolyInf (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) (hne : (uniClosedSet ps qs).Nonempty) {k : ℕ}
    (hlam_ne : {lam : ℝ | g - C lam ∈ uniPreorderingCone ps qs k}.Nonempty) :
    uniPreorderingLowerBound g ps qs k ≤ uniPolyInf g ps qs := by
  rw [uniPreorderingLowerBound_def]
  refine csSup_le hlam_ne fun lam hmem ↦ ?_
  obtain ⟨t₀, ht₀, heq⟩ := exists_eval_eq_uniPolyInf g hcomp hne
  have hnn := eval_nonneg_of_mem_uniPreorderingCone hmem ht₀
  rw [eval_sub, eval_C, heq] at hnn
  linarith

/-- **Finite-order univariate SOS exactness**: assuming `S = uniClosedSet ps qs` is compact, each
`p ∈ ps` has only simple real roots, distinct polynomials in `ps` share no real root, and either
every `q ∈ qs` vanishes identically or some nonzero `q₀ ∈ qs` has only simple real roots, the
shifted polynomial `g - C (uniPolyInf g ps qs)` lies in `uniPreorderingCone ps qs k` for all
sufficiently large `k`. -/
theorem exists_sub_C_mem_uniPreorderingCone_of_simple (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs))
    (hp_simp : ∀ p ∈ ps, p ≠ 0 ∧ ∀ r : ℝ, p.rootMultiplicity r ≤ 1)
    (hp_cop : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ → ∀ r : ℝ, ¬ (p₁.eval r = 0 ∧ p₂.eval r = 0))
    (hqs : (∀ q ∈ qs, q = 0) ∨ ∃ q₀ ∈ qs, q₀ ≠ 0 ∧ ∀ r : ℝ, q₀.rootMultiplicity r ≤ 1) :
    ∃ K : ℕ, ∀ k ≥ K, g - C (uniPolyInf g ps qs) ∈ uniPreorderingCone ps qs k := by
  rcases (uniClosedSet ps qs).eq_empty_or_nonempty with hemp | _
  · obtain ⟨K, hK⟩ := sub_C_mem_uniPreorderingCone_of_empty g hemp
    exact ⟨K, fun k hk ↦ hK k hk (uniPolyInf g ps qs)⟩
  have hnn : ∀ t ∈ uniClosedSet ps qs, 0 ≤ (g - C (uniPolyInf g ps qs)).eval t := by
    intro t ht
    rw [eval_sub, eval_C]
    exact sub_nonneg.mpr (uniPolyInf_le_eval g hcomp ht)
  rcases hqs with hq_zero | hq₀
  · have hS_eq : uniClosedSet ps qs = uniClosedSet ps [] := by
      ext t
      simp only [mem_uniClosedSet_iff, List.not_mem_nil, false_implies, implies_true, and_true,
        and_iff_left_iff_imp]
      intro _ q hq
      rw [hq_zero q hq, eval_zero]
    have hcomp' : IsCompact (uniClosedSet ps []) := hS_eq ▸ hcomp
    have hnn' : ∀ t ∈ uniClosedSet ps [], 0 ≤ (g - C (uniPolyInf g ps qs)).eval t :=
      fun t ht ↦ hnn t (hS_eq.symm ▸ ht)
    obtain ⟨hno, hend⟩ := uniClosedSet_no_isolated_of_pairwise hp_simp hp_cop
    obtain ⟨K, hK⟩ := exists_mem_uniPreorderingCone_of_endpoint_simple hcomp' hno hend hnn'
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [uniPreorderingCone_qs_zero_eq ps qs hq_zero k]
    exact hK k hk
  · exact exists_mem_uniPreorderingCone_of_finite hnn (Or.inr hq₀)

/-- Under the hypotheses of `exists_sub_C_mem_uniPreorderingCone_of_simple` and nonemptiness of
`uniClosedSet ps qs`, the real-valued SOS lower bound `uniPreorderingLowerBound g ps qs k`
equals `uniPolyInf g ps qs` for all sufficiently large `k`. -/
theorem uniPreorderingLowerBound_eq_uniPolyInf_of_simple (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) (hne : (uniClosedSet ps qs).Nonempty)
    (hp_simp : ∀ p ∈ ps, p ≠ 0 ∧ ∀ r : ℝ, p.rootMultiplicity r ≤ 1)
    (hp_cop : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ → ∀ r : ℝ, ¬ (p₁.eval r = 0 ∧ p₂.eval r = 0))
    (hqs : (∀ q ∈ qs, q = 0) ∨ ∃ q₀ ∈ qs, q₀ ≠ 0 ∧ ∀ r : ℝ, q₀.rootMultiplicity r ≤ 1) :
    ∃ K : ℕ, ∀ k ≥ K, uniPreorderingLowerBound g ps qs k = uniPolyInf g ps qs := by
  obtain ⟨K, hK⟩ := exists_sub_C_mem_uniPreorderingCone_of_simple g hcomp hp_simp hp_cop hqs
  refine ⟨K, fun k hk ↦ le_antisymm ?_ ?_⟩
  · exact uniPreorderingLowerBound_le_uniPolyInf g hcomp hne ⟨uniPolyInf g ps qs, hK k hk⟩
  · rw [uniPreorderingLowerBound_def]
    obtain ⟨t₀, ht₀, _⟩ := exists_eval_eq_uniPolyInf g hcomp hne
    refine le_csSup ?_ (hK k hk)
    exact ⟨g.eval t₀, fun lam hmem ↦ by
      have hnn := eval_nonneg_of_mem_uniPreorderingCone hmem ht₀
      rw [eval_sub, eval_C] at hnn
      linarith⟩

/-- Under the hypotheses of `exists_sub_C_mem_uniPreorderingCone_of_simple` and nonemptiness of
`uniClosedSet ps qs`, `uniPreorderingSup g ps qs k` equals `(uniPolyInf g ps qs : EReal)` for all
sufficiently large `k`. -/
theorem uniPreorderingSup_eq_uniPolyInf_of_simple (g : ℝ[X]) {ps qs : List ℝ[X]}
    (hcomp : IsCompact (uniClosedSet ps qs)) (hne : (uniClosedSet ps qs).Nonempty)
    (hp_simp : ∀ p ∈ ps, p ≠ 0 ∧ ∀ r : ℝ, p.rootMultiplicity r ≤ 1)
    (hp_cop : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ → ∀ r : ℝ, ¬ (p₁.eval r = 0 ∧ p₂.eval r = 0))
    (hqs : (∀ q ∈ qs, q = 0) ∨ ∃ q₀ ∈ qs, q₀ ≠ 0 ∧ ∀ r : ℝ, q₀.rootMultiplicity r ≤ 1) :
    ∃ K : ℕ, ∀ k ≥ K, uniPreorderingSup g ps qs k = (uniPolyInf g ps qs : EReal) := by
  obtain ⟨K, hK⟩ := exists_sub_C_mem_uniPreorderingCone_of_simple g hcomp hp_simp hp_cop hqs
  refine ⟨K, fun k hk ↦ le_antisymm (uniPreorderingSup_le_uniPolyInf g hcomp hne k) ?_⟩
  rw [uniPreorderingSup_def]
  exact le_sSup ⟨uniPolyInf g ps qs, rfl, hK k hk⟩

end UnivariateSOSExactness

section MultiIntervalAndEndpointWitnesses

/-- Positive multi-interval Kuhlmann–Marshall–Schwartz witness:
`p = X * (X - 1) * (X - 2) * (3 - X)` cuts out `Set.Icc 0 1 ∪ Set.Icc 2 3`, which is compact with
no isolated points and simple boundary roots `{0, 1, 2, 3}`, so every polynomial nonnegative on
`[0, 1] ∪ [2, 3]` belongs to `uniPreorderingCone [p] [] k` for all sufficiently large `k`. -/
theorem disjoint_intervals_mem_iUnion_uniPreorderingCone :
    let p : ℝ[X] := X * (X - 1) * (X - 2) * (3 - X)
    uniClosedSet [p] [] = Set.Icc 0 1 ∪ Set.Icc 2 3 ∧
      ∀ h : ℝ[X], (∀ t ∈ Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3, 0 ≤ h.eval t) →
        ∃ K : ℕ, ∀ k ≥ K, h ∈ uniPreorderingCone [p] [] k := by
  intro p
  have hp_eval (t : ℝ) : p.eval t = t * (t - 1) * (t - 2) * (3 - t) := by
    dsimp [p]; simp [eval_mul, eval_sub, eval_X, eval_ofNat]
  have hset : uniClosedSet [p] [] = Set.Icc 0 1 ∪ Set.Icc 2 3 := by
    ext t
    simp only [mem_uniClosedSet_iff, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, Set.mem_union, Set.mem_Icc, hp_eval]
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      rcases lt_or_ge t 0 with ht0 | ht0
      · have hpos3 : 0 < (1 - t) * (2 - t) * (3 - t) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        have heq : t * (t - 1) * (t - 2) * (3 - t) = t * ((1 - t) * (2 - t) * (3 - t)) := by ring
        rw [heq] at h
        linarith [mul_neg_of_neg_of_pos ht0 hpos3]
      · have h1 : 1 < t := hnot.1 ht0
        rcases lt_or_ge t 2 with ht2 | ht2
        · have hpos2 : 0 < t * (t - 1) := mul_pos (by linarith) (by linarith)
          have hneg2 : (t - 2) * (3 - t) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
          have heq : t * (t - 1) * (t - 2) * (3 - t) = (t * (t - 1)) * ((t - 2) * (3 - t)) := by
            ring
          rw [heq] at h
          linarith [mul_neg_of_pos_of_neg hpos2 hneg2]
        · have h3 : 3 < t := hnot.2 ht2
          have hpos3 : 0 < t * (t - 1) * (t - 2) :=
            mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          have hneg3 : 3 - t < 0 := by linarith
          linarith [mul_neg_of_pos_of_neg hpos3 hneg3]
    · rintro (⟨h0, h1⟩ | ⟨h2, h3⟩)
      · have h23 : 0 ≤ (t - 2) * (t - 3) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
      · have h01 : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have := hp_eval (1 / 2)
    rw [h0, eval_zero] at this
    norm_num at this
  have hroot_simp : ∀ r : ℝ, p.rootMultiplicity r ≤ 1 := fun r ↦ by
    rw [Polynomial.rootMultiplicity_le_iff hp_ne r 1]
    intro hdvd
    by_cases hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3
    · have hfactor : ∃ q : ℝ[X], p = (X - C r) * q ∧ q.eval r ≠ 0 := by
        rcases hr with rfl | rfl | rfl | rfl
        · refine ⟨(X - 1) * (X - 2) * (3 - X), ?_, by norm_num⟩
          dsimp [p]; simp only [map_zero, sub_zero]; ring
        · refine ⟨X * (X - 2) * (3 - X), ?_, by norm_num⟩
          dsimp [p]; simp only [map_one]; ring
        · refine ⟨X * (X - 1) * (3 - X), ?_, by norm_num⟩
          dsimp [p]; simp only [map_ofNat]; ring
        · refine ⟨-X * (X - 1) * (X - 2), ?_, by norm_num⟩
          dsimp [p]; simp only [map_ofNat]; ring
      obtain ⟨q, hq_fac, hq_ne⟩ := hfactor
      obtain ⟨w, hw⟩ := hdvd
      have hdiv : q = (X - C r) * w := by
        have heq : (X - C r) * (q - (X - C r) * w) = 0 := by
          calc
            (X - C r) * (q - (X - C r) * w) = p - (X - C r) ^ 2 * w := by
              rw [hq_fac, sq]; ring
            _ = 0 := sub_eq_zero.mpr hw
        exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (X_sub_C_ne_zero r))
      have hev := congrArg (Polynomial.eval r) hdiv
      simp only [eval_sub, eval_X, eval_C, sub_self, zero_mul, eval_mul] at hev
      exact hq_ne hev
    · have hp_ne_r : p.eval r ≠ 0 := by
        rw [hp_eval]
        push Not at hr
        rcases hr with ⟨h0, h1, h2, h3⟩
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
          (sub_ne_zero.mpr h2)) (sub_ne_zero.mpr (Ne.symm h3))
      have hdiv0 := eval_dvd (x := r) hdvd
      have h0 : ((X - C r) ^ (1 + 1)).eval r = 0 := by simp
      rw [h0, zero_dvd_iff] at hdiv0
      exact hp_ne_r hdiv0
  have hcomp : IsCompact (uniClosedSet [p] []) := by
    rw [hset]
    exact isCompact_Icc.union isCompact_Icc
  have hp_simp : ∀ q ∈ ([p] : List ℝ[X]), q ≠ 0 ∧ ∀ r : ℝ, q.rootMultiplicity r ≤ 1 := by
    intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨hp_ne, hroot_simp⟩
  have hp_cop : ∀ p₁ ∈ ([p] : List ℝ[X]), ∀ p₂ ∈ ([p] : List ℝ[X]), p₁ ≠ p₂ →
      ∀ r : ℝ, ¬ (p₁.eval r = 0 ∧ p₂.eval r = 0) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [List.mem_singleton.mp hp₁, List.mem_singleton.mp hp₂] at hne
    exact False.elim (hne rfl)
  obtain ⟨hno, hend⟩ := uniClosedSet_no_isolated_of_pairwise hp_simp hp_cop
  refine ⟨hset, fun h hnn ↦ ?_⟩
  rw [← hset] at hnn
  exact exists_mem_uniPreorderingCone_of_endpoint_simple hcomp hno hend hnn

/-- Sharpness witness for the endpoint simple-root condition: `p = (1 + X) * (1 - X) ^ 3` cuts out
`[-1, 1]` (compact with no isolated points), and `1 - X` is nonnegative on `[-1, 1]`, yet
`1 - X ∉ uniPreorderingCone [p] [] k` for every `k : ℕ` because the boundary root `1` of `p` has
multiplicity `3`. -/
theorem not_mem_iUnion_uniPreorderingCone_double_endpoint (k : ℕ) :
    let p : ℝ[X] := (1 + X) * (1 - X) ^ 3
    uniClosedSet [p] [] = Set.Icc (-1) 1 ∧
      IsCompact (uniClosedSet [p] []) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (1 - X : ℝ[X]).eval t) ∧
      (1 - X : ℝ[X]) ∉ uniPreorderingCone [p] [] k := by
  intro p
  have hp_eval (t : ℝ) : p.eval t = (1 + t) * (1 - t) ^ 3 := by
    dsimp [p]; simp [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one]
  have hset : uniClosedSet [p] [] = Set.Icc (-1) 1 := by
    ext t
    simp only [mem_uniClosedSet_iff, List.mem_singleton, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, Set.mem_Icc, hp_eval]
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      rcases lt_or_ge t (-1) with ht_lo | ht_lo
      · have h1t : 1 + t < 0 := by linarith
        have h3 : 0 < (1 - t) ^ 3 := pow_pos (by linarith) 3
        linarith [mul_neg_of_neg_of_pos h1t h3]
      · have ht_hi : 1 < t := hnot ht_lo
        have h1t : 0 < 1 + t := by linarith
        have h3 : (1 - t) ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) (by linarith)
        linarith [mul_neg_of_pos_of_neg h1t h3]
    · intro ⟨hlo, hhi⟩
      exact mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
  refine ⟨hset, hset ▸ isCompact_Icc, fun t ht ↦ ?_, fun hmem ↦ ?_⟩
  · simp only [eval_sub, eval_one, eval_X]; linarith [ht.2]
  · rw [mem_uniPreorderingCone_iff] at hmem
    rcases hmem with ⟨σ, ψ, hσ, _, heq⟩
    have huniv : (Finset.univ : Finset (Fin ([p] : List ℝ[X]).length → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext α
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : α 0 with
      | false => left; ext i; fin_cases i; exact h0
      | true => right; ext i; fin_cases i; exact h0
    have hψ0 : (∑ j : Fin ([] : List ℝ[X]).length, ψ j * ([] : List ℝ[X])[j]) = 0 := by simp
    rw [hψ0, add_zero, huniv, Finset.sum_pair (fun h ↦ by
      have := congrFun h 0
      simp at this)] at heq
    have hprod_f : listProdBool [p] (fun _ ↦ false) = 1 := listProdBool_false [p]
    have hprod_t : listProdBool [p] (fun _ ↦ true) = p := by
      rw [listProdBool_def]
      have huniv1 : (Finset.univ : Finset (Fin ([p] : List ℝ[X]).length)) = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun i _ ↦ Fin.eq_zero i⟩
      rw [huniv1, Finset.prod_singleton]
      simp
    rw [hprod_f, mul_one, hprod_t] at heq
    have hev1 := congrArg (Polynomial.eval 1) heq
    have hp1 : p.eval 1 = 0 := by rw [hp_eval]; norm_num
    simp only [eval_sub, eval_one, eval_X, sub_self, eval_add, eval_mul, hp1, mul_zero,
      add_zero] at hev1
    have hσf_dvd : (X - C 1) ^ 2 ∣ σ (fun _ ↦ false) :=
      div_X_sub_C_sq_of_isSumSq (hσ (fun _ ↦ false)).1 1 hev1.symm
    have hp_dvd : (X - C 1) ^ 2 ∣ p := by
      refine ⟨(1 + X) * (1 - X), ?_⟩
      dsimp [p]; simp only [map_one]; ring
    have hdvd_lin : (X - C 1) ^ 2 ∣ (1 - X : ℝ[X]) := by
      rw [heq]
      exact dvd_add hσf_dvd (dvd_mul_of_dvd_right hp_dvd _)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd_lin (by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      norm_num at this)
    have hdegL : ((X - C 1 : ℝ[X]) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    have hdegR : (1 - X : ℝ[X]).natDegree = 1 := by
      rw [show (1 - X : ℝ[X]) = -(X - C (1 : ℝ)) by simp only [map_one]; ring,
        natDegree_neg, natDegree_X_sub_C]
    omega

end MultiIntervalAndEndpointWitnesses

end Optimization.SumOfSquares
