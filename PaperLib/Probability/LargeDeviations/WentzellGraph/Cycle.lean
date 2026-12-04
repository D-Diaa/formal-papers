module

public import PaperLib.Probability.LargeDeviations.WentzellGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Field

/-!
# Exponential Asymptotic Transfer and Freidlin–Wentzell Cycle Theory

Builds on `PaperLib.Probability.LargeDeviations.WentzellGraph.Basic` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) to establish finite-$v$ exponential asymptotic
transfer, Freidlin–Wentzell cycle exit-rate theory, the strict subcycle inequality, augmentation
invariance under adjoining an absorbing sink, and explicit finite-state witnesses.

## Main definitions

- `PaperLib.ProbabilityTheory.minExpectedHitCost`, `PaperLib.ProbabilityTheory.embedOption`,
  `PaperLib.ProbabilityTheory.liftOptionGraph`, `PaperLib.ProbabilityTheory.internalWGraphFinset`,
  `PaperLib.ProbabilityTheory.minInternalWGraphCost`,
  `PaperLib.ProbabilityTheory.minCycleInternalCost`, `PaperLib.ProbabilityTheory.cycleExitRate`,
  `PaperLib.ProbabilityTheory.IsFWCycle`, `PaperLib.ProbabilityTheory.threeStateChain`,
  `PaperLib.ProbabilityTheory.twoStateCycleCost`.

## Main results

- `PaperLib.ProbabilityTheory.le_inv_mul_log_wGraphHittingProb`,
  `PaperLib.ProbabilityTheory.inv_mul_log_wGraphHittingProb_le`,
  `PaperLib.ProbabilityTheory.le_inv_mul_log_wGraphExpectedHitTime`,
  `PaperLib.ProbabilityTheory.inv_mul_log_wGraphExpectedHitTime_le`,
  `PaperLib.ProbabilityTheory.tendsto_inv_mul_log_wGraphHittingProb`,
  `PaperLib.ProbabilityTheory.tendsto_inv_mul_log_wGraphExpectedHitTime`: exponential transfer.
- `PaperLib.ProbabilityTheory.IsFWCycle.minWGraphCost_insert_eq_minInternalWGraphCost`,
  `PaperLib.ProbabilityTheory.IsFWCycle.minExpectedHitCost_eq_minCycleInternalCost`,
  `PaperLib.ProbabilityTheory.IsFWCycle.tendsto_inv_mul_log_wGraphExpectedHitTime`,
  `PaperLib.ProbabilityTheory.IsFWCycle.minWGraphCost_lt_of_reaches_compl`,
  `PaperLib.ProbabilityTheory.IsFWCycle.cycleExitRate_lt_of_ssubset`,
  `PaperLib.ProbabilityTheory.cycleExitRate_option_map_eq_of_nonneg`,
  `PaperLib.ProbabilityTheory.IsFWCycle.cycleExitRate_option_map_eq`: cycle exit-rate theory.

## References

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer, 1984,
  doi:10.1007/978-1-4684-0176-9.
- A. D. Wentzell and M. I. Freidlin, *On small random perturbations of dynamical systems*, Russian
  Math. Surveys, 1970, doi:10.1070/rm1970v025n01abeh001254.
- B. Hajek, *Cooling Schedules for Optimal Annealing*, Math. Oper. Res., 1988,
  doi:10.1287/moor.13.2.311.
- D. Mitra, F. Romeo, and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Adv. Appl. Probab., 1986, doi:10.2307/1427186.
- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993,
  doi:10.1007/978-1-4471-3267-7.
-/

public section

open scoped BigOperators Topology
open Finset Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Exponential Asymptotic Transfer -/

section ExponentialTransfer

variable {L : Type*} [Fintype L] [DecidableEq L]

private lemma exists_finset_image_eq_sInf' {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) : ∃ x ∈ s, f x = sInf (f '' (s : Set α)) := by
  classical
  have hm_mem : (s.image f).min' (hs.image f) ∈ s.image f := Finset.min'_mem _ (hs.image f)
  have hm_least : IsLeast (f '' (s : Set α)) ((s.image f).min' (hs.image f)) :=
    ⟨by simpa using hm_mem, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ Finset.min'_le _ _ (mem_image_of_mem f hx)⟩
  obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hm_mem
  exact ⟨x, hx, hfx.trans hm_least.csInf_eq.symm⟩

/-- Minimal numerator cost in the Freidlin--Wentzell expected hitting-time formula starting from
`i`: `inf_{k ∈ Wᶜ} minWGraphPathCost V (insert k W) i k`. -/
noncomputable def minExpectedHitCost (V : L → L → ℝ) (W : Finset L) (i : L) : ℝ :=
  sInf ((fun k ↦ minWGraphPathCost V (insert k W) i k) '' ((Wᶜ : Finset L) : Set L))

lemma minExpectedHitCost_def (V : L → L → ℝ) (W : Finset L) (i : L) :
    minExpectedHitCost V W i =
      sInf ((fun k ↦ minWGraphPathCost V (insert k W) i k) '' ((Wᶜ : Finset L) : Set L)) := by rfl

lemma minExpectedHitCost_le (V : L → L → ℝ) {W : Finset L} {i k : L} (hk : k ∉ W) :
    minExpectedHitCost V W i ≤ minWGraphPathCost V (insert k W) i k :=
  csInf_le (Wᶜ.finite_toSet.image _).bddBelow ⟨k, Finset.mem_coe.mpr (mem_compl.mpr hk), rfl⟩

lemma exists_minWGraphPathCost_eq_minExpectedHitCost (V : L → L → ℝ) {W : Finset L} {i : L}
    (hi : i ∉ W) : ∃ k ∈ Wᶜ, minWGraphPathCost V (insert k W) i k = minExpectedHitCost V W i :=
  exists_finset_image_eq_sInf' Wᶜ _ ⟨i, mem_compl.mpr hi⟩

/-- Two-sided exponential bounds on single-graph weights under entrywise exponential bounds. -/
lemma exp_le_wGraphWeight {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L} {v δ : ℝ}
    (hlo : ∀ i ∉ W, ∀ j ≠ i, Real.exp (-v * (V i j + δ)) ≤ P i j)
    {g : L → L} (hg : IsWGraph W g) :
    Real.exp (-v * (wGraphCost V W g + (Wᶜ.card : ℝ) * δ)) ≤ wGraphWeight P W g := by
  have hexp : Real.exp (-v * (wGraphCost V W g + (Wᶜ.card : ℝ) * δ)) =
      ∏ i ∈ Wᶜ, Real.exp (-v * (V i (g i) + δ)) := by
    rw [← Real.exp_sum, wGraphCost_def]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [hexp, wGraphWeight_def]
  exact Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i hi ↦
    hlo i (mem_compl.mp hi) (g i) (hg.apply_ne_self (mem_compl.mp hi))

lemma wGraphWeight_le_exp {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L} {v δ : ℝ}
    (hnn : ∀ i ∉ W, ∀ j ≠ i, 0 ≤ P i j)
    (hhi : ∀ i ∉ W, ∀ j ≠ i, P i j ≤ Real.exp (-v * (V i j - δ)))
    {g : L → L} (hg : IsWGraph W g) :
    wGraphWeight P W g ≤ Real.exp (-v * (wGraphCost V W g - (Wᶜ.card : ℝ) * δ)) := by
  have hexp : Real.exp (-v * (wGraphCost V W g - (Wᶜ.card : ℝ) * δ)) =
      ∏ i ∈ Wᶜ, Real.exp (-v * (V i (g i) - δ)) := by
    rw [← Real.exp_sum, wGraphCost_def]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    ring
  rw [hexp, wGraphWeight_def]
  exact Finset.prod_le_prod₀
    (fun i hi ↦ hnn i (mem_compl.mp hi) (g i) (hg.apply_ne_self (mem_compl.mp hi)))
    (fun i hi ↦ hhi i (mem_compl.mp hi) (g i) (hg.apply_ne_self (mem_compl.mp hi)))

/-- Two-sided exponential bounds on sums of `$W$-graph` weights over any nonempty subset `S`. -/
lemma exp_le_sum_wGraphWeight {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L} {v δ : ℝ}
    (hlo : ∀ i ∉ W, ∀ j ≠ i, Real.exp (-v * (V i j + δ)) ≤ P i j)
    {S : Finset (L → L)} (hS : S ⊆ wGraphFinset W) (hne : S.Nonempty) :
    Real.exp (-v * (sInf (wGraphCost V W '' (S : Set (L → L))) + (Wᶜ.card : ℝ) * δ)) ≤
      ∑ g ∈ S, wGraphWeight P W g := by
  obtain ⟨g₀, hg₀, hEq⟩ := exists_finset_image_eq_sInf' S (wGraphCost V W) hne
  have hnn : ∀ g ∈ S, 0 ≤ wGraphWeight P W g := fun g hg ↦
    le_trans (Real.exp_pos _).le (exp_le_wGraphWeight hlo (mem_wGraphFinset.mp (hS hg)))
  calc Real.exp (-v * (sInf (wGraphCost V W '' (S : Set (L → L))) + (Wᶜ.card : ℝ) * δ))
      = Real.exp (-v * (wGraphCost V W g₀ + (Wᶜ.card : ℝ) * δ)) := by rw [hEq]
    _ ≤ wGraphWeight P W g₀ := exp_le_wGraphWeight hlo (mem_wGraphFinset.mp (hS hg₀))
    _ ≤ ∑ g ∈ S, wGraphWeight P W g := Finset.single_le_sum hnn hg₀

lemma sum_wGraphWeight_le_exp {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L} {v δ : ℝ}
    (hv : 0 ≤ v)
    (hnn : ∀ i ∉ W, ∀ j ≠ i, 0 ≤ P i j)
    (hhi : ∀ i ∉ W, ∀ j ≠ i, P i j ≤ Real.exp (-v * (V i j - δ)))
    {S : Finset (L → L)} (hS : S ⊆ wGraphFinset W) :
    ∑ g ∈ S, wGraphWeight P W g ≤
      (S.card : ℝ) *
        Real.exp (-v * (sInf (wGraphCost V W '' (S : Set (L → L))) - (Wᶜ.card : ℝ) * δ)) := by
  let M := sInf (wGraphCost V W '' (S : Set (L → L)))
  calc ∑ g ∈ S, wGraphWeight P W g
      ≤ ∑ _g ∈ S, Real.exp (-v * (M - (Wᶜ.card : ℝ) * δ)) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hle : M ≤ wGraphCost V W g := csInf_le (S.finite_toSet.image _).bddBelow ⟨g, hg, rfl⟩
        exact le_trans (wGraphWeight_le_exp hnn hhi (mem_wGraphFinset.mp (hS hg)))
          (Real.exp_le_exp.mpr (by nlinarith))
    _ = (S.card : ℝ) * Real.exp (-v * (M - (Wᶜ.card : ℝ) * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma inv_mul_log_div_ge {v A B a b C : ℝ} (hv : 0 < v) (hB : 0 < B) (hC : 0 < C)
    (hA_lb : Real.exp (-v * a) ≤ A) (hB_ub : B ≤ C * Real.exp (-v * b)) :
    (b - a) - v⁻¹ * Real.log C ≤ v⁻¹ * Real.log (A / B) := by
  have hA : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA_lb
  have hlogA : -v * a ≤ Real.log A := by
    rw [← Real.log_exp (-v * a)]; exact Real.log_le_log (Real.exp_pos _) hA_lb
  have hlogB : Real.log B ≤ Real.log C + -v * b := by
    calc Real.log B ≤ Real.log (C * Real.exp (-v * b)) := Real.log_le_log hB hB_ub
      _ = Real.log C + -v * b := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [Real.log_div hA.ne' hB.ne']
  have hdiff : v * (b - a) - Real.log C ≤ Real.log A - Real.log B := by linarith
  calc (b - a) - v⁻¹ * Real.log C
      = v⁻¹ * (v * (b - a) - Real.log C) := by field_simp
    _ ≤ v⁻¹ * (Real.log A - Real.log B) := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr hv).le

private lemma inv_mul_log_div_le {v A B a b C : ℝ} (hv : 0 < v) (hA : 0 < A) (hC : 0 < C)
    (hA_ub : A ≤ C * Real.exp (-v * a)) (hB_lb : Real.exp (-v * b) ≤ B) :
    v⁻¹ * Real.log (A / B) ≤ (b - a) + v⁻¹ * Real.log C := by
  have h := inv_mul_log_div_ge hv hA hC hB_lb hA_ub
  rw [← inv_div, Real.log_inv, mul_neg] at h; linarith

/-- Explicit finite-`v` logarithmic lower bound for `wGraphHittingProb`. -/
theorem le_inv_mul_log_wGraphHittingProb {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L}
    {v δ : ℝ} (hv : 0 < v)
    (hlo : ∀ a ∉ W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P a b)
    (hhi : ∀ a ∉ W, ∀ b ≠ a, P a b ≤ Real.exp (-v * (V a b - δ)))
    {i j₀ : L} (hi : i ∉ W) (hj₀ : j₀ ∈ W) :
    -(minWGraphPathCost V W i j₀ - minWGraphCost V W) - 2 * (Wᶜ.card : ℝ) * δ -
        v⁻¹ * Real.log (wGraphFinset W).card ≤
      v⁻¹ * Real.log (wGraphHittingProb P W i j₀) := by
  have hnn : ∀ a ∉ W, ∀ b ≠ a, 0 ≤ P a b := fun a ha b hb ↦
    le_trans (Real.exp_pos _).le (hlo a ha b hb)
  have hWne : (wGraphFinset W).Nonempty := wGraphFinset_nonempty_of_nonempty ⟨j₀, hj₀⟩
  have hden_pos : 0 < ∑ g ∈ wGraphFinset W, wGraphWeight P W g :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_le_sum_wGraphWeight hlo Subset.rfl hWne)
  have h := inv_mul_log_div_ge hv hden_pos (Nat.cast_pos.mpr hWne.card_pos)
    (exp_le_sum_wGraphWeight hlo (wGraphPathFinset_subset W i j₀)
      (wGraphPathFinset_nonempty_of_notMem hi hj₀))
    (sum_wGraphWeight_le_exp hv.le hnn hhi Subset.rfl)
  rw [← minWGraphPathCost_def, ← minWGraphCost_def] at h
  rw [wGraphHittingProb_def]; linarith

/-- Explicit finite-`v` logarithmic upper bound for `wGraphHittingProb`. -/
theorem inv_mul_log_wGraphHittingProb_le {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L}
    {v δ : ℝ} (hv : 0 < v)
    (hlo : ∀ a ∉ W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P a b)
    (hhi : ∀ a ∉ W, ∀ b ≠ a, P a b ≤ Real.exp (-v * (V a b - δ)))
    {i j₀ : L} (hi : i ∉ W) (hj₀ : j₀ ∈ W) :
    v⁻¹ * Real.log (wGraphHittingProb P W i j₀) ≤
      -(minWGraphPathCost V W i j₀ - minWGraphCost V W) + 2 * (Wᶜ.card : ℝ) * δ +
        v⁻¹ * Real.log (wGraphPathFinset W i j₀).card := by
  have hnn : ∀ a ∉ W, ∀ b ≠ a, 0 ≤ P a b := fun a ha b hb ↦
    le_trans (Real.exp_pos _).le (hlo a ha b hb)
  have hPne := wGraphPathFinset_nonempty_of_notMem hi hj₀
  have hnum_pos : 0 < ∑ g ∈ wGraphPathFinset W i j₀, wGraphWeight P W g :=
    lt_of_lt_of_le (Real.exp_pos _)
      (exp_le_sum_wGraphWeight hlo (wGraphPathFinset_subset W i j₀) hPne)
  have h := inv_mul_log_div_le hv hnum_pos (Nat.cast_pos.mpr hPne.card_pos)
    (sum_wGraphWeight_le_exp hv.le hnn hhi (wGraphPathFinset_subset W i j₀))
    (exp_le_sum_wGraphWeight hlo Subset.rfl (wGraphFinset_nonempty_of_nonempty ⟨j₀, hj₀⟩))
  rw [← minWGraphPathCost_def, ← minWGraphCost_def] at h
  rw [wGraphHittingProb_def]; linarith

private lemma card_insert_compl_real (W : Finset L) {k : L} (hk : k ∈ Wᶜ) :
    (((insert k W)ᶜ).card : ℝ) = (Wᶜ.card : ℝ) - 1 := by
  have hcomp : (insert k W)ᶜ = Wᶜ.erase k := by ext x; simp [mem_compl, mem_erase]
  rw [hcomp, Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.one_le_card.mpr ⟨k, hk⟩),
    Nat.cast_one]

/-- Explicit finite-`v` logarithmic lower bound for `wGraphExpectedHitTime`. -/
theorem le_inv_mul_log_wGraphExpectedHitTime {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L}
    {v δ : ℝ} (hv : 0 < v) (hW : W.Nonempty)
    (hlo : ∀ a ∉ W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P a b)
    (hhi : ∀ a ∉ W, ∀ b ≠ a, P a b ≤ Real.exp (-v * (V a b - δ)))
    {i : L} (hi : i ∉ W) :
    (minWGraphCost V W - minExpectedHitCost V W i) - (2 * (Wᶜ.card : ℝ) - 1) * δ -
        v⁻¹ * Real.log (wGraphFinset W).card ≤
      v⁻¹ * Real.log (wGraphExpectedHitTime P W i) := by
  have hnn : ∀ a ∉ W, ∀ b ≠ a, 0 ≤ P a b := fun a ha b hb ↦
    le_trans (Real.exp_pos _).le (hlo a ha b hb)
  obtain ⟨k₀, hk₀, hEq_k₀⟩ := exists_minWGraphPathCost_eq_minExpectedHitCost V hi
  have hlo_sub : ∀ k, ∀ a ∉ insert k W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P a b :=
    fun k a ha b hb ↦ hlo a (fun h ↦ ha (mem_insert_of_mem h)) b hb
  have hnum_k₀ : Real.exp (-v * (minExpectedHitCost V W i + ((Wᶜ.card : ℝ) - 1) * δ)) ≤
      ∑ g ∈ wGraphPathFinset (insert k₀ W) i k₀, wGraphWeight P (insert k₀ W) g := by
    rw [← hEq_k₀, minWGraphPathCost_def, ← card_insert_compl_real W hk₀]
    refine exp_le_sum_wGraphWeight (hlo_sub k₀) (wGraphPathFinset_subset _ _ _)
      (wGraphPathFinset_nonempty_of_mem (mem_insert_self k₀ W) ?_)
    by_cases hik : i = k₀
    · exact Or.inr hik
    · exact Or.inl fun h ↦ (mem_insert.mp h).elim hik hi
  have hnum_lb : Real.exp (-v * (minExpectedHitCost V W i + ((Wᶜ.card : ℝ) - 1) * δ)) ≤
      ∑ k ∈ Wᶜ, ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g :=
    le_trans hnum_k₀ (Finset.single_le_sum
      (f := fun k ↦ ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g)
      (fun k _ ↦ Finset.sum_nonneg fun g hg ↦ le_trans (Real.exp_pos _).le
        (exp_le_wGraphWeight (hlo_sub k) (mem_wGraphPathFinset.mp hg).1)) hk₀)
  have hWne := wGraphFinset_nonempty_of_nonempty hW
  have hden_pos : 0 < ∑ g ∈ wGraphFinset W, wGraphWeight P W g :=
    lt_of_lt_of_le (Real.exp_pos _) (exp_le_sum_wGraphWeight hlo Subset.rfl hWne)
  have h := inv_mul_log_div_ge hv hden_pos (Nat.cast_pos.mpr hWne.card_pos) hnum_lb
    (sum_wGraphWeight_le_exp hv.le hnn hhi Subset.rfl)
  rw [← minWGraphCost_def] at h
  rw [wGraphExpectedHitTime_def]; linarith

/-- Explicit finite-`v` logarithmic upper bound for `wGraphExpectedHitTime`. -/
theorem inv_mul_log_wGraphExpectedHitTime_le {P : Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L}
    {v δ : ℝ} (hv : 0 < v) (hW : W.Nonempty)
    (hlo : ∀ a ∉ W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P a b)
    (hhi : ∀ a ∉ W, ∀ b ≠ a, P a b ≤ Real.exp (-v * (V a b - δ)))
    {i : L} (hi : i ∉ W) :
    v⁻¹ * Real.log (wGraphExpectedHitTime P W i) ≤
      (minWGraphCost V W - minExpectedHitCost V W i) + (2 * (Wᶜ.card : ℝ) - 1) * δ +
        v⁻¹ * Real.log (∑ k ∈ Wᶜ, (wGraphPathFinset (insert k W) i k).card : ℕ) := by
  have hnn : ∀ a ∉ W, ∀ b ≠ a, 0 ≤ P a b := fun a ha b hb ↦
    le_trans (Real.exp_pos _).le (hlo a ha b hb)
  have hlo_sub : ∀ k, ∀ a ∉ insert k W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P a b :=
    fun k a ha b hb ↦ hlo a (fun h ↦ ha (mem_insert_of_mem h)) b hb
  let N : ℕ := ∑ k ∈ Wᶜ, (wGraphPathFinset (insert k W) i k).card
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le
    (wGraphPathFinset_nonempty_of_mem (mem_insert_self i W) (Or.inr rfl)).card_pos
    (Finset.single_le_sum (f := fun k ↦ (wGraphPathFinset (insert k W) i k).card)
      (fun _ _ ↦ Nat.zero_le _) (mem_compl.mpr hi)))
  have hnum_ub : ∑ k ∈ Wᶜ, ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g ≤
      (N : ℝ) * Real.exp (-v * (minExpectedHitCost V W i - ((Wᶜ.card : ℝ) - 1) * δ)) := by
    have hN_cast : (N : ℝ) = ∑ k ∈ Wᶜ, ((wGraphPathFinset (insert k W) i k).card : ℝ) := by
      simp [N]
    rw [hN_cast, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsub := sum_wGraphWeight_le_exp (W := insert k W) hv.le
      (fun a ha b hb ↦ hnn a (fun h ↦ ha (mem_insert_of_mem h)) b hb)
      (fun a ha b hb ↦ hhi a (fun h ↦ ha (mem_insert_of_mem h)) b hb)
      (wGraphPathFinset_subset (insert k W) i k)
    rw [card_insert_compl_real W hk, ← minWGraphPathCost_def] at hsub
    refine le_trans hsub (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
    have hle := minExpectedHitCost_le V (i := i) (mem_compl.mp hk)
    nlinarith
  have hnum_pos : 0 < ∑ k ∈ Wᶜ,
      ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g :=
    lt_of_lt_of_le (Real.exp_pos _) (le_trans
      (exp_le_sum_wGraphWeight (hlo_sub i) (wGraphPathFinset_subset _ _ _)
        (wGraphPathFinset_nonempty_of_mem (mem_insert_self i W) (Or.inr rfl)))
      (Finset.single_le_sum
        (f := fun k ↦ ∑ g ∈ wGraphPathFinset (insert k W) i k, wGraphWeight P (insert k W) g)
        (fun k _ ↦ Finset.sum_nonneg fun g hg ↦ le_trans (Real.exp_pos _).le
          (exp_le_wGraphWeight (hlo_sub k) (mem_wGraphPathFinset.mp hg).1)) (mem_compl.mpr hi)))
  have h := inv_mul_log_div_le hv hnum_pos hN_pos hnum_ub
    (exp_le_sum_wGraphWeight hlo Subset.rfl (wGraphFinset_nonempty_of_nonempty hW))
  rw [← minWGraphCost_def] at h
  rw [wGraphExpectedHitTime_def]; linarith

private lemma tendsto_of_eventually_sandwiched {f : ℝ → ℝ} {L₀ : ℝ}
    (h : ∀ ε > 0, ∀ᶠ v in Filter.atTop, L₀ - ε ≤ f v ∧ f v ≤ L₀ + ε) :
    Filter.Tendsto f Filter.atTop (𝓝 L₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with v ⟨hlo, hhi⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma eventually_inv_mul_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : ℝ in Filter.atTop, v⁻¹ * c < ε :=
  (tendsto_order.mp (by simpa using tendsto_inv_atTop_zero.mul_const c)).2 ε hε

/-- **Exact Logarithmic Limit for Hitting Probabilities**: under two-sided exponential estimates on
transition probabilities with rate matrix `V`, `v⁻¹ * log (wGraphHittingProb (P v) W i j₀)`
converges to `-(minWGraphPathCost V W i j₀ - minWGraphCost V W)`. -/
theorem tendsto_inv_mul_log_wGraphHittingProb {P : ℝ → Matrix L L ℝ} {V : L → L → ℝ} {W : Finset L}
    (hP : ∀ δ > 0, ∀ᶠ v in Filter.atTop,
      ∀ a ∉ W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P v a b ∧
        P v a b ≤ Real.exp (-v * (V a b - δ)))
    {i j₀ : L} (hi : i ∉ W) (hj₀ : j₀ ∈ W) :
    Filter.Tendsto (fun v ↦ v⁻¹ * Real.log (wGraphHittingProb (P v) W i j₀)) Filter.atTop
      (𝓝 (-(minWGraphPathCost V W i j₀ - minWGraphCost V W))) := by
  refine tendsto_of_eventually_sandwiched fun ε hε ↦ ?_
  have hcard_pos : (0 : ℝ) < (Wᶜ.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, mem_compl.mpr hi⟩)
  let δ := ε / (4 * (Wᶜ.card : ℝ))
  have hδ : 0 < δ := by positivity
  filter_upwards [hP δ hδ, Filter.eventually_gt_atTop (0 : ℝ),
    eventually_inv_mul_lt (Real.log (wGraphFinset W).card) (half_pos hε),
    eventually_inv_mul_lt (Real.log (wGraphPathFinset W i j₀).card) (half_pos hε)]
    with v hPv hv h1 h2
  have hlo := le_inv_mul_log_wGraphHittingProb hv (fun a ha b hb ↦ (hPv a ha b hb).1)
    (fun a ha b hb ↦ (hPv a ha b hb).2) hi hj₀
  have hhi := inv_mul_log_wGraphHittingProb_le hv (fun a ha b hb ↦ (hPv a ha b hb).1)
    (fun a ha b hb ↦ (hPv a ha b hb).2) hi hj₀
  have h2mδ : 2 * (Wᶜ.card : ℝ) * δ = ε / 2 := by
    have hne : (Wᶜ.card : ℝ) ≠ 0 := hcard_pos.ne'
    dsimp [δ]; field_simp; ring
  constructor <;> linarith

/-- **Exact Logarithmic Limit for Expected Hitting Time**: under two-sided exponential estimates
with rate matrix `V`, `v⁻¹ * log (wGraphExpectedHitTime (P v) W i)` converges to
`minWGraphCost V W - minExpectedHitCost V W i`. -/
theorem tendsto_inv_mul_log_wGraphExpectedHitTime {P : ℝ → Matrix L L ℝ} {V : L → L → ℝ}
    {W : Finset L} (hW : W.Nonempty)
    (hP : ∀ δ > 0, ∀ᶠ v in Filter.atTop,
      ∀ a ∉ W, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P v a b ∧
        P v a b ≤ Real.exp (-v * (V a b - δ)))
    {i : L} (hi : i ∉ W) :
    Filter.Tendsto (fun v ↦ v⁻¹ * Real.log (wGraphExpectedHitTime (P v) W i)) Filter.atTop
      (𝓝 (minWGraphCost V W - minExpectedHitCost V W i)) := by
  refine tendsto_of_eventually_sandwiched fun ε hε ↦ ?_
  have hcard_ge1 : (1 : ℝ) ≤ Wᶜ.card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨i, mem_compl.mpr hi⟩
  have hm_pos : (0 : ℝ) < 2 * (Wᶜ.card : ℝ) - 1 := by linarith
  let δ := ε / (2 * (2 * (Wᶜ.card : ℝ) - 1))
  have hδ : 0 < δ := by positivity
  let N : ℕ := ∑ k ∈ Wᶜ, (wGraphPathFinset (insert k W) i k).card
  filter_upwards [hP δ hδ, Filter.eventually_gt_atTop (0 : ℝ),
    eventually_inv_mul_lt (Real.log (wGraphFinset W).card) (half_pos hε),
    eventually_inv_mul_lt (Real.log (N : ℝ)) (half_pos hε)] with v hPv hv h1 h2
  have hlo := le_inv_mul_log_wGraphExpectedHitTime hv hW (fun a ha b hb ↦ (hPv a ha b hb).1)
    (fun a ha b hb ↦ (hPv a ha b hb).2) hi
  have hhi := inv_mul_log_wGraphExpectedHitTime_le hv hW (fun a ha b hb ↦ (hPv a ha b hb).1)
    (fun a ha b hb ↦ (hPv a ha b hb).2) hi
  have h2mδ : (2 * (Wᶜ.card : ℝ) - 1) * δ = ε / 2 := by dsimp [δ]; field_simp
  constructor <;> linarith

end ExponentialTransfer

/-! ### Option Embedding Helpers -/

section OptionHelpers

variable {L : Type*}

/-- Embedding `π : Finset L` into `Option L` via `Option.some`. -/
def embedOption (π : Finset L) : Finset (Option L) :=
  π.map ⟨Option.some, Option.some_injective L⟩

lemma embedOption_def (π : Finset L) :
    embedOption π = π.map ⟨Option.some, Option.some_injective L⟩ := by rfl

@[simp, grind =]
lemma mem_embedOption_some {π : Finset L} {x : L} : some x ∈ embedOption π ↔ x ∈ π := by
  simp [embedOption]

@[simp]
lemma notMem_embedOption_none (π : Finset L) : (none : Option L) ∉ embedOption π := by
  simp [embedOption]

lemma sum_embedOption {M : Type*} [AddCommMonoid M] (π : Finset L) (f : Option L → M) :
    ∑ x ∈ embedOption π, f x = ∑ i ∈ π, f (some i) :=
  Finset.sum_map π ⟨Option.some, Option.some_injective L⟩ f

lemma embedOption_erase [DecidableEq L] (π : Finset L) (i : L) :
    (embedOption π).erase (some i) = embedOption (π.erase i) := by ext x; cases x <;> simp

/-- Lift a functional graph `g : L → L` to `Option L` fixing `none`. -/
def liftOptionGraph (g : L → L) : Option L → Option L
  | none => none
  | some x => some (g x)

lemma liftOptionGraph_def (g : L → L) : liftOptionGraph g = Option.map g :=
  funext fun x ↦ by cases x <;> rfl

lemma liftOptionGraph_iterate (g : L → L) (n : ℕ) (x : L) :
    (liftOptionGraph g)^[n] (some x) = some (g^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

lemma isWGraph_liftOptionGraph [DecidableEq L] {W : Finset L} {g : L → L} (hg : IsWGraph W g) :
    IsWGraph (insert none (embedOption W)) (liftOptionGraph g) := by
  refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
  · cases x with
    | none => rfl
    | some i => simp [liftOptionGraph, hg.apply_eq_of_mem (by simpa using hx)]
  · cases x with
    | none => exact ⟨0, mem_insert_self none _⟩
    | some i =>
      obtain ⟨n, hn⟩ := hg.2 i
      exact ⟨n, by rw [liftOptionGraph_iterate]; exact mem_insert_of_mem (by simpa using hn)⟩

end OptionHelpers

/-! ### Freidlin--Wentzell Cycles, Strict Subcycle Inequality, and Augmentation Invariance -/

section FWCycles

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The set of internal spanning trees on `π` rooted at `i`: `(insert i πᶜ)`-graphs in which every
vertex of `π` terminates at `i` (hence no arrow leaves `π`). -/
def internalWGraphFinset (π : Finset L) (i : L) : Finset (L → L) :=
  (wGraphFinset (insert i πᶜ)).filter (fun g ↦ ∀ j ∈ π, wGraphSink g j = i)

lemma internalWGraphFinset_def (π : Finset L) (i : L) :
    internalWGraphFinset π i =
      (wGraphFinset (insert i πᶜ)).filter (fun g ↦ ∀ j ∈ π, wGraphSink g j = i) := by rfl

@[simp, grind =]
lemma mem_internalWGraphFinset {π : Finset L} {i : L} {g : L → L} :
    g ∈ internalWGraphFinset π i ↔ IsWGraph (insert i πᶜ) g ∧ ∀ j ∈ π, wGraphSink g j = i := by
  simp [internalWGraphFinset]

lemma internalWGraphFinset_subset_path (π : Finset L) {i j : L} (hj : j ∈ π) :
    internalWGraphFinset π i ⊆ wGraphPathFinset (insert i πᶜ) j i := fun _ hg ↦
  let ⟨hg_is, hall⟩ := mem_internalWGraphFinset.mp hg
  mem_wGraphPathFinset.mpr ⟨hg_is, hall j hj⟩

lemma internalWGraphFinset_maps_to {π : Finset L} {i : L} (hi : i ∈ π) {g : L → L}
    (hg : g ∈ internalWGraphFinset π i) {j : L} (hj : j ∈ π) : g j ∈ π := by
  obtain ⟨hg_is, hall⟩ := mem_internalWGraphFinset.mp hg
  by_contra hout
  have hsink : wGraphSink g (g j) = g j :=
    hg_is.wGraphSink_eq_of_mem (mem_insert_of_mem (mem_compl.mpr hout))
  rw [hg_is.wGraphSink_apply j, hall j hj] at hsink
  exact hout (hsink ▸ hi)

lemma internalWGraphFinset_nonempty {π : Finset L} {i : L} (hi : i ∈ π) :
    (internalWGraphFinset π i).Nonempty := by
  refine ⟨starWGraph (insert i πᶜ) i, mem_internalWGraphFinset.mpr
    ⟨isWGraph_starWGraph (mem_insert_self i πᶜ), fun j hj ↦ ?_⟩⟩
  by_cases hji : j = i
  · subst hji; exact (isWGraph_starWGraph (mem_insert_self j πᶜ)).wGraphSink_eq_of_mem
      (mem_insert_self j πᶜ)
  · exact wGraphSink_starWGraph (mem_insert_self i πᶜ) (by simp [hji, hj])

lemma wGraphCost_internal_eq_sum_erase {M : Type*} [AddCommMonoid M] (V : L → L → M)
    (π : Finset L) (i : L) (g : L → L) :
    wGraphCost V (insert i πᶜ) g = ∑ j ∈ π.erase i, V j (g j) := by
  rw [wGraphCost_def]; congr 1; ext x; simp [mem_erase]

/-- Minimal internal spanning-tree cost inside `π` rooted at `i`, denoted $M_2(\pi, i)$. -/
noncomputable def minInternalWGraphCost (V : L → L → ℝ) (π : Finset L) (i : L) : ℝ :=
  sInf (wGraphCost V (insert i πᶜ) '' (internalWGraphFinset π i : Set (L → L)))

lemma minInternalWGraphCost_def (V : L → L → ℝ) (π : Finset L) (i : L) :
    minInternalWGraphCost V π i =
      sInf (wGraphCost V (insert i πᶜ) '' (internalWGraphFinset π i : Set (L → L))) := by rfl

lemma minInternalWGraphCost_le (V : L → L → ℝ) {π : Finset L} {i : L} {g : L → L}
    (hg : g ∈ internalWGraphFinset π i) :
    minInternalWGraphCost V π i ≤ wGraphCost V (insert i πᶜ) g :=
  csInf_le ((internalWGraphFinset π i).finite_toSet.image _).bddBelow ⟨g, hg, rfl⟩

lemma exists_wGraphCost_eq_minInternalWGraphCost (V : L → L → ℝ) {π : Finset L} {i : L}
    (hi : i ∈ π) :
    ∃ g ∈ internalWGraphFinset π i, wGraphCost V (insert i πᶜ) g = minInternalWGraphCost V π i :=
  exists_finset_image_eq_sInf' (internalWGraphFinset π i) _ (internalWGraphFinset_nonempty hi)

lemma minWGraphPathCost_le_minInternalWGraphCost (V : L → L → ℝ) {π : Finset L} {i j : L}
    (hi : i ∈ π) (hj : j ∈ π) :
    minWGraphPathCost V (insert i πᶜ) j i ≤ minInternalWGraphCost V π i := by
  obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minInternalWGraphCost V hi
  exact hEq ▸ minWGraphPathCost_le V (internalWGraphFinset_subset_path π hj hg)

/-- Minimum internal spanning-tree cost of `π`: $M_2(\pi) = \min_{i \in \pi} M_2(\pi, i)$. -/
noncomputable def minCycleInternalCost (V : L → L → ℝ) (π : Finset L) : ℝ :=
  sInf (minInternalWGraphCost V π '' (π : Set L))

lemma minCycleInternalCost_def (V : L → L → ℝ) (π : Finset L) :
    minCycleInternalCost V π = sInf (minInternalWGraphCost V π '' (π : Set L)) := by rfl

lemma minCycleInternalCost_le (V : L → L → ℝ) {π : Finset L} {i : L} (hi : i ∈ π) :
    minCycleInternalCost V π ≤ minInternalWGraphCost V π i :=
  csInf_le (π.finite_toSet.image _).bddBelow ⟨i, hi, rfl⟩

lemma exists_minInternalWGraphCost_eq_minCycleInternalCost (V : L → L → ℝ) {π : Finset L}
    (hπ : π.Nonempty) : ∃ i ∈ π, minInternalWGraphCost V π i = minCycleInternalCost V π :=
  exists_finset_image_eq_sInf' π _ hπ

/-- The Freidlin--Wentzell cycle exit rate $C(\pi) = M_1(\pi) - M_2(\pi)$ of a subset `π`. -/
noncomputable def cycleExitRate (V : L → L → ℝ) (π : Finset L) : ℝ :=
  minWGraphCost V πᶜ - minCycleInternalCost V π

lemma cycleExitRate_def (V : L → L → ℝ) (π : Finset L) :
    cycleExitRate V π = minWGraphCost V πᶜ - minCycleInternalCost V π := by rfl

lemma minInternalWGraphCost_singleton (V : L → L → ℝ) (i : L) :
    minInternalWGraphCost V {i} i = 0 := by
  obtain ⟨_, _, hEq⟩ := exists_wGraphCost_eq_minInternalWGraphCost V (mem_singleton_self i)
  rw [← hEq, wGraphCost_internal_eq_sum_erase, erase_singleton, Finset.sum_empty]

lemma minCycleInternalCost_singleton (V : L → L → ℝ) (i : L) :
    minCycleInternalCost V {i} = 0 := by
  obtain ⟨j, hj, hEq⟩ :=
    exists_minInternalWGraphCost_eq_minCycleInternalCost V (singleton_nonempty i)
  rw [mem_singleton.mp hj, minInternalWGraphCost_singleton] at hEq; exact hEq.symm

/-- A nonempty proper subset `π ⊂ L` is a **Freidlin--Wentzell cycle** for cost matrix `V` if for
every distinct `i, j ∈ π` and every `k ∉ π`, the minimal `(insert j πᶜ)`-graph sending `i` to `j`
has strictly smaller cost than any `(insert j πᶜ)`-graph sending `i` to `k`. -/
@[expose] def IsFWCycle (V : L → L → ℝ) (π : Finset L) : Prop :=
  π.Nonempty ∧ πᶜ.Nonempty ∧
    ∀ i ∈ π, ∀ j ∈ π, i ≠ j → ∀ k ∉ π,
      minWGraphPathCost V (insert j πᶜ) i j < minWGraphPathCost V (insert j πᶜ) i k

lemma isFWCycle_iff (V : L → L → ℝ) (π : Finset L) :
    IsFWCycle V π ↔ π.Nonempty ∧ πᶜ.Nonempty ∧
      ∀ i ∈ π, ∀ j ∈ π, i ≠ j → ∀ k ∉ π,
        minWGraphPathCost V (insert j πᶜ) i j < minWGraphPathCost V (insert j πᶜ) i k := Iff.rfl

/-- Every singleton `{i}` with nonempty complement is a Freidlin--Wentzell cycle. -/
lemma isFWCycle_singleton (V : L → L → ℝ) {i : L} (hne : ({i} : Finset L)ᶜ.Nonempty) :
    IsFWCycle V {i} :=
  ⟨singleton_nonempty i, hne, fun _ ha _ hb hab _ _ ↦
    (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim⟩

/-- In a Freidlin--Wentzell cycle `π`, every optimal `(insert j πᶜ)`-graph stays inside `π`;
hence `minWGraphCost V (insert j πᶜ) = minInternalWGraphCost V π j`. -/
theorem IsFWCycle.minWGraphCost_insert_eq_minInternalWGraphCost {V : L → L → ℝ} {π : Finset L}
    (hπ : IsFWCycle V π) {j : L} (hj : j ∈ π) :
    minWGraphCost V (insert j πᶜ) = minInternalWGraphCost V π j := by
  apply le_antisymm
  · exact le_trans
      (minWGraphCost_le_minWGraphPathCost V
        (wGraphPathFinset_nonempty_of_mem (mem_insert_self j πᶜ) (Or.inr rfl)))
      (minWGraphPathCost_le_minInternalWGraphCost V hj hj)
  · obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minWGraphCost V
      (wGraphFinset_nonempty_of_nonempty (insert_nonempty j πᶜ))
    have hg_is := mem_wGraphFinset.mp hg
    have hall : ∀ i ∈ π, wGraphSink g i = j := fun i hi ↦ by
      by_contra hne
      have hk : wGraphSink g i ∉ π :=
        mem_compl.mp ((mem_insert.mp (hg_is.wGraphSink_mem i)).resolve_left hne)
      have hij : i ≠ j := fun h ↦ hne (by
        subst h; exact hg_is.wGraphSink_eq_of_mem (mem_insert_self i πᶜ))
      have hlt := hπ.2.2 i hi j hj hij (wGraphSink g i) hk
      have h1 : minWGraphCost V (insert j πᶜ) ≤ minWGraphPathCost V (insert j πᶜ) i j :=
        minWGraphCost_le_minWGraphPathCost V
          (wGraphPathFinset_nonempty_of_notMem (by simp [hij, hi]) (mem_insert_self j πᶜ))
      have h2 : minWGraphPathCost V (insert j πᶜ) i (wGraphSink g i) ≤
          wGraphCost V (insert j πᶜ) g :=
        minWGraphPathCost_le V (mem_wGraphPathFinset.mpr ⟨hg_is, rfl⟩)
      linarith
    exact hEq ▸ minInternalWGraphCost_le V (mem_internalWGraphFinset.mpr ⟨hg_is, hall⟩)

/-- In a Freidlin--Wentzell cycle `π`, `minWGraphPathCost V (insert j πᶜ) i j` equals
`minInternalWGraphCost V π j` for all `i, j ∈ π`. -/
theorem IsFWCycle.minWGraphPathCost_insert_eq_minInternalWGraphCost {V : L → L → ℝ} {π : Finset L}
    (hπ : IsFWCycle V π) {i j : L} (hi : i ∈ π) (hj : j ∈ π) :
    minWGraphPathCost V (insert j πᶜ) i j = minInternalWGraphCost V π j := by
  apply le_antisymm (minWGraphPathCost_le_minInternalWGraphCost V hj hi)
  rw [← hπ.minWGraphCost_insert_eq_minInternalWGraphCost hj]
  refine minWGraphCost_le_minWGraphPathCost V
    (wGraphPathFinset_nonempty_of_mem (mem_insert_self j πᶜ) ?_)
  by_cases hij : i = j
  · exact Or.inr hij
  · exact Or.inl (by simp [hij, hi])

/-- **Uniformity of Expected Exit-Time Cost**: in a Freidlin--Wentzell cycle `π`, the expected
exit-time numerator cost `minExpectedHitCost V πᶜ i` is independent of the starting state `i ∈ π`
and equals `minCycleInternalCost V π`. -/
theorem IsFWCycle.minExpectedHitCost_eq_minCycleInternalCost {V : L → L → ℝ} {π : Finset L}
    (hπ : IsFWCycle V π) {i : L} (hi : i ∈ π) :
    minExpectedHitCost V πᶜ i = minCycleInternalCost V π := by
  rw [minExpectedHitCost_def, minCycleInternalCost_def, compl_compl]
  congr 1; ext y; simp only [Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, hπ.minWGraphPathCost_insert_eq_minInternalWGraphCost hi hk ▸ h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, hk, (hπ.minWGraphPathCost_insert_eq_minInternalWGraphCost hi hk).symm ▸ h⟩⟩

/-- **Cycle Exit-Time Logarithmic Limit**: under two-sided exponential transition estimates with
rate matrix `V`, for any Freidlin--Wentzell cycle `π` and any starting state `i ∈ π`,
`v⁻¹ * log (wGraphExpectedHitTime (P v) πᶜ i)` converges to `cycleExitRate V π`. -/
theorem IsFWCycle.tendsto_inv_mul_log_wGraphExpectedHitTime {P : ℝ → Matrix L L ℝ} {V : L → L → ℝ}
    {π : Finset L} (hπ : IsFWCycle V π)
    (hP : ∀ δ > 0, ∀ᶠ v in Filter.atTop,
      ∀ a ∈ π, ∀ b ≠ a, Real.exp (-v * (V a b + δ)) ≤ P v a b ∧
        P v a b ≤ Real.exp (-v * (V a b - δ)))
    {i : L} (hi : i ∈ π) :
    Filter.Tendsto (fun v ↦ v⁻¹ * Real.log (wGraphExpectedHitTime (P v) πᶜ i)) Filter.atTop
      (𝓝 (cycleExitRate V π)) := by
  rw [cycleExitRate_def, ← hπ.minExpectedHitCost_eq_minCycleInternalCost hi]
  refine PaperLib.ProbabilityTheory.tendsto_inv_mul_log_wGraphExpectedHitTime hπ.2.1 ?_
    (by simpa using hi)
  intro δ hδ
  filter_upwards [hP δ hδ] with v hv a ha b hb
  exact hv a (by simpa using ha) b hb

private lemma isWGraph_glue {α : Type*} {W S : Finset α} {g h : α → α}
    (hfix : ∀ x ∈ W, g x = x) (hS : ∀ x ∈ S, ∃ n, g^[n] x ∈ W)
    (hagree : ∀ x, x ∉ W → x ∉ S → g x = h x)
    (hh : ∀ x, ∃ n, h^[n] x ∈ W ∨ h^[n] x ∈ S) : IsWGraph W g := by
  classical
  refine ⟨hfix, fun x ↦ ?_⟩
  let hex := hh x
  let m := Nat.find hex
  have heq : ∀ k ≤ m, g^[k] x = h^[k] x := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), Function.iterate_succ_apply']
      have hmin := Nat.find_min hex (Nat.lt_of_succ_le hk); push Not at hmin
      exact hagree _ hmin.1 hmin.2
  rcases Nat.find_spec hex with hw | hs
  · exact ⟨m, (heq m le_rfl).symm ▸ hw⟩
  · obtain ⟨r, hr⟩ := hS (h^[m] x) hs
    exact ⟨r + m, by rw [Function.iterate_add_apply, heq m le_rfl]; exact hr⟩

private lemma reach_of_agree_on_invariant {α : Type*} {W B : Finset α} {g f : α → α}
    (hstep : ∀ x ∈ B, f x ∈ B ∨ f x ∈ W) (hagree : ∀ x ∈ B, g x = f x)
    (hf : ∀ x ∈ B, ∃ n, f^[n] x ∉ B) {x : α} (hx : x ∈ B) :
    ∃ n, g^[n] x = f^[n] x ∧ f^[n] x ∈ W := by
  classical
  let hex := hf x hx
  let m := Nat.find hex
  have hmem : ∀ k < m, f^[k] x ∈ B := fun k hk ↦ by
    by_contra hnot; exact Nat.find_min hex hk hnot
  have heq : ∀ k ≤ m, g^[k] x = f^[k] x := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk),
        Function.iterate_succ_apply', hagree _ (hmem k (Nat.lt_of_succ_le hk))]
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hsp : f^[m] x ∉ B := Nat.find_spec hex
    rw [hm0, Function.iterate_zero_apply] at hsp; exact hsp hx
  have hfm := hstep _ (hmem (m - 1) (Nat.sub_lt hm_pos Nat.one_pos))
  rw [← Function.iterate_succ_apply' f (m - 1) x, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hm_pos] at hfm
  exact ⟨m, heq m le_rfl, hfm.resolve_left (Nat.find_spec hex)⟩

/-- **Optimal Sub-exit Theorem**: in a Freidlin--Wentzell cycle `π`, for every nonempty proper
subset `π' ⊂ π` and every `(π')ᶜ`-graph `h` sending some vertex of `π'` to `πᶜ`, one has
`minWGraphCost V (π')ᶜ < wGraphCost V (π')ᶜ h`. -/
theorem IsFWCycle.minWGraphCost_lt_of_reaches_compl {V : L → L → ℝ} {π : Finset L}
    (hπ : IsFWCycle V π) :
    ∀ {π' : Finset L}, π'.Nonempty → π' ⊂ π →
      ∀ {h : L → L}, IsWGraph π'ᶜ h → (∃ u ∈ π', wGraphSink h u ∉ π) →
        minWGraphCost V π'ᶜ < wGraphCost V π'ᶜ h := by
  suffices hrec : ∀ d : ℕ, ∀ {π' : Finset L}, π'.Nonempty → π' ⊂ π → (π \ π').card = d →
      ∀ {h : L → L}, IsWGraph π'ᶜ h → (∃ u ∈ π', wGraphSink h u ∉ π) →
        minWGraphCost V π'ᶜ < wGraphCost V π'ᶜ h by
    intro π' hne hss h hh hex; exact hrec (π \ π').card hne hss rfl hh hex
  intro d
  induction d with
  | zero =>
    intro π' _ hss hcard
    have hpos : 0 < (π \ π').card := (Finset.sdiff_nonempty.mpr hss.2).card_pos
    omega
  | succ d ih =>
    intro π' _ hss hcard h hh ⟨u, huπ', hu_out⟩
    by_cases hd0 : d = 0
    · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by omega : (π \ π').card = 1)
      have hy_diff : y ∈ π \ π' := hy_eq.symm ▸ mem_singleton_self y
      have hyπ : y ∈ π := (mem_sdiff.mp hy_diff).1
      have hy_notπ' : y ∉ π' := (mem_sdiff.mp hy_diff).2
      have hcompl_eq : π'ᶜ = insert y πᶜ := by
        ext x; simp only [mem_compl, mem_insert]
        refine ⟨fun hx ↦ if hxπ : x ∈ π then
          Or.inl (mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hxπ, hx⟩)) else Or.inr hxπ,
          fun h' ↦ h'.elim (fun hx_eq ↦ hx_eq ▸ hy_notπ') (fun hxπ hx' ↦ hxπ (hss.1 hx'))⟩
      have huy : u ≠ y := fun heq ↦ hy_notπ' (heq ▸ huπ')
      have hlt := hπ.2.2 u (hss.1 huπ') y hyπ huy (wGraphSink h u) hu_out
      rw [hcompl_eq]
      have h1 : minWGraphCost V (insert y πᶜ) ≤ minWGraphPathCost V (insert y πᶜ) u y :=
        minWGraphCost_le_minWGraphPathCost V
          (wGraphPathFinset_nonempty_of_notMem (by simp [huy, hss.1 huπ']) (mem_insert_self y πᶜ))
      have h2 : minWGraphPathCost V (insert y πᶜ) u (wGraphSink h u) ≤
          wGraphCost V (insert y πᶜ) h :=
        minWGraphPathCost_le V (mem_wGraphPathFinset.mpr ⟨hcompl_eq ▸ hh, rfl⟩)
      linarith
    · obtain ⟨y, hy_diff⟩ := Finset.card_pos.mp (by omega : 0 < (π \ π').card)
      have hyπ : y ∈ π := (mem_sdiff.mp hy_diff).1
      have hy_notπ' : y ∉ π' := (mem_sdiff.mp hy_diff).2
      let π'' := insert y π'
      have hπ''_sub : π'' ⊆ π := insert_subset_iff.mpr ⟨hyπ, hss.1⟩
      have hdiff_eq : π \ π'' = (π \ π').erase y := by
        ext x; simp only [π'', mem_sdiff, mem_erase, mem_insert, not_or]; tauto
      have hdiff_card : (π \ π'').card = d := by
        rw [hdiff_eq, Finset.card_erase_of_mem hy_diff, hcard]; omega
      have hπ''_ss : π'' ⊂ π := Finset.ssubset_iff_subset_ne.mpr ⟨hπ''_sub, fun heq ↦ by
        have : (π \ π'').card = 0 := by rw [heq, sdiff_self, Finset.bot_eq_empty, card_empty]
        omega⟩
      have hπ''_compl_ne : π''ᶜ.Nonempty :=
        let ⟨z, hz⟩ := hπ.2.1; ⟨z, mem_compl.mpr fun h' ↦ mem_compl.mp hz (hπ''_sub h')⟩
      obtain ⟨h'', hh''_mem, hh''_eq⟩ :=
        exists_wGraphCost_eq_minWGraphCost V (wGraphFinset_nonempty_of_nonempty hπ''_compl_ne)
      have hh'' : IsWGraph π''ᶜ h'' := mem_wGraphFinset.mp hh''_mem
      let A : Finset L := π'.filter (fun a ↦ wGraphSink h a = y)
      let B : Finset L := π' \ A
      let g₁ : L → L := fun x ↦ if x ∈ A then h x else if x ∈ π' then h'' x else x
      let g₂ : L → L := fun x ↦ if x ∈ B then h x else if x ∈ π'' then h'' x else x
      have hg₁ : IsWGraph π'ᶜ g₁ := isWGraph_glue (S := A) (h := h'')
        (fun x hx ↦ by
          have hx' : x ∉ π' := mem_compl.mp hx
          simp [g₁, hx', show x ∉ A from fun hm ↦ hx' (mem_filter.mp hm).1])
        (fun a ha ↦ by
          obtain ⟨n, heq, hw⟩ := reach_of_agree_on_invariant (W := π'ᶜ) (B := A) (g := g₁) (f := h)
            (fun x hx ↦ if hxh : h x ∈ π' then Or.inl (mem_filter.mpr ⟨hxh,
              (hh.wGraphSink_apply x).trans (mem_filter.mp hx).2⟩)
              else Or.inr (mem_compl.mpr hxh))
            (fun x hx ↦ by simp [g₁, hx])
            (fun x _ ↦ let ⟨n, hn⟩ := hh.2 x; ⟨n, fun hm ↦ mem_compl.mp hn (mem_filter.mp hm).1⟩)
            ha
          exact ⟨n, heq.symm ▸ hw⟩)
        (fun x hxW hxA ↦ by simp [g₁, hxA, mem_compl.not.mp hxW])
        (fun x ↦ let ⟨n, hn⟩ := hh''.2 x
          ⟨n, Or.inl (mem_compl.mpr fun hm ↦ mem_compl.mp hn (mem_insert_of_mem hm))⟩)
      have hB_reach : ∀ b ∈ B, ∃ n, g₂^[n] b = h^[n] b ∧ h^[n] b ∈ π''ᶜ := fun b hb ↦
        reach_of_agree_on_invariant (W := π''ᶜ) (B := B) (f := h)
          (fun x hx ↦ by
            have ⟨hxπ', hxA⟩ := mem_sdiff.mp hx
            have hxsink : wGraphSink h x ≠ y := fun hs ↦ hxA (mem_filter.mpr ⟨hxπ', hs⟩)
            by_cases hxh : h x ∈ π'
            · exact Or.inl (mem_sdiff.mpr ⟨hxh, fun hm ↦
                hxsink ((hh.wGraphSink_apply x).symm.trans (mem_filter.mp hm).2)⟩)
            · have hney : h x ≠ y := fun heq ↦ hxsink (by
                have h1 := hh.wGraphSink_apply x
                rw [heq, hh.wGraphSink_eq_of_mem (mem_compl.mpr hy_notπ')] at h1; exact h1.symm)
              exact Or.inr (mem_compl.mpr (by simp [π'', hxh, hney])))
          (fun x hx ↦ by simp [g₂, hx])
          (fun x _ ↦ let ⟨n, hn⟩ := hh.2 x; ⟨n, fun hm ↦ mem_compl.mp hn (mem_sdiff.mp hm).1⟩) hb
      have hg₂ : IsWGraph π''ᶜ g₂ := isWGraph_glue (S := B) (h := h'')
        (fun x hx ↦ by
          have hx'' : x ∉ π'' := mem_compl.mp hx
          have hxB : x ∉ B := fun hm ↦ hx'' (mem_insert_of_mem (mem_sdiff.mp hm).1)
          simp [g₂, hxB, hx''])
        (fun b hb ↦ let ⟨n, heq, hw⟩ := hB_reach b hb; ⟨n, heq.symm ▸ hw⟩)
        (fun x hxW hxB ↦ by simp [g₂, hxB, mem_compl.not.mp hxW])
        (fun x ↦ let ⟨n, hn⟩ := hh''.2 x; ⟨n, Or.inl hn⟩)
      have hu_sink : wGraphSink g₂ u = wGraphSink h u := by
        have huB : u ∈ B := mem_sdiff.mpr ⟨huπ', fun hm ↦ hu_out ((mem_filter.mp hm).2 ▸ hyπ)⟩
        obtain ⟨n, heq, hw⟩ := hB_reach u huB
        have hw' : h^[n] u ∈ π'ᶜ := mem_compl.mpr fun hm ↦ mem_compl.mp hw (mem_insert_of_mem hm)
        exact ((hg₂.iterate_eq_wGraphSink_of_mem (heq.symm ▸ hw)).symm.trans heq).trans
          (hh.iterate_eq_wGraphSink_of_mem hw')
      have hcost_sum : wGraphCost V π'ᶜ g₁ + wGraphCost V π''ᶜ g₂ =
          wGraphCost V π'ᶜ h + wGraphCost V π''ᶜ h'' := by
        rw [wGraphCost_def, wGraphCost_def, wGraphCost_def, wGraphCost_def,
          compl_compl, compl_compl]
        have hsp1 : ∀ f : L → L, ∑ x ∈ π', V x (f x) =
            (∑ x ∈ A, V x (f x)) + ∑ x ∈ B, V x (f x) := fun f ↦
          (Finset.sum_sdiff (filter_subset _ π')).symm.trans (add_comm _ _)
        have hsp2 : ∀ f : L → L, ∑ x ∈ π'', V x (f x) =
            V y (f y) + (∑ x ∈ A, V x (f x)) + ∑ x ∈ B, V x (f x) := fun f ↦ by
          rw [Finset.sum_insert hy_notπ', hsp1 f, add_assoc]
        rw [hsp1 g₁, hsp2 g₂, hsp1 h, hsp2 h'']
        rw [Finset.sum_congr rfl fun x hx ↦ show V x (g₁ x) = V x (h x) by simp [g₁, hx],
          Finset.sum_congr rfl fun x hx ↦ show V x (g₁ x) = V x (h'' x) by
            have ⟨h1, h2⟩ := mem_sdiff.mp hx; simp [g₁, h1, h2],
          show V y (g₂ y) = V y (h'' y) by
            have hyB : y ∉ B := fun hm ↦ hy_notπ' (mem_sdiff.mp hm).1
            simp [g₂, hyB, show y ∈ π'' from mem_insert_self ..],
          Finset.sum_congr rfl fun x hx ↦ show V x (g₂ x) = V x (h'' x) by
            have hxB : x ∉ B := fun hm ↦ (mem_sdiff.mp hm).2 hx
            simp [g₂, hxB, show x ∈ π'' from mem_insert_of_mem (mem_filter.mp hx).1],
          Finset.sum_congr rfl fun x hx ↦ show V x (g₂ x) = V x (h x) by simp [g₂, hx]]
        ring
      have h1 : minWGraphCost V π'ᶜ ≤ wGraphCost V π'ᶜ g₁ :=
        minWGraphCost_le V (mem_wGraphFinset.mpr hg₁)
      have h2 : minWGraphCost V π''ᶜ < wGraphCost V π''ᶜ g₂ :=
        ih (insert_nonempty y π') hπ''_ss hdiff_card hg₂
          ⟨u, mem_insert_of_mem huπ', hu_sink.symm ▸ hu_out⟩
      linarith

/-- **Strict Subcycle Inequality**: for any Freidlin--Wentzell cycle `π` and any nonempty proper
subset `π' ⊂ π` (in particular, any strict subcycle), `cycleExitRate V π' < cycleExitRate V π`. -/
theorem IsFWCycle.cycleExitRate_lt_of_ssubset {V : L → L → ℝ} {π : Finset L}
    (hπ : IsFWCycle V π) {π' : Finset L} (hπ'_ne : π'.Nonempty) (hss : π' ⊂ π) :
    cycleExitRate V π' < cycleExitRate V π := by
  rw [cycleExitRate_def, cycleExitRate_def]
  obtain ⟨g₁, hg₁_mem, hg₁_eq⟩ :=
    exists_wGraphCost_eq_minWGraphCost V (wGraphFinset_nonempty_of_nonempty hπ.2.1)
  have hg₁ : IsWGraph πᶜ g₁ := mem_wGraphFinset.mp hg₁_mem
  obtain ⟨j₀, hj₀π', hj₀_eq⟩ := exists_minInternalWGraphCost_eq_minCycleInternalCost V hπ'_ne
  obtain ⟨g₂', hg₂'_mem, hg₂'_eq⟩ := exists_wGraphCost_eq_minInternalWGraphCost V hj₀π'
  have hg₂'_is : IsWGraph (insert j₀ π'ᶜ) g₂' := (mem_internalWGraphFinset.mp hg₂'_mem).1
  let h₁ : L → L := fun x ↦ if x ∈ π' then g₁ x else x
  let h₂ : L → L := fun x ↦ if x ∈ π' then g₂' x else g₁ x
  have hh₁ : IsWGraph π'ᶜ h₁ := isWGraph_glue (S := ∅) (h := g₁)
    (fun x hx ↦ by simp [h₁, mem_compl.mp hx]) (fun _ h ↦ (notMem_empty _ h).elim)
    (fun x hxW _ ↦ by simp [h₁, mem_compl.not.mp hxW])
    (fun x ↦ let ⟨n, hn⟩ := hg₁.2 x
      ⟨n, Or.inl (mem_compl.mpr fun hm ↦ mem_compl.mp hn (hss.1 hm))⟩)
  have hh₂ : IsWGraph (insert j₀ πᶜ) h₂ := isWGraph_glue (S := π') (h := g₁)
    (fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hxπ
      · simp [h₂, hj₀π', hg₂'_is.apply_eq_of_mem (mem_insert_self _ _)]
      · simp [h₂, show x ∉ π' from fun hm ↦ mem_compl.mp hxπ (hss.1 hm), hg₁.apply_eq_of_mem hxπ])
    (fun x hx ↦ if hxj : x = j₀ then ⟨0, hxj ▸ mem_insert_self j₀ πᶜ⟩ else
      let ⟨n, heq, hw⟩ := reach_of_agree_on_invariant (W := insert j₀ πᶜ) (B := π'.erase j₀)
        (f := g₂')
        (fun y hy ↦ if hyj : g₂' y = j₀ then Or.inr (hyj ▸ mem_insert_self j₀ πᶜ)
          else Or.inl (mem_erase.mpr ⟨hyj, internalWGraphFinset_maps_to hj₀π' hg₂'_mem
            (mem_erase.mp hy).2⟩))
        (fun y hy ↦ by simp [h₂, (mem_erase.mp hy).2])
        (fun y hy ↦ ⟨Fintype.card L, fun hm ↦ (mem_erase.mp hm).1
          ((wGraphSink_def g₂' y).symm.trans
            ((mem_internalWGraphFinset.mp hg₂'_mem).2 y (mem_erase.mp hy).2))⟩)
        (mem_erase.mpr ⟨hxj, hx⟩)
      ⟨n, heq.symm ▸ hw⟩)
    (fun x _ hx' ↦ by simp [h₂, hx'])
    (fun x ↦ let ⟨n, hn⟩ := hg₁.2 x; ⟨n, Or.inl (mem_insert_of_mem hn)⟩)
  have hcost_sum : wGraphCost V π'ᶜ h₁ + wGraphCost V (insert j₀ πᶜ) h₂ =
      minWGraphCost V πᶜ + minCycleInternalCost V π' := by
    rw [← hg₁_eq, ← hj₀_eq, ← hg₂'_eq, wGraphCost_internal_eq_sum_erase,
      wGraphCost_internal_eq_sum_erase, wGraphCost_def, wGraphCost_def, compl_compl, compl_compl]
    have hsp_π : ∀ f : L → L, ∑ x ∈ π, V x (f x) =
        (∑ x ∈ π', V x (f x)) + ∑ x ∈ π \ π', V x (f x) := fun f ↦
      (Finset.sum_sdiff hss.1).symm.trans (add_comm _ _)
    have hsp_er : ∀ f : L → L, ∑ x ∈ π.erase j₀, V x (f x) =
        (∑ x ∈ π'.erase j₀, V x (f x)) + ∑ x ∈ π \ π', V x (f x) := fun f ↦ by
      have hsdiff : π.erase j₀ \ π'.erase j₀ = π \ π' := by
        ext x; simp only [mem_sdiff, mem_erase]
        exact ⟨fun ⟨⟨hxj, h1⟩, h2⟩ ↦ ⟨h1, fun hx' ↦ h2 ⟨hxj, hx'⟩⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨fun hxj ↦ h2 (hxj ▸ hj₀π'), h1⟩, fun ⟨_, hx'⟩ ↦ h2 hx'⟩⟩
      rw [← hsdiff, add_comm, Finset.sum_sdiff (erase_subset_erase j₀ hss.1)]
    rw [hsp_π g₁, hsp_er h₂,
      Finset.sum_congr rfl fun x hx ↦ show V x (h₁ x) = V x (g₁ x) by simp [h₁, hx],
      Finset.sum_congr rfl fun x hx ↦
        show V x (h₂ x) = V x (g₂' x) by simp [h₂, (mem_erase.mp hx).2],
      Finset.sum_congr rfl fun x hx ↦
        show V x (h₂ x) = V x (g₁ x) by simp [h₂, (mem_sdiff.mp hx).2]]
    ring
  have hle1 : minWGraphCost V π'ᶜ ≤ wGraphCost V π'ᶜ h₁ :=
    minWGraphCost_le V (mem_wGraphFinset.mpr hh₁)
  have hle2 : minCycleInternalCost V π ≤ wGraphCost V (insert j₀ πᶜ) h₂ :=
    le_trans (minCycleInternalCost_le V (hss.1 hj₀π'))
      ((hπ.minWGraphCost_insert_eq_minInternalWGraphCost (hss.1 hj₀π')).symm ▸
        minWGraphCost_le V (mem_wGraphFinset.mpr hh₂))
  by_cases hcaseA : ∃ x ∈ π \ π', wGraphSink h₂ x ∉ π
  · obtain ⟨x, hx_diff, hx_out⟩ := hcaseA
    have hxπ : x ∈ π := (mem_sdiff.mp hx_diff).1
    have hxj₀ : x ≠ j₀ := fun h ↦ (mem_sdiff.mp hx_diff).2 (h ▸ hj₀π')
    have hlt := hπ.2.2 x hxπ j₀ (hss.1 hj₀π') hxj₀ (wGraphSink h₂ x) hx_out
    have hpath_eq := hπ.minWGraphPathCost_insert_eq_minInternalWGraphCost hxπ (hss.1 hj₀π')
    have h2_strict : minCycleInternalCost V π < wGraphCost V (insert j₀ πᶜ) h₂ :=
      lt_of_le_of_lt (minCycleInternalCost_le V (hss.1 hj₀π'))
        (lt_of_lt_of_le (hpath_eq.symm ▸ hlt)
          (minWGraphPathCost_le V (mem_wGraphPathFinset.mpr ⟨hh₂, rfl⟩)))
    linarith
  · push Not at hcaseA
    have hex_exit : ∃ u ∈ π', g₁ u ∉ π := by
      by_contra hno; push Not at hno
      have hall_in : ∀ x ∈ π, g₁ x ∈ π := fun x hx ↦ by
        by_cases hx' : x ∈ π'
        · exact hno x hx'
        · by_contra hout
          have h1 : h₂^[1] x = g₁ x := by simp [h₂, hx']
          have hsink_eq : wGraphSink h₂ x = g₁ x :=
            (hh₂.iterate_eq_wGraphSink_of_mem
              (h1.symm ▸ mem_insert_of_mem (mem_compl.mpr hout))).symm.trans h1
          exact hout (hsink_eq ▸ hcaseA x (mem_sdiff.mpr ⟨hx, hx'⟩))
      obtain ⟨u₀, hu₀⟩ := hπ'_ne
      have hstay : ∀ n, g₁^[n] u₀ ∈ π := fun n ↦ by
        induction n with
        | zero => exact hss.1 hu₀
        | succ n ihn => rw [Function.iterate_succ_apply']; exact hall_in _ ihn
      obtain ⟨n, hn⟩ := hg₁.2 u₀
      exact mem_compl.mp hn (hstay n)
    obtain ⟨u, huπ', hu_out⟩ := hex_exit
    have hsink_u : wGraphSink h₁ u ∉ π := by
      have h1 : h₁^[1] u = g₁ u := by simp [h₁, huπ']
      have heq : wGraphSink h₁ u = g₁ u :=
        (hh₁.iterate_eq_wGraphSink_of_mem
          (h1.symm ▸ mem_compl.mpr fun hm ↦ hu_out (hss.1 hm))).symm.trans h1
      exact heq.symm ▸ hu_out
    have h1_strict := hπ.minWGraphCost_lt_of_reaches_compl hπ'_ne hss hh₁ ⟨u, huπ', hsink_u⟩
    linarith

/-! ### Augmentation Invariance (Adjoining an Absorbing Sink `none : Option L`) -/

lemma embedOption_compl (π : Finset L) :
    (embedOption π)ᶜ = insert none (embedOption πᶜ) := by
  ext x; cases x <;> simp

/-- Internal spanning-tree costs are unconditionally invariant under adjoining an extra sink
`none : Option L`. -/
lemma minInternalWGraphCost_option_map (V : L → L → ℝ) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j) (π : Finset L) {i : L} (hi : i ∈ π) :
    minInternalWGraphCost V_aug (embedOption π) (some i) = minInternalWGraphCost V π i := by
  apply le_antisymm
  · obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minInternalWGraphCost V hi
    obtain ⟨hg_is, hall⟩ := mem_internalWGraphFinset.mp hg
    have hins : insert (some i) (embedOption π)ᶜ = insert none (embedOption (insert i πᶜ)) := by
      ext x; cases x <;> simp [or_comm]
    have hlift_is : IsWGraph (insert (some i) (embedOption π)ᶜ) (liftOptionGraph g) :=
      hins.symm ▸ isWGraph_liftOptionGraph hg_is
    have hlift_mem : liftOptionGraph g ∈ internalWGraphFinset (embedOption π) (some i) := by
      refine mem_internalWGraphFinset.mpr ⟨hlift_is, fun x hx ↦ ?_⟩
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      have h1 : (liftOptionGraph g)^[Fintype.card L] (some j) = some i := by
        rw [liftOptionGraph_iterate, ← wGraphSink_def]; exact congr_arg some (hall j hj)
      exact (hlift_is.iterate_eq_wGraphSink_of_mem
        (h1.symm ▸ mem_insert_self (some i) _)).symm.trans h1
    have hcost : wGraphCost V_aug (insert (some i) (embedOption π)ᶜ) (liftOptionGraph g) =
        wGraphCost V (insert i πᶜ) g := by
      rw [wGraphCost_internal_eq_sum_erase, wGraphCost_internal_eq_sum_erase, embedOption_erase,
        sum_embedOption]
      exact Finset.sum_congr rfl fun j _ ↦ hV j (g j)
    exact hEq ▸ hcost ▸ minInternalWGraphCost_le V_aug hlift_mem
  · obtain ⟨g_aug, hg_aug, hEq⟩ :=
      exists_wGraphCost_eq_minInternalWGraphCost V_aug (mem_embedOption_some.mpr hi)
    obtain ⟨hg_is, hall⟩ := mem_internalWGraphFinset.mp hg_aug
    let g : L → L := fun x ↦ if x ∈ π then (g_aug (some x)).getD i else x
    have hmap : ∀ j ∈ π, g_aug (some j) = some (g j) := fun j hj ↦ by
      have hmem := internalWGraphFinset_maps_to (mem_embedOption_some.mpr hi) hg_aug
        (mem_embedOption_some.mpr hj)
      rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
      dsimp only [Function.Embedding.coeFn_mk] at hk
      simp [g, hj, ← hk]
    have hiter : ∀ j ∈ π, ∀ n, g_aug^[n] (some j) = some (g^[n] j) ∧ g^[n] j ∈ π := fun j hj n ↦ by
      induction n with
      | zero => exact ⟨rfl, hj⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih.1, hmap _ ih.2, Function.iterate_succ_apply']
        have hmem := internalWGraphFinset_maps_to (mem_embedOption_some.mpr hi) hg_aug
          (mem_embedOption_some.mpr ih.2)
        rw [hmap _ ih.2, mem_embedOption_some] at hmem
        exact ⟨rfl, hmem⟩
    have hg_is' : IsWGraph (insert i πᶜ) g := by
      refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
      · rcases mem_insert.mp hx with rfl | hxπ
        · simp [g, hi, hg_is.apply_eq_of_mem (mem_insert_self (some x) _)]
        · simp [g, mem_compl.mp hxπ]
      · by_cases hx : x ∈ π
        · have h2 : g^[Fintype.card (Option L)] x = i := Option.some.inj
            ((hiter x hx (Fintype.card (Option L))).1.symm.trans
              ((wGraphSink_def g_aug (some x)).symm.trans
                (hall (some x) (mem_embedOption_some.mpr hx))))
          exact ⟨Fintype.card (Option L), h2.symm ▸ mem_insert_self i πᶜ⟩
        · exact ⟨0, mem_insert_of_mem (mem_compl.mpr hx)⟩
    have hg_mem : g ∈ internalWGraphFinset π i :=
      mem_internalWGraphFinset.mpr ⟨hg_is', fun j hj ↦ by
        have h3 : g^[Fintype.card (Option L)] j = i := Option.some.inj
          ((hiter j hj (Fintype.card (Option L))).1.symm.trans
            ((wGraphSink_def g_aug (some j)).symm.trans
              (hall (some j) (mem_embedOption_some.mpr hj))))
        exact (hg_is'.iterate_eq_wGraphSink_of_mem (h3.symm ▸ mem_insert_self i πᶜ)).symm.trans h3⟩
    have hcost : wGraphCost V (insert i πᶜ) g =
        wGraphCost V_aug (insert (some i) (embedOption π)ᶜ) g_aug := by
      rw [wGraphCost_internal_eq_sum_erase, wGraphCost_internal_eq_sum_erase, embedOption_erase,
        sum_embedOption]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hmap j (mem_erase.mp hj).2, hV]
    exact hEq ▸ hcost ▸ minInternalWGraphCost_le V hg_mem

lemma minCycleInternalCost_option_map (V : L → L → ℝ) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j) (π : Finset L) :
    minCycleInternalCost V_aug (embedOption π) = minCycleInternalCost V π := by
  rw [minCycleInternalCost_def, minCycleInternalCost_def]
  congr 1; ext y; simp only [Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨x, hx, h⟩ ↦ let ⟨i, hi, hix⟩ := Finset.mem_map.mp hx
      ⟨i, hi, (hix ▸ h) ▸ (minInternalWGraphCost_option_map V V_aug hV π hi).symm⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨some i, mem_embedOption_some.mpr hi,
      h ▸ minInternalWGraphCost_option_map V V_aug hV π hi⟩⟩

/-- Adjoining an absorbing sink `none : Option L` can never increase `minWGraphCost V πᶜ`. -/
lemma minWGraphCost_option_map_le (V : L → L → ℝ) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j) {π : Finset L} (hπc : πᶜ.Nonempty) :
    minWGraphCost V_aug (embedOption π)ᶜ ≤ minWGraphCost V πᶜ := by
  obtain ⟨g, hg, hEq⟩ :=
    exists_wGraphCost_eq_minWGraphCost V (wGraphFinset_nonempty_of_nonempty hπc)
  have hlift : IsWGraph (embedOption π)ᶜ (liftOptionGraph g) :=
    embedOption_compl π ▸ isWGraph_liftOptionGraph (mem_wGraphFinset.mp hg)
  have hcost : wGraphCost V_aug (embedOption π)ᶜ (liftOptionGraph g) = wGraphCost V πᶜ g := by
    rw [wGraphCost_def, wGraphCost_def, compl_compl, compl_compl, sum_embedOption]
    exact Finset.sum_congr rfl fun j _ ↦ hV j (g j)
  exact hEq ▸ hcost ▸ minWGraphCost_le V_aug (mem_wGraphFinset.mpr hlift)

lemma cycleExitRate_option_map_le (V : L → L → ℝ) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j) {π : Finset L} (hπc : πᶜ.Nonempty) :
    cycleExitRate V_aug (embedOption π) ≤ cycleExitRate V π := by
  rw [cycleExitRate_def, cycleExitRate_def, minCycleInternalCost_option_map V V_aug hV π]
  linarith [minWGraphCost_option_map_le V V_aug hV hπc]

private lemma minWGraphCost_le_of_no_none (V : L → L → ℝ) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j) (π : Finset L) {g_aug : Option L → Option L}
    (hg_is : IsWGraph (embedOption π)ᶜ g_aug) (hno : ∀ i ∈ π, g_aug (some i) ≠ none) :
    minWGraphCost V πᶜ ≤ wGraphCost V_aug (embedOption π)ᶜ g_aug := by
  classical
  by_cases hπne : π.Nonempty
  · obtain ⟨i₀, _⟩ := hπne
    let g : L → L := fun x ↦ if x ∈ π then (g_aug (some x)).getD i₀ else x
    have hmap : ∀ i ∈ π, g_aug (some i) = some (g i) := fun i hi ↦ by
      cases hval : g_aug (some i) with
      | none => exact (hno i hi hval).elim
      | some j => simp [g, hi, hval]
    have hg : IsWGraph πᶜ g := by
      refine ⟨fun x hx ↦ by simp [g, mem_compl.mp hx], fun x ↦ ?_⟩
      obtain ⟨n, hn⟩ := hg_is.2 (some x)
      have hstep : ∀ k, g_aug^[k] (some x) = some (g^[k] x) ∨ g^[k] x ∈ πᶜ := fun k ↦ by
        induction k with
        | zero => left; rfl
        | succ k ihk =>
          rcases ihk with heq | hmem
          · by_cases hk : g^[k] x ∈ π
            · left; rw [Function.iterate_succ_apply', heq, hmap _ hk, Function.iterate_succ_apply']
            · right; rw [Function.iterate_succ_apply']; simp [g, hk]
          · right; rw [Function.iterate_succ_apply']; simp [g, mem_compl.mp hmem]
      exact (hstep n).elim
        (fun heq ↦ ⟨n, by rw [heq, embedOption_compl] at hn; simpa using hn⟩) (fun hmem ↦ ⟨n, hmem⟩)
    have hcost : wGraphCost V πᶜ g = wGraphCost V_aug (embedOption π)ᶜ g_aug := by
      rw [wGraphCost_def, wGraphCost_def, compl_compl, compl_compl, sum_embedOption]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hmap i hi, hV]
    exact hcost ▸ minWGraphCost_le V (mem_wGraphFinset.mpr hg)
  · rw [not_nonempty_iff_eq_empty.mp hπne] at *
    have h1 : wGraphCost V (∅ : Finset L)ᶜ id = 0 := by simp [wGraphCost_def]
    have h2 : wGraphCost V_aug (embedOption (∅ : Finset L))ᶜ g_aug = 0 := by
      simp [wGraphCost_def, embedOption]
    rw [h2, ← h1]
    exact minWGraphCost_le V (mem_wGraphFinset.mpr (by simpa using IsWGraph.id_of_univ))

/-- **Augmentation Invariance (General Nonnegative Costs)**: if `V_aug ≥ 0` and every transition
from `π` to the added sink `none` costs at least `minWGraphCost V πᶜ`, then adjoining `none` leaves
`cycleExitRate V π` unchanged. -/
theorem cycleExitRate_option_map_eq_of_nonneg (V : L → L → ℝ) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j)
    (hV_nn : ∀ x y, 0 ≤ V_aug x y) {π : Finset L} (hπc : πᶜ.Nonempty)
    (hb : ∀ i ∈ π, minWGraphCost V πᶜ ≤ V_aug (some i) none) :
    cycleExitRate V_aug (embedOption π) = cycleExitRate V π := by
  apply le_antisymm (cycleExitRate_option_map_le V V_aug hV hπc)
  rw [cycleExitRate_def, cycleExitRate_def, minCycleInternalCost_option_map V V_aug hV π]
  suffices h : minWGraphCost V πᶜ ≤ minWGraphCost V_aug (embedOption π)ᶜ by linarith
  have hne : ((embedOption π)ᶜ).Nonempty := ⟨none, mem_compl.mpr (notMem_embedOption_none π)⟩
  obtain ⟨g_aug, hg_mem, hg_eq⟩ :=
    exists_wGraphCost_eq_minWGraphCost V_aug (wGraphFinset_nonempty_of_nonempty hne)
  rw [← hg_eq]
  by_cases hhit : ∃ i ∈ π, g_aug (some i) = none
  · obtain ⟨i₀, hi₀, hi₀_none⟩ := hhit
    calc minWGraphCost V πᶜ ≤ V_aug (some i₀) none := hb i₀ hi₀
      _ = V_aug (some i₀) (g_aug (some i₀)) := by rw [hi₀_none]
      _ ≤ ∑ x ∈ embedOption π, V_aug x (g_aug x) :=
          Finset.single_le_sum (fun x _ ↦ hV_nn x (g_aug x)) (mem_embedOption_some.mpr hi₀)
      _ = wGraphCost V_aug (embedOption π)ᶜ g_aug := by rw [wGraphCost_def, compl_compl]
  · push Not at hhit
    exact minWGraphCost_le_of_no_none V V_aug hV π (mem_wGraphFinset.mp hg_mem) hhit

/-- **Sharp Augmentation Invariance for Freidlin--Wentzell Cycles**: if `π` is a
Freidlin--Wentzell cycle and every transition from `π` to the added absorbing sink `none` costs at
least `cycleExitRate V π`, then adjoining `none` leaves `cycleExitRate V π` unchanged. -/
theorem IsFWCycle.cycleExitRate_option_map_eq {V : L → L → ℝ} {π : Finset L}
    (hπ : IsFWCycle V π) (V_aug : Option L → Option L → ℝ)
    (hV : ∀ i j, V_aug (some i) (some j) = V i j)
    (hb : ∀ i ∈ π, cycleExitRate V π ≤ V_aug (some i) none) :
    cycleExitRate V_aug (embedOption π) = cycleExitRate V π := by
  classical
  apply le_antisymm (cycleExitRate_option_map_le V V_aug hV hπ.2.1)
  rw [cycleExitRate_def, cycleExitRate_def, minCycleInternalCost_option_map V V_aug hV π]
  suffices h : minWGraphCost V πᶜ ≤ minWGraphCost V_aug (embedOption π)ᶜ by linarith
  have hne : ((embedOption π)ᶜ).Nonempty := ⟨none, mem_compl.mpr (notMem_embedOption_none π)⟩
  obtain ⟨g_aug, hg_mem, hg_eq⟩ :=
    exists_wGraphCost_eq_minWGraphCost V_aug (wGraphFinset_nonempty_of_nonempty hne)
  rw [← hg_eq]
  suffices hrec : ∀ r : ℕ, ∀ g : Option L → Option L, IsWGraph (embedOption π)ᶜ g →
      (π.filter (fun i ↦ g (some i) = none)).card = r →
      minWGraphCost V πᶜ ≤ wGraphCost V_aug (embedOption π)ᶜ g by
    exact hrec _ g_aug (mem_wGraphFinset.mp hg_mem) rfl
  intro r
  induction r with
  | zero =>
    intro g hg hcard
    refine minWGraphCost_le_of_no_none V V_aug hV π hg fun i hi heq ↦ ?_
    have hm : i ∈ π.filter (fun j ↦ g (some j) = none) := mem_filter.mpr ⟨hi, heq⟩
    rw [Finset.card_eq_zero.mp hcard] at hm; exact notMem_empty _ hm
  | succ r ih =>
    intro g hg hcard
    obtain ⟨i₀, hi₀_T⟩ := Finset.card_pos.mp
      (show 0 < (π.filter (fun i ↦ g (some i) = none)).card by omega)
    have hi₀π : i₀ ∈ π := (mem_filter.mp hi₀_T).1
    have hi₀_none : g (some i₀) = none := (mem_filter.mp hi₀_T).2
    by_cases hr0 : r = 0
    · have hno_other : ∀ i ∈ π, i ≠ i₀ → g (some i) ≠ none := fun i hi hne heq ↦ by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [hcard, hr0])
        exact hne ((mem_singleton.mp (hx ▸ mem_filter.mpr ⟨hi, heq⟩)).trans
          (mem_singleton.mp (hx ▸ hi₀_T)).symm)
      let g_upd := Function.update g (some i₀) (some i₀)
      have hg_upd := hg.update_self_insert (some i₀)
      have hdesc : minWGraphCost V (insert i₀ πᶜ) ≤
          wGraphCost V_aug (insert (some i₀) (embedOption π)ᶜ) g_upd := by
        have hcompl_eq : insert (some i₀) (embedOption π)ᶜ = (embedOption (π.erase i₀))ᶜ := by
          ext x; cases x with
          | none => simp
          | some j =>
            simp only [mem_insert, mem_compl, mem_embedOption_some, mem_erase, Option.some.injEq]
            tauto
        have hcompl_L : insert i₀ πᶜ = (π.erase i₀)ᶜ := by
          ext x; simp only [mem_insert, mem_compl, mem_erase]; tauto
        rw [hcompl_L, hcompl_eq]
        refine minWGraphCost_le_of_no_none V V_aug hV (π.erase i₀)
          (hcompl_eq ▸ hg_upd) fun i hi ↦ ?_
        have ⟨hne, hiπ⟩ := mem_erase.mp hi
        have hupd : g_upd (some i) = g (some i) := Function.update_of_ne (by simpa using hne) _ _
        rw [hupd]; exact hno_other i hiπ hne
      have hcost_split : wGraphCost V_aug (embedOption π)ᶜ g =
          V_aug (some i₀) none + wGraphCost V_aug (insert (some i₀) (embedOption π)ᶜ) g_upd := by
        rw [wGraphCost_def, compl_compl, wGraphCost_internal_eq_sum_erase,
          ← Finset.add_sum_erase _ _ (mem_embedOption_some.mpr hi₀π), hi₀_none]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [show g_upd x = g x from Function.update_of_ne (mem_erase.mp hx).1 _ _]
      have hM2_le : minCycleInternalCost V π ≤ minWGraphCost V (insert i₀ πᶜ) :=
        (hπ.minWGraphCost_insert_eq_minInternalWGraphCost hi₀π).symm ▸
          minCycleInternalCost_le V hi₀π
      have hb₀ := hb i₀ hi₀π; rw [cycleExitRate_def] at hb₀; linarith
    · let π₁ : Finset L := π.filter (fun i ↦ ∃ n : ℕ, g^[n] (some i) = some i₀)
      have hi₀_π₁ : i₀ ∈ π₁ := mem_filter.mpr ⟨hi₀π, ⟨0, rfl⟩⟩
      have hπ₁_sub : π₁ ⊆ π := filter_subset _ _
      have hπ₁_ss : π₁ ⊂ π := Finset.ssubset_iff_subset_ne.mpr ⟨hπ₁_sub, fun heq ↦ by
        obtain ⟨i₁, hi₁_T, hi₁_ne⟩ := Finset.exists_mem_ne
          (show 1 < (π.filter (fun i ↦ g (some i) = none)).card by omega) i₀
        obtain ⟨n, hn⟩ := (mem_filter.mp (heq.symm ▸ (mem_filter.mp hi₁_T).1 : i₁ ∈ π₁)).2
        cases n with
        | zero => exact hi₁_ne (Option.some.inj hn)
        | succ n =>
          rw [Function.iterate_succ_apply, (mem_filter.mp hi₁_T).2,
            hg.iterate_eq_of_mem (mem_compl.mpr (notMem_embedOption_none π))] at hn
          cases hn⟩
      have hπ₁c_ne : π₁ᶜ.Nonempty :=
        let ⟨z, hz⟩ := hπ.2.1; ⟨z, mem_compl.mpr fun h' ↦ mem_compl.mp hz (hπ₁_sub h')⟩
      obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ :=
        exists_wGraphCost_eq_minWGraphCost V (wGraphFinset_nonempty_of_nonempty hπ₁c_ne)
      have hh₁ : IsWGraph π₁ᶜ h₁ := mem_wGraphFinset.mp hh₁_mem
      let g' : Option L → Option L := fun x ↦
        if x ∈ embedOption π₁ then liftOptionGraph h₁ x else g x
      have hout_avoid : ∀ x ∉ embedOption π₁, g x ∉ embedOption π₁ := fun x hx hgx ↦ by
        rcases Finset.mem_map.mp hgx with ⟨j, hjπ₁, hgx_eq⟩
        dsimp only [Function.Embedding.coeFn_mk] at hgx_eq
        obtain ⟨n, hn⟩ := (mem_filter.mp hjπ₁).2
        cases x with
        | none =>
          rw [hg.apply_eq_of_mem (mem_compl.mpr (notMem_embedOption_none π))] at hgx_eq
          cases hgx_eq
        | some i =>
          by_cases hiπ : i ∈ π
          · exact hx (mem_embedOption_some.mpr (mem_filter.mpr ⟨hiπ, n + 1, by
              rw [Function.iterate_succ_apply, ← hgx_eq, hn]⟩))
          · rw [hg.apply_eq_of_mem (mem_compl.mpr (by simpa using hiπ))] at hgx_eq
            exact hiπ (hπ₁_sub (Option.some.inj hgx_eq.symm ▸ hjπ₁))
      have hg' : IsWGraph (embedOption π)ᶜ g' := isWGraph_glue (S := (embedOption π₁)ᶜ)
        (h := liftOptionGraph h₁)
        (fun x hx ↦ by
          have hx₁ : x ∉ embedOption π₁ := fun hm ↦ by
            rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
            exact mem_compl.mp hx (mem_embedOption_some.mpr (hπ₁_sub hj))
          simp [g', hx₁, hg.apply_eq_of_mem hx])
        (fun x hx ↦ if hxW : x ∈ (embedOption π)ᶜ then ⟨0, hxW⟩ else
          let ⟨n, heq, hw⟩ := reach_of_agree_on_invariant (W := (embedOption π)ᶜ)
            (B := embedOption π \ embedOption π₁) (f := g)
            (fun y hy ↦ if hgy : g y ∈ embedOption π then
              Or.inl (mem_sdiff.mpr ⟨hgy, hout_avoid y (mem_sdiff.mp hy).2⟩)
              else Or.inr (mem_compl.mpr hgy))
            (fun y hy ↦ by simp [g', (mem_sdiff.mp hy).2])
            (fun y _ ↦ let ⟨n, hn⟩ := hg.2 y; ⟨n, fun hm ↦ mem_compl.mp hn (mem_sdiff.mp hm).1⟩)
            (mem_sdiff.mpr ⟨not_not.mp (mem_compl.not.mp hxW), mem_compl.mp hx⟩)
          ⟨n, heq.symm ▸ hw⟩)
        (fun x _ hxS ↦ by simp [g', mem_compl.not.mp hxS])
        (fun x ↦ let ⟨n, hn⟩ := (embedOption_compl π₁ ▸ isWGraph_liftOptionGraph hh₁).2 x
          ⟨n, Or.inr hn⟩)
      have hcard' : (π.filter (fun i ↦ g' (some i) = none)).card = r := by
        have hfilt_eq : π.filter (fun i ↦ g' (some i) = none) =
            (π.filter (fun i ↦ g (some i) = none)).erase i₀ := by
          ext i; simp only [mem_filter, mem_erase]
          refine ⟨fun ⟨hiπ, hg'i⟩ ↦ ?_, fun ⟨hine, hiπ, hgi⟩ ↦ ?_⟩
          · have hi_notπ₁ : i ∉ π₁ := fun hi₁ ↦ by simp [g', hi₁, liftOptionGraph] at hg'i
            exact ⟨fun heq ↦ hi_notπ₁ (heq ▸ hi₀_π₁), hiπ, by simpa [g', hi_notπ₁] using hg'i⟩
          · have hi_notπ₁ : i ∉ π₁ := fun hi₁ ↦ by
              obtain ⟨n, hn⟩ := (mem_filter.mp hi₁).2
              cases n with
              | zero => exact hine (Option.some.inj hn)
              | succ n =>
                rw [Function.iterate_succ_apply, hgi,
                  hg.iterate_eq_of_mem (mem_compl.mpr (notMem_embedOption_none π))] at hn
                cases hn
            exact ⟨hiπ, by simpa [g', hi_notπ₁] using hgi⟩
        rw [hfilt_eq, Finset.card_erase_of_mem hi₀_T, hcard]; omega
      have htree_cost : minCycleInternalCost V π₁ + V_aug (some i₀) none ≤
          ∑ x ∈ embedOption π₁, V_aug x (g x) := by
        let g_int : L → L := fun i ↦ if i ∈ π₁.erase i₀ then (g (some i)).getD i₀ else i
        have hmap_int : ∀ i ∈ π₁.erase i₀, g (some i) = some (g_int i) ∧ g_int i ∈ π₁ := by
          intro i hi
          have ⟨hine, hiπ₁⟩ := mem_erase.mp hi
          obtain ⟨n, hn⟩ := (mem_filter.mp hiπ₁).2
          cases n with
          | zero => exact (hine (Option.some.inj hn)).elim
          | succ n =>
            rw [Function.iterate_succ_apply] at hn
            cases hval : g (some i) with
            | none =>
              rw [hval, hg.iterate_eq_of_mem (mem_compl.mpr (notMem_embedOption_none π))] at hn
              cases hn
            | some j =>
              have hj_eq : g_int i = j := by simp [g_int, hine, hiπ₁, hval]
              rw [hval] at hn
              have hjπ : j ∈ π := by
                by_contra hj_notπ
                rw [hg.iterate_eq_of_mem (mem_compl.mpr (by simpa using hj_notπ))] at hn
                exact hj_notπ (Option.some.inj hn ▸ hi₀π)
              exact ⟨by rw [hj_eq], hj_eq ▸ mem_filter.mpr ⟨hjπ, n, hn⟩⟩
        have hg_int_mem : g_int ∈ internalWGraphFinset π₁ i₀ := by
          have hfix : ∀ i ∈ insert i₀ π₁ᶜ, g_int i = i := fun i hi ↦ by
            have hnotin : i ∉ π₁.erase i₀ := (mem_insert.mp hi).elim
              (fun h ↦ h ▸ notMem_erase i₀ π₁) (fun h ↦ by simp [mem_compl.mp h])
            simp only [g_int, hnotin, ↓reduceIte]
          have hreach : ∀ i ∈ π₁, ∃ n, g_int^[n] i = i₀ := fun i hi ↦ by
            obtain ⟨n, hn⟩ := (mem_filter.mp hi).2
            have hstep : ∀ k ≤ n, (g^[k] (some i) = some (g_int^[k] i) ∧ g_int^[k] i ∈ π₁) ∨
                ∃ m ≤ k, g_int^[m] i = i₀ := fun k hk ↦ by
              induction k with
              | zero => exact Or.inl ⟨rfl, hi⟩
              | succ k ihk =>
                rcases ihk (Nat.le_of_succ_le hk) with ⟨heq, hkin⟩ | ⟨m, hm, hmi⟩
                · by_cases hki : g_int^[k] i = i₀
                  · exact Or.inr ⟨k, Nat.le_succ k, hki⟩
                  · have hm' := hmap_int _ (mem_erase.mpr ⟨hki, hkin⟩)
                    refine Or.inl ⟨?_, by rw [Function.iterate_succ_apply']; exact hm'.2⟩
                    rw [Function.iterate_succ_apply', heq, hm'.1, Function.iterate_succ_apply']
                · exact Or.inr ⟨m, Nat.le_succ_of_le hm, hmi⟩
            exact (hstep n le_rfl).elim
              (fun ⟨heq, _⟩ ↦ ⟨n, Option.some.inj (heq.symm.trans hn)⟩) (fun ⟨m, _, hmi⟩ ↦ ⟨m, hmi⟩)
          have hg_int_is : IsWGraph (insert i₀ π₁ᶜ) g_int :=
            ⟨hfix, fun x ↦ if hx : x ∈ π₁ then
              let ⟨n, hn⟩ := hreach x hx; ⟨n, hn.symm ▸ mem_insert_self i₀ π₁ᶜ⟩
              else ⟨0, mem_insert_of_mem (mem_compl.mpr hx)⟩⟩
          exact mem_internalWGraphFinset.mpr ⟨hg_int_is, fun j hj ↦
            let ⟨_, hn⟩ := hreach j hj
            (hg_int_is.iterate_eq_wGraphSink_of_mem
              (hn.symm ▸ mem_insert_self i₀ π₁ᶜ)).symm.trans hn⟩
        have hsum_eq : ∑ x ∈ embedOption π₁, V_aug x (g x) =
            V_aug (some i₀) none + wGraphCost V (insert i₀ π₁ᶜ) g_int := by
          rw [← Finset.add_sum_erase _ _ (mem_embedOption_some.mpr hi₀_π₁), hi₀_none,
            embedOption_erase, sum_embedOption, wGraphCost_internal_eq_sum_erase]
          congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hmap_int i hi).1, hV]
        rw [hsum_eq]
        linarith [minCycleInternalCost_le V hi₀_π₁, minInternalWGraphCost_le V hg_int_mem]
      have hsub_lt := hπ.cycleExitRate_lt_of_ssubset ⟨i₀, hi₀_π₁⟩ hπ₁_ss
      have hcost_lt :
          wGraphCost V_aug (embedOption π)ᶜ g' < wGraphCost V_aug (embedOption π)ᶜ g := by
        rw [wGraphCost_def, wGraphCost_def, compl_compl]
        have hsub_opt : embedOption π₁ ⊆ embedOption π := Finset.map_subset_map.mpr hπ₁_sub
        rw [← Finset.sum_sdiff hsub_opt, ← Finset.sum_sdiff hsub_opt,
          Finset.sum_congr rfl fun x hx ↦ show V_aug x (g' x) = V_aug x (g x) by
            simp [g', (mem_sdiff.mp hx).2]]
        have hin_eq : ∑ x ∈ embedOption π₁, V_aug x (g' x) = minWGraphCost V π₁ᶜ := by
          rw [← hh₁_eq, wGraphCost_def, compl_compl, sum_embedOption]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [g', hi, liftOptionGraph, hV]
        rw [hin_eq]
        have hb₀ := hb i₀ hi₀π; rw [cycleExitRate_def] at hsub_lt
        linarith
      exact le_trans (ih g' hg' hcard') hcost_lt.le

end FWCycles

/-! ### Concrete 3-State Markov Chain and 2-State Cycle Witnesses -/

section Witnesses

/-- Concrete 3-state transition matrix on `Fin 3` with absorbing sink `2` and transient states
`{0, 1}`: from `0`, probabilities are `(0, 1/2, 1/2)`; from `1`, `(1/2, 0, 1/2)`; from `2`,
`(0, 0, 1)`. -/
noncomputable def threeStateChain : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1 / 2)
    else if i = 1 then (if j = 1 then 0 else 1 / 2)
    else if j = 2 then 1 else 0

lemma threeStateChain_row_sum (i : Fin 3) : ∑ j : Fin 3, threeStateChain i j = 1 := by
  fin_cases i <;> simp [threeStateChain, Fin.sum_univ_three] <;> norm_num

/-- Non-vacuity witness for `IsWGraph`: on `Fin 3` with sink set `{2}`, `starWGraph {2} 2` is a
`{2}`-graph. -/
theorem exists_isWGraph_fin_three : ∃ g : Fin 3 → Fin 3, IsWGraph ({2} : Finset (Fin 3)) g :=
  ⟨starWGraph {2} 2, isWGraph_starWGraph (mem_singleton_self 2)⟩

/-- Non-tautology witness for `IsWGraph`: on `Fin 3` with sink set `{2}`, the identity map is not a
`{2}`-graph. -/
theorem exists_not_isWGraph_fin_three : ∃ g : Fin 3 → Fin 3, ¬ IsWGraph ({2} : Finset (Fin 3)) g :=
  ⟨id, fun h ↦ h.apply_ne_self (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))) rfl⟩

/-- Concrete 3-state verification of the Directed Matrix-Tree Theorem, exact hitting probability
(`= 1`), and exact expected hitting time (`= 2`) for `threeStateChain` with sink `{2}`. -/
theorem threeStateChain_det_and_hitting :
    ((1 : Matrix {i : Fin 3 // i ∉ ({2} : Finset (Fin 3))}
        {i : Fin 3 // i ∉ ({2} : Finset (Fin 3))} ℝ) -
      threeStateChain.submatrix Subtype.val Subtype.val).det =
        ∑ g ∈ wGraphFinset ({2} : Finset (Fin 3)), wGraphWeight threeStateChain {2} g ∧
      wGraphHittingProb threeStateChain {2} 0 2 = 1 ∧
      wGraphExpectedHitTime threeStateChain {2} 0 = 2 := by
  have hrow : ∀ i ∉ ({2} : Finset (Fin 3)), ∑ j : Fin 3, threeStateChain i j = 1 :=
    fun i _ ↦ threeStateChain_row_sum i
  have hdet := det_one_sub_submatrix_eq_sum_wGraphWeight threeStateChain {2} hrow
  have hden_pos :
      ∑ g ∈ wGraphFinset ({2} : Finset (Fin 3)), wGraphWeight threeStateChain {2} g ≠ 0 := by
    have hgt : (0 : ℝ) < ∑ g ∈ wGraphFinset ({2} : Finset (Fin 3)),
        wGraphWeight threeStateChain {2} g := lt_of_lt_of_le
      (wGraphWeight_pos threeStateChain fun i hi ↦ by
        fin_cases i <;> simp [threeStateChain, starWGraph_apply] at hi ⊢)
      (Finset.single_le_sum (fun g _ ↦ wGraphWeight_nonneg threeStateChain (fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [threeStateChain]) {2} g)
        (mem_wGraphFinset.mpr (isWGraph_starWGraph (mem_singleton_self 2))))
    exact hgt.ne'
  have hhit : wGraphHittingProb threeStateChain {2} 0 2 = 1 :=
    (eq_wGraphHittingProb_of_harmonic threeStateChain {2} hrow hden_pos (mem_singleton_self 2)
      (fun _ ↦ (1 : ℝ)) (fun j hj ↦ by rw [mem_singleton.mp hj]; simp)
      (fun i hi ↦ by
        fin_cases i <;> simp [threeStateChain, Fin.sum_univ_three] at hi ⊢ <;> norm_num) 0).symm
  have htime : wGraphExpectedHitTime threeStateChain {2} 0 = 2 := by
    have h := eq_wGraphExpectedHitTime_of_poisson threeStateChain {2} hrow hden_pos
      (fun i ↦ if i = 2 then (0 : ℝ) else 2) (fun j hj ↦ by rw [mem_singleton.mp hj]; simp)
      (fun i hi ↦ by
        fin_cases i <;> simp [threeStateChain, Fin.sum_univ_three] at hi ⊢ <;> norm_num)
      (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)))
    simpa using h.symm
  exact ⟨hdet, hhit, htime⟩

/-- Concrete 3-state cost matrix where `{0, 1}` is a Freidlin--Wentzell cycle with internal costs
`V(0, 1) = V(1, 0) = 1` and exit costs `V(0, 2) = 5`, `V(1, 2) = 6`, giving `cycleExitRate = 5`. -/
def twoStateCycleCost : Fin 3 → Fin 3 → ℝ :=
  fun i j ↦
    if i = j then 0
    else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 0 then 1
    else if i = 0 ∧ j = 2 then 5
    else 6

private lemma minWGraphPathCost_single_nonSink {V : Fin 3 → Fin 3 → ℝ} {W : Finset (Fin 3)}
    {i j : Fin 3} (hcomp : Wᶜ = {i}) (hj : j ∈ W) :
    minWGraphPathCost V W i j = V i j := by
  have hi : i ∉ W := mem_compl.mp (hcomp.symm ▸ mem_singleton_self i)
  apply le_antisymm
  · have h1 := minWGraphPathCost_le V (g := starWGraph W j) (W := W) (i := i) (j := j)
      (mem_wGraphPathFinset.mpr ⟨isWGraph_starWGraph hj, wGraphSink_starWGraph hj hi⟩)
    simpa only [wGraphCost_def, hcomp, Finset.sum_singleton, starWGraph_apply, hi, ↓reduceIte]
      using h1
  · obtain ⟨g, hg, hEq⟩ :=
      exists_wGraphCost_eq_minWGraphPathCost V (wGraphPathFinset_nonempty_of_notMem hi hj)
    obtain ⟨hg_is, hsink⟩ := mem_wGraphPathFinset.mp hg
    have hgi_mem : g i ∈ W := by
      by_contra hout
      exact hg_is.apply_ne_self hi (mem_singleton.mp (hcomp ▸ mem_compl.mpr hout))
    have hgi_eq : g i = j :=
      (hg_is.iterate_eq_wGraphSink_of_mem (show g^[1] i ∈ W from hgi_mem)).trans hsink
    rw [← hEq, wGraphCost_def, hcomp, Finset.sum_singleton, hgi_eq]

/-- Non-vacuity witness for `IsFWCycle` with explicit cycle exit rate `M₁ - M₂ = 6 - 1 = 5`. -/
theorem exists_isFWCycle_fin_three :
    IsFWCycle twoStateCycleCost ({0, 1} : Finset (Fin 3)) ∧
      cycleExitRate twoStateCycleCost ({0, 1} : Finset (Fin 3)) = 5 := by
  let π : Finset (Fin 3) := {0, 1}
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  have hpath01 : minWGraphPathCost twoStateCycleCost {1, 2} 0 1 = 1 := by
    rw [minWGraphPathCost_single_nonSink (by decide) (by decide)]; simp [twoStateCycleCost]
  have hpath02 : minWGraphPathCost twoStateCycleCost {1, 2} 0 2 = 5 := by
    rw [minWGraphPathCost_single_nonSink (by decide) (by decide)]; simp [twoStateCycleCost]
  have hpath10 : minWGraphPathCost twoStateCycleCost {0, 2} 1 0 = 1 := by
    rw [minWGraphPathCost_single_nonSink (by decide) (by decide)]; simp [twoStateCycleCost]
  have hpath12 : minWGraphPathCost twoStateCycleCost {0, 2} 1 2 = 6 := by
    rw [minWGraphPathCost_single_nonSink (by decide) (by decide)]; simp [twoStateCycleCost]
  have h01 : insert (1 : Fin 3) πᶜ = {1, 2} := by decide
  have h10 : insert (0 : Fin 3) πᶜ = {0, 2} := by decide
  have hcyc : IsFWCycle twoStateCycleCost π := by
    refine ⟨by decide, by decide, fun i hi j hj hij k hk ↦ ?_⟩
    have hk2 : k = 2 := by rcases hfin3 k with rfl | rfl | rfl <;> simp [π] at hk ⊢
    subst hk2
    rcases mem_insert.mp hi with rfl | hi1 <;> rcases mem_insert.mp hj with rfl | hj1
    · exact (hij rfl).elim
    · rw [mem_singleton.mp hj1, h01, hpath01, hpath02]; norm_num
    · rw [mem_singleton.mp hi1, h10, hpath10, hpath12]; norm_num
    · exact (hij ((mem_singleton.mp hi1).trans (mem_singleton.mp hj1).symm)).elim
  have hM1 : minWGraphCost twoStateCycleCost πᶜ = 6 := by
    rw [show πᶜ = {2} by decide]
    apply le_antisymm
    · let g_opt : Fin 3 → Fin 3 := fun x ↦ if x = 1 then 0 else 2
      have hg_opt : IsWGraph ({2} : Finset (Fin 3)) g_opt :=
        ⟨fun x hx ↦ by rw [mem_singleton.mp hx]; rfl,
          fun x ↦ by fin_cases x; exacts [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]⟩
      have h1 := minWGraphCost_le twoStateCycleCost (mem_wGraphFinset.mpr hg_opt)
      rw [wGraphCost_def, show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide,
        Finset.sum_pair (by decide)] at h1
      simp only [twoStateCycleCost, g_opt] at h1; norm_num at h1; exact h1
    · obtain ⟨g, hg, hEq⟩ := exists_wGraphCost_eq_minWGraphCost twoStateCycleCost
        (wGraphFinset_nonempty_of_nonempty (singleton_nonempty 2))
      have hg_is := mem_wGraphFinset.mp hg
      rw [← hEq, wGraphCost_def, show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide,
        Finset.sum_pair (by decide)]
      have hne0 := hg_is.apply_ne_self (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)))
      have hne1 := hg_is.apply_ne_self (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))
      rcases hfin3 (g 0) with h0 | h0 | h0
      · exact (hne0 h0).elim
      · rcases hfin3 (g 1) with h1 | h1 | h1
        · exact (hg_is.iterate_ne_self_of_pos (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)))
            (by norm_num : 0 < 2)
            (by rw [Function.iterate_succ_apply, Function.iterate_one, h0, h1])).elim
        · exact (hne1 h1).elim
        · rw [h0, h1]; simp [twoStateCycleCost]
      · rcases hfin3 (g 1) with h1 | h1 | h1
        · rw [h0, h1]; simp [twoStateCycleCost]; norm_num
        · exact (hne1 h1).elim
        · rw [h0, h1]; simp [twoStateCycleCost]
  have hM2 : minCycleInternalCost twoStateCycleCost π = 1 := by
    have h0 : minInternalWGraphCost twoStateCycleCost π 0 = 1 := by
      rw [← hcyc.minWGraphPathCost_insert_eq_minInternalWGraphCost (i := 1) (by decide) (by decide),
        h10, hpath10]
    have h1 : minInternalWGraphCost twoStateCycleCost π 1 = 1 := by
      rw [← hcyc.minWGraphPathCost_insert_eq_minInternalWGraphCost (i := 0) (by decide) (by decide),
        h01, hpath01]
    obtain ⟨j, hj, hEq⟩ := exists_minInternalWGraphCost_eq_minCycleInternalCost
      twoStateCycleCost (by decide : π.Nonempty)
    rcases mem_insert.mp hj with rfl | hj1
    · linarith
    · rw [mem_singleton.mp hj1] at hEq; linarith
  exact ⟨hcyc, by rw [cycleExitRate_def, hM1, hM2]; norm_num⟩

/-- Non-tautology witness for `IsFWCycle`: with constant zero cost `V ≡ 0`, `{0, 1}` is not a
Freidlin--Wentzell cycle on `Fin 3` because the strict inequality fails. -/
theorem exists_not_isFWCycle_fin_three :
    ¬ IsFWCycle (fun (_ _ : Fin 3) ↦ (0 : ℝ)) ({0, 1} : Finset (Fin 3)) := by
  intro hcyc
  have hlt := hcyc.2.2 0 (by decide) 1 (by decide) (by decide) 2 (by decide)
  have hzero : ∀ j ∈ insert (1 : Fin 3) ({0, 1} : Finset (Fin 3))ᶜ,
      minWGraphPathCost (fun (_ _ : Fin 3) ↦ (0 : ℝ))
        (insert 1 ({0, 1} : Finset (Fin 3))ᶜ) 0 j = 0 := fun j hj ↦ by
    obtain ⟨_, _, hEq⟩ := exists_wGraphCost_eq_minWGraphPathCost (fun (_ _ : Fin 3) ↦ (0 : ℝ))
      (wGraphPathFinset_nonempty_of_notMem (i := 0) (by decide) hj)
    rw [← hEq, wGraphCost_def, Finset.sum_const_zero]
  rw [hzero 1 (by decide), hzero 2 (by decide)] at hlt
  exact lt_irrefl 0 hlt

end Witnesses

end PaperLib.ProbabilityTheory
