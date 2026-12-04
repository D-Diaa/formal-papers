module

public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import PaperLib.Probability.RandomWalk.KilledGreen.Basic

/-!
# Killed Green Subset Expansion, Last-Exit Decomposition, and Lattice Witnesses

This module develops two-barrier domain perturbation and last-exit decompositions for killed Green
functions on countable Markov chains, specializes the killed Green theory to the integer lattice
walk `PaperLib.ProbabilityTheory.latticeWalk d`, and provides concrete `[Nontrivial]` positive and
sharpness witnesses in dimensions `d = 1` and `d = 3`.

1. **Domain subset expansion and last-exit decomposition**:
   `killedGreenENNReal_eq_add_tsum_of_subset`, `killedGreen_eq_add_tsum_of_subset`,
   `hitting_eq_tsum_killedGreenENNReal_mul`, `hitting_real_eq_sum_killedGreen_mul`, and
   `hitting_real_eq_sum_killedGreen_mul_avoid`.
2. **`latticeWalk d` specialization**: finiteness for nonempty `A` in every dimension `d ≥ 1` and
   for all `A` in transient dimensions `3 ≤ d`, unkilled `greenFun` recovery at `A = ∅`, symmetry,
   translation invariance (`latticeWalk_killedGreen_image_add`), and unconditional strict-inequality
   diagonal escape in recurrent dimensions `d ≤ 2`.
3. **Concrete `[Nontrivial]` witnesses on `ℤ¹` and `ℤ³`**: exact two-point interval evaluations on
   `ℤ¹`, the empty-barrier witness on `ℤ³`, and the finite nonempty singleton witness
   `A = {Pi.single 0 1}` at `x = 0` on `ℤ³` (derived from a general transient singleton theorem for
   `3 ≤ d` and `x ≠ y`) establishing strict inequality between `ℙ_x(τ_A < τ_x^+)` and
   `ℙ_x(τ_A ≤ τ_x^+)` and hence `G_A(x, x) ≠ [ℙ_x(τ_A < τ_x^+)]⁻¹`.

## Main declarations

* `ProbabilityTheory.Kernel.killedGreenENNReal_eq_add_tsum_of_subset`,
  `ProbabilityTheory.Kernel.killedGreen_eq_add_tsum_of_subset`,
  `ProbabilityTheory.Kernel.hitting_eq_tsum_killedGreenENNReal_mul`,
  `ProbabilityTheory.Kernel.hitting_real_eq_sum_killedGreen_mul`,
  `ProbabilityTheory.Kernel.hitting_real_eq_sum_killedGreen_mul_avoid`.
* `ProbabilityTheory.latticeWalk_killedGreenENNReal_ne_top_of_nonempty`,
  `ProbabilityTheory.latticeWalk_killedGreenENNReal_ne_top_of_three_le`,
  `ProbabilityTheory.latticeWalk_killedGreen_empty_eq_greenFun`,
  `ProbabilityTheory.latticeWalk_killedGreenENNReal_symm`,
  `ProbabilityTheory.latticeWalk_killedGreen_symm`,
  `ProbabilityTheory.latticeWalk_killedGreenENNReal_image_add`,
  `ProbabilityTheory.latticeWalk_killedGreen_image_add`,
  `ProbabilityTheory.latticeWalk_killedGreen_self_of_le_two`.
* `ProbabilityTheory.latticeWalk_one_killedGreen_pair_self`,
  `ProbabilityTheory.latticeWalk_one_killedGreen_asymmetric_pair`,
  `ProbabilityTheory.latticeWalk_three_empty_strict_escape_eq_zero`,
  `ProbabilityTheory.latticeWalk_singleton_strict_escape_lt_of_three_le`,
  `ProbabilityTheory.latticeWalk_three_singleton_strict_escape_lt`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset

namespace ProbabilityTheory.Kernel

/-! ### 1. Domain Subset Expansion and Last-Exit Decomposition -/

section SubsetExpansionAndLastExit

private lemma stoppedValue_eq_of_eq_coe {Ω β : Type*} {u : ℕ → Ω → β} {τ : Ω → WithTop ℕ}
    {ω : Ω} {m : ℕ} (h : τ ω = (m : WithTop ℕ)) :
    stoppedValue u τ ω = u m ω := by
  simp only [stoppedValue, h]; rfl

private lemma ennreal_tsum_sum_range_mul (f g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑ m ∈ Finset.range (k + 1), f m * g (k - m)) =
      (∑' m : ℕ, f m) * ∑' k : ℕ, g k := by
  have h1 (k : ℕ) : (∑ m ∈ Finset.range (k + 1), f m * g (k - m)) =
      ∑' m : ℕ, if m ≤ k then f m * g (k - m) else 0 := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ ite_eq_right (by simp at hm; omega)]
    exact Finset.sum_congr rfl fun m hm ↦
      (ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).symm
  simp_rw [h1]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  have hsupp : Function.support (fun k : ℕ ↦ if m ≤ k then f m * g (k - m) else 0) ⊆
      Set.range (fun r : ℕ ↦ r + m) := fun k hk ↦ by
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_imp] at hk
    exact ⟨k - m, Nat.sub_add_cancel hk.1⟩
  rw [← (add_left_injective m).tsum_eq hsupp]
  simp_rw [Nat.le_add_left, ite_true, Nat.add_sub_cancel, ENNReal.tsum_mul_left]

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Domain subset expansion in `ℝ≥0∞`**: on a countable state space, for `A' ⊆ A`,
`κ.killedGreenENNReal A' x y` decomposes into `κ.killedGreenENNReal A x y` plus the harmonic
hitting sum over first entrance locations `w ∈ A \ A'`. -/
theorem killedGreenENNReal_eq_add_tsum_of_subset (κ : Kernel V V) [IsMarkovKernel κ]
    {A' A : Set V} (hsub : A' ⊆ A) (x y : V) :
    κ.killedGreenENNReal A' x y = κ.killedGreenENNReal A x y +
      ∑' w : V, (A \ A').indicator (fun w ↦
        markovChainLaw (Measure.dirac x) κ
          {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
            stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = w} *
          κ.killedGreenENNReal A' w y) w := by
  classical
  let P (u : V) := markovChainLaw (Measure.dirac u) κ
  let E (B : Set V) (k : ℕ) : Set (ℕ → V) := {ω | (∀ i ≤ k, ω i ∉ B) ∧ ω k = y}
  let Hpre (w : V) (m : ℕ) : Set (Fin (m + 1) → V) :=
    {u | (∀ i : Fin m, u i.castSucc ∉ A) ∧ u (Fin.last m) = w}
  let H (w : V) (m : ℕ) : Set (ℕ → V) := (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' Hpre w m
  have hEm (B : Set V) (k : ℕ) : MeasurableSet (E B k) :=
    measurableSet_avoidVisit B.to_countable.measurableSet (measurableSet_singleton y) k
  have hHm (w : V) (m : ℕ) : MeasurableSet (H w m) :=
    (Hpre w m).to_countable.measurableSet.preimage (by fun_prop)
  have hH_mem (w : V) (m : ℕ) (ω : ℕ → V) : ω ∈ H w m ↔ (∀ i < m, ω i ∉ A) ∧ ω m = w := by
    simp only [H, Hpre, mem_preimage, mem_ofPred_eq, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, h2⟩⟩
  have hH_union {w : V} (hw : w ∈ A) :
      {ω : ℕ → V | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = w} =
        ⋃ m : ℕ, H w m := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, hH_mem]
    refine ⟨fun ⟨hne, hval⟩ ↦ ?_, fun ⟨m, hnot, hwm⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      exact ⟨m, (hittingAfter_zero_eq_coe_iff.mp hm.symm).1,
        (stoppedValue_eq_of_eq_coe hm.symm).symm.trans hval⟩
    · have heq := hittingAfter_zero_eq_coe_iff.mpr ⟨hnot, hwm.symm ▸ hw⟩
      exact ⟨by simp [heq], (stoppedValue_eq_of_eq_coe heq).trans hwm⟩
  have hH_disj {w : V} (hw : w ∈ A) : Pairwise (Disjoint on H w) := fun m₁ m₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; rw [hH_mem] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2.1 m₁ hlt (h1.2.symm ▸ hw)
    · exact h1.1 m₂ hgt (h2.2.symm ▸ hw)
  have hk_split (k : ℕ) : P x (E A' k) = P x (E A k) +
      ∑' w : ↥(A \ A'), ∑ m ∈ Finset.range (k + 1), P x (H w.1 m) * P w.1 (E A' (k - m)) := by
    let cell (p : ↥(A \ A') × Fin (k + 1)) : Set (ℕ → V) :=
      H p.1.1 p.2.1 ∩ ((shift V)^[p.2.1] ⁻¹' E A' (k - p.2.1))
    have hcell_m (p : ↥(A \ A') × Fin (k + 1)) : MeasurableSet (cell p) :=
      (hHm _ _).inter ((hEm A' _).preimage (measurable_shift_iterate _))
    have hpart : E A' k = E A k ∪ ⋃ p : ↥(A \ A') × Fin (k + 1), cell p := by
      ext ω; simp only [cell, mem_union, mem_iUnion, mem_inter_iff, hH_mem, mem_preimage]
      refine ⟨fun hω ↦ ?_, ?_⟩
      · by_cases hall : ∀ i ≤ k, ω i ∉ A; · exact Or.inl ⟨hall, hω.2⟩
        push Not at hall; set m := Nat.find hall; obtain ⟨hmk, hωmA⟩ := Nat.find_spec hall
        have htail : ω ∈ (shift V)^[m] ⁻¹' E A' (k - m) := ⟨fun j hj ↦ by
          simpa only [shift_iterate_apply] using hω.1 (j + m) (by omega),
          by simp only [shift_iterate_apply]; rw [Nat.sub_add_cancel hmk]; exact hω.2⟩
        exact Or.inr ⟨(⟨ω m, ⟨hωmA, hω.1 m hmk⟩⟩, ⟨m, Nat.lt_succ_of_le hmk⟩),
          ⟨fun i hi hA ↦ Nat.find_min hall hi ⟨le_trans hi.le hmk, hA⟩, rfl⟩, htail⟩
      · rintro (hEA | ⟨⟨w, ⟨m, hmk⟩⟩, ⟨hnotA, _⟩, htail⟩)
        · exact ⟨fun i hi hA' ↦ hEA.1 i hi (hsub hA'), hEA.2⟩
        · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hmk
          obtain ⟨hshiftA', hyk⟩ : (∀ j ≤ k - m, ω (j + m) ∉ A') ∧ ω (k - m + m) = y := by
            simpa only [E, mem_ofPred_eq, shift_iterate_apply] using htail
          refine ⟨fun i hi ↦ ?_, by rwa [Nat.sub_add_cancel hmk'] at hyk⟩
          by_cases him : i < m; · exact fun hA' ↦ hnotA i him (hsub hA')
          have := hshiftA' (i - m) (by omega); rwa [Nat.sub_add_cancel (not_lt.mp him)] at this
    have hdisj_top : Disjoint (E A k) (⋃ p : ↥(A \ A') × Fin (k + 1), cell p) := by
      rw [Set.disjoint_left]; intro ω hEA hp; obtain ⟨⟨w, ⟨m, hmk⟩⟩, hp⟩ := mem_iUnion.mp hp
      exact hEA.1 m (Nat.lt_succ_iff.mp hmk) (((hH_mem w.1 m ω).mp hp.1).2.symm ▸ w.2.1)
    have hdisj_cells : Pairwise (Disjoint on cell) := by
      rintro ⟨w₁, ⟨m₁, hm₁⟩⟩ ⟨w₂, ⟨m₂, hm₂⟩⟩ hne
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
      have hh₁ := (hH_mem w₁.1 m₁ ω).mp h1.1; have hh₂ := (hH_mem w₂.1 m₂ ω).mp h2.1
      rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
      · exact hh₂.1 m₁ hlt (hh₁.2.symm ▸ w₁.2.1)
      · subst heq; exact hne (Prod.ext (Subtype.ext (hh₁.2.symm.trans hh₂.2)) rfl)
      · exact hh₁.1 m₂ hgt (hh₂.2.symm ▸ w₂.2.1)
    rw [hpart, measure_union hdisj_top (MeasurableSet.iUnion hcell_m),
      measure_iUnion hdisj_cells hcell_m, tsum_prod',
      show (∑' w : ↥(A \ A'), ∑' j : Fin (k + 1), P x (cell (w, j))) =
        ∑' w : ↥(A \ A'), ∑ j : Fin (k + 1), P x (cell (w, j)) from
        tsum_congr fun _ ↦ tsum_fintype _]
    congr 1; refine tsum_congr fun w ↦ ?_; rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ markovChainLaw_inter_shift_iterate_of_prefix κ x w.1 j.1
      (fun _ (hu : _ ∈ Hpre w.1 j.1) ↦ hu.2) (hEm A' _)
  rw [κ.killedGreenENNReal_eq_tsum A'.to_countable.measurableSet x y,
    κ.killedGreenENNReal_eq_tsum A.to_countable.measurableSet x y]
  dsimp only [P, E] at hk_split; simp_rw [hk_split]; rw [tsum_add, tsum_comm]; congr 1
  rw [← (tsum_subtype (A \ A') fun w ↦ markovChainLaw (Measure.dirac x) κ
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = w} *
      κ.killedGreenENNReal A' w y)]
  refine tsum_congr fun w ↦ ?_
  rw [hH_union w.2.1, measure_iUnion (hH_disj w.2.1) (hHm w.1),
    κ.killedGreenENNReal_eq_tsum A'.to_countable.measurableSet w.1 y]
  exact ennreal_tsum_sum_range_mul (fun m ↦ (markovChainLaw (Measure.dirac x) κ) (H w.1 m))
    (fun r ↦ (markovChainLaw (Measure.dirac w.1) κ) {ω | (∀ j ≤ r, ω j ∉ A') ∧ ω r = y})

/-- **Real-valued domain subset expansion**: on a countable state space, for `A' ⊆ A` with finite
`κ.killedGreenENNReal A' x y`, `κ.killedGreen A' x y` equals `κ.killedGreen A x y` plus the real
first-hitting sum over `w ∈ A \ A'`. -/
theorem killedGreen_eq_add_tsum_of_subset (κ : Kernel V V) [IsMarkovKernel κ]
    {A' A : Set V} (hsub : A' ⊆ A) {x y : V} (hfin : κ.killedGreenENNReal A' x y ≠ ⊤) :
    κ.killedGreen A' x y = κ.killedGreen A x y +
      ∑' w : V, (A \ A').indicator (fun w ↦
        (markovChainLaw (Measure.dirac x) κ).real
          {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
            stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = w} *
          κ.killedGreen A' w y) w := by
  have henn := killedGreenENNReal_eq_add_tsum_of_subset κ hsub x y
  have hfinA : κ.killedGreenENNReal A x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (κ.killedGreenENNReal_anti hsub x y)
  let f (w : V) : ℝ≥0∞ := (A \ A').indicator (fun w ↦ markovChainLaw (Measure.dirac x) κ
    {ω | hittingAfter (fun k z ↦ z k) A 0 ω ≠ ⊤ ∧
      stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) A 0) ω = w} *
    κ.killedGreenENNReal A' w y) w
  have hfin_sum : (∑' w : V, f w) ≠ ⊤ := ne_top_of_le_ne_top hfin (henn ▸ le_add_self)
  have hterm_ne : ∀ w : V, f w ≠ ⊤ := fun w ↦ ne_top_of_le_ne_top hfin_sum (le_tsum f w)
  rw [killedGreen_def, henn, ENNReal.toReal_add hfinA hfin_sum, ← killedGreen_def,
    ENNReal.tsum_toReal_eq hterm_ne]
  congr 1; refine tsum_congr fun w ↦ ?_; dsimp only [f]
  by_cases hw : w ∈ A \ A'
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, ENNReal.toReal_mul, measureReal_def,
      killedGreen_def]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, ENNReal.toReal_zero]

/-- **Last-exit decomposition before hitting a smaller target in `ℝ≥0∞`** on a countable state
space: for `A₁ ⊆ A₂`, `y ∈ A₁`, and `z ∈ A₂ \ A₁`, decomposing trajectories by their last visit to
`A₂ \ A₁` before hitting `A₁` expresses the hitting distribution of `A₁` at `y` as an `A₁`-killed
Green sum over `v ∈ A₂ \ A₁`. -/
theorem hitting_eq_tsum_killedGreenENNReal_mul (κ : Kernel V V) [IsMarkovKernel κ]
    {A₁ A₂ : Set V} (hsub : A₁ ⊆ A₂) {y : V} (hy : y ∈ A₁) {z : V} (hz : z ∈ A₂ \ A₁) :
    markovChainLaw (Measure.dirac z) κ
        {ω | hittingAfter (fun k x ↦ x k) A₁ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k x ↦ x k) (hittingAfter (fun k x ↦ x k) A₁ 0) ω = y} =
      ∑' v : V, (A₂ \ A₁).indicator (fun v ↦ κ.killedGreenENNReal A₁ z v *
        markovChainLaw (Measure.dirac v) κ
          {ω | hittingAfter (fun k x ↦ x k) A₂ 1 ω = hittingAfter (fun k x ↦ x k) {y} 1 ω ∧
            hittingAfter (fun k x ↦ x k) A₂ 1 ω ≠ ⊤}) v := by
  classical
  let P (u : V) := markovChainLaw (Measure.dirac u) κ
  let Cpre (v : V) (k : ℕ) : Set (Fin (k + 1) → V) :=
    {u | (∀ i : Fin (k + 1), u i ∉ A₁) ∧ u (Fin.last k) = v}
  let C (v : V) (k : ℕ) : Set (ℕ → V) := (fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' Cpre v k
  let D : Set (ℕ → V) := {η | hittingAfter (fun k x ↦ x k) A₂ 1 η =
    hittingAfter (fun k x ↦ x k) {y} 1 η ∧ hittingAfter (fun k x ↦ x k) A₂ 1 η ≠ ⊤}
  have hCm (v : V) (k : ℕ) : MeasurableSet (C v k) :=
    (Cpre v k).to_countable.measurableSet.preimage (by fun_prop)
  have hC_mem (v : V) (k : ℕ) (ω : ℕ → V) : ω ∈ C v k ↔ (∀ i ≤ k, ω i ∉ A₁) ∧ ω k = v := by
    simp only [C, Cpre, mem_preimage, mem_ofPred_eq, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, Nat.lt_succ_of_le hi⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.lt_succ_iff.mp i.2), h2⟩⟩
  have hDm : MeasurableSet D := by
    have hτ2 := (Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (n := 1) A₂.to_countable.measurableSet).measurable'
    have hτy := (Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (n := 1) (measurableSet_singleton y)).measurable'
    rw [show D = ⋃ r : ℕ, ({η | hittingAfter (fun k x ↦ x k) A₂ 1 η = (r : WithTop ℕ)} ∩
        {η | hittingAfter (fun k x ↦ x k) {y} 1 η = (r : WithTop ℕ)}) by
      ext η; simp only [D, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨he, hne⟩ ↦ ?_, fun ⟨r, hr2, hry⟩ ↦ ⟨hr2.trans hry.symm, by simp [hr2]⟩⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne; exact ⟨r, hr.symm, he ▸ hr.symm⟩]
    exact MeasurableSet.iUnion fun r ↦
      ((measurableSet_singleton (r : WithTop ℕ)).preimage hτ2).inter
        ((measurableSet_singleton (r : WithTop ℕ)).preimage hτy)
  let F (p : ↥(A₂ \ A₁) × ℕ) : Set (ℕ → V) := C p.1.1 p.2 ∩ ((shift V)^[p.2] ⁻¹' D)
  have hFm (p : ↥(A₂ \ A₁) × ℕ) : MeasurableSet (F p) :=
    (hCm _ _).inter (hDm.preimage (measurable_shift_iterate _))
  have hD_char (η : ℕ → V) : η ∈ D ↔ ∃ r ≥ 1, (∀ j, 1 ≤ j → j < r → η j ∉ A₂) ∧ η r = y := by
    simp only [D, mem_ofPred_eq]; refine ⟨fun ⟨heq, hne⟩ ↦ ?_, fun ⟨r, hr1, hout, hry⟩ ↦ ?_⟩
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hle1 : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k x ↦ x k) A₂ 1 η := le_hittingAfter η
      rw [← hr] at hle1; have hr1 : 1 ≤ r := Nat.cast_le.mp hle1
      have hmem : stoppedValue (fun k x ↦ x k)
          (hittingAfter (fun k x ↦ x k) {y} 1) η ∈ ({y} : Set V) :=
        hittingAfter_mem_set_of_ne_top (heq ▸ hne)
      rw [stoppedValue_eq_of_eq_coe (heq.symm.trans hr.symm), Set.mem_singleton_iff] at hmem
      refine ⟨r, hr1, fun j hj1 hjr hjA₂ ↦ ?_, hmem⟩
      have hle := hittingAfter_le_of_mem (u := fun k (x : ℕ → V) ↦ x k) hj1 hjA₂
      rw [← hr] at hle; exact (not_le_of_gt hjr) (Nat.cast_le.mp hle)
    · have hle2 : hittingAfter (fun k x ↦ x k) A₂ 1 η ≤ (r : WithTop ℕ) :=
        hittingAfter_le_of_mem hr1 (hry.symm ▸ hsub hy)
      have hge2 : (r : WithTop ℕ) ≤ hittingAfter (fun k x ↦ x k) A₂ 1 η := by
        refine le_of_not_gt fun hlt ↦ ?_
        obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
        have hle1 : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k x ↦ x k) A₂ 1 η := le_hittingAfter η
        rw [← hj] at hle1; have hj1 : 1 ≤ j := Nat.cast_le.mp hle1
        have hmem : stoppedValue (fun k x ↦ x k) (hittingAfter (fun k x ↦ x k) A₂ 1) η ∈ A₂ :=
          hittingAfter_mem_set_of_ne_top (ne_top_of_lt hlt)
        rw [stoppedValue_eq_of_eq_coe hj.symm] at hmem
        exact hout j hj1 (Nat.cast_lt.mp (hj ▸ hlt)) hmem
      have heq2 := le_antisymm hle2 hge2
      have hley : hittingAfter (fun k x ↦ x k) {y} 1 η ≤ (r : WithTop ℕ) :=
        hittingAfter_le_of_mem hr1 (Set.mem_singleton_iff.mpr hry)
      have hgey : (r : WithTop ℕ) ≤ hittingAfter (fun k x ↦ x k) {y} 1 η :=
        heq2 ▸ hittingAfter_apply_anti _ 1 η (Set.singleton_subset_iff.mpr (hsub hy))
      exact ⟨heq2.trans (le_antisymm hley hgey).symm, by simp [heq2]⟩
  have hae_part : ({ω : ℕ → V | hittingAfter (fun k x ↦ x k) A₁ 0 ω ≠ ⊤ ∧
      stoppedValue (fun k x ↦ x k) (hittingAfter (fun k x ↦ x k) A₁ 0) ω = y} : Set (ℕ → V)) =ᵐ[
      P z] ⋃ p : ↥(A₂ \ A₁) × ℕ, F p := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ z] with ω h0
    simp only [F, mem_iUnion, mem_inter_iff, hC_mem, mem_preimage, hD_char]
    refine ⟨fun ⟨hne, hval⟩ ↦ ?_, fun ⟨⟨v, k⟩, ⟨hnotA₁, _⟩, r, _, houtA₂, hry⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hnotA₁ := (hittingAfter_zero_eq_coe_iff.mp hm.symm).1
      have hmy : ω m = y := (stoppedValue_eq_of_eq_coe hm.symm).symm.trans hval
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0' ↦ hz.2 (h0 ▸ h0' ▸ hmy ▸ hy)
      let S : Finset ℕ := (Finset.range m).filter fun i ↦ ω i ∈ A₂
      have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, h0.symm ▸ hz.1⟩
      let k : ℕ := S.max' ⟨0, h0S⟩
      have hk_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
      have hkm : k < m := Finset.mem_range.mp hk_mem.1
      refine ⟨(⟨ω k, ⟨hk_mem.2, hnotA₁ k hkm⟩⟩, k),
        ⟨fun i hi ↦ hnotA₁ i (lt_of_le_of_lt hi hkm), rfl⟩,
        m - k, by omega, fun j _ hjr hjA₂ ↦ ?_, ?_⟩
      · rw [shift_iterate_apply] at hjA₂
        have := S.le_max' (j + k) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjA₂⟩)
        omega
      · simp [shift_iterate_apply, Nat.sub_add_cancel hkm.le, hmy]
    · rw [shift_iterate_apply] at hry
      have hall_notA₁ : ∀ i < r + k, ω i ∉ A₁ := fun i hi ↦ by
        by_cases hik : i ≤ k; · exact hnotA₁ i hik
        intro hiA₁; refine houtA₂ (i - k) (by omega) (by omega) ?_
        rw [shift_iterate_apply, Nat.sub_add_cancel (by omega)]; exact hsub hiA₁
      have heq := hittingAfter_zero_eq_coe_iff.mpr ⟨hall_notA₁, hry.symm ▸ hy⟩
      exact ⟨by simp [heq], (stoppedValue_eq_of_eq_coe heq).trans hry⟩
  have hdisj : Pairwise (Disjoint on F) := by
    rintro ⟨v₁, k₁⟩ ⟨v₂, k₂⟩ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    obtain ⟨⟨hnot₁, hvk₁⟩, ⟨r₁, _, hout₁, hry₁⟩⟩ :=
      And.intro ((hC_mem v₁.1 k₁ ω).mp h1.1) ((hD_char _).mp h1.2)
    obtain ⟨⟨hnot₂, hvk₂⟩, ⟨r₂, _, hout₂, hry₂⟩⟩ :=
      And.intro ((hC_mem v₂.1 k₂ ω).mp h2.1) ((hD_char _).mp h2.2)
    rw [shift_iterate_apply] at hry₁ hry₂
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hk₂_lt : k₂ < r₁ + k₁ := by
        by_contra hge; exact hnot₂ (r₁ + k₁) (not_lt.mp hge) (hry₁.symm ▸ hy)
      exact hout₁ (k₂ - k₁) (by omega) (by omega) (by
        rw [shift_iterate_apply, Nat.sub_add_cancel hlt.le, hvk₂]; exact v₂.2.1)
    · subst heq; exact hne (Prod.ext (Subtype.ext (hvk₁.symm.trans hvk₂)) rfl)
    · have hk₁_lt : k₁ < r₂ + k₂ := by
        by_contra hge; exact hnot₁ (r₂ + k₂) (not_lt.mp hge) (hry₂.symm ▸ hy)
      exact hout₂ (k₁ - k₂) (by omega) (by omega) (by
        rw [shift_iterate_apply, Nat.sub_add_cancel hgt.le, hvk₁]; exact v₁.2.1)
  rw [measure_congr hae_part, measure_iUnion hdisj hFm, tsum_prod',
    ← (tsum_subtype (A₂ \ A₁) fun v ↦ κ.killedGreenENNReal A₁ z v * P v D)]
  refine tsum_congr fun v ↦ ?_
  rw [κ.killedGreenENNReal_eq_tsum A₁.to_countable.measurableSet z v.1, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_; dsimp only [F]
  rw [markovChainLaw_inter_shift_iterate_of_prefix κ z v.1 k
    (fun _ (hu : _ ∈ Cpre v.1 k) ↦ hu.2) hDm]
  congr 2; ext ω; exact hC_mem v.1 k ω

/-- **Real-valued last-exit decomposition** on a countable state space for finite `A₂ \ A₁`,
`A₁ ⊆ A₂`, `y ∈ A₁`, and `z ∈ A₂ \ A₁`. -/
theorem hitting_real_eq_sum_killedGreen_mul (κ : Kernel V V) [IsMarkovKernel κ]
    {A₁ A₂ : Set V} (hsub : A₁ ⊆ A₂) (hfin : (A₂ \ A₁).Finite) {y : V} (hy : y ∈ A₁)
    {z : V} (hz : z ∈ A₂ \ A₁) :
    (markovChainLaw (Measure.dirac z) κ).real
        {ω | hittingAfter (fun k x ↦ x k) A₁ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k x ↦ x k) (hittingAfter (fun k x ↦ x k) A₁ 0) ω = y} =
      ∑ v ∈ hfin.toFinset, κ.killedGreen A₁ z v * (markovChainLaw (Measure.dirac v) κ).real
        {ω | hittingAfter (fun k x ↦ x k) A₂ 1 ω = hittingAfter (fun k x ↦ x k) {y} 1 ω ∧
          hittingAfter (fun k x ↦ x k) A₂ 1 ω ≠ ⊤} := by
  have henn := hitting_eq_tsum_killedGreenENNReal_mul κ hsub hy hz
  let g (v : V) : ℝ≥0∞ := (A₂ \ A₁).indicator (fun v ↦ κ.killedGreenENNReal A₁ z v *
    markovChainLaw (Measure.dirac v) κ
      {ω | hittingAfter (fun k x ↦ x k) A₂ 1 ω = hittingAfter (fun k x ↦ x k) {y} 1 ω ∧
        hittingAfter (fun k x ↦ x k) A₂ 1 ω ≠ ⊤}) v
  have htsum_g : (∑' v : V, g v) = ∑ v ∈ hfin.toFinset, g v := tsum_eq_sum fun v hv ↦ by
    dsimp only [g]; rw [Set.indicator_of_notMem fun hm ↦ hv (hfin.mem_toFinset.mpr hm)]
  change _ = ∑' v : V, g v at henn; rw [htsum_g] at henn
  have hsum_ne : (∑ v ∈ hfin.toFinset, g v) ≠ ⊤ := henn ▸ measure_ne_top _ _
  have hterm_ne : ∀ v ∈ hfin.toFinset, g v ≠ ⊤ := fun v hv ↦
    ne_top_of_le_ne_top hsum_ne (Finset.single_le_sum (fun _ _ ↦ bot_le) hv)
  rw [measureReal_def, henn, ENNReal.toReal_sum hterm_ne]
  refine Finset.sum_congr rfl fun v hv ↦ ?_; dsimp only [g]
  rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hv), ENNReal.toReal_mul, killedGreen_def,
    measureReal_def]

/-- Equivalent form of the real-valued last-exit decomposition with explicit avoidance of `A₂`
strictly prior to `hittingAfter _ A₁ 0` and terminal evaluation at `hittingAfter _ A₂ 1`. -/
theorem hitting_real_eq_sum_killedGreen_mul_avoid (κ : Kernel V V) [IsMarkovKernel κ]
    {A₁ A₂ : Set V} (hsub : A₁ ⊆ A₂) (hfin : (A₂ \ A₁).Finite) {y : V} (hy : y ∈ A₁)
    {z : V} (hz : z ∈ A₂ \ A₁) :
    (markovChainLaw (Measure.dirac z) κ).real
        {ω | hittingAfter (fun k x ↦ x k) A₁ 0 ω ≠ ⊤ ∧
          stoppedValue (fun k x ↦ x k) (hittingAfter (fun k x ↦ x k) A₁ 0) ω = y} =
      ∑ v ∈ hfin.toFinset, κ.killedGreen A₁ z v * (markovChainLaw (Measure.dirac v) κ).real
        {ω | hittingAfter (fun k x ↦ x k) A₂ 1 ω ≠ ⊤ ∧
          (∀ j : ℕ, 1 ≤ j →
            (j : WithTop ℕ) < hittingAfter (fun k x ↦ x k) A₁ 0 ω → ω j ∉ A₂) ∧
          stoppedValue (fun k x ↦ x k) (hittingAfter (fun k x ↦ x k) A₂ 1) ω = y} := by
  rw [hitting_real_eq_sum_killedGreen_mul κ hsub hfin hy hz]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (κ.killedGreen A₁ z v * ·) (measureReal_congr ?_)
  refine Filter.Eventually.of_forall fun ω ↦ ?_; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨heq, hne⟩ ↦ ?_, fun ⟨hne, _, hval⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmem : stoppedValue (fun k x ↦ x k)
        (hittingAfter (fun k x ↦ x k) {y} 1) ω ∈ ({y} : Set V) :=
      hittingAfter_mem_set_of_ne_top (heq ▸ hne)
    rw [stoppedValue_eq_of_eq_coe (heq.symm.trans hr.symm), Set.mem_singleton_iff] at hmem
    have hleA₁ : hittingAfter (fun k x ↦ x k) A₁ 0 ω ≤ (r : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le r) (hmem.symm ▸ hy)
    refine ⟨hne, fun j hj1 hjlt hjA₂ ↦ ?_, (stoppedValue_eq_of_eq_coe hr.symm).trans hmem⟩
    have hjr : j < r := Nat.cast_lt.mp (lt_of_lt_of_le hjlt hleA₁)
    have hle2 := hittingAfter_le_of_mem (u := fun k (x : ℕ → V) ↦ x k) hj1 hjA₂
    rw [← hr] at hle2; exact (not_le_of_gt hjr) (Nat.cast_le.mp hle2)
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    have hle1 : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k x ↦ x k) A₂ 1 ω := le_hittingAfter ω
    rw [← hr] at hle1; have hr1 : 1 ≤ r := Nat.cast_le.mp hle1
    have hry : ω r = y := (stoppedValue_eq_of_eq_coe hr.symm).symm.trans hval
    have hley : hittingAfter (fun k x ↦ x k) {y} 1 ω ≤ (r : WithTop ℕ) :=
      hittingAfter_le_of_mem hr1 (Set.mem_singleton_iff.mpr hry)
    have hgey : (r : WithTop ℕ) ≤ hittingAfter (fun k x ↦ x k) {y} 1 ω :=
      hr.trans_le (hittingAfter_apply_anti _ 1 ω (Set.singleton_subset_iff.mpr (hsub hy)))
    exact ⟨hr.symm.trans (le_antisymm hley hgey).symm, hne⟩

end SubsetExpansionAndLastExit

end ProbabilityTheory.Kernel

/-! ### 2. Specialization to `latticeWalk d`, Translation Invariance, and Concrete Witnesses -/

namespace ProbabilityTheory

section LatticeWalkKilledGreen

private lemma killedGreenENNReal_congr_kernel {V : Type*} [MeasurableSpace V]
    {κ₁ κ₂ : Kernel V V} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂)
    (A : Set V) (x y : V) : κ₁.killedGreenENNReal A x y = κ₂.killedGreenENNReal A x y := by
  subst h; rfl

private lemma isRecurrent_congr_kernel {V : Type*} [MeasurableSpace V]
    {κ₁ κ₂ : Kernel V V} [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) (x : V) :
    κ₁.IsRecurrent x ↔ κ₂.IsRecurrent x := by subst h; rfl

/-- On `ℤ^d` (`d ≥ 1`), `(latticeWalk d).killedGreenENNReal A x y` is finite for nonempty `A`. -/
theorem latticeWalk_killedGreenENNReal_ne_top_of_nonempty (d : ℕ) [NeZero d]
    {A : Set (Fin d → ℤ)} (hA : A.Nonempty) (x y : Fin d → ℤ) :
    (latticeWalk d).killedGreenENNReal A x y ≠ ⊤ :=
  (latticeWalk d).killedGreenENNReal_ne_top_of_nonempty hA x y

/-- On transient `ℤ^d` (`3 ≤ d`), `(latticeWalk d).killedGreenENNReal A x y` is finite for every
subset `A`. -/
theorem latticeWalk_killedGreenENNReal_ne_top_of_three_le {d : ℕ} (hd : 3 ≤ d)
    (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    let _ : NeZero d := ⟨by omega⟩
    (latticeWalk d).killedGreenENNReal A x y ≠ ⊤ := by
  let _ : NeZero d := ⟨by omega⟩
  have hP := (SimpleGraph.latticeGraph d).isStochasticMatrix_srwMatrix_of_connected
    (SimpleGraph.connected_latticeGraph d)
  let _ := ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix hP
  have ht := (SimpleGraph.isTransientChain_srwMatrix_latticeGraph_iff d).mpr hd
  have h0 : (latticeWalk d).killedGreenENNReal ∅ x y =
      ProbabilityTheory.Kernel.greenFunENNReal (SimpleGraph.latticeGraph d).srwMatrix x y :=
    (killedGreenENNReal_congr_kernel
      (SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d).symm ∅ x y).trans
      (ProbabilityTheory.Kernel.killedGreenENNReal_transitionKernelOfMatrix_empty hP x y)
  exact ne_top_of_le_ne_top (h0 ▸ ht.greenFunENNReal_ne_top hP x y)
    ((latticeWalk d).killedGreenENNReal_anti (Set.empty_subset A) x y)

/-- At `A = ∅`, `(latticeWalk d).killedGreen ∅ x y` equals `greenFun (latticeGraph d).srwMatrix`. -/
theorem latticeWalk_killedGreen_empty_eq_greenFun {d : ℕ} [NeZero d] (x y : Fin d → ℤ) :
    (latticeWalk d).killedGreen ∅ x y =
      ProbabilityTheory.Kernel.greenFun (SimpleGraph.latticeGraph d).srwMatrix x y := by
  have hP := (SimpleGraph.latticeGraph d).isStochasticMatrix_srwMatrix_of_connected
    (SimpleGraph.connected_latticeGraph d)
  let _ := ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix hP
  rw [ProbabilityTheory.Kernel.killedGreen_def, killedGreenENNReal_congr_kernel
      (SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d).symm ∅ x y,
    ← ProbabilityTheory.Kernel.killedGreen_def]
  exact ProbabilityTheory.Kernel.killedGreen_transitionKernelOfMatrix_empty hP x y

/-- Symmetry of `(latticeWalk d).killedGreenENNReal A x y`. -/
theorem latticeWalk_killedGreenENNReal_symm (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ))
    (x y : Fin d → ℤ) :
    (latticeWalk d).killedGreenENNReal A x y = (latticeWalk d).killedGreenENNReal A y x :=
  (latticeWalk d).killedGreenENNReal_symm
    (fun u v ↦ by simpa [pow_one] using latticeWalk_pow_symm d 1 u v) A x y

/-- Symmetry of `(latticeWalk d).killedGreen A x y`. -/
theorem latticeWalk_killedGreen_symm (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    (latticeWalk d).killedGreen A x y = (latticeWalk d).killedGreen A y x := by
  rw [ProbabilityTheory.Kernel.killedGreen_def, ProbabilityTheory.Kernel.killedGreen_def,
    latticeWalk_killedGreenENNReal_symm]

private lemma latticeWalk_markovChainLaw_map_add_right (d : ℕ) [NeZero d] (x v : Fin d → ℤ) :
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).map (fun ω n ↦ ω n + v) =
      markovChainLaw (Measure.dirac (x + v)) (latticeWalk d) := by
  have h := Measure.markovChainLaw_map_comp (Measure.dirac x) (latticeWalk d) (latticeWalk d)
    (f := fun y : Fin d → ℤ ↦ y + v) Measurable.of_discrete fun s ↦ by
      rw [latticeWalk_apply, latticeWalk_apply,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1; ext z; simp [Function.comp_apply, add_right_comm]
  simpa [Measure.map_dirac' (Measurable.of_discrete (f := fun y : Fin d → ℤ ↦ y + v))] using h

/-- **Translation invariance of `killedGreenENNReal`** on `ℤ^d`. -/
theorem latticeWalk_killedGreenENNReal_image_add (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ))
    (x y v : Fin d → ℤ) :
    (latticeWalk d).killedGreenENNReal ((· + v) '' A) (x + v) (y + v) =
      (latticeWalk d).killedGreenENNReal A x y := by
  rw [(latticeWalk d).killedGreenENNReal_eq_tsum ((· + v) '' A).to_countable.measurableSet,
    (latticeWalk d).killedGreenENNReal_eq_tsum A.to_countable.measurableSet]
  refine tsum_congr fun k ↦ ?_
  rw [← latticeWalk_markovChainLaw_map_add_right d x v,
    Measure.map_apply (by fun_prop) (ProbabilityTheory.Kernel.measurableSet_avoidVisit
      ((· + v) '' A).to_countable.measurableSet (measurableSet_singleton _) k)]
  congr 1; ext ω; simp [add_left_inj]

/-- **Translation invariance of `killedGreen`** on `ℤ^d`. -/
theorem latticeWalk_killedGreen_image_add (d : ℕ) [NeZero d] (A : Set (Fin d → ℤ))
    (x y v : Fin d → ℤ) :
    (latticeWalk d).killedGreen ((· + v) '' A) (x + v) (y + v) =
      (latticeWalk d).killedGreen A x y := by
  rw [ProbabilityTheory.Kernel.killedGreen_def, ProbabilityTheory.Kernel.killedGreen_def,
    latticeWalk_killedGreenENNReal_image_add]

/-- In dimensions `d ≤ 2` (`d ≥ 1`), `latticeWalk d` is recurrent, so the strict-inequality
diagonal escape formula holds unconditionally for every `A` and `x ∉ A`. -/
theorem latticeWalk_killedGreen_self_of_le_two {d : ℕ} [NeZero d] (hd : d ≤ 2)
    (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∉ A) :
    (latticeWalk d).killedGreen A x x = ((markovChainLaw (Measure.dirac x) (latticeWalk d)).real
      {ω | hittingAfter (fun k z ↦ z k) A 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  have hP := (SimpleGraph.latticeGraph d).isStochasticMatrix_srwMatrix_of_connected
    (SimpleGraph.connected_latticeGraph d)
  let _ := ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix hP
  have hnot_tr : ¬ ProbabilityTheory.Kernel.IsTransientChain
      (SimpleGraph.latticeGraph d).srwMatrix :=
    mt (SimpleGraph.isTransientChain_srwMatrix_latticeGraph_iff d).mp (by omega)
  rw [ProbabilityTheory.Kernel.isTransientChain_iff_forall_isTransient, not_forall] at hnot_tr
  obtain ⟨y, hy⟩ := hnot_tr
  rw [Kernel.isTransient_iff, not_not,
    isRecurrent_congr_kernel (SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d)] at hy
  exact (latticeWalk d).killedGreen_self_of_isRecurrent A.to_countable.measurableSet hx
    (hy.of_reaches ((Kernel.isIrreducible_count_iff_forall_reaches.mp inferInstance) y x))

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

private lemma latticeWalk_one_tsum_step_real (f : (Fin 1 → ℤ) → ℝ) (x : Fin 1 → ℤ) :
    (∑' z : Fin 1 → ℤ, ((latticeWalk 1) x).real {z} * f z) =
      (1 / 2 : ℝ) * f (x + fun _ ↦ 1) + (1 / 2 : ℝ) * f (x - fun _ ↦ 1) := by
  have h1 : x + (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ x - (fun _ : Fin 1 ↦ (1 : ℤ)) := fun h ↦ by
    have h0 := congrFun h 0; simp at h0; omega
  have hsupp : ∀ z : Fin 1 → ℤ, z ∉ ({x + fun _ ↦ 1, x - fun _ ↦ 1} : Finset (Fin 1 → ℤ)) →
      ((latticeWalk 1) x).real {z} * f z = 0 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot : ¬ (SimpleGraph.latticeGraph 1).Adj x z := by
      rw [SimpleGraph.latticeGraph_adj]; rintro ⟨⟨i, b⟩, rfl⟩; fin_cases i; cases b
      · exact hz.2 (by ext j; fin_cases j; simp [sub_eq_add_neg])
      · exact hz.1 (by ext j; fin_cases j; simp)
    have h0 : (latticeWalk 1) x {z} = 0 := by
      rw [← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph 1,
        ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton,
        (SimpleGraph.latticeGraph 1).srwMatrix_of_not_adj hnot, ENNReal.ofReal_zero]
    simp [measureReal_def, h0]
  have hadj_p : (SimpleGraph.latticeGraph 1).Adj x (x + fun _ ↦ 1) :=
    (SimpleGraph.latticeGraph_adj _ _ _).mpr ⟨(0, true), by ext j; fin_cases j; simp⟩
  have hadj_m : (SimpleGraph.latticeGraph 1).Adj x (x - fun _ ↦ 1) :=
    (SimpleGraph.latticeGraph_adj _ _ _).mpr
      ⟨(0, false), by ext j; fin_cases j; simp [sub_eq_add_neg]⟩
  have hval {z : Fin 1 → ℤ} (hadj : (SimpleGraph.latticeGraph 1).Adj x z) :
      ((latticeWalk 1) x).real {z} = 1 / 2 := by
    rw [measureReal_def, ← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph 1,
      ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton,
      (SimpleGraph.latticeGraph 1).srwMatrix_of_adj hadj, SimpleGraph.degree_latticeGraph]; norm_num
  rw [tsum_eq_sum hsupp, Finset.sum_pair h1, hval hadj_p, hval hadj_m]

/-- **Positive witness on `ℤ¹`**: `G_{\{0, 2\}}(1, 1) = 1`. -/
theorem latticeWalk_one_killedGreen_pair_self :
    (latticeWalk 1).killedGreen {fun _ ↦ 0, fun _ ↦ 2} (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  let A : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 2}
  have h1_not : (fun _ : Fin 1 ↦ (1 : ℤ)) ∉ A := by
    rintro (h | h) <;> { have := congrFun h 0; simp at this }
  have hstep := (latticeWalk 1).killedGreen_eq_tsum_step h1_not
    (latticeWalk_killedGreenENNReal_ne_top_of_nonempty 1 ⟨fun _ ↦ 0, Or.inl rfl⟩
      (fun _ ↦ 1) (fun _ ↦ 1))
  rw [ite_eq_left rfl, latticeWalk_one_tsum_step_real,
    show ((fun _ : Fin 1 ↦ (1 : ℤ)) + fun _ ↦ 1) = fun _ ↦ 2 by ext; simp,
    show ((fun _ : Fin 1 ↦ (1 : ℤ)) - fun _ ↦ 1) = fun _ ↦ 0 by ext; simp,
    (latticeWalk 1).killedGreen_of_mem_left A.to_countable.measurableSet (Or.inr rfl),
    (latticeWalk 1).killedGreen_of_mem_left A.to_countable.measurableSet (Or.inl rfl)] at hstep
  linarith

/-- **Positive witness on `ℤ¹`**: `G_{\{-1, 2\}}(1, 1) = 4 / 3` and
`G_{\{-1, 2\}}(0, 1) = 2 / 3`. -/
theorem latticeWalk_one_killedGreen_asymmetric_pair :
    (latticeWalk 1).killedGreen {fun _ ↦ -1, fun _ ↦ 2} (fun _ ↦ 1) (fun _ ↦ 1) = 4 / 3 ∧
      (latticeWalk 1).killedGreen {fun _ ↦ -1, fun _ ↦ 2} 0 (fun _ ↦ 1) = 2 / 3 := by
  let A : Set (Fin 1 → ℤ) := {fun _ ↦ -1, fun _ ↦ 2}
  have hne_A : A.Nonempty := ⟨fun _ ↦ -1, Or.inl rfl⟩
  have h1_not : (fun _ : Fin 1 ↦ (1 : ℤ)) ∉ A := by
    rintro (h | h) <;> { have := congrFun h 0; simp at this }
  have h0_not : (0 : Fin 1 → ℤ) ∉ A := by
    rintro (h | h) <;> { have := congrFun h 0; simp at this }
  have h01_ne : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ by have := congrFun h 0; simp at this
  have hs1 := (latticeWalk 1).killedGreen_eq_tsum_step h1_not
    (latticeWalk_killedGreenENNReal_ne_top_of_nonempty 1 hne_A (fun _ ↦ 1) (fun _ ↦ 1))
  have hs0 := (latticeWalk 1).killedGreen_eq_tsum_step_of_ne h0_not h01_ne
    (latticeWalk_killedGreenENNReal_ne_top_of_nonempty 1 hne_A 0 (fun _ ↦ 1))
  rw [ite_eq_left rfl, latticeWalk_one_tsum_step_real,
    show ((fun _ : Fin 1 ↦ (1 : ℤ)) + fun _ ↦ 1) = fun _ ↦ 2 by ext; simp,
    show ((fun _ : Fin 1 ↦ (1 : ℤ)) - fun _ ↦ 1) = 0 by ext; simp,
    (latticeWalk 1).killedGreen_of_mem_left A.to_countable.measurableSet (Or.inr rfl)] at hs1
  rw [latticeWalk_one_tsum_step_real,
    show ((0 : Fin 1 → ℤ) + fun _ ↦ 1) = fun _ ↦ 1 by ext; simp,
    show ((0 : Fin 1 → ℤ) - fun _ ↦ 1) = fun _ ↦ -1 by ext; simp,
    (latticeWalk 1).killedGreen_of_mem_left A.to_countable.measurableSet (Or.inl rfl)] at hs0
  constructor <;> linarith

/-- **Empty-barrier witness on `ℤ³`**: `(latticeWalk 3).killedGreenENNReal ∅ 0 0 ≠ ⊤`, whereas
`ℙ_0(τ_∅ < τ_0^+) = 0`. -/
theorem latticeWalk_three_empty_strict_escape_eq_zero :
    markovChainLaw (Measure.dirac 0) (latticeWalk 3)
        {ω | hittingAfter (fun k z ↦ z k) (∅ : Set (Fin 3 → ℤ)) 0 ω <
          hittingAfter (fun k z ↦ z k) {0} 1 ω} = 0 ∧
      (latticeWalk 3).killedGreenENNReal ∅ 0 0 ≠ ⊤ :=
  ⟨by rw [show {ω : ℕ → (Fin 3 → ℤ) | hittingAfter (fun k z ↦ z k) (∅ : Set (Fin 3 → ℤ)) 0 ω <
    hittingAfter (fun k z ↦ z k) {0} 1 ω} = ∅ by ext ω; simp, measure_empty],
    latticeWalk_killedGreenENNReal_ne_top_of_three_le le_rfl ∅ 0 0⟩

/-- **Nonempty singleton sharpness in transient dimensions (`3 ≤ d`)**: for any distinct lattice
points `x ≠ y` in `Fin d → ℤ` with `3 ≤ d`, the strict hitting-before-return probability
`ℙ_x(τ_{y} < τ_x^+)` is strictly smaller than `ℙ_x(τ_{y} ≤ τ_x^+)`, so
`(latticeWalk d).killedGreen {y} x x ≠ (ℙ_x(τ_{y} < τ_x^+))⁻¹`. -/
theorem latticeWalk_singleton_strict_escape_lt_of_three_le {d : ℕ} (hd : 3 ≤ d)
    {x y : Fin d → ℤ} (hxy : x ≠ y) :
    let _ : NeZero d := ⟨by omega⟩
    (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω <
          hittingAfter (fun k z ↦ z k) {x} 1 ω} <
      (markovChainLaw (Measure.dirac x) (latticeWalk d)).real
        {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω ≤
          hittingAfter (fun k z ↦ z k) {x} 1 ω} ∧
      (latticeWalk d).killedGreen {y} x x ≠
        ((markovChainLaw (Measure.dirac x) (latticeWalk d)).real
          {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω <
            hittingAfter (fun k z ↦ z k) {x} 1 ω})⁻¹ := by
  let _ : NeZero d := ⟨by omega⟩
  set κ := latticeWalk d
  let P (u : Fin d → ℤ) := markovChainLaw (Measure.dirac u) κ
  have hfin (B : Set (Fin d → ℤ)) (u v : Fin d → ℤ) : κ.killedGreenENNReal B u v ≠ ⊤ :=
    latticeWalk_killedGreenENNReal_ne_top_of_three_le hd B u v
  have hx_not_y : x ∉ ({y} : Set (Fin d → ℤ)) := fun h ↦ hxy (Set.mem_singleton_iff.mp h)
  set g : ℝ := κ.killedGreen ∅ x x
  set p : ℝ := (P x).real {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω ≠ ⊤}
  set q_lt : ℝ := (P x).real
    {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω < hittingAfter (fun k z ↦ z k) {x} 1 ω}
  set q_le : ℝ := (P x).real
    {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω ≤ hittingAfter (fun k z ↦ z k) {x} 1 ω}
  have hg_ge_one : 1 ≤ g :=
    κ.one_le_killedGreen_self_of_notMem MeasurableSet.empty (Set.notMem_empty x) (hfin ∅ x x)
  have hgy_ge_one : 1 ≤ κ.killedGreen {y} x x :=
    κ.one_le_killedGreen_self_of_notMem (measurableSet_singleton y) hx_not_y (hfin {y} x x)
  have hgyy : κ.killedGreen ∅ y y = g := by
    simpa only [Set.image_empty, add_sub_cancel] using
      latticeWalk_killedGreen_image_add d ∅ x x (y - x)
  have hhit_eq_p : (P x).real
      {ω | hittingAfter (fun k z ↦ z k) {y} 0 ω ≠ ⊤ ∧
        stoppedValue (fun k z ↦ z k) (hittingAfter (fun k z ↦ z k) {y} 0) ω = y} = p := by
    refine congrArg (P x).real ?_
    ext ω; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hne ↦ Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne)
  have hgxy : κ.killedGreen ∅ x y = p * g := by
    rw [κ.killedGreen_eq_hitBefore_mul_self MeasurableSet.empty x y, hgyy]
    congr 1; refine congrArg (P x).real ?_; ext ω; simp [lt_top_iff_ne_top]
  have hsub_empty : g = κ.killedGreen {y} x x + p ^ 2 * g := by
    have hexp := κ.killedGreen_eq_add_tsum_of_subset (Set.empty_subset {y}) (hfin ∅ x x)
    rw [Set.sdiff_empty] at hexp
    rw [tsum_eq_single y (fun w hwy ↦ by
      rw [Set.indicator_of_notMem (fun hw ↦ hwy (Set.mem_singleton_iff.mp hw))]),
      Set.indicator_of_mem (Set.mem_singleton y), hhit_eq_p,
      latticeWalk_killedGreen_symm d ∅ y x, hgxy] at hexp
    linarith [hexp]
  have hp_nonneg : 0 ≤ p := measureReal_nonneg
  have hp_lt_one : p < 1 := by
    by_contra! hp1
    have hp2 : 1 ≤ p ^ 2 := by nlinarith
    have hpg : g ≤ p ^ 2 * g := by nlinarith
    linarith
  have hsub_pair : ({y} : Set (Fin d → ℤ)) ⊆ {x, y} := fun z hz ↦ Or.inr hz
  have hdiff_eq : ({x, y} : Set (Fin d → ℤ)) \ {y} = {x} := by
    ext z; simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hxy⟩⟩
  have hfin_diff : (({x, y} : Set (Fin d → ℤ)) \ {y}).Finite := hdiff_eq ▸ Set.finite_singleton x
  have hfinset_eq : hfin_diff.toFinset = {x} := by ext z; simp [hdiff_eq]
  have hlast := κ.hitting_real_eq_sum_killedGreen_mul hsub_pair hfin_diff (Set.mem_singleton y)
    (hdiff_eq ▸ Set.mem_singleton x)
  rw [hhit_eq_p, hfinset_eq, Finset.sum_singleton] at hlast
  have hae_event : (P x).real
      {ω | hittingAfter (fun k z ↦ z k) {x, y} 1 ω = hittingAfter (fun k z ↦ z k) {y} 1 ω ∧
        hittingAfter (fun k z ↦ z k) {x, y} 1 ω ≠ ⊤} = q_lt := by
    refine measureReal_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω h0
    have hτy01 : hittingAfter (fun k z ↦ z k) {y} 0 ω = hittingAfter (fun k z ↦ z k) {y} 1 ω := by
      apply WithTop.eq_of_forall_le_coe_iff; intro m
      rw [hittingAfter_le_iff, hittingAfter_le_iff]
      simp only [Set.mem_Icc, Nat.zero_le, true_and, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hjm, hjy⟩ ↦
          ⟨j, ⟨Nat.pos_of_ne_zero fun h0' ↦ hxy (h0 ▸ h0' ▸ hjy), hjm⟩, hjy⟩,
        fun ⟨j, ⟨_, hjm⟩, hjy⟩ ↦ ⟨j, hjm, hjy⟩⟩
    change (_ ∧ _) ↔ _ < _
    rw [hτy01]
    refine ⟨fun ⟨heq, hne⟩ ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (heq ▸ hne)
      have hry : ω r = y := by
        have hm := hittingAfter_mem_set_of_ne_top (s := ({y} : Set _)) (heq ▸ hne)
        rw [← hr] at hm
        exact Set.mem_singleton_iff.mp (hm : ω r ∈ ({y} : Set _))
      refine lt_of_not_ge fun hle ↦ ?_
      have hne_x : hittingAfter (fun k z ↦ z k) {x} 1 ω ≠ ⊤ :=
        ne_top_of_le_ne_top (heq ▸ hne) hle
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hne_x
      have h1j : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k z ↦ z k) {x} 1 ω := le_hittingAfter ω
      rw [← hj] at h1j
      have hj1 : 1 ≤ j := Nat.cast_le.mp h1j
      have hjx : ω j = x := by
        have hm := hittingAfter_mem_set_of_ne_top hne_x
        rw [← hj] at hm
        exact Set.mem_singleton_iff.mp (hm : ω j ∈ ({x} : Set _))
      have hle_xy : hittingAfter (fun k z ↦ z k) {x, y} 1 ω ≤ (j : WithTop ℕ) :=
        hittingAfter_le_of_mem hj1 (Or.inl hjx)
      have hjr : j = r := le_antisymm (Nat.cast_le.mp ((hj.trans_le hle).trans_eq hr.symm))
        (Nat.cast_le.mp (hr.trans_le (heq ▸ hle_xy)))
      exact hxy (hjx ▸ hjr ▸ hry)
    · have hne_y : hittingAfter (fun k z ↦ z k) {y} 1 ω ≠ ⊤ := ne_top_of_lt hlt
      have hle_xy : hittingAfter (fun k z ↦ z k) {x, y} 1 ω ≤
          hittingAfter (fun k z ↦ z k) {y} 1 ω :=
        hittingAfter_apply_anti _ 1 ω fun z hz ↦ Or.inr hz
      have hne_xy : hittingAfter (fun k z ↦ z k) {x, y} 1 ω ≠ ⊤ :=
        ne_top_of_le_ne_top hne_y hle_xy
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hne_xy
      have h1j : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k z ↦ z k) {x, y} 1 ω :=
        le_hittingAfter ω
      rw [← hj] at h1j
      have hj1 : 1 ≤ j := Nat.cast_le.mp h1j
      have hjmem : ω j ∈ ({x, y} : Set _) := by
        have hm := hittingAfter_mem_set_of_ne_top hne_xy
        rw [← hj] at hm
        exact hm
      rcases hjmem with hjx | hjy
      · have hle_x : hittingAfter (fun k z ↦ z k) {x} 1 ω ≤ (j : WithTop ℕ) :=
          hittingAfter_le_of_mem hj1 (Set.mem_singleton_iff.mpr hjx)
        exact absurd (hle_x.trans (hj.trans_le hle_xy)) (not_le_of_gt hlt)
      · have hle_y : hittingAfter (fun k z ↦ z k) {y} 1 ω ≤ (j : WithTop ℕ) :=
          hittingAfter_le_of_mem hj1 (Set.mem_singleton_iff.mpr hjy)
        exact ⟨le_antisymm hle_xy (hle_y.trans_eq hj), hne_xy⟩
  rw [hae_event] at hlast
  have hG_inv : κ.killedGreen {y} x x = q_le⁻¹ :=
    κ.killedGreen_self_of_notMem (measurableSet_singleton y) hx_not_y
  have hq_le_pos : 0 < q_le := inv_pos.mp (hG_inv ▸ lt_of_lt_of_le zero_lt_one hgy_ge_one)
  have hq_rel : q_lt = p * q_le := by
    rw [hG_inv] at hlast
    have hmul := (eq_inv_mul_iff_mul_eq₀ hq_le_pos.ne').mp hlast
    linarith
  have hlt_q : q_lt < q_le := by nlinarith
  exact ⟨hlt_q, fun h ↦ hlt_q.ne (inv_inj.mp (hG_inv.symm.trans h)).symm⟩

/-- **Sharpness witness on `ℤ³` for finite nonempty `A = {Pi.single 0 1}` at `x = 0`**:
`ℙ_0(τ_A < τ_0^+) < ℙ_0(τ_A ≤ τ_0^+)` and
`(latticeWalk 3).killedGreen {Pi.single 0 1} 0 0 ≠ (ℙ_0(τ_A < τ_0^+))⁻¹`. -/
theorem latticeWalk_three_singleton_strict_escape_lt :
    (markovChainLaw (Measure.dirac 0) (latticeWalk 3)).real
        {ω | hittingAfter (fun k z ↦ z k) {Pi.single 0 1} 0 ω <
          hittingAfter (fun k z ↦ z k) {0} 1 ω} <
      (markovChainLaw (Measure.dirac 0) (latticeWalk 3)).real
        {ω | hittingAfter (fun k z ↦ z k) {Pi.single 0 1} 0 ω ≤
          hittingAfter (fun k z ↦ z k) {0} 1 ω} ∧
      (latticeWalk 3).killedGreen {Pi.single 0 1} 0 0 ≠
        ((markovChainLaw (Measure.dirac 0) (latticeWalk 3)).real
          {ω | hittingAfter (fun k z ↦ z k) {Pi.single 0 1} 0 ω <
            hittingAfter (fun k z ↦ z k) {0} 1 ω})⁻¹ :=
  latticeWalk_singleton_strict_escape_lt_of_three_le le_rfl fun h ↦ by
    have h0 := congrFun h 0; simp at h0

end LatticeWalkKilledGreen

end ProbabilityTheory

end
