module

public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Statistics.InferentialModel.Possibility
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Credal Sets, Capacity Duality, Choquet Integrals, and Credal Score Calibration

Imprecise-probabilistic theory of credal sets, conjugate capacities, possibility Choquet integrals,
and joint credal score calibration under standard Lean axioms, building on `upperProb`,
`lowerProb`, and `upperExpectation` from `PaperLib.Probability.SublinearExpectation.Capacity`
and `possibilityMeasure`, `IsPossibilityContour`, and `measureReal_sublevel_score_le` from
`PaperLib.Statistics.InferentialModel.Possibility`, following P. Walley, *Statistical Reasoning
with Imprecise Probabilities*, Chapman & Hall, 1991; M. C. M. Troffaes and G. de Cooman,
*Lower Previsions*, Wiley, 2014; and D. Dubois and H. Prade, *Possibility Theory*, Plenum, 1988.

Note: `PaperLib.Probability.PossibilityMeasure.CredalSet` transitively imports
`PaperLib.Probability.PossibilityMeasure.Basic`, which defines
`ProbabilityTheory.possibilityMeasure` with identical fully qualified names to
`PaperLib.Statistics.InferentialModel.Possibility`, so those two hierarchies cannot be
co-imported in Lean; this module builds `measureCredalSet` directly on the inferential-model
`possibilityMeasure`.

## Main declarations (`ProbabilityTheory.*`)

- `dualCapacity`, `IsTwoMonotoneCapacity`, `IsTwoMonotoneCapacity.superadditive_of_disjoint`,
  `IsTwoMonotoneCapacity.le_dualCapacity`, `dualCapacity_possibilityMeasure_inter`,
  `isTwoMonotoneCapacity_dualCapacity_possibilityMeasure`: conjugate capacities, $2$-monotonicity,
  and necessity-measure minitivity.
- `vacuousUpperProb`, `measureCredalSet`, `measureCredalSet_vacuousUpperProb`,
  `upperProb_measureCredalSet_vacuousUpperProb`: vacuous prior and dominated credal sets.
- `measureCredalSet_possibilityMeasure_nonempty`, `upperProb_measureCredalSet_possibilityMeasure`,
  `upperExpectation_possibilityMeasure`: possibility credal nonemptiness, `upperProb` recovery,
  and horizontal Choquet integration for `upperExpectation`.
- `upperJointProb`, `upperJointProb_eq_upperExpectation`, `upperJointProb_prod`,
  `credalScoreContour`, `upperJointProb_credalScoreContour_le`, `credalConfidenceSet`,
  `upperJointProb_notMem_credalConfidenceSet_le`, `credalScoreContour_possibilityMeasure`: upper
  joint probabilities and finite-sample credal score calibration.
- `exists_not_isTwoMonotoneCapacity_lowerProb`,
  `exists_upperExpectation_ne_choquet_singleton`: sharpness counterexamples.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section CapacityDuality
variable {Θ : Type*}

/-- Conjugate (dual) capacity $c^\star(A) = 1 - c(A^c)$ of $c : \mathcal{P}(\Theta) \to
\mathbb{R}$. -/
def dualCapacity (c : Set Θ → ℝ) (A : Set Θ) : ℝ := 1 - c Aᶜ

theorem dualCapacity_def (c : Set Θ → ℝ) (A : Set Θ) : dualCapacity c A = 1 - c Aᶜ := by rfl

@[simp, grind =] theorem dualCapacity_apply (c : Set Θ → ℝ) (A : Set Θ) :
    dualCapacity c A = 1 - c Aᶜ := by rfl

@[simp, grind =] theorem dualCapacity_dualCapacity (c : Set Θ → ℝ) :
    dualCapacity (dualCapacity c) = c := by ext A; simp

/-- Evaluating `dualCapacity c` on a complement recovers $1 - c(A)$. -/
theorem dualCapacity_compl (c : Set Θ → ℝ) (A : Set Θ) : dualCapacity c Aᶜ = 1 - c A := by simp

/-- A set function $l : \mathcal{P}(\Theta) \to \mathbb{R}$ is a $2$-monotone capacity if
$l(\emptyset) = 0$, $l$ is monotone, and $l(A) + l(B) \le l(A \cup B) + l(A \cap B)$. -/
def IsTwoMonotoneCapacity (l : Set Θ → ℝ) : Prop :=
  l ∅ = 0 ∧ Monotone l ∧ ∀ A B : Set Θ, l A + l B ≤ l (A ∪ B) + l (A ∩ B)

theorem isTwoMonotoneCapacity_def (l : Set Θ → ℝ) : IsTwoMonotoneCapacity l =
    (l ∅ = 0 ∧ Monotone l ∧ ∀ A B : Set Θ, l A + l B ≤ l (A ∪ B) + l (A ∩ B)) := by rfl

theorem isTwoMonotoneCapacity_iff {l : Set Θ → ℝ} : IsTwoMonotoneCapacity l ↔
    l ∅ = 0 ∧ Monotone l ∧ ∀ A B : Set Θ, l A + l B ≤ l (A ∪ B) + l (A ∩ B) := by rfl

/-- Every $2$-monotone capacity is nonnegative on all subsets. -/
theorem IsTwoMonotoneCapacity.nonneg {l : Set Θ → ℝ} (hl : IsTwoMonotoneCapacity l) (A : Set Θ) :
    0 ≤ l A := hl.1 ▸ hl.2.1 (empty_subset A)

/-- Every $2$-monotone capacity is superadditive on disjoint subsets. -/
theorem IsTwoMonotoneCapacity.superadditive_of_disjoint {l : Set Θ → ℝ}
    (hl : IsTwoMonotoneCapacity l) {A B : Set Θ} (hAB : Disjoint A B) : l A + l B ≤ l (A ∪ B) := by
  have h := hl.2.2 A B; rwa [hAB.inter_eq, hl.1, add_zero] at h

/-- A normalized $2$-monotone capacity with $l(\Theta) = 1$ is dominated pointwise by its dual. -/
theorem IsTwoMonotoneCapacity.le_dualCapacity {l : Set Θ → ℝ} (hl : IsTwoMonotoneCapacity l)
    (huniv : l univ = 1) (A : Set Θ) : l A ≤ dualCapacity l A := by
  have h := hl.superadditive_of_disjoint (disjoint_compl_right (a := A))
  rw [union_compl_self, huniv] at h; rw [dualCapacity_apply]; linarith

/-- Binary minitivity of the necessity measure conjugate to `possibilityMeasure`. -/
theorem dualCapacity_possibilityMeasure_inter {π : Θ → ℝ} (h : IsPossibilityContour π)
    (A B : Set Θ) : dualCapacity (possibilityMeasure π) (A ∩ B) =
      min (dualCapacity (possibilityMeasure π) A) (dualCapacity (possibilityMeasure π) B) := by
  have hbdd : BddAbove (π '' (Aᶜ ∪ Bᶜ)) := bddAbove_image_of_bddAbove_range h.bddAbove _
  simp only [dualCapacity_apply, compl_inter, possibilityMeasure_union h.nonneg hbdd]
  rcases le_total (possibilityMeasure π Aᶜ) (possibilityMeasure π Bᶜ) with hle | hle
  · rw [max_eq_right hle, min_eq_right (by linarith)]
  · rw [max_eq_left hle, min_eq_left (by linarith)]

/-- For any possibility contour $\pi$, `dualCapacity (possibilityMeasure π)` is $2$-monotone. -/
theorem isTwoMonotoneCapacity_dualCapacity_possibilityMeasure {π : Θ → ℝ}
    (h : IsPossibilityContour π) : IsTwoMonotoneCapacity (dualCapacity (possibilityMeasure π)) := by
  have hmono : Monotone (dualCapacity (possibilityMeasure π)) := fun A B hAB ↦ by
    simp only [dualCapacity_apply]
    linarith [possibilityMeasure_mono h.nonneg (compl_subset_compl.mpr hAB)
      (bddAbove_image_of_bddAbove_range h.bddAbove Aᶜ)]
  refine ⟨by simp [possibilityMeasure_univ h], hmono, fun A B ↦ ?_⟩
  rw [dualCapacity_possibilityMeasure_inter h A B]
  have hmax := max_le (hmono (subset_union_left (s := A) (t := B))) (hmono subset_union_right)
  rcases le_total (dualCapacity (possibilityMeasure π) A)
      (dualCapacity (possibilityMeasure π) B) with hle | hle
  · rw [max_eq_right hle] at hmax; rw [min_eq_left hle]; linarith
  · rw [max_eq_left hle] at hmax; rw [min_eq_right hle]; linarith

end CapacityDuality

section CredalSets
variable {Θ : Type*}

/-- The vacuous upper probability $\Pi_{\mathrm{vac}}(A) = \sup_{\theta \in A} 1$. -/
noncomputable def vacuousUpperProb (A : Set Θ) : ℝ := possibilityMeasure (fun _ : Θ ↦ (1 : ℝ)) A

theorem vacuousUpperProb_def (A : Set Θ) :
    vacuousUpperProb A = possibilityMeasure (fun _ : Θ ↦ (1 : ℝ)) A := by rfl

theorem vacuousUpperProb_apply (A : Set Θ) :
    vacuousUpperProb A = possibilityMeasure (fun _ : Θ ↦ (1 : ℝ)) A := by rfl

@[simp, grind =] theorem vacuousUpperProb_empty : vacuousUpperProb (∅ : Set Θ) = 0 := by
  simp [vacuousUpperProb_def]

/-- On any nonempty subset $A \subseteq \Theta$, `vacuousUpperProb A = 1`. -/
theorem vacuousUpperProb_of_nonempty {A : Set Θ} (hA : A.Nonempty) : vacuousUpperProb A = 1 := by
  rw [vacuousUpperProb_def, possibilityMeasure_def, hA.image_const, csSup_singleton]

variable [MeasurableSpace Θ]

/-- The credal set of all probability measures $Q$ dominated by $u$ on measurable sets. -/
def measureCredalSet (u : Set Θ → ℝ) : Set (Measure Θ) :=
  {Q : Measure Θ | IsProbabilityMeasure Q ∧ ∀ A : Set Θ, MeasurableSet A → Q.real A ≤ u A}

theorem measureCredalSet_def (u : Set Θ → ℝ) : measureCredalSet u =
    {Q : Measure Θ | IsProbabilityMeasure Q ∧ ∀ A : Set Θ, MeasurableSet A → Q.real A ≤ u A} := by
  rfl

theorem mem_measureCredalSet_iff {u : Set Θ → ℝ} {Q : Measure Θ} :
    Q ∈ measureCredalSet u ↔
      IsProbabilityMeasure Q ∧ ∀ A : Set Θ, MeasurableSet A → Q.real A ≤ u A := by
  rfl

/-- The credal set of `vacuousUpperProb` consists of all probability measures on $\Theta$. -/
theorem measureCredalSet_vacuousUpperProb :
    measureCredalSet (vacuousUpperProb (Θ := Θ)) = {Q : Measure Θ | IsProbabilityMeasure Q} := by
  ext Q; simp only [mem_measureCredalSet_iff, mem_ofPred_eq, and_iff_left_iff_imp]; intro _ A _
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · rw [vacuousUpperProb_of_nonempty hAne]; exact measureReal_le_one

/-- On a nonempty measurable space $\Theta$, `upperProb` over the vacuous credal set recovers
`vacuousUpperProb` on every measurable event. -/
theorem upperProb_measureCredalSet_vacuousUpperProb [Nonempty Θ] {A : Set Θ}
    (hA : MeasurableSet A) :
    upperProb (measureCredalSet (vacuousUpperProb (Θ := Θ))) A = vacuousUpperProb A := by
  have hprob : ∀ Q ∈ measureCredalSet (vacuousUpperProb (Θ := Θ)), IsProbabilityMeasure Q :=
    fun _ hQ ↦ (mem_measureCredalSet_iff.mp hQ).1
  have hne : (measureCredalSet (vacuousUpperProb (Θ := Θ))).Nonempty := ⟨Measure.dirac
    (Classical.arbitrary Θ), by rw [measureCredalSet_vacuousUpperProb]; infer_instance⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · rw [vacuousUpperProb_empty, upperProb_empty]
  · have hdir : Measure.dirac θ₀ ∈ measureCredalSet (vacuousUpperProb (Θ := Θ)) := by
      rw [measureCredalSet_vacuousUpperProb]; infer_instance
    rw [vacuousUpperProb_of_nonempty ⟨θ₀, hθ₀⟩]
    refine le_antisymm (upperProb_le_one hne hprob A) ((le_of_eq ?_).trans
      (le_upperProb_of_mem hprob hdir A))
    simp [measureReal_def, Measure.dirac_apply' θ₀ hA, hθ₀]

end CredalSets

section ChoquetIntegral
variable {Θ : Type*}

private lemma exists_gt_of_lt_one {q : Θ → ℝ} (hq : IsPossibilityContour q) {r : ℝ} (hr : r < 1) :
    ∃ θ : Θ, r < q θ := by
  have := hq.nonempty; rw [← hq.sSup_eq_one] at hr
  obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := (lt_csSup_iff hq.bddAbove (Set.range_nonempty q)).mp hr
  exact ⟨θ, hθ⟩

private lemma tendsto_one_sub_const_mul_half_pow (c : ℝ) :
    Tendsto (fun m : ℕ ↦ 1 - c * (1 / 2 : ℝ) ^ m) atTop (nhds 1) := by
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub (hpow.const_mul c)

private lemma slice_rect_iUnion_eq {a b : Θ → ℝ} (hb01 : ∀ θ : Θ, 0 ≤ b θ ∧ b θ ≤ 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (Prod.mk s ⁻¹' ⋃ θ : Θ, Ioo 0 (a θ) ×ˢ Ioo 0 (b θ)) ∩ Ioo (0 : ℝ) 1 =
      Ioo 0 (sSup (b '' {θ : Θ | s < a θ})) := by
  have hb : BddAbove (b '' {θ : Θ | s < a θ}) := ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact (hb01 θ).2⟩
  have hle1 : sSup (b '' {θ : Θ | s < a θ}) ≤ 1 :=
    Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact (hb01 θ).2) zero_le_one
  ext t; simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_prod, mem_Ioo]
  refine ⟨fun ⟨⟨θ, ⟨_, hsa⟩, ⟨ht0, htb⟩⟩, _, _⟩ ↦
    ⟨ht0, htb.trans_le (le_csSup hb (mem_image_of_mem b hsa))⟩, fun ⟨ht0, htsup⟩ ↦ ?_⟩
  have hne : (b '' {θ : Θ | s < a θ}).Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty.mp he, Real.sSup_empty] at htsup; linarith
  obtain ⟨_, ⟨θ, hsa, rfl⟩, htb⟩ := (lt_csSup_iff hb hne).mp htsup
  exact ⟨⟨θ, ⟨hs.1, hsa⟩, ⟨ht0, htb⟩⟩, ht0, htsup.trans_le hle1⟩

private lemma choquet_fubini_identity {q g : Θ → ℝ} (hq : IsPossibilityContour q)
    (hg01 : ∀ θ : Θ, 0 ≤ g θ ∧ g θ ≤ 1) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (possibilityMeasure q {θ : Θ | t < g θ}) ∂volume =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (sSup (g '' {θ : Θ | s < q θ})) ∂volume := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let U : Set (ℝ × ℝ) := ⋃ θ : Θ, Ioo 0 (q θ) ×ˢ Ioo 0 (g θ)
  have hU : MeasurableSet U := (isOpen_iUnion fun _ ↦ isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have h1 : (ν.prod ν) U =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (sSup (g '' {θ : Θ | s < q θ})) ∂volume := by
    rw [Measure.prod_apply hU]; refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [Measure.restrict_apply (measurable_prodMk_left hU), slice_rect_iUnion_eq hg01 hs,
      Real.volume_Ioo, sub_zero]
  have h2 : (ν.prod ν) U =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (possibilityMeasure q {θ : Θ | t < g θ}) ∂volume := by
    rw [Measure.prod_apply_symm hU]; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpre : (fun s ↦ (s, t)) ⁻¹' U = Prod.mk t ⁻¹' ⋃ θ : Θ, Ioo 0 (g θ) ×ˢ Ioo 0 (q θ) := by
      ext s; simp [U, and_comm]
    rw [Measure.restrict_apply (measurable_prodMk_right hU), hpre,
      slice_rect_iUnion_eq (fun θ ↦ ⟨hq.nonneg θ, hq.le_one θ⟩) ht, possibilityMeasure_def,
      Real.volume_Ioo, sub_zero]
  exact h2.symm.trans h1

private lemma antitone_sSup_superlevel {q g : Θ → ℝ} (hg01 : ∀ θ : Θ, 0 ≤ g θ ∧ g θ ≤ 1) :
    Antitone (fun s : ℝ ↦ sSup (g '' {θ : Θ | s < q θ})) := fun s₁ s₂ hs ↦ by
  dsimp only; rcases Set.eq_empty_or_nonempty {θ : Θ | s₂ < q θ} with hempty | hne
  · rw [hempty, image_empty, Real.sSup_empty]
    exact Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).1)
  · exact csSup_le_csSup ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).2⟩ (hne.image g)
      (image_mono fun _ (hθ : s₂ < q _) ↦ hs.trans_lt hθ)

private noncomputable def meshSeq (N : ℕ) (m : ℕ) : ℝ :=
  if m ≤ N - 1 then (m : ℝ) / N else 1 - (1 / (N : ℝ)) * (1 / 2 : ℝ) ^ (m - (N - 1))

private lemma meshSeq_props {N : ℕ} (hN2 : 2 ≤ N) :
    meshSeq N 0 = 0 ∧ Monotone (meshSeq N) ∧ Tendsto (meshSeq N) atTop (nhds 1) ∧
      ∀ m : ℕ, meshSeq N (m + 1) < 1 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨by simp [meshSeq], monotone_nat_of_le_succ fun m ↦ ?_, ?_, fun m ↦ ?_⟩
  · by_cases hm1 : m + 1 ≤ N - 1
    · simp only [meshSeq, Nat.le_of_succ_le hm1, hm1, ↓reduceIte]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hN_pos.le
    · by_cases hm0 : m ≤ N - 1
      · have hm_eq : m = N - 1 := by omega
        subst hm_eq; simp only [meshSeq, le_refl, hm1, ↓reduceIte,
          show N - 1 + 1 - (N - 1) = 1 by omega, pow_one]
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN_pos.ne']
        linarith [div_nonneg zero_le_one hN_pos.le]
      · simp only [meshSeq, hm0, hm1, ↓reduceIte, show m + 1 - (N - 1) = m - (N - 1) + 1 by omega]
        have hpow : (1 / 2 : ℝ) ^ (m - (N - 1) + 1) ≤ (1 / 2 : ℝ) ^ (m - (N - 1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        nlinarith [div_nonneg zero_le_one hN_pos.le]
  · have hev : (fun k : ℕ ↦ 1 - (1 / (N : ℝ)) * (1 / 2 : ℝ) ^ k) =ᶠ[atTop]
        fun k : ℕ ↦ meshSeq N (k + (N - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      simp [meshSeq, show ¬ (k + (N - 1) ≤ N - 1) by omega]
    exact (tendsto_add_atTop_iff_nat (N - 1)).mp
      ((tendsto_one_sub_const_mul_half_pow (1 / (N : ℝ))).congr' hev)
  · by_cases hm1 : m + 1 ≤ N - 1
    · simp only [meshSeq, hm1, ↓reduceIte]
      rw [div_lt_one hN_pos]; exact_mod_cast (by omega : m + 1 < N)
    · simp only [meshSeq, hm1, ↓reduceIte]
      linarith [mul_pos (div_pos one_pos hN_pos)
        (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m + 1 - (N - 1)))]

variable [MeasurableSpace Θ]

private noncomputable def staircaseMeasure (u : ℕ → ℝ) (ϑ : ℕ → Θ) : Measure Θ :=
  Measure.sum fun m : ℕ ↦ ENNReal.ofReal (u (m + 1) - u m) • Measure.dirac (ϑ m)

private lemma sum_staircase_weights {u : ℕ → ℝ} (hu0 : u 0 = 0) (hu_mono : Monotone u) (N : ℕ) :
    (∑ m ∈ Finset.range N, ENNReal.ofReal (u (m + 1) - u m)) = ENNReal.ofReal (u N) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ m))),
    Finset.sum_range_sub u N, hu0, sub_zero]

private lemma staircaseMeasure_mem_measureCredalSet {q : Θ → ℝ} (hq : IsPossibilityContour q)
    {u : ℕ → ℝ} {ϑ : ℕ → Θ} (hu0 : u 0 = 0) (hu_mono : Monotone u)
    (hu_lim : Tendsto u atTop (nhds 1)) (hϑ : ∀ m : ℕ, u (m + 1) ≤ q (ϑ m)) :
    staircaseMeasure u ϑ ∈ measureCredalSet (possibilityMeasure q) := by
  classical
  have hprob : IsProbabilityMeasure (staircaseMeasure u ϑ) := by
    constructor; rw [staircaseMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ENNReal.ofReal (u (m + 1) - u m))
        atTop (nhds 1) := by
      simp_rw [sum_staircase_weights hu0 hu_mono]
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hu_lim
    exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) hlim
  refine ⟨hprob, fun A hA ↦ ?_⟩
  let S : Set ℕ := {m : ℕ | ϑ m ∈ A}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hall : ∀ m : ℕ,
        (ENNReal.ofReal (u (m + 1) - u m) • Measure.dirac (ϑ m)) A = 0 := fun m ↦ by
      simp [Measure.dirac_apply' (ϑ m) hA, show ϑ m ∉ A from fun hm ↦ hS_empty.subset hm]
    simp [measureReal_def, staircaseMeasure, Measure.sum_apply _ hA, hall,
      possibilityMeasure_nonneg hq.nonneg A]
  · by_cases hS_bdd : BddAbove S
    · obtain ⟨B, hB⟩ := hS_bdd
      let F : Finset ℕ := (Finset.range (B + 1)).filter (· ∈ S)
      have hF_ne : F.Nonempty := let ⟨m₀, hm₀⟩ := hS_ne
        ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB hm₀)), hm₀⟩⟩
      let M : ℕ := F.max' hF_ne
      have hM_mem : ϑ M ∈ A := (Finset.mem_filter.mp (Finset.max'_mem F hF_ne)).2
      have hle_sum : staircaseMeasure u ϑ A ≤ ENNReal.ofReal (u (M + 1)) := by
        rw [staircaseMeasure, Measure.sum_apply _ hA, ← sum_staircase_weights hu0 hu_mono (M + 1),
          tsum_eq_sum (s := Finset.range (M + 1))]
        · refine Finset.sum_le_sum fun m _ ↦ ?_
          simp only [smul_apply, Measure.dirac_apply' (ϑ m) hA, smul_eq_mul]
          exact mul_le_of_le_one_right zero_le (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
        · intro m hm_not
          have hmA : ϑ m ∉ A := fun hm_in ↦ hm_not <| Finset.mem_range.mpr <|
            Nat.lt_succ_of_le <| F.le_max' m <| Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB hm_in)), hm_in⟩
          simp [Measure.dirac_apply' (ϑ m) hA, hmA]
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sum).trans
        (ENNReal.toReal_ofReal (hu0 ▸ hu_mono (Nat.zero_le _))).le).trans
        ((hϑ M).trans (apply_le_possibilityMeasure
          (bddAbove_image_of_bddAbove_range hq.bddAbove A) hM_mem))
    · refine measureReal_le_one.trans (le_of_tendsto' hu_lim fun k ↦ ?_)
      have hex : ∃ m ∈ S, k ≤ m := by
        by_contra hnot; push Not at hnot; exact hS_bdd ⟨k, fun m hm ↦ (hnot m hm).le⟩
      obtain ⟨m, hmA, hkm⟩ := hex
      exact (hu_mono (hkm.trans (Nat.le_succ m))).trans ((hϑ m).trans
        (apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hq.bddAbove A) hmA))

/-- For every measurable space $\Theta$ and every possibility contour $q : \Theta \to [0, 1]$,
`measureCredalSet (possibilityMeasure q)` is nonempty without measurability or attainment
hypotheses. -/
theorem measureCredalSet_possibilityMeasure_nonempty {q : Θ → ℝ} (hq : IsPossibilityContour q) :
    (measureCredalSet (possibilityMeasure q)).Nonempty := by
  obtain ⟨hu0, hu_mono, hu_lim, hu_lt1⟩ := meshSeq_props (le_refl 2)
  choose ϑ hϑ using fun m : ℕ ↦ exists_gt_of_lt_one hq (hu_lt1 m)
  exact ⟨staircaseMeasure (meshSeq 2) ϑ,
    staircaseMeasure_mem_measureCredalSet hq hu0 hu_mono hu_lim fun m ↦ (hϑ m).le⟩

/-- On every measurable subset $A \subseteq \Theta$, `upperProb` over
`measureCredalSet (possibilityMeasure q)` equals `possibilityMeasure q A`. -/
theorem upperProb_measureCredalSet_possibilityMeasure {q : Θ → ℝ} (hq : IsPossibilityContour q)
    {A : Set Θ} (hA : MeasurableSet A) :
    upperProb (measureCredalSet (possibilityMeasure q)) A = possibilityMeasure q A := by
  have hprob : ∀ Q ∈ measureCredalSet (possibilityMeasure q), IsProbabilityMeasure Q :=
    fun _ hQ ↦ (mem_measureCredalSet_iff.mp hQ).1
  rw [upperProb_apply]
  refine le_antisymm (csSup_le ((measureCredalSet_possibilityMeasure_nonempty hq).image _)
    (by rintro _ ⟨Q, hQ, rfl⟩; exact (mem_measureCredalSet_iff.mp hQ).2 A hA)) ?_
  rw [← upperProb_apply]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [possibilityMeasure_empty, upperProb_empty]
  · rw [possibilityMeasure_def]; refine csSup_le (hAne.image q) ?_; rintro _ ⟨θ₀, hθ₀, rfl⟩
    let u : ℕ → ℝ := fun | 0 => 0 | k + 1 => 1 - (1 - q θ₀) * (1 / 2 : ℝ) ^ k
    have hu_mono : Monotone u := monotone_nat_of_le_succ fun m ↦ by
      cases m with
      | zero => simp [u, hq.nonneg θ₀]
      | succ k =>
        have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
        dsimp only [u]; linarith [mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr (hq.le_one θ₀))]
    have hu_lim : Tendsto u atTop (nhds 1) :=
      (tendsto_add_atTop_iff_nat 1).mp (tendsto_one_sub_const_mul_half_pow (1 - q θ₀))
    have hex : ∀ m : ℕ, ∃ θ : Θ, u (m + 1) ≤ q θ ∧ (m = 0 → θ = θ₀) := fun
      | 0 => ⟨θ₀, by simp [u], fun _ ↦ rfl⟩
      | k + 1 => by
        rcases eq_or_lt_of_le (hq.le_one θ₀) with hq1 | hqlt
        · exact ⟨θ₀, by simp [u, hq1], by simp⟩
        · obtain ⟨θ, hθ⟩ := exists_gt_of_lt_one hq (show u (k + 2) < 1 by
            dsimp only [u]
            linarith [mul_pos (sub_pos.mpr hqlt) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1))])
          exact ⟨θ, hθ.le, by simp⟩
    choose ϑ hϑ using hex
    have hQ : staircaseMeasure u ϑ ∈ measureCredalSet (possibilityMeasure q) :=
      staircaseMeasure_mem_measureCredalSet hq rfl hu_mono hu_lim fun m ↦ (hϑ m).1
    have := hprob _ hQ
    have hle_Q : ENNReal.ofReal (q θ₀) ≤ staircaseMeasure u ϑ A := by
      rw [staircaseMeasure, Measure.sum_apply _ hA]
      refine (le_of_eq ?_).trans (CompleteLattice.summable.le_tsum 0 (fun _ _ ↦ zero_le))
      simp [u, (hϑ 0).2 rfl, Measure.dirac_apply' θ₀ hA, hθ₀]
    exact ((ENNReal.toReal_ofReal (hq.nonneg θ₀)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top _ A) hle_Q)).trans
      (le_upperProb_of_mem hprob hQ A)

private lemma layer_cake_unit {Q : Measure Θ} [IsProbabilityMeasure Q] {g : Θ → ℝ}
    (hg_meas : Measurable g) (hg01 : ∀ θ : Θ, 0 ≤ g θ ∧ g θ ≤ 1) :
    ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q = ∫⁻ t in Ioo (0 : ℝ) 1, Q {θ : Θ | t < g θ} ∂volume := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let E : Set (Θ × ℝ) := {p : Θ × ℝ | p.2 < g p.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (hg_meas.comp measurable_fst)
  have h1 : (Q.prod ν) E = ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q := by
    rw [Measure.prod_apply hE]; refine lintegral_congr fun θ ↦ ?_
    have hset : Prod.mk θ ⁻¹' E ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (g θ) := by
      ext t; simp only [E, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨htg, ht0, _⟩ ↦ ⟨ht0, htg⟩, fun ⟨ht0, htg⟩ ↦ ⟨htg, ht0, htg.trans_le (hg01 θ).2⟩⟩
    rw [Measure.restrict_apply (measurable_prodMk_left hE), hset, Real.volume_Ioo, sub_zero]
  rw [← h1, Measure.prod_apply_symm hE]; rfl

private lemma setLIntegral_biUnion_finset_le {s : Finset ℕ} {J : ℕ → Set ℝ}
    (hJ : ∀ r ∈ s, MeasurableSet (J r)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ⋃ r ∈ s, J r, f x ∂volume ≤ ∑ r ∈ s, ∫⁻ x in J r, f x ∂volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have ha : MeasurableSet (J a) := hJ a (Finset.mem_insert_self a t)
    have ht : MeasurableSet (⋃ r ∈ t, J r) :=
      Finset.measurableSet_biUnion t fun r hr ↦ hJ r (Finset.mem_insert_of_mem hr)
    have hle : ∫⁻ x in J a ∪ ⋃ r ∈ t, J r, f x ∂volume ≤
        ∫⁻ x in J a, f x ∂volume + ∫⁻ x in ⋃ r ∈ t, J r, f x ∂volume := by
      rw [← lintegral_indicator (ha.union ht), ← lintegral_indicator ha, ← lintegral_indicator ht,
        ← lintegral_add_left (hf.indicator ha)]
      exact lintegral_mono fun x ↦ by
        by_cases hxa : x ∈ J a <;> by_cases hxt : x ∈ ⋃ r ∈ t, J r <;> simp [hxa, hxt]
    exact hle.trans (add_le_add le_rfl (ih fun r hr ↦ hJ r (Finset.mem_insert_of_mem hr)))

/-- **Possibility-Contour Choquet Integral Theorem**: for any possibility contour
$q : \Theta \to [0, 1]$ and any measurable gamble $g : \Theta \to [0, 1]$, `upperExpectation`
over `measureCredalSet (possibilityMeasure q)` equals the horizontal Choquet integral
$\int_{(0, 1)} \sup_{\theta : q(\theta) > s} g(\theta)\,\mathrm{d}s$. -/
theorem upperExpectation_possibilityMeasure {q g : Θ → ℝ} (hq : IsPossibilityContour q)
    (hg_meas : Measurable g) (hg01 : ∀ θ : Θ, 0 ≤ g θ ∧ g θ ≤ 1) :
    upperExpectation (measureCredalSet (possibilityMeasure q)) g =
      ∫ s in Ioo (0 : ℝ) 1, sSup (g '' {θ : Θ | s < q θ}) := by
  let h : ℝ → ℝ := fun s ↦ sSup (g '' {θ : Θ | s < q θ})
  have hh_anti : Antitone h := antitone_sSup_superlevel hg01
  have hh_nn : ∀ s : ℝ, 0 ≤ h s := fun _ ↦
    Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).1)
  have hh_le1 : ∀ s : ℝ, h s ≤ 1 := fun _ ↦
    Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).2) zero_le_one
  have hI_eq : ∫ s in Ioo (0 : ℝ) 1, h s =
      (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nn)
      hh_anti.measurable.aestronglyMeasurable
  have hprob : ∀ Q ∈ measureCredalSet (possibilityMeasure q), IsProbabilityMeasure Q :=
    fun _ hQ ↦ (mem_measureCredalSet_iff.mp hQ).1
  refine le_antisymm ?_ ?_
  · rw [upperExpectation_apply]
    refine csSup_le ((measureCredalSet_possibilityMeasure_nonempty hq).image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩; have := hprob Q hQ
    have hgQ_eq : ∫ θ, g θ ∂Q = (∫⁻ θ, ENNReal.ofReal (g θ) ∂Q).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ ↦ (hg01 θ).1)
        hg_meas.aestronglyMeasurable
    have hle_enn : ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q ≤
        ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume := by
      rw [layer_cake_unit hg_meas hg01, ← choquet_fubini_identity hq hg01]
      refine setLIntegral_mono (antitone_sSup_superlevel (q := g)
        (fun θ ↦ ⟨hq.nonneg θ, hq.le_one θ⟩)).measurable.ennreal_ofReal fun t _ ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q {θ : Θ | t < g θ})]
      exact ENNReal.ofReal_le_ofReal
        ((mem_measureCredalSet_iff.mp hQ).2 _ (measurableSet_lt measurable_const hg_meas))
    have hfin : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
        (setLIntegral_mono measurable_const fun s _ ↦ ENNReal.ofReal_le_ofReal (hh_le1 s))
    dsimp only; rw [hgQ_eq, hI_eq]; exact ENNReal.toReal_mono hfin hle_enn
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
    let N : ℕ := max N₀ 2
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hinvN : 1 / (N : ℝ) < δ / 2 := by
      have h1 := (div_lt_iff₀ hδ).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 2)))
      rw [div_lt_iff₀ hN_pos]; linarith
    obtain ⟨hu0, hu_mono, hu_lim, hu_lt1⟩ := meshSeq_props (le_max_right N₀ 2)
    let ε : ℝ := δ / 2
    have hex_ϑ : ∀ m : ℕ, ∃ θ : Θ,
        meshSeq N (m + 1) < q θ ∧ h (meshSeq N (m + 1)) - ε < g θ := fun m ↦ by
      obtain ⟨θ₁, hθ₁⟩ := exists_gt_of_lt_one hq (hu_lt1 m)
      have hb : BddAbove (g '' {θ : Θ | meshSeq N (m + 1) < q θ}) :=
        ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).2⟩
      obtain ⟨_, ⟨θ, hqθ, rfl⟩, hgθ⟩ := (lt_csSup_iff hb ⟨g θ₁, mem_image_of_mem g hθ₁⟩).mp
        (sub_lt_self _ (half_pos hδ))
      exact ⟨θ, hqθ, hgθ⟩
    choose ϑ hϑ using hex_ϑ
    let Q : Measure Θ := staircaseMeasure (meshSeq N) ϑ
    have hQ_mem : Q ∈ measureCredalSet (possibilityMeasure q) :=
      staircaseMeasure_mem_measureCredalSet hq hu0 hu_mono hu_lim fun m ↦ (hϑ m).1.le
    have := hprob Q hQ_mem
    have hQ_int_ge : ∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * g (ϑ k) ≤ ∫ θ, g θ ∂Q := by
      have hgQ_eq : ∫ θ, g θ ∂Q = (∫⁻ θ, ENNReal.ofReal (g θ) ∂Q).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ ↦ (hg01 θ).1)
          hg_meas.aestronglyMeasurable
      have hfinQ : ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) (lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (hg01 θ).2)
      have hsum_le : ENNReal.ofReal (∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * g (ϑ k)) ≤
          ∫⁻ θ, ENNReal.ofReal (g θ) ∂Q := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (hg01 _).1),
          show Q = staircaseMeasure (meshSeq N) ϑ from rfl, staircaseMeasure, lintegral_sum_measure]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
          (CompleteLattice.summable.sum_le_tsum (Finset.range (N - 1)) (fun _ _ ↦ zero_le))
        have hk1 : k + 1 ≤ N - 1 := by rw [Finset.mem_range] at hk; omega
        have hdiff : meshSeq N (k + 1) - meshSeq N k = 1 / (N : ℝ) := by
          simp only [meshSeq, hk1, Nat.le_of_succ_le hk1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
        rw [lintegral_smul_measure, lintegral_dirac' _ hg_meas.ennreal_ofReal, smul_eq_mul,
          hdiff, ENNReal.ofReal_mul (by positivity)]
      rw [hgQ_eq, ← ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hg01 _).1)]
      exact ENNReal.toReal_mono hfinQ hsum_le
    let J : ℕ → Set ℝ := fun r ↦ Icc ((r : ℝ) / N) (((r + 1 : ℕ) : ℝ) / N)
    have hcov : Ioo (0 : ℝ) 1 ⊆ ⋃ r ∈ Finset.range N, J r := fun s hs ↦ by
      let r : ℕ := ⌊s * (N : ℝ)⌋₊
      have hsN_nn : 0 ≤ s * (N : ℝ) := mul_nonneg hs.1.le hN_pos.le
      refine mem_iUnion₂.mpr
        ⟨r, Finset.mem_range.mpr ((Nat.floor_lt hsN_nn).mpr (by nlinarith [hs.2])),
          (div_le_iff₀ hN_pos).mpr (Nat.floor_le hsN_nn),
          (le_div_iff₀ hN_pos).mpr (by push_cast; exact (Nat.lt_floor_add_one (s * (N : ℝ))).le)⟩
    have hvolJ : ∀ r : ℕ, volume (J r) = ENNReal.ofReal (1 / (N : ℝ)) := fun r ↦ by
      dsimp [J]; rw [Real.volume_Icc]; congr 1; push_cast; ring
    have hI_le : ∫ s in Ioo (0 : ℝ) 1, h s ≤
        1 / (N : ℝ) + ∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * h (meshSeq N (k + 1)) := by
      have hU_meas : MeasurableSet (⋃ r ∈ Finset.range N, J r) :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc
      have henn : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume ≤ ENNReal.ofReal
          (1 / (N : ℝ) + ∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * h (meshSeq N (k + 1))) := by
        calc ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume
            ≤ ∫⁻ s in ⋃ r ∈ Finset.range N, J r, ENNReal.ofReal (h s) ∂volume := by
              rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hU_meas]
              exact lintegral_mono fun s ↦ by
                by_cases hs : s ∈ Ioo (0 : ℝ) 1
                · rw [indicator_of_mem hs, indicator_of_mem (hcov hs)]
                · simp [hs]
          _ ≤ ∑ r ∈ Finset.range N, ∫⁻ s in J r, ENNReal.ofReal (h s) ∂volume :=
              setLIntegral_biUnion_finset_le (fun _ _ ↦ measurableSet_Icc)
                hh_anti.measurable.ennreal_ofReal
          _ = (∑ k ∈ Finset.range (N - 1), ∫⁻ s in J (k + 1), ENNReal.ofReal (h s) ∂volume) +
                ∫⁻ s in J 0, ENNReal.ofReal (h s) ∂volume := by
              conv_lhs => rw [show N = (N - 1) + 1 by omega]
              exact Finset.sum_range_succ' _ (N - 1)
          _ ≤ (∑ k ∈ Finset.range (N - 1),
                ENNReal.ofReal ((1 / (N : ℝ)) * h (meshSeq N (k + 1)))) +
                ENNReal.ofReal (1 / (N : ℝ)) := by
              refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
              · have hk1 : k + 1 ≤ N - 1 := by rw [Finset.mem_range] at hk; omega
                have huk1 : meshSeq N (k + 1) = ((k + 1 : ℕ) : ℝ) / N := by simp [meshSeq, hk1]
                refine (setLIntegral_mono measurable_const fun s hs ↦
                  ENNReal.ofReal_le_ofReal (hh_anti (huk1 ▸ hs.1))).trans_eq ?_
                rw [setLIntegral_const, hvolJ, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
              · refine (setLIntegral_mono measurable_const fun s _ ↦
                  ENNReal.ofReal_le_one.mpr (hh_le1 s)).trans_eq ?_
                rw [setLIntegral_const, hvolJ, one_mul]
          _ = ENNReal.ofReal (1 / (N : ℝ) +
                ∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * h (meshSeq N (k + 1))) := by
              rw [add_comm, ENNReal.ofReal_add (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hh_nn _)),
                ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (hh_nn _))]
      rw [hI_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans (ENNReal.toReal_ofReal
        (add_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (hh_nn _)))).le
    have hsum_step : ∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * h (meshSeq N (k + 1)) ≤
        (∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * g (ϑ k)) + δ / 2 := by
      have h1 : ∑ k ∈ Finset.range (N - 1), (1 / (N : ℝ)) * h (meshSeq N (k + 1)) ≤
          ∑ k ∈ Finset.range (N - 1), ((1 / (N : ℝ)) * g (ϑ k) + (1 / (N : ℝ)) * ε) :=
        Finset.sum_le_sum fun k _ ↦ by nlinarith [(hϑ k).2, div_nonneg zero_le_one hN_pos.le]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hprod : ((N - 1 : ℕ) : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hN_pos]; exact_mod_cast Nat.sub_le N 1
      dsimp only [ε] at h1; nlinarith
    have hQ_le_sup :
        ∫ θ, g θ ∂Q ≤ upperExpectation (measureCredalSet (possibilityMeasure q)) g := by
      refine le_upperExpectation_of_mem ⟨1, ?_⟩ hQ_mem
      rintro _ ⟨Q', hQ', rfl⟩; have := hprob Q' hQ'
      exact (integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ (hg01 θ).1)
        (integrable_const 1) (Eventually.of_forall fun θ ↦ (hg01 θ).2)).trans (by simp)
    change ∫ s in Ioo (0 : ℝ) 1, h s ≤ _; linarith

end ChoquetIntegral

section CredalCalibration
variable {Θ Y : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]

/-- Upper joint probability $\overline{P}_{\mathcal{C}, \kappa}(E) = \sup_{Q \in \mathcal{C}}
((Q \otimes_{\mathrm{m}} \kappa) \circ \mathrm{swap}^{-1})^{\mathrm{r}}(E)$. -/
noncomputable def upperJointProb (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (E : Set (Y × Θ)) : ℝ :=
  sSup ((fun Q : Measure Θ ↦ ((Q.compProd κ).map Prod.swap).real E) '' 𝒞)

theorem upperJointProb_def (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (E : Set (Y × Θ)) :
    upperJointProb 𝒞 κ E =
      sSup ((fun Q : Measure Θ ↦ ((Q.compProd κ).map Prod.swap).real E) '' 𝒞) := by rfl

@[simp, grind =] theorem upperJointProb_apply (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y)
    (E : Set (Y × Θ)) : upperJointProb 𝒞 κ E =
      sSup ((fun Q : Measure Θ ↦ ((Q.compProd κ).map Prod.swap).real E) '' 𝒞) := by rfl

/-- Nonnegativity of `upperJointProb`. -/
theorem upperJointProb_nonneg (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (E : Set (Y × Θ)) :
    0 ≤ upperJointProb 𝒞 κ E :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg)

private lemma isProbabilityMeasure_swap_compProd {Q : Measure Θ} [IsProbabilityMeasure Q]
    (κ : Kernel Θ Y) [IsMarkovKernel κ] : IsProbabilityMeasure ((Q.compProd κ).map Prod.swap) :=
  (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

/-- Disintegration bridge between `upperJointProb` and `upperExpectation`. -/
theorem upperJointProb_eq_upperExpectation {𝒞 : Set (Measure Θ)}
    (hprob : ∀ Q ∈ 𝒞, IsProbabilityMeasure Q) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    {E : Set (Y × Θ)} (hE : MeasurableSet E) : upperJointProb 𝒞 κ E =
      upperExpectation 𝒞 (fun θ : Θ ↦ (κ θ).real {y : Y | (y, θ) ∈ E}) := by
  rw [upperJointProb_def, upperExpectation_def]; congr 1; refine image_congr fun Q hQ ↦ ?_
  have := hprob Q hQ
  have hswapE : MeasurableSet (Prod.swap ⁻¹' E) := hE.preimage measurable_swap
  have hg_meas : Measurable (fun θ : Θ ↦ (κ θ).real {y : Y | (y, θ) ∈ E}) :=
    (Kernel.measurable_kernel_prodMk_left hswapE).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hg_meas.aestronglyMeasurable, measureReal_def, Measure.map_apply measurable_swap hE,
    Measure.compProd_apply hswapE]
  congr 1; exact lintegral_congr fun θ ↦ (ENNReal.ofReal_toReal (measure_ne_top (κ θ) _)).symm

/-- Rectangle specialization of `upperJointProb` on $B \times A \subseteq Y \times \Theta$. -/
theorem upperJointProb_prod {𝒞 : Set (Measure Θ)} (hprob : ∀ Q ∈ 𝒞, IsProbabilityMeasure Q)
    (κ : Kernel Θ Y) [IsMarkovKernel κ] {B : Set Y} {A : Set Θ} (hB : MeasurableSet B)
    (hA : MeasurableSet A) : upperJointProb 𝒞 κ (B ×ˢ A) =
      upperExpectation 𝒞 (A.indicator fun θ : Θ ↦ (κ θ).real B) := by
  rw [upperJointProb_eq_upperExpectation hprob κ (hB.prod hA)]
  congr 2; ext θ; by_cases hθ : θ ∈ A <;> simp [hθ]

/-- Credal score contour $\overline{\pi}_y(\theta) = \overline{P}_{\mathcal{C}, \kappa}
(\{(y', \theta') \mid S(y', \theta') \le S(y, \theta)\})$. -/
noncomputable def credalScoreContour (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (S : Y → Θ → ℝ)
    (y : Y) (θ : Θ) : ℝ := upperJointProb 𝒞 κ {p : Y × Θ | S p.1 p.2 ≤ S y θ}

theorem credalScoreContour_def (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (S : Y → Θ → ℝ) (y : Y)
    (θ : Θ) :
    credalScoreContour 𝒞 κ S y θ = upperJointProb 𝒞 κ {p : Y × Θ | S p.1 p.2 ≤ S y θ} := by rfl

@[simp, grind =] theorem credalScoreContour_apply (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y)
    (S : Y → Θ → ℝ) (y : Y) (θ : Θ) :
    credalScoreContour 𝒞 κ S y θ = upperJointProb 𝒞 κ {p : Y × Θ | S p.1 p.2 ≤ S y θ} := by rfl

/-- **Finite-Sample Credal Score Calibration**: for any probability credal set $\mathcal{C}$,
Markov kernel $\kappa$, jointly measurable score $S$, and $\alpha \ge 0$, the upper joint
probability that $\overline{\pi}_Y(\Theta) \le \alpha$ is at most $\alpha$. -/
theorem upperJointProb_credalScoreContour_le {𝒞 : Set (Measure Θ)}
    (hprob : ∀ Q ∈ 𝒞, IsProbabilityMeasure Q) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    {S : Y → Θ → ℝ} (hS : Measurable (Function.uncurry S)) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProb 𝒞 κ {p : Y × Θ | credalScoreContour 𝒞 κ S p.1 p.2 ≤ α} ≤ α := by
  refine Real.sSup_le ?_ hα; rintro _ ⟨Q, hQ, rfl⟩; have := hprob Q hQ
  let μ : Measure (Y × Θ) := (Q.compProd κ).map Prod.swap
  have : IsProbabilityMeasure μ := isProbabilityMeasure_swap_compProd κ
  have hsub : {p : Y × Θ | credalScoreContour 𝒞 κ S p.1 p.2 ≤ α} ⊆
      {p : Y × Θ | μ.real {p' : Y × Θ | S p'.1 p'.2 ≤ S p.1 p.2} ≤ α} := fun p hp ↦ by
    simp only [mem_ofPred_eq, credalScoreContour_apply, upperJointProb_apply] at hp ⊢
    refine (le_csSup ⟨1, ?_⟩ (mem_image_of_mem _ hQ)).trans hp
    rintro _ ⟨Q', hQ', rfl⟩; have := hprob Q' hQ'
    have := isProbabilityMeasure_swap_compProd (Q := Q') κ; exact measureReal_le_one
  exact (measureReal_mono hsub).trans (measureReal_sublevel_score_le μ hS.aemeasurable hα)

/-- The $(1 - \alpha)$-level credal confidence set $C_\alpha(y) = \{\theta \in \Theta \mid
\alpha < \overline{\pi}_y(\theta)\}$. -/
def credalConfidenceSet (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (S : Y → Θ → ℝ) (α : ℝ)
    (y : Y) : Set Θ := {θ : Θ | α < credalScoreContour 𝒞 κ S y θ}

theorem credalConfidenceSet_def (𝒞 : Set (Measure Θ)) (κ : Kernel Θ Y) (S : Y → Θ → ℝ) (α : ℝ)
    (y : Y) : credalConfidenceSet 𝒞 κ S α y = {θ : Θ | α < credalScoreContour 𝒞 κ S y θ} := by rfl

@[simp, grind =] theorem mem_credalConfidenceSet_iff {𝒞 : Set (Measure Θ)} {κ : Kernel Θ Y}
    {S : Y → Θ → ℝ} {α : ℝ} {y : Y} {θ : Θ} :
    θ ∈ credalConfidenceSet 𝒞 κ S α y ↔ α < credalScoreContour 𝒞 κ S y θ := by rfl

/-- Joint non-coverage error bound for `credalConfidenceSet`. -/
theorem upperJointProb_notMem_credalConfidenceSet_le {𝒞 : Set (Measure Θ)}
    (hprob : ∀ Q ∈ 𝒞, IsProbabilityMeasure Q) (κ : Kernel Θ Y) [IsMarkovKernel κ]
    {S : Y → Θ → ℝ} (hS : Measurable (Function.uncurry S)) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProb 𝒞 κ {p : Y × Θ | p.2 ∉ credalConfidenceSet 𝒞 κ S α p.1} ≤ α := by
  have hset : {p : Y × Θ | p.2 ∉ credalConfidenceSet 𝒞 κ S α p.1} =
      {p : Y × Θ | credalScoreContour 𝒞 κ S p.1 p.2 ≤ α} := by ext p; simp
  rw [hset]; exact upperJointProb_credalScoreContour_le hprob κ hS hα

/-- Choquet integral formula for `credalScoreContour` under a possibility prior. -/
theorem credalScoreContour_possibilityMeasure {q : Θ → ℝ} (hq : IsPossibilityContour q)
    (κ : Kernel Θ Y) [IsMarkovKernel κ] {S : Y → Θ → ℝ} (hS : Measurable (Function.uncurry S))
    (y : Y) (θ : Θ) : credalScoreContour (measureCredalSet (possibilityMeasure q)) κ S y θ =
      ∫ s in Ioo (0 : ℝ) 1,
        sSup ((fun ϑ : Θ ↦ (κ ϑ).real {y' : Y | S y' ϑ ≤ S y θ}) '' {ϑ : Θ | s < q ϑ}) := by
  have hprob : ∀ Q ∈ measureCredalSet (possibilityMeasure q), IsProbabilityMeasure Q :=
    fun _ hQ ↦ (mem_measureCredalSet_iff.mp hQ).1
  have hE : MeasurableSet {p : Y × Θ | S p.1 p.2 ≤ S y θ} := hS measurableSet_Iic
  have hg_meas : Measurable (fun ϑ : Θ ↦ (κ ϑ).real {y' : Y | S y' ϑ ≤ S y θ}) :=
    (Kernel.measurable_kernel_prodMk_left (hE.preimage measurable_swap)).ennreal_toReal
  rw [credalScoreContour_def, upperJointProb_eq_upperExpectation hprob κ hE]
  exact upperExpectation_possibilityMeasure hq hg_meas
    (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)

end CredalCalibration

section SharpnessWitnesses

private lemma twoPoint_measure_isProb {n : ℕ} (a b : Fin n) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b) := by
  constructor
  simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma twoPoint_measureReal_apply {n : ℕ} (a b : Fin n) (S : Set (Fin n)) :
    (ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b).real S =
      S.indicator (fun _ ↦ (1 / 2 : ℝ)) a + S.indicator (fun _ ↦ (1 / 2 : ℝ)) b := by
  have hmS : MeasurableSet S := MeasurableSpace.measurableSet_top
  have hfin (x : Fin n) : ENNReal.ofReal (1 / 2) * S.indicator 1 x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases hx : x ∈ S <;> simp [hx])
  simp only [measureReal_def, FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply' _ hmS, smul_eq_mul]
  rw [ENNReal.toReal_add (hfin a) (hfin b)]
  have heval (x : Fin n) :
      (ENNReal.ofReal (1 / 2) * S.indicator 1 x).toReal = S.indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [heval a, heval b]

/-- There exists a nonempty set $\mathcal{C}$ of probability measures on `Fin 4` whose lower
probability `lowerProb 𝒞` is not $2$-monotone. -/
theorem exists_not_isTwoMonotoneCapacity_lowerProb :
    ∃ 𝒞 : Set (Measure (Fin 4)), 𝒞.Nonempty ∧ (∀ Q ∈ 𝒞, IsProbabilityMeasure Q) ∧
      ¬ IsTwoMonotoneCapacity (lowerProb 𝒞) := by
  let Q₁ := ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 4) + ENNReal.ofReal (1 / 2) • .dirac 2
  let Q₂ := ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Fin 4) + ENNReal.ofReal (1 / 2) • .dirac 3
  refine ⟨{Q₁, Q₂}, ⟨Q₁, by simp⟩,
    by rintro Q (rfl | rfl); exacts [twoPoint_measure_isProb 0 2, twoPoint_measure_isProb 1 3], ?_⟩
  intro h2m; let A : Set (Fin 4) := {0, 1}; let B : Set (Fin 4) := {1, 2}
  have hA : (1 / 2 : ℝ) ≤ lowerProb {Q₁, Q₂} A := by
    rw [lowerProb_apply]; exact le_csInf (by simp) (by
      rintro _ ⟨Q, rfl | rfl, rfl⟩ <;> [dsimp only [Q₁]; dsimp only [Q₂]] <;>
        rw [twoPoint_measureReal_apply] <;> simp [A])
  have hB : (1 / 2 : ℝ) ≤ lowerProb {Q₁, Q₂} B := by
    rw [lowerProb_apply]; exact le_csInf (by simp) (by
      rintro _ ⟨Q, rfl | rfl, rfl⟩ <;> [dsimp only [Q₁]; dsimp only [Q₂]] <;>
        rw [twoPoint_measureReal_apply] <;> simp [B])
  have hAB_u : lowerProb {Q₁, Q₂} (A ∪ B) ≤ 1 / 2 :=
    (lowerProb_le_of_mem (by simp : Q₂ ∈ {Q₁, Q₂}) (A ∪ B)).trans
      (by dsimp only [Q₂]; rw [twoPoint_measureReal_apply]; simp [A, B])
  have hAB_i : lowerProb {Q₁, Q₂} (A ∩ B) ≤ 0 :=
    (lowerProb_le_of_mem (by simp : Q₁ ∈ {Q₁, Q₂}) (A ∩ B)).trans
      (by dsimp only [Q₁]; rw [twoPoint_measureReal_apply]; simp [A, B])
  linarith [h2m.2.2 A B]

/-- Consonance ($u = \Pi_q$) is sharp in `upperExpectation_possibilityMeasure`: on `Fin 3`, there
exist an upper capacity $u$ whose conjugate `dualCapacity u` is a normalized $2$-monotone
Dempster–Shafer belief function with singleton contour $q(\theta) = u(\{\theta\})$ satisfying
`IsPossibilityContour q`, and a measurable gamble $g : \mathrm{Fin}\,3 \to [0, 1]$, such that
`upperExpectation (measureCredalSet u) g ≠ ∫ s in Ioo 0 1, sSup (g '' {θ | s < u {θ}})`. -/
theorem exists_upperExpectation_ne_choquet_singleton :
    ∃ (u : Set (Fin 3) → ℝ) (g : Fin 3 → ℝ),
      IsTwoMonotoneCapacity (dualCapacity u) ∧ dualCapacity u univ = 1 ∧
      IsPossibilityContour (fun θ : Fin 3 ↦ u {θ}) ∧
      Measurable g ∧ (∀ θ : Fin 3, 0 ≤ g θ ∧ g θ ≤ 1) ∧
      upperExpectation (measureCredalSet u) g ≠
        ∫ s in Ioo (0 : ℝ) 1, sSup (g '' {θ : Fin 3 | s < u {θ}}) := by
  classical
  let f (b : Fin 3) (A : Set (Fin 3)) : ℝ := if (0 : Fin 3) ∈ A ∧ b ∈ A then 1 / 2 else 0
  let bel : Set (Fin 3) → ℝ := fun A ↦ f 1 A + f 2 A
  let u : Set (Fin 3) → ℝ := dualCapacity bel
  let g : Fin 3 → ℝ := fun θ ↦ if θ = 0 then 0 else 1
  have hf_mono (b : Fin 3) {A B : Set (Fin 3)} (hAB : A ⊆ B) : f b A ≤ f b B := by
    dsimp only [f]
    split_ifs with h1 h2 <;> [norm_num; exact absurd ⟨hAB h1.1, hAB h1.2⟩ h2; norm_num; norm_num]
  have hf_2m (b : Fin 3) (A B : Set (Fin 3)) : f b A + f b B ≤ f b (A ∪ B) + f b (A ∩ B) := by
    by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases hbA : b ∈ A <;>
      by_cases h0B : (0 : Fin 3) ∈ B <;> by_cases hbB : b ∈ B <;>
      simp [f, h0A, hbA, h0B, hbB]
  have hbel_2m : IsTwoMonotoneCapacity bel := ⟨by simp [bel, f],
    fun A B hAB ↦ add_le_add (hf_mono 1 hAB) (hf_mono 2 hAB),
    fun A B ↦ by dsimp only [bel]; linarith [hf_2m 1 A B, hf_2m 2 A B]⟩
  have hu0 : u {0} = 1 := by simp [u, bel, f]
  have hu1 : u {1} = 1 / 2 := by simp [u, bel, f]; norm_num
  have hu2 : u {2} = 1 / 2 := by simp [u, bel, f]; norm_num
  have hq : IsPossibilityContour (fun θ : Fin 3 ↦ u {θ}) :=
    isPossibilityContour_of_exists_eq_one
      (fun θ ↦ by fin_cases θ <;> simp [hu0, hu1, hu2] <;> norm_num) ⟨0, hu0⟩
  have hg01 : ∀ θ : Fin 3, 0 ≤ g θ ∧ g θ ≤ 1 := fun θ ↦ by fin_cases θ <;> simp [g]
  refine ⟨u, g, by simpa [u] using hbel_2m, by simp [u, bel, f]; norm_num, hq,
    measurable_of_finite g, hg01, ?_⟩
  let Qstar := ENNReal.ofReal (1 / 2) • Measure.dirac (1 : Fin 3) +
    ENNReal.ofReal (1 / 2) • Measure.dirac 2
  have hQ_mem : Qstar ∈ measureCredalSet u := by
    refine mem_measureCredalSet_iff.mpr ⟨twoPoint_measure_isProb 1 2, fun A _ ↦ ?_⟩
    dsimp only [Qstar]; rw [twoPoint_measureReal_apply]
    have hb (b : Fin 3) : A.indicator (fun _ ↦ (1 / 2 : ℝ)) b + f b Aᶜ ≤ 1 / 2 := by
      by_cases hbA : b ∈ A
      · simp [f, hbA]
      · simp only [f, hbA, not_false_eq_true, indicator_of_notMem, zero_add]; split_ifs <;> norm_num
    dsimp only [u]; rw [dualCapacity_apply]; dsimp only [bel]; linarith [hb 1, hb 2]
  have hsup_ge1 : (1 : ℝ) ≤ upperExpectation (measureCredalSet u) g := by
    have hint_Q : ∫ θ, g θ ∂Qstar = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ ↦ (hg01 θ).1)
        (measurable_of_finite g).aestronglyMeasurable]
      dsimp only [Qstar]
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ (measurable_of_finite _), lintegral_dirac' _ (measurable_of_finite _)]
      have hsum1 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      simp only [g, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        ENNReal.ofReal_one, smul_eq_mul, mul_one, hsum1, ENNReal.toReal_one]
    rw [← hint_Q]; refine le_upperExpectation_of_mem ⟨1, ?_⟩ hQ_mem
    rintro _ ⟨Q, hQ, rfl⟩; have := (mem_measureCredalSet_iff.mp hQ).1
    exact (integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ (hg01 θ).1)
      (integrable_const 1) (Eventually.of_forall fun θ ↦ (hg01 θ).2)).trans (by simp)
  have hchoq_le : ∫ s in Ioo (0 : ℝ) 1, sSup (g '' {θ : Fin 3 | s < u {θ}}) ≤ 1 / 2 := by
    let h : ℝ → ℝ := fun s ↦ sSup (g '' {θ : Fin 3 | s < u {θ}})
    have hh_anti : Antitone h := antitone_sSup_superlevel hg01
    have hh_nn : ∀ s : ℝ, 0 ≤ h s := fun _ ↦
      Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).1)
    have hh_le1 : ∀ s : ℝ, h s ≤ 1 := fun _ ↦
      Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact (hg01 θ).2) zero_le_one
    have hh_zero : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, h s = 0 := fun s hs ↦ by
      refine le_antisymm (Real.sSup_le ?_ le_rfl) (hh_nn s)
      rintro _ ⟨θ, hθ, rfl⟩; fin_cases θ
      · simp [g]
      · exfalso; simp [hu1] at hθ; linarith [hs.1]
      · exfalso; simp [hu2] at hθ; linarith [hs.1]
    have henn : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (h s) ∂volume ≤ ENNReal.ofReal (1 / 2) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine (lintegral_mono fun s ↦ ?_).trans_eq
        (by rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
          sub_zero, one_mul] :
          ∫⁻ s, (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) s ∂volume = _)
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · rcases le_or_gt s (1 / 2) with hsle | hsgt
        · have hs_ioc : s ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hs.1, hsle⟩
          rw [indicator_of_mem hs, indicator_of_mem hs_ioc]
          exact ENNReal.ofReal_le_one.mpr (hh_le1 s)
        · simp [hs, hh_zero s ⟨hsgt, hs.2⟩]
      · simp [hs]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nn)
      hh_anti.measurable.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans
      (ENNReal.toReal_ofReal (by norm_num)).le
  linarith

end SharpnessWitnesses

end ProbabilityTheory
