module

public import PaperLib.Optimization.PiecewiseLinear.BoxActivation

import Mathlib.Tactic.Linarith

/-!
# Polyhedral Convex Hull, Sorted-Prefix Separation, and Big-M Exactness for Shifted ReLU

Exact polyhedral convex hull characterization, active-sorted prefix separation, and binary Big-$M$
linearization exactness for the shifted rectified linear unit `y ↦ relu (dotProduct a y + d)` over
an axis-aligned box `box lb ub`.

## Main declarations

- **Shifted ReLU convex-hull polytope**: `Optimization.reluCutBound`,
  `Optimization.reluCutBound_def`, `Optimization.IsReLUHullPolytope`,
  `Optimization.isReLUHullPolytope_def`, `Optimization.isReLUHullPolytope_iff`,
  `Optimization.convex_isReLUHullPolytope`, `Optimization.relu_le_reluCutBound`,
  `Optimization.isReLUHullPolytope_relu`,
  `Optimization.graphOnBox_relu_subset_isReLUHullPolytope`,
  `Optimization.convexHull_graphOnBox_relu_subset_isReLUHullPolytope`,
  `Optimization.isReLUHullPolytope_subset_convexHull_graphOnBox_relu`,
  `Optimization.mem_convexHull_graphOnBox_relu_iff`.
- **Sorted-prefix separation**: `Optimization.exists_prefix_crossing_relu`,
  `Optimization.prefix_crossing_relu_mem_convexHull`,
  `Optimization.isReLUHullPolytope_iff_prefix_cut`, `Optimization.IsReLUPrefixPolytope`,
  `Optimization.isReLUPrefixPolytope_def`, `Optimization.isReLUPrefixPolytope_iff`,
  `Optimization.isReLUHullPolytope_iff_isReLUPrefixPolytope`.
- **Big-$M$ exactness for shifted ReLU**: `Optimization.IsReLUBigM`,
  `Optimization.isReLUBigM_def`, `Optimization.isReLUBigM_iff`,
  `Optimization.IsReLUBigM.eq_relu`, `Optimization.isReLUBigM_of_bounds`,
  `Optimization.exists_isReLUBigM_iff`, `Optimization.exists_isReLUBigM_box_iff`.
-/

public section

namespace Optimization

/-! ### Exact polyhedral convex hull of shifted ReLU on a box -/

section ReLUHull

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper-envelope cut right-hand side for subset `I : Finset ι` and pivot coordinate `o : ι` in
the polyhedral convex hull of `y ↦ relu (dotProduct a y + d)` over `box lb ub`. -/
@[expose] noncomputable def reluCutBound (a lb ub : ι → ℝ) (d : ℝ) (I : Finset ι) (o : ι)
    (y : ι → ℝ) : ℝ :=
  ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
    ((subsetLowerBound a lb ub I + d) /
        (upperCorner a lb ub o - lowerCorner a lb ub o)) *
      (y o - lowerCorner a lb ub o)

/-- Definitional equality for `reluCutBound`. -/
theorem reluCutBound_def (a lb ub : ι → ℝ) (d : ℝ) (I : Finset ι) (o : ι) (y : ι → ℝ) :
    reluCutBound a lb ub d I o y =
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
        ((subsetLowerBound a lb ub I + d) /
            (upperCorner a lb ub o - lowerCorner a lb ub o)) *
          (y o - lowerCorner a lb ub o) := rfl

/-- Polyhedral convex-hull predicate for the graph of `y ↦ relu (dotProduct a y + d)` over
`box lb ub`, incorporating box bounds, the two lower-envelope halfspaces, degenerate single-piece
regimes, and all `(I, o)` crossing upper-envelope cuts. -/
@[expose] def IsReLUHullPolytope (a lb ub : ι → ℝ) (d : ℝ) (y : ι → ℝ) (w : ℝ) : Prop :=
  y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
    (boxMax a lb ub + d ≤ 0 → w ≤ 0) ∧
    (0 ≤ boxMin a lb ub + d → w ≤ dotProduct a y + d) ∧
    ∀ I : Finset ι, ∀ o : ι, o ∉ I →
      0 ≤ subsetLowerBound a lb ub I + d →
      subsetLowerBound a lb ub (insert o I) + d < 0 →
      w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
        ((subsetLowerBound a lb ub I + d) /
            (upperCorner a lb ub o - lowerCorner a lb ub o)) *
          (y o - lowerCorner a lb ub o)

/-- Definitional equality for `IsReLUHullPolytope`. -/
theorem isReLUHullPolytope_def (a lb ub : ι → ℝ) (d : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsReLUHullPolytope a lb ub d y w =
      (y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        (boxMax a lb ub + d ≤ 0 → w ≤ 0) ∧
        (0 ≤ boxMin a lb ub + d → w ≤ dotProduct a y + d) ∧
        ∀ I : Finset ι, ∀ o : ι, o ∉ I →
          0 ≤ subsetLowerBound a lb ub I + d →
          subsetLowerBound a lb ub (insert o I) + d < 0 →
          w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
            ((subsetLowerBound a lb ub I + d) /
                (upperCorner a lb ub o - lowerCorner a lb ub o)) *
              (y o - lowerCorner a lb ub o)) := rfl

/-- Unfolding characterization of `IsReLUHullPolytope`. -/
theorem isReLUHullPolytope_iff (a lb ub : ι → ℝ) (d : ℝ) (y : ι → ℝ) (w : ℝ) :
    IsReLUHullPolytope a lb ub d y w ↔
      y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        (boxMax a lb ub + d ≤ 0 → w ≤ 0) ∧
        (0 ≤ boxMin a lb ub + d → w ≤ dotProduct a y + d) ∧
        ∀ I : Finset ι, ∀ o : ι, o ∉ I →
          0 ≤ subsetLowerBound a lb ub I + d →
          subsetLowerBound a lb ub (insert o I) + d < 0 →
          w ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
            ((subsetLowerBound a lb ub I + d) /
                (upperCorner a lb ub o - lowerCorner a lb ub o)) *
              (y o - lowerCorner a lb ub o) := Iff.rfl

private lemma reluCutBound_combo (a lb ub : ι → ℝ) (d : ℝ) (I : Finset ι) (o : ι)
    {y₁ y₂ : ι → ℝ} {s t : ℝ} (hst : s + t = 1) :
    reluCutBound a lb ub d I o (s • y₁ + t • y₂) =
      s * reluCutBound a lb ub d I o y₁ + t * reluCutBound a lb ub d I o y₂ := by
  simp only [reluCutBound_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i ∈ I, a i * (s * y₁ i + t * y₂ i - lowerCorner a lb ub i) =
      s * ∑ i ∈ I, a i * (y₁ i - lowerCorner a lb ub i) +
        t * ∑ i ∈ I, a i * (y₂ i - lowerCorner a lb ub i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : lowerCorner a lb ub i = (s + t) * lowerCorner a lb ub i := by rw [hst, one_mul]
    linarith [show a i * (s * y₁ i + t * y₂ i - (s + t) * lowerCorner a lb ub i) =
      s * (a i * (y₁ i - lowerCorner a lb ub i)) +
        t * (a i * (y₂ i - lowerCorner a lb ub i)) by ring,
      show a i * (s * y₁ i + t * y₂ i - lowerCorner a lb ub i) =
        a i * (s * y₁ i + t * y₂ i - (s + t) * lowerCorner a lb ub i) by rw [← hc]]
  rw [hsum]
  set m := (subsetLowerBound a lb ub I + d) / (upperCorner a lb ub o - lowerCorner a lb ub o)
  have hc : lowerCorner a lb ub o = (s + t) * lowerCorner a lb ub o := by rw [hst, one_mul]
  have hpiv : m * (s * y₁ o + t * y₂ o - lowerCorner a lb ub o) =
      s * (m * (y₁ o - lowerCorner a lb ub o)) + t * (m * (y₂ o - lowerCorner a lb ub o)) := by
    calc m * (s * y₁ o + t * y₂ o - lowerCorner a lb ub o)
        = m * (s * y₁ o + t * y₂ o - (s + t) * lowerCorner a lb ub o) := by rw [← hc]
      _ = s * (m * (y₁ o - lowerCorner a lb ub o)) +
            t * (m * (y₂ o - lowerCorner a lb ub o)) := by ring
  linarith

/-- Convexity of the polyhedral region `{p | IsReLUHullPolytope a lb ub d p.1 p.2}`. -/
theorem convex_isReLUHullPolytope (a lb ub : ι → ℝ) (d : ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | IsReLUHullPolytope a lb ub d p.1 p.2} := by
  intro ⟨y₁, w₁⟩ h₁ ⟨y₂, w₂⟩ h₂ s t hs ht hst
  simp only [Set.mem_ofPred_eq, isReLUHullPolytope_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hy₁, hw₁, hlo₁, hmax₁, hmin₁, hcut₁⟩
  rcases h₂ with ⟨hy₂, hw₂, hlo₂, hmax₂, hmin₂, hcut₂⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hd : d = (s + t) * d := by rw [hst, one_mul]
  refine ⟨convex_box lb ub hy₁ hy₂ hs ht hst, add_nonneg (mul_nonneg hs hw₁) (mul_nonneg ht hw₂),
    ?_, ?_, ?_, ?_⟩
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hlo₁ hs, mul_le_mul_of_nonneg_left hlo₂ ht]
  · intro hbm
    linarith [mul_nonpos_of_nonneg_of_nonpos hs (hmax₁ hbm),
      mul_nonpos_of_nonneg_of_nonpos ht (hmax₂ hbm)]
  · intro hbm
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hmin₁ hbm) hs,
      mul_le_mul_of_nonneg_left (hmin₂ hbm) ht]
  · intro I o ho hI hIo
    change s * w₁ + t * w₂ ≤ reluCutBound a lb ub d I o (s • y₁ + t • y₂)
    rw [reluCutBound_combo a lb ub d I o hst]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcut₁ I o ho hI hIo) hs)
      (mul_le_mul_of_nonneg_left (hcut₂ I o ho hI hIo) ht)

/-- Rewriting `reluCutBound` in normalized coordinates when `upperCorner ≠ lowerCorner` at `o`. -/
private lemma reluCutBound_eq_normCoord (a lb ub y : ι → ℝ) (d : ℝ) (I : Finset ι) {o : ι}
    (hne : upperCorner a lb ub o ≠ lowerCorner a lb ub o) :
    reluCutBound a lb ub d I o y =
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) +
        (subsetLowerBound a lb ub I + d) * normCoord a lb ub y o := by
  rw [reluCutBound_def, div_upperCorner_sub_lowerCorner_mul_eq a lb ub y hne]

/-- Soundness of every `(I, o)` crossing cut for `relu (dotProduct a y + d)` over `box lb ub`. -/
theorem relu_le_reluCutBound {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {d : ℝ}
    {I : Finset ι} {o : ι} (ho : o ∉ I)
    (hI : 0 ≤ subsetLowerBound a lb ub I + d)
    (hIo : subsetLowerBound a lb ub (insert o I) + d < 0) :
    relu (dotProduct a y + d) ≤ reluCutBound a lb ub d I o y := by
  obtain ⟨_, _, _, hne⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by linarith :
    subsetLowerBound a lb ub (insert o I) < subsetLowerBound a lb ub I)
  rw [reluCutBound_eq_normCoord a lb ub y d I hne, relu_le_iff]
  have hzo0 : 0 ≤ normCoord a lb ub y o := normCoord_nonneg a hy o
  have hzo1 : normCoord a lb ub y o ≤ 1 := normCoord_le_one a hy o
  refine ⟨?_, add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_sub_lowerCorner_nonneg a hy i)
    (mul_nonneg hI hzo0)⟩
  have hdecomp := dotProduct_eq_subsetLowerBound_add a lb ub y I
  have hoc : o ∈ Iᶜ := Finset.mem_compl.mpr ho
  have hsum_compl : ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) ≤
      a o * (y o - upperCorner a lb ub o) := by
    rw [← Finset.add_sum_erase Iᶜ _ hoc]
    have hrest : ∑ j ∈ Iᶜ.erase o, a j * (y j - upperCorner a lb ub j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_sub_upperCorner_nonpos a hy j
    linarith
  have hstep : a o * (upperCorner a lb ub o - lowerCorner a lb ub o) =
      subsetLowerBound a lb ub I - subsetLowerBound a lb ub (insert o I) :=
    (subsetLowerBound_sub_insert a lb ub ho).symm
  have hao_term : a o * (y o - upperCorner a lb ub o) =
      -(|a o| * (ub o - lb o) * (1 - normCoord a lb ub y o)) :=
    mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord a hy o
  have habs_step : |a o| * (ub o - lb o) =
      subsetLowerBound a lb ub I - subsetLowerBound a lb ub (insert o I) :=
    (subsetLowerBound_sub_insert_eq_abs a lb ub ho).symm
  have h1mz : 0 ≤ 1 - normCoord a lb ub y o := sub_nonneg.mpr hzo1
  have hgap : 0 ≤ (subsetLowerBound a lb ub I - subsetLowerBound a lb ub (insert o I) -
      (subsetLowerBound a lb ub I + d)) * (1 - normCoord a lb ub y o) :=
    mul_nonneg (by linarith) h1mz
  nlinarith

/-- Every point on the shifted ReLU graph over `box lb ub` satisfies `IsReLUHullPolytope`. -/
theorem isReLUHullPolytope_relu {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (d : ℝ) :
    IsReLUHullPolytope a lb ub d y (relu (dotProduct a y + d)) := by
  rw [isReLUHullPolytope_iff]
  refine ⟨hy, relu_nonneg _, le_relu _, ?_, ?_, ?_⟩
  · intro hmax
    rw [relu_of_nonpos (by linarith [dotProduct_le_boxMax a hy])]
  · intro hmin
    rw [relu_of_nonneg (by linarith [boxMin_le_dotProduct a hy])]
  · intro I o ho hI hIo
    exact relu_le_reluCutBound hy ho hI hIo

/-- Soundness of `IsReLUHullPolytope` on `graphOnBox a lb ub (fun t ↦ relu (t + d))`. -/
theorem graphOnBox_relu_subset_isReLUHullPolytope (a lb ub : ι → ℝ) (d : ℝ) :
    graphOnBox a lb ub (fun t ↦ relu (t + d)) ⊆
      {p | IsReLUHullPolytope a lb ub d p.1 p.2} := by
  rintro ⟨y, w⟩ hp
  rcases mem_graphOnBox.mp hp with ⟨hy, hw⟩
  dsimp only at hy hw
  rw [Set.mem_ofPred_eq, hw]
  exact isReLUHullPolytope_relu hy d

/-- Soundness: the convex hull of the shifted ReLU graph over `box lb ub` is contained in
`{p | IsReLUHullPolytope a lb ub d p.1 p.2}`. -/
theorem convexHull_graphOnBox_relu_subset_isReLUHullPolytope (a lb ub : ι → ℝ) (d : ℝ) :
    convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) ⊆
      {p | IsReLUHullPolytope a lb ub d p.1 p.2} :=
  convexHull_min (graphOnBox_relu_subset_isReLUHullPolytope a lb ub d)
    (convex_isReLUHullPolytope a lb ub d)

/-- Existence of a crossing index `k : Fin (Fintype.card ι)` along any bijection
`e : Fin (Fintype.card ι) ≃ ι` whenever `boxMin a lb ub + d < 0 < boxMax a lb ub + d`. -/
theorem exists_prefix_crossing_relu {a lb ub : ι → ℝ} {d : ℝ}
    (hmin : boxMin a lb ub + d < 0) (hmax : 0 < boxMax a lb ub + d)
    (e : Fin (Fintype.card ι) ≃ ι) :
    ∃ k : Fin (Fintype.card ι),
      0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d ∧
        subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0 := by
  let f : ℕ → ℝ := fun r ↦ subsetLowerBound a lb ub (prefixFinset e r) + d
  have hf0 : 0 ≤ f 0 := by
    simp only [f, prefixFinset_zero, subsetLowerBound_empty_eq_boxMax]; linarith
  have hfn : f (Fintype.card ι) < 0 := by
    simp only [f, prefixFinset_eq_univ e le_rfl, subsetLowerBound_univ]; exact hmin
  obtain ⟨r, _, hr, hge, hlt⟩ := exists_crossing_between (Nat.zero_le (Fintype.card ι)) hf0 hfn
  refine ⟨⟨r, hr⟩, hge, ?_⟩
  simpa only [f, prefixFinset_succ e ⟨r, hr⟩] using hlt

/-- Core convex-hull construction at an active-sorted crossing index `k`: the prefix cut value
`(y, reluCutBound a lb ub d (prefixFinset e k.val) (e k) y)` lies in the convex hull of the
shifted ReLU graph over `box lb ub`. -/
theorem prefix_crossing_relu_mem_convexHull {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) {d : ℝ}
    {e : Fin (Fintype.card ι) ≃ ι} (hs : IsActiveSorted a lb ub y e)
    {k : Fin (Fintype.card ι)}
    (hk0 : 0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d)
    (hk1 : subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0) :
    (y, reluCutBound a lb ub d (prefixFinset e k.val) (e k) y) ∈
      convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) := by
  set I := prefixFinset e k.val
  set o := e k
  obtain ⟨ho, hao, _, hneo⟩ := nondegenerate_of_subsetLowerBound_insert_lt (by linarith :
    subsetLowerBound a lb ub (insert o I) < subsetLowerBound a lb ub I)
  set τ := normCoord a lb ub y o
  have hτ0 : 0 ≤ τ := normCoord_nonneg a hy o
  have hτ1 : τ ≤ 1 := normCoord_le_one a hy o
  have hcut : reluCutBound a lb ub d I o y =
      ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) + (subsetLowerBound a lb ub I + d) * τ :=
    reluCutBound_eq_normCoord a lb ub y d I hneo
  have hI_le : ∀ i ∈ I, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ τ := by
    intro i hi hai hnei
    have h1 := normCoord_le_sortedThreshold_of_mem hy hs hi hai hnei
    have h2 : sortedThreshold a lb ub y e k.val ≤ sortedThreshold a lb ub y e (k.val + 1) :=
      sortedThreshold_mono hy hs (Nat.le_succ k.val)
    rw [sortedThreshold_succ_of_active a lb ub y e k hao hneo] at h2
    exact h1.trans h2
  have hIc_ge : ∀ j ∈ Iᶜ, a j ≠ 0 → upperCorner a lb ub j ≠ lowerCorner a lb ub j →
      τ ≤ normCoord a lb ub y j := by
    intro j hj haj hnej
    have hj_not : j ∉ prefixFinset e k.val := Finset.mem_compl.mp hj
    have h := sortedThreshold_succ_le_normCoord_of_notMem hy hs hj_not haj hnej
    rwa [sortedThreshold_succ_of_active a lb ub y e k hao hneo] at h
  have hIo_le : ∀ i ∈ insert o I, a i ≠ 0 → upperCorner a lb ub i ≠ lowerCorner a lb ub i →
      normCoord a lb ub y i ≤ τ := by
    intro i hi hai hnei
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact le_rfl
    · exact hI_le i hi' hai hnei
  rcases eq_or_lt_of_le hτ0 with hτ_zero | hτ_pos
  · -- Edge case `τ = 0`: `normCoord = 0` on active `insert o I`, giving
    -- `dotProduct a y + d ≤ subsetLowerBound a lb ub (insert o I) + d < 0`
    have hτ_eq : τ = 0 := hτ_zero.symm
    have hsum_I : ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy i]
      by_cases hai : a i = 0
      · simp [hai]
      · by_cases hnei : upperCorner a lb ub i = lowerCorner a lb ub i
        · rw [(upperCorner_eq_lowerCorner_iff a lb ub i).mp hnei]; simp
        · have hz0 : normCoord a lb ub y i = 0 :=
            le_antisymm ((hI_le i hi hai hnei).trans hτ_eq.le) (normCoord_nonneg a hy i)
          rw [hz0, mul_zero]
    have hsum_Io : ∑ i ∈ insert o I, a i * (y i - lowerCorner a lb ub i) = 0 := by
      have ho_zero : a o * (y o - lowerCorner a lb ub o) = 0 := by
        rw [mul_sub_lowerCorner_eq_abs_mul_normCoord a hy o]
        change |a o| * (ub o - lb o) * τ = 0
        rw [hτ_eq, mul_zero]
      rw [Finset.sum_insert ho, ho_zero, hsum_I, add_zero]
    have hdot_le : dotProduct a y ≤ subsetLowerBound a lb ub (insert o I) := by
      rw [dotProduct_eq_subsetLowerBound_add a lb ub y (insert o I), hsum_Io, add_zero]
      have hcompl : ∑ j ∈ (insert o I)ᶜ, a j * (y j - upperCorner a lb ub j) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_sub_upperCorner_nonpos a hy j
      linarith
    have hw_eq : reluCutBound a lb ub d I o y = relu (dotProduct a y + d) := by
      rw [hcut, hsum_I, hτ_eq, mul_zero, add_zero, relu_of_nonpos (by linarith)]
    rw [hw_eq]
    exact subset_convexHull ℝ _ ⟨hy, rfl⟩
  · rcases eq_or_lt_of_le hτ1 with hτ_one | hτ_lt_one
    · -- Edge case `τ = 1`: `normCoord = 1` on active `Iᶜ`, so `0 ≤ L(I) + d ≤ aᵀ y + d`
      have hsum_Ic : ∑ j ∈ Iᶜ, a j * (y j - upperCorner a lb ub j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [mul_sub_upperCorner_eq_neg_abs_mul_one_sub_normCoord a hy j]
        by_cases haj : a j = 0
        · simp [haj]
        · by_cases hnej : upperCorner a lb ub j = lowerCorner a lb ub j
          · rw [(upperCorner_eq_lowerCorner_iff a lb ub j).mp hnej]; simp
          · have hz1 : normCoord a lb ub y j = 1 :=
              le_antisymm (normCoord_le_one a hy j) (hτ_one ▸ hIc_ge j hj haj hnej)
            rw [hz1, sub_self, mul_zero, neg_zero]
      have hdot_eq : dotProduct a y =
          subsetLowerBound a lb ub I + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) := by
        rw [dotProduct_eq_subsetLowerBound_add a lb ub y I, hsum_Ic, add_zero]
      have hdot_nonneg : 0 ≤ dotProduct a y + d := by
        have hsum_nn : 0 ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) :=
          Finset.sum_nonneg fun i _ ↦ mul_sub_lowerCorner_nonneg a hy i
        rw [hdot_eq]; linarith
      have hw_eq : reluCutBound a lb ub d I o y = relu (dotProduct a y + d) := by
        rw [hcut, hτ_one, mul_one, relu_of_nonneg hdot_nonneg, hdot_eq]; ring
      rw [hw_eq]
      exact subset_convexHull ℝ _ ⟨hy, rfl⟩
    · -- Interior case `0 < τ < 1`: universal two-point split `(lowerSplit, upperSplit)`
      set y₀ := lowerSplit a lb ub y τ
      set y₁ := upperSplit a lb ub y τ
      have hy₀ : y₀ ∈ box lb ub := lowerSplit_mem_box hy hτ_lt_one
      have hy₁ : y₁ ∈ box lb ub := upperSplit_mem_box hy hτ_pos
      have hy_comb : (1 - τ) • y₀ + τ • y₁ = y :=
        convex_combo_lowerSplit_upperSplit a lb ub y hτ_pos hτ_lt_one
      have hy₀_dot : dotProduct a y₀ + d < 0 := by
        linarith [dotProduct_lowerSplit_le_subsetLowerBound a hy hτ_lt_one hIo_le]
      have hy₁_mul : τ * dotProduct a y₁ =
          τ * subsetLowerBound a lb ub I + ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) :=
        mul_dotProduct_upperSplit_of_split a hy hτ_pos hI_le hIc_ge
      have hy₁_nonneg : 0 ≤ dotProduct a y₁ + d := by
        have hmul_nonneg : 0 ≤ τ * (dotProduct a y₁ + d) := by
          have hsum_nonneg : 0 ≤ ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) :=
            Finset.sum_nonneg fun i _ ↦ mul_sub_lowerCorner_nonneg a hy i
          have h1 : τ * (dotProduct a y₁ + d) =
              τ * (subsetLowerBound a lb ub I + d) +
                ∑ i ∈ I, a i * (y i - lowerCorner a lb ub i) := by linarith
          rw [h1]
          exact add_nonneg (mul_nonneg hτ_pos.le hk0) hsum_nonneg
        exact nonneg_of_mul_nonneg_right hmul_nonneg hτ_pos
      refine mem_convexHull_graphOnBox_of_split hy₀ hy₁ hτ_pos.le hτ_lt_one.le hy_comb ?_
      rw [relu_of_nonpos hy₀_dot.le, mul_zero, zero_add, relu_of_nonneg hy₁_nonneg, hcut]
      linarith

/-- Completeness at a given active-sorted crossing cut: if `(y, w)` satisfies `y ∈ box lb ub`,
`0 ≤ w`, `dotProduct a y + d ≤ w`, and `w ≤ reluCutBound a lb ub d (prefixFinset e k.val) (e k) y`
at an active-sorted crossing index `k`, then `(y, w)` belongs to the convex hull of the shifted
ReLU graph over `box lb ub`. -/
private lemma mem_convexHull_relu_of_prefix_cut {a lb ub y : ι → ℝ} {d w : ℝ}
    (hy : y ∈ box lb ub) (hw0 : 0 ≤ w) (hw_aff : dotProduct a y + d ≤ w)
    {e : Fin (Fintype.card ι) ≃ ι} (hs : IsActiveSorted a lb ub y e)
    {k : Fin (Fintype.card ι)}
    (hk0 : 0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d)
    (hk1 : subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0)
    (hw_cut : w ≤ reluCutBound a lb ub d (prefixFinset e k.val) (e k) y) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) := by
  have hlo : (y, relu (dotProduct a y + d)) ∈
      convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) :=
    subset_convexHull ℝ _ ⟨hy, rfl⟩
  have hhi := prefix_crossing_relu_mem_convexHull hy hs hk0 hk1
  exact mem_convexHull_graphOnBox_of_between hlo hhi (relu_le_iff.mpr ⟨hw_aff, hw0⟩) hw_cut

/-- Completeness: every point in `{p | IsReLUHullPolytope a lb ub d p.1 p.2}` lies in the convex
hull of `graphOnBox a lb ub (fun t ↦ relu (t + d))`. -/
theorem isReLUHullPolytope_subset_convexHull_graphOnBox_relu (a lb ub : ι → ℝ) (d : ℝ) :
    {p | IsReLUHullPolytope a lb ub d p.1 p.2} ⊆
      convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) := by
  rintro ⟨y, w⟩ hp
  rw [Set.mem_ofPred_eq, isReLUHullPolytope_iff] at hp
  rcases hp with ⟨hy, hw0, hw_aff, hmax, hmin, hcuts⟩
  by_cases hbmax : boxMax a lb ub + d ≤ 0
  · have hw_eq : w = relu (dotProduct a y + d) := by
      rw [relu_of_nonpos (by linarith [dotProduct_le_boxMax a hy])]
      exact le_antisymm (hmax hbmax) hw0
    rw [hw_eq]; exact subset_convexHull ℝ _ ⟨hy, rfl⟩
  · by_cases hbmin : 0 ≤ boxMin a lb ub + d
    · have hw_eq : w = relu (dotProduct a y + d) := by
        rw [relu_of_nonneg (by linarith [boxMin_le_dotProduct a hy])]
        exact le_antisymm (hmin hbmin) hw_aff
      rw [hw_eq]; exact subset_convexHull ℝ _ ⟨hy, rfl⟩
    · obtain ⟨e, hm⟩ := exists_equiv_monotone_normCoord a lb ub y
      obtain ⟨k, hk0, hk1⟩ := exists_prefix_crossing_relu (not_le.mp hbmin) (not_le.mp hbmax) e
      exact mem_convexHull_relu_of_prefix_cut hy hw0 hw_aff (isActiveSorted_of_monotone hm)
        hk0 hk1 (hcuts (prefixFinset e k.val) (e k) (apply_notMem_prefixFinset e k) hk0 hk1)

/-- Exact halfspace characterization of the convex hull of the shifted ReLU graph on a box:
`(y, w)` belongs to `convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d)))` if and only if
`IsReLUHullPolytope a lb ub d y w` holds. -/
theorem mem_convexHull_graphOnBox_relu_iff (a lb ub : ι → ℝ) (d : ℝ) (y : ι → ℝ) (w : ℝ) :
    (y, w) ∈ convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) ↔
      IsReLUHullPolytope a lb ub d y w :=
  ⟨fun h ↦ convexHull_graphOnBox_relu_subset_isReLUHullPolytope a lb ub d h,
    fun h ↦ isReLUHullPolytope_subset_convexHull_graphOnBox_relu a lb ub d h⟩

end ReLUHull

/-! ### Active-sorted prefix separation for shifted ReLU -/

section SortedSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sorted-prefix separation equivalence along an active-sorted crossing index `k`: for any
`y ∈ box lb ub` and active-sorted bijection `e`, if `k` satisfies
`0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d` and
`subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0` (which automatically
occurs whenever `boxMin a lb ub + d < 0 < boxMax a lb ub + d`), then the single prefix cut
`(prefixFinset e k.val, e k)` (together with `0 ≤ w` and `dotProduct a y + d ≤ w`) is necessary
and sufficient for all exponentially many `(I, o)` inequalities of `IsReLUHullPolytope`. -/
theorem isReLUHullPolytope_iff_prefix_cut {a lb ub y : ι → ℝ} {d w : ℝ} (hy : y ∈ box lb ub)
    {e : Fin (Fintype.card ι) ≃ ι} (hs : IsActiveSorted a lb ub y e)
    {k : Fin (Fintype.card ι)}
    (hk0 : 0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d)
    (hk1 : subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0) :
    IsReLUHullPolytope a lb ub d y w ↔
      0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        w ≤ ∑ i ∈ prefixFinset e k.val, a i * (y i - lowerCorner a lb ub i) +
          ((subsetLowerBound a lb ub (prefixFinset e k.val) + d) /
              (upperCorner a lb ub (e k) - lowerCorner a lb ub (e k))) *
            (y (e k) - lowerCorner a lb ub (e k)) := by
  constructor
  · intro h
    rw [isReLUHullPolytope_iff] at h
    rcases h with ⟨_, hw0, hw_aff, _, _, hcuts⟩
    exact ⟨hw0, hw_aff,
      hcuts (prefixFinset e k.val) (e k) (apply_notMem_prefixFinset e k) hk0 hk1⟩
  · rintro ⟨hw0, hw_aff, hw_cut⟩
    have hmem := mem_convexHull_relu_of_prefix_cut hy hw0 hw_aff hs hk0 hk1 hw_cut
    exact convexHull_graphOnBox_relu_subset_isReLUHullPolytope a lb ub d hmem

/-- Polynomial-size prefix polytope description along a bijection `e : Fin (Fintype.card ι) ≃ ι`,
checking only the linear lower bounds, the two degenerate regime bounds, and the prefix cuts
`(prefixFinset e k.val, e k)` for `k : Fin (Fintype.card ι)`. -/
@[expose] def IsReLUPrefixPolytope (a lb ub : ι → ℝ) (d : ℝ) (e : Fin (Fintype.card ι) ≃ ι)
    (y : ι → ℝ) (w : ℝ) : Prop :=
  y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
    (boxMax a lb ub + d ≤ 0 → w ≤ 0) ∧
    (0 ≤ boxMin a lb ub + d → w ≤ dotProduct a y + d) ∧
    ∀ k : Fin (Fintype.card ι),
      0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d →
      subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0 →
      w ≤ ∑ i ∈ prefixFinset e k.val, a i * (y i - lowerCorner a lb ub i) +
        ((subsetLowerBound a lb ub (prefixFinset e k.val) + d) /
            (upperCorner a lb ub (e k) - lowerCorner a lb ub (e k))) *
          (y (e k) - lowerCorner a lb ub (e k))

/-- Definitional equality for `IsReLUPrefixPolytope`. -/
theorem isReLUPrefixPolytope_def (a lb ub : ι → ℝ) (d : ℝ) (e : Fin (Fintype.card ι) ≃ ι)
    (y : ι → ℝ) (w : ℝ) :
    IsReLUPrefixPolytope a lb ub d e y w =
      (y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        (boxMax a lb ub + d ≤ 0 → w ≤ 0) ∧
        (0 ≤ boxMin a lb ub + d → w ≤ dotProduct a y + d) ∧
        ∀ k : Fin (Fintype.card ι),
          0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d →
          subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0 →
          w ≤ ∑ i ∈ prefixFinset e k.val, a i * (y i - lowerCorner a lb ub i) +
            ((subsetLowerBound a lb ub (prefixFinset e k.val) + d) /
                (upperCorner a lb ub (e k) - lowerCorner a lb ub (e k))) *
              (y (e k) - lowerCorner a lb ub (e k))) := rfl

/-- Unfolding characterization of `IsReLUPrefixPolytope`. -/
theorem isReLUPrefixPolytope_iff (a lb ub : ι → ℝ) (d : ℝ) (e : Fin (Fintype.card ι) ≃ ι)
    (y : ι → ℝ) (w : ℝ) :
    IsReLUPrefixPolytope a lb ub d e y w ↔
      y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        (boxMax a lb ub + d ≤ 0 → w ≤ 0) ∧
        (0 ≤ boxMin a lb ub + d → w ≤ dotProduct a y + d) ∧
        ∀ k : Fin (Fintype.card ι),
          0 ≤ subsetLowerBound a lb ub (prefixFinset e k.val) + d →
          subsetLowerBound a lb ub (insert (e k) (prefixFinset e k.val)) + d < 0 →
          w ≤ ∑ i ∈ prefixFinset e k.val, a i * (y i - lowerCorner a lb ub i) +
            ((subsetLowerBound a lb ub (prefixFinset e k.val) + d) /
                (upperCorner a lb ub (e k) - lowerCorner a lb ub (e k))) *
              (y (e k) - lowerCorner a lb ub (e k)) := Iff.rfl

/-- Unconditional equivalence across all regimes between `IsReLUHullPolytope` and
`IsReLUPrefixPolytope` along any active-sorted bijection `e`. -/
theorem isReLUHullPolytope_iff_isReLUPrefixPolytope {a lb ub y : ι → ℝ} {d w : ℝ}
    {e : Fin (Fintype.card ι) ≃ ι} (hs : IsActiveSorted a lb ub y e) :
    IsReLUHullPolytope a lb ub d y w ↔ IsReLUPrefixPolytope a lb ub d e y w := by
  constructor
  · intro h
    rw [isReLUHullPolytope_iff] at h
    rcases h with ⟨hy, hw0, hw_aff, hmax, hmin, hcuts⟩
    exact ⟨hy, hw0, hw_aff, hmax, hmin,
      fun k hk0 hk1 ↦ hcuts (prefixFinset e k.val) (e k) (apply_notMem_prefixFinset e k) hk0 hk1⟩
  · intro h
    rw [isReLUPrefixPolytope_iff] at h
    rcases h with ⟨hy, hw0, hw_aff, hmax, hmin, hpref⟩
    by_cases hbmax : boxMax a lb ub + d ≤ 0
    · have hw_eq : w = relu (dotProduct a y + d) := by
        rw [relu_of_nonpos (by linarith [dotProduct_le_boxMax a hy])]
        exact le_antisymm (hmax hbmax) hw0
      rw [hw_eq]; exact isReLUHullPolytope_relu hy d
    · by_cases hbmin : 0 ≤ boxMin a lb ub + d
      · have hw_eq : w = relu (dotProduct a y + d) := by
          rw [relu_of_nonneg (by linarith [boxMin_le_dotProduct a hy])]
          exact le_antisymm (hmin hbmin) hw_aff
        rw [hw_eq]; exact isReLUHullPolytope_relu hy d
      · obtain ⟨k, hk0, hk1⟩ := exists_prefix_crossing_relu (not_le.mp hbmin) (not_le.mp hbmax) e
        exact (isReLUHullPolytope_iff_prefix_cut hy hs hk0 hk1).mpr
          ⟨hw0, hw_aff, hpref k hk0 hk1⟩

end SortedSeparation

/-! ### Binary Big-$M$ exactness for shifted ReLU -/

section ReLUBigM

variable {ι : Type*} [Fintype ι]

/-- Binary Big-$M$ mixed-integer linear system for `w = relu (dotProduct a y + d)` with lower bound
`mLo` and upper bound `mHi` on `dotProduct a y + d`. -/
@[expose] def IsReLUBigM (a : ι → ℝ) (d mLo mHi : ℝ) (y : ι → ℝ) (w ω : ℝ) : Prop :=
  (ω = 0 ∨ ω = 1) ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
    w ≤ dotProduct a y + d - mLo * (1 - ω) ∧ w ≤ mHi * ω

/-- Definitional equality for `IsReLUBigM`. -/
theorem isReLUBigM_def (a : ι → ℝ) (d mLo mHi : ℝ) (y : ι → ℝ) (w ω : ℝ) :
    IsReLUBigM a d mLo mHi y w ω =
      ((ω = 0 ∨ ω = 1) ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        w ≤ dotProduct a y + d - mLo * (1 - ω) ∧ w ≤ mHi * ω) := rfl

@[simp, grind =]
theorem isReLUBigM_iff (a : ι → ℝ) (d mLo mHi : ℝ) (y : ι → ℝ) (w ω : ℝ) :
    IsReLUBigM a d mLo mHi y w ω ↔
      (ω = 0 ∨ ω = 1) ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
        w ≤ dotProduct a y + d - mLo * (1 - ω) ∧ w ≤ mHi * ω := Iff.rfl

/-- Soundness of `IsReLUBigM`: any solution `(w, ω)` forces `w = relu (dotProduct a y + d)`
without needing external bound hypotheses on `mLo` or `mHi`. -/
theorem IsReLUBigM.eq_relu {a : ι → ℝ} {d mLo mHi : ℝ} {y : ι → ℝ} {w ω : ℝ}
    (h : IsReLUBigM a d mLo mHi y w ω) :
    w = relu (dotProduct a y + d) := by
  rcases h with ⟨hω, hw0, hw_aff, hw_lo, hw_hi⟩
  rcases hω with rfl | rfl
  · have hw_zero : w = 0 := le_antisymm (by simpa using hw_hi) hw0
    rw [hw_zero, eq_comm]
    exact relu_of_nonpos (by linarith)
  · have hw_eq : w = dotProduct a y + d := le_antisymm (by simpa using hw_lo) hw_aff
    rw [hw_eq, eq_comm]
    exact relu_of_nonneg (by linarith)

/-- Canonical binary witness construction for `IsReLUBigM` whenever
`mLo ≤ dotProduct a y + d ≤ mHi`. -/
theorem isReLUBigM_of_bounds {a : ι → ℝ} {d mLo mHi : ℝ} {y : ι → ℝ}
    (hLo : mLo ≤ dotProduct a y + d) (hHi : dotProduct a y + d ≤ mHi) :
    ∃ ω : ℝ, IsReLUBigM a d mLo mHi y (relu (dotProduct a y + d)) ω := by
  rcases le_total (dotProduct a y + d) 0 with hneg | hpos
  · refine ⟨0, Or.inl rfl, relu_nonneg _, le_relu _, ?_, ?_⟩
    · rw [relu_of_nonpos hneg]; linarith
    · rw [relu_of_nonpos hneg, mul_zero]
  · refine ⟨1, Or.inr rfl, relu_nonneg _, le_relu _, ?_, ?_⟩
    · rw [relu_of_nonneg hpos]; linarith
    · rw [relu_of_nonneg hpos, mul_one]; exact hHi

/-- Exactness of the binary Big-$M$ formulation for shifted ReLU: whenever
`mLo ≤ dotProduct a y + d ≤ mHi`, there exists `ω` satisfying `IsReLUBigM a d mLo mHi y w ω` if
and only if `w = relu (dotProduct a y + d)`. -/
theorem exists_isReLUBigM_iff {a : ι → ℝ} {d mLo mHi : ℝ} {y : ι → ℝ} {w : ℝ}
    (hLo : mLo ≤ dotProduct a y + d) (hHi : dotProduct a y + d ≤ mHi) :
    (∃ ω, IsReLUBigM a d mLo mHi y w ω) ↔ w = relu (dotProduct a y + d) := by
  constructor
  · rintro ⟨ω, hω⟩; exact hω.eq_relu
  · rintro rfl; exact isReLUBigM_of_bounds hLo hHi

section ReLUBigMBox

variable [DecidableEq ι]

/-- Box-bound specialization of `exists_isReLUBigM_iff` with `mLo = boxMin a lb ub + d` and
`mHi = boxMax a lb ub + d` for `y ∈ box lb ub`. -/
theorem exists_isReLUBigM_box_iff {a lb ub y : ι → ℝ} (hy : y ∈ box lb ub) (d w : ℝ) :
    (∃ ω, IsReLUBigM a d (boxMin a lb ub + d) (boxMax a lb ub + d) y w ω) ↔
      w = relu (dotProduct a y + d) :=
  exists_isReLUBigM_iff (by linarith [boxMin_le_dotProduct a hy])
    (by linarith [dotProduct_le_boxMax a hy])

end ReLUBigMBox

end ReLUBigM

/-! ### Concrete two-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` interior convex-hull witness on `[-1, 1]^2` with `a = (1, 1)` and `d = 0`:
at `y = (0, 0)`, the value `w = 1 / 2` lies strictly above `relu (dotProduct a y) = 0` yet belongs
to `convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + 0)))`. -/
theorem relu_hull_interior_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let lb : Fin 2 → ℝ := ![-1, -1]
    let ub : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![0, 0]
    y ∈ box lb ub ∧
      relu (dotProduct a y + 0) < (1 / 2 : ℝ) ∧
      (y, (1 / 2 : ℝ)) ∈ convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + 0))) := by
  intro a lb ub y
  have hy : y ∈ box lb ub := by
    intro i; fin_cases i <;> norm_num [y, lb, ub]
  have hdot : dotProduct a y = 0 := by
    simp [dotProduct, Fin.sum_univ_two, a, y]
  have hlt : relu (dotProduct a y + 0) < (1 / 2 : ℝ) := by
    rw [hdot, add_zero, relu_zero]; norm_num
  have hmem : (y, (1 / 2 : ℝ)) ∈ convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + 0))) := by
    let y₀ : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
    let y₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hy₀ : y₀ ∈ box lb ub := by intro i; fin_cases i <;> norm_num [y₀, lb, ub]
    have hy₁ : y₁ ∈ box lb ub := by intro i; fin_cases i <;> norm_num [y₁, lb, ub]
    have hcomb : (1 - (1 / 2 : ℝ)) • y₀ + (1 / 2 : ℝ) • y₁ = y := by
      ext i; fin_cases i <;> norm_num [y₀, y₁, y]
    have hdot₀ : dotProduct a y₀ + 0 = -1 := by
      simp only [dotProduct, Fin.sum_univ_two, a, y₀]; norm_num
    have hdot₁ : dotProduct a y₁ + 0 = 1 := by
      simp only [dotProduct, Fin.sum_univ_two, a, y₁]; norm_num
    refine mem_convexHull_graphOnBox_of_split hy₀ hy₁ (by norm_num) (by norm_num) hcomb ?_
    rw [hdot₀, hdot₁, relu_of_nonpos (by norm_num), relu_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hy, hlt, hmem⟩

/-- Sharpness of the multivariate `(I, o)` cuts on `Fin 2`: on `[0, 1]^2` with `a = (1, 1)` and
`d = -1`, at `y = (1, 0)` the value `w = 1 / 2` satisfies the scalar two-branch triangle
relaxation `0 ≤ w`, `dotProduct a y + d ≤ w`, and
`w ≤ ((boxMax a lb ub + d) / (boxMax a lb ub - boxMin a lb ub)) *`
`(dotProduct a y - boxMin a lb ub)`,
yet violates the `(I, o) = ({1}, 0)` cut (`w ≤ 0`) and therefore lies outside
`convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d)))`. -/
theorem relu_triangle_relaxation_not_hull_witness :
    let a : Fin 2 → ℝ := ![1, 1]
    let lb : Fin 2 → ℝ := ![0, 0]
    let ub : Fin 2 → ℝ := ![1, 1]
    let d : ℝ := -1
    let y : Fin 2 → ℝ := ![1, 0]
    let w : ℝ := 1 / 2
    y ∈ box lb ub ∧ 0 ≤ w ∧ dotProduct a y + d ≤ w ∧
      w ≤ ((boxMax a lb ub + d) / (boxMax a lb ub - boxMin a lb ub)) *
        (dotProduct a y - boxMin a lb ub) ∧
      (y, w) ∉ convexHull ℝ (graphOnBox a lb ub (fun t ↦ relu (t + d))) := by
  intro a lb ub d y w
  have hy : y ∈ box lb ub := by intro i; fin_cases i <;> norm_num [y, lb, ub]
  have hlc0 : lowerCorner a lb ub 0 = 0 := by
    rw [lowerCorner_of_nonneg _ _ (by norm_num [a])]; rfl
  have hlc1 : lowerCorner a lb ub 1 = 0 := by
    rw [lowerCorner_of_nonneg _ _ (by norm_num [a])]; rfl
  have huc0 : upperCorner a lb ub 0 = 1 := by
    rw [upperCorner_of_nonneg _ _ (by norm_num [a])]; rfl
  have huc1 : upperCorner a lb ub 1 = 1 := by
    rw [upperCorner_of_nonneg _ _ (by norm_num [a])]; rfl
  have hbmin : boxMin a lb ub = 0 := by
    rw [boxMin_eq_sum, Fin.sum_univ_two, hlc0, hlc1]; norm_num [a]
  have hbmax : boxMax a lb ub = 2 := by
    rw [boxMax_eq_sum, Fin.sum_univ_two, huc0, huc1]; norm_num [a]
  have hdot : dotProduct a y = 1 := by
    simp [dotProduct, Fin.sum_univ_two, a, y]
  refine ⟨hy, by norm_num [w], by rw [hdot]; norm_num [d, w],
    by rw [hbmin, hbmax, hdot]; norm_num [d, w], ?_⟩
  rw [mem_convexHull_graphOnBox_relu_iff]
  intro hhull
  rw [isReLUHullPolytope_iff] at hhull
  rcases hhull with ⟨_, _, _, _, _, hcuts⟩
  have hI : subsetLowerBound a lb ub ({1} : Finset (Fin 2)) = 1 := by
    have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [subsetLowerBound_def, hc, Finset.sum_singleton, Finset.sum_singleton, hlc1, huc0]
    norm_num [a]
  have hIo : subsetLowerBound a lb ub (insert (0 : Fin 2) ({1} : Finset (Fin 2))) = 0 := by
    have huniv : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
    rw [huniv, subsetLowerBound_univ, hbmin]
  have hcut := hcuts ({1} : Finset (Fin 2)) 0 (by decide) (by rw [hI]; norm_num [d])
    (by rw [hIo]; norm_num [d])
  rw [Finset.sum_singleton, hI, hlc1, hlc0, huc0] at hcut
  norm_num [a, y, d, w] at hcut

/-- Concrete `Fin 2` Big-$M$ witness across both inactive (`ω = 0`) and active (`ω = 1`) regimes,
together with infeasibility when `dotProduct a y + d` exceeds `mHi`. -/
theorem relu_bigM_regimes_witness :
    let a : Fin 2 → ℝ := ![1, -1]
    let d : ℝ := 0
    IsReLUBigM a d (-2) 2 ![-1, 1] 0 0 ∧
      IsReLUBigM a d (-2) 2 ![1, -1] 2 1 ∧
      ¬ ∃ ω, IsReLUBigM a d (-2) 1 ![1, -1] 2 ω := by
  intro a d
  refine ⟨?_, ?_, ?_⟩
  · rw [isReLUBigM_iff]; simp only [dotProduct, Fin.sum_univ_two, a, d]; norm_num
  · rw [isReLUBigM_iff]; simp only [dotProduct, Fin.sum_univ_two, a, d]; norm_num
  · rintro ⟨ω, hω⟩
    rw [isReLUBigM_iff] at hω
    rcases hω with ⟨rfl | rfl, _, _, _, hhi⟩ <;> norm_num at hhi

end Witnesses

end Optimization
