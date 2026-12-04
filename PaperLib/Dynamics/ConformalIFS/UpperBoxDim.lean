module

public import PaperLib.Dynamics.ConformalIFS.CylinderPoint
public import PaperLib.Dynamics.ConformalIFS.HausdorffDim

/-!
# Upper Box Dimension of Conformal IFS Limit Sets

Upper box-counting dimension bounds and the Mauldin--Urbański / Banaji reduction formula for
countable conformal iterated function systems (CIFSs) on finite-dimensional real inner product
spaces.

## Main declarations

- `Dynamics.IsConformalIFS.upperBoxDim_limitSet_le_of_tsum_derivSupNorm_lt_top`: upper box
  dimension covering bound from word-sum convergence and a branch point set.
- `Dynamics.IsConformalIFS.upperBoxDim_limitSet_le_of_cifsPressure_lt_zero`: pressure form of the
  covering bound via `cifsPressure_lt_zero_iff_summable_word`.
- `Dynamics.IsConformalIFS.upperBoxDim_branchPointSet_le_limitSet`: lower bound
  `upperBoxDim P ≤ upperBoxDim h.limitSet` for any branch point set `P`.
- `Dynamics.IsConformalIFS.upperBoxDim_limitSet_eq_max_of_forall_lt`,
  `Dynamics.IsConformalIFS.upperBoxDim_limitSet_eq_max_dimH_upperBoxDim`: Mauldin--Urbański /
  Banaji formula `upperBoxDim h.limitSet = max (dimH h.limitSet) (upperBoxDim P)`.
- `Dynamics.upperBoxDim_cantor_limitSet_le`, `Dynamics.upperBoxDim_cantor_limitSet_eq`:
  non-vacuity witnesses on the middle-thirds Cantor CIFS.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

section Helpers

private lemma exists_set_encard_eq_externalCoveringNumber {E : Type*} [PseudoMetricSpace E]
    {ε : ℝ≥0} {A : Set E} (h : externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set E, C.Finite ∧ IsCover ε A C ∧ C.encard = externalCoveringNumber ε A := by
  simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
    not_infinite] at h
  obtain ⟨C', hC'_cov, hC'_fin⟩ := h
  have : Nonempty {s : Set E // IsCover ε A s} := ⟨C', hC'_cov⟩
  obtain ⟨C, hC⟩ :=
    ENat.exists_eq_iInf (fun C : {s : Set E // IsCover ε A s} ↦ (C : Set E).encard)
  refine ⟨C, Set.encard_lt_top_iff.mp ?_, C.2, by rw [hC]; simp_rw [iInf_subtype]; rfl⟩
  simpa only [hC, iInf_lt_top, encard_lt_top_iff, Subtype.exists, exists_prop] using
    ⟨C', hC'_cov, hC'_fin⟩

private lemma isCover_biUnion_externalCoveringNumber_le {E α : Type*} [PseudoMetricSpace E]
    [DecidableEq E] {r : ℝ≥0} {A : Set E} (F : Finset α) (B : α → Finset E) {K : ℕ}
    (hB : ∀ a ∈ F, (B a).card ≤ K)
    (hcov : A ⊆ ⋃ z ∈ (F.biUnion B : Finset E), closedBall z r) :
    externalCoveringNumber r A ≤ (K : ℕ∞) * (F.card : ℕ∞) := by
  refine (isCover_iff_subset_iUnion_closedBall.mpr hcov).externalCoveringNumber_le_encard.trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul F (fun a ↦ (B a).card) K hB).trans_eq
      (by rw [smul_eq_mul, mul_comm])))

private lemma externalCoveringNumber_union_le {E : Type*} [PseudoMetricSpace E] (ε : ℝ≥0)
    (A B : Set E) : externalCoveringNumber ε (A ∪ B) ≤
      externalCoveringNumber ε A + externalCoveringNumber ε B := by
  by_cases hA : externalCoveringNumber ε A = ⊤; · simp [hA]
  by_cases hB : externalCoveringNumber ε B = ⊤; · simp [hB]
  obtain ⟨C₁, _, hC₁, hc₁⟩ := exists_set_encard_eq_externalCoveringNumber hA
  obtain ⟨C₂, _, hC₂, hc₂⟩ := exists_set_encard_eq_externalCoveringNumber hB
  have hU : IsCover ε (A ∪ B) (C₁ ∪ C₂) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hC₁ hC₂ ⊢
    rw [biUnion_union]; exact union_subset_union hC₁ hC₂
  exact hU.externalCoveringNumber_le_encard.trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

private lemma externalCoveringNumber_biUnion_finset_le {E ι : Type*} [PseudoMetricSpace E]
    (ε : ℝ≥0) (F : Finset ι) (S : ι → Set E) :
    externalCoveringNumber ε (⋃ i ∈ F, S i) ≤
      ∑ i ∈ F, externalCoveringNumber ε (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (externalCoveringNumber_union_le ε _ _).trans (add_le_add le_rfl ih)

private lemma exists_finset_cover_closedBall_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : ℝ} (hL : 0 ≤ L) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (c : E) {r : ℝ≥0}, 0 < r →
      ∃ B : Finset E, B.card ≤ K ∧
        closedBall c (L * (r : ℝ)) ⊆ ⋃ y ∈ B, closedBall y r := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((1 + 2 * L) ^ Module.finrank ℝ E)
  refine ⟨max 1 K₀, le_max_left _ _, fun c {r} hr ↦ ?_⟩
  obtain ⟨B, _, hB_cov, hB_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (A := closedBall c (L * (r : ℝ))) (x := c) (r := Real.toNNReal L * r) (ε := r) hr.ne'
    (by rw [NNReal.coe_mul, Real.coe_toNNReal _ hL])
  have h1 : (1 + 2 * ((Real.toNNReal L * r : ℝ≥0) : ℝ) / (r : ℝ)) ^ Module.finrank ℝ E =
      (1 + 2 * L) ^ Module.finrank ℝ E := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hL]; congr 1; field_simp [(NNReal.coe_pos.mpr hr).ne']
  rw [isCover_iff_subset_iUnion_closedBall] at hB_cov
  exact ⟨B, Nat.cast_le.mp ((hB_card.trans (h1 ▸ hK₀.le)).trans (Nat.cast_le.mpr
    (le_max_right _ _))), hB_cov⟩

end Helpers

/-! ### Section 1: Upper Box Dimension Covering Bound -/

section UpperBoxDimBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma upperBoxDim_limitSet_cluster_le (h : IsConformalIFS S X V)
    {P : Set E} (hP : IsBranchPointSet S X P) {s t C_P : ℝ≥0} {K_bdp D_dist D_diam : ℝ}
    (hts : t ≤ s) (hCP : HasBoxScaling C_P t P) (hK_ge1 : 1 ≤ K_bdp)
    (hbdp : ∀ w x, x ∈ V → ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K_bdp * ‖fderiv ℝ (wordMap S w) x‖)
    (hD_dist : 1 ≤ D_dist) (hdist : ∀ w : Word ι, ∀ x ∈ X, ∀ y ∈ X,
      D_dist⁻¹ * derivSupNorm S V w * dist x y ≤ dist (wordMap S w x) (wordMap S w y) ∧
        dist (wordMap S w x) (wordMap S w y) ≤ D_dist * derivSupNorm S V w * dist x y)
    (hD_diam : 1 ≤ D_diam) (hdiam : ∀ w : Word ι,
      D_diam⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' X) ∧
        diam (wordMap S w '' X) ≤ D_diam * derivSupNorm S V w)
    {M_cov : ℕ} (hcov_L : ∀ (c : E) {r : ℝ≥0}, 0 < r →
      ∃ B : Finset E, B.card ≤ M_cov ∧
        closedBall c ((D_dist * (D_diam * K_bdp + 1)) * (r : ℝ)) ⊆ ⋃ y ∈ B, closedBall y r)
    {r : ℝ≥0} (hr0 : 0 < r) {u : Word ι} (hu_ge : (r : ℝ) ≤ derivSupNorm S V u) :
    (externalCoveringNumber r (wordMap S u ''
      ⋃ j ∈ {j : ι | derivSupNorm S V (u ++ [j]) < (r : ℝ)}, S j '' X) : ℝ≥0∞) ≤
      ↑((M_cov : ℝ≥0) * C_P) * ENNReal.ofReal (derivSupNorm S V u ^ (s : ℝ)) *
        ↑(r⁻¹ ^ (s : ℝ)) := by
  classical
  have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
  have hsn : 0 < derivSupNorm S V u := (NNReal.coe_pos.mpr hr0).trans_le hu_ge
  let p : ι → E := fun i ↦ ((isBranchPointSet_iff.mp hP).2 i).choose
  have hp_spec : ∀ i, p i ∈ P ∧ p i ∈ S i '' X :=
    fun i ↦ ((isBranchPointSet_iff.mp hP).2 i).choose_spec.1
  let δ_u : ℝ≥0 := Real.toNNReal ((r : ℝ) / derivSupNorm S V u)
  have hδu_pos : 0 < δ_u := Real.toNNReal_pos.mpr (div_pos (NNReal.coe_pos.mpr hr0) hsn)
  have hδu_le : δ_u ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    exact (div_le_one hsn).mpr hu_ge
  have hcov_P : coveringNumber δ_u P ≠ ⊤ := fun htop ↦ by
    have := hCP.2 hδu_pos hδu_le; rw [htop] at this
    exact (lt_of_le_of_lt this ENNReal.coe_lt_top).false
  obtain ⟨C_u, hCu_sub, hCu_fin, hCu_cov, hCu_card⟩ :=
    exists_set_encard_eq_coveringNumber hcov_P
  rw [isCover_iff_subset_iUnion_closedBall] at hCu_cov
  choose B_c hBc_card hBc_cov using fun c : E ↦ hcov_L (wordMap S u c) hr0
  have hCov : wordMap S u ''
      (⋃ j ∈ {j : ι | derivSupNorm S V (u ++ [j]) < (r : ℝ)}, S j '' X) ⊆
      ⋃ z ∈ (hCu_fin.toFinset.biUnion B_c : Finset E), closedBall z r := by
    rintro _ ⟨y, hyY, rfl⟩; rcases mem_iUnion₂.mp hyY with ⟨j, hj, hyS⟩
    rcases mem_iUnion₂.mp (hCu_cov (hp_spec j).1) with ⟨c, hc, hpc⟩
    have hsn_j : derivSupNorm S V [j] < K_bdp * ((r : ℝ) / derivSupNorm S V u) := by
      rw [mul_div_assoc', lt_div_iff₀ hsn]
      calc derivSupNorm S V [j] * derivSupNorm S V u
          = K_bdp * (K_bdp⁻¹ * derivSupNorm S V u * derivSupNorm S V [j]) := by
              field_simp [hK_pos.ne']
        _ ≤ K_bdp * derivSupNorm S V (u ++ [j]) :=
            mul_le_mul_of_nonneg_left (h.le_derivSupNorm_append hK_pos hbdp u [j]) hK_pos.le
        _ < K_bdp * r := mul_lt_mul_of_pos_left hj hK_pos
    have hdiam_j : diam (S j '' X) ≤ D_diam * K_bdp * ((r : ℝ) / derivSupNorm S V u) := by
      calc diam (S j '' X) = diam (wordMap S [j] '' X) := by rw [wordMap_singleton]
        _ ≤ D_diam * derivSupNorm S V [j] := (hdiam [j]).2
        _ ≤ D_diam * K_bdp * ((r : ℝ) / derivSupNorm S V u) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsn_j.le (zero_le_one.trans hD_diam)
    have hdist_yp : dist y (p j) ≤ D_diam * K_bdp * ((r : ℝ) / derivSupNorm S V u) :=
      (dist_le_diam_of_mem (by simpa [wordMap_singleton] using
        (h.isCompact_wordMap_image_X [j]).isBounded) hyS (hp_spec j).2).trans hdiam_j
    have hdist_pc : dist (p j) c ≤ (r : ℝ) / derivSupNorm S V u := by
      simpa [δ_u, Real.coe_toNNReal _ (div_nonneg r.coe_nonneg hsn.le)] using mem_closedBall.mp hpc
    have hdist_yc : dist y c ≤ (D_diam * K_bdp + 1) * ((r : ℝ) / derivSupNorm S V u) := by
      linarith [dist_triangle y (p j) c]
    have hdist_u : dist (wordMap S u y) (wordMap S u c) ≤
        (D_dist * (D_diam * K_bdp + 1)) * (r : ℝ) :=
      ((hdist u y ((h.mapsTo_X j).image_subset hyS) c (hP.subset_X h (hCu_sub hc))).2).trans <|
        (mul_le_mul_of_nonneg_left hdist_yc
          (mul_nonneg (zero_le_one.trans hD_dist) hsn.le)).trans_eq (by field_simp [hsn.ne'])
    rcases mem_iUnion₂.mp (hBc_cov c (mem_closedBall.mpr hdist_u)) with ⟨z, hzB, hwuz⟩
    exact mem_iUnion₂.mpr
      ⟨z, Finset.mem_biUnion.mpr ⟨c, hCu_fin.mem_toFinset.mpr hc, hzB⟩, hwuz⟩
  have hCov_le : (externalCoveringNumber r (wordMap S u ''
      ⋃ j ∈ {j : ι | derivSupNorm S V (u ++ [j]) < (r : ℝ)}, S j '' X) : ℝ≥0∞) ≤
      ↑(M_cov : ℝ≥0) * (coveringNumber δ_u P : ℝ≥0∞) :=
    (ENat.toENNReal_mono (isCover_biUnion_externalCoveringNumber_le hCu_fin.toFinset B_c
      (fun c _ ↦ hBc_card c) hCov)).trans_eq (by
        rw [ENat.toENNReal_mul, ENat.toENNReal_coe, ← hCu_card,
          hCu_fin.encard_eq_coe_toFinset_card]; simp)
  have hCP_s : (coveringNumber δ_u P : ℝ≥0∞) ≤ ↑(C_P * δ_u⁻¹ ^ (s : ℝ)) :=
    (hCP.2 hδu_pos hδu_le).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (NNReal.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hδu_pos).mpr hδu_le) hts) zero_le))
  have hδ_pow : ((δ_u⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (derivSupNorm S V u ^ (s : ℝ)) * ↑(r⁻¹ ^ (s : ℝ)) := by
    rw [ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hsn.le _)]
    congr 1; push_cast; rw [Real.coe_toNNReal _ (div_nonneg r.coe_nonneg hsn.le), inv_div,
      div_eq_mul_inv, Real.mul_rpow hsn.le (inv_nonneg.mpr r.coe_nonneg)]
  calc (externalCoveringNumber r _ : ℝ≥0∞)
      ≤ ↑(M_cov : ℝ≥0) * ↑(C_P * δ_u⁻¹ ^ (s : ℝ)) :=
        hCov_le.trans (mul_le_mul_of_nonneg_left hCP_s zero_le)
    _ = ↑((M_cov : ℝ≥0) * C_P) * ENNReal.ofReal (derivSupNorm S V u ^ (s : ℝ)) *
          ↑(r⁻¹ ^ (s : ℝ)) := by rw [ENNReal.coe_mul, ENNReal.coe_mul, hδ_pow]; ring

/-- **Upper Box Dimension Covering Bound**: if `P` is a branch point set with `upperBoxDim P < s`
and `∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ (s : ℝ)) < ⊤`, then
`upperBoxDim h.limitSet ≤ s`. -/
theorem IsConformalIFS.upperBoxDim_limitSet_le_of_tsum_derivSupNorm_lt_top [Nontrivial E]
    (h : IsConformalIFS S X V) {P : Set E} (hP : IsBranchPointSet S X P) {s : ℝ≥0}
    (hs_gt : upperBoxDim P < s)
    (hsum : ∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ (s : ℝ)) < ⊤) :
    upperBoxDim h.limitSet ≤ s := by
  classical
  obtain ⟨t, ht_lt, C_P, hCP⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hs_gt
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := h.bdp
  obtain ⟨D_dist, hD_dist, hdist⟩ := h.exists_dist_bounds
  obtain ⟨D_diam, hD_diam, hdiam⟩ := h.exists_diam_image_X_bounds
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  obtain ⟨M_cov, _, hcov_L⟩ := exists_finset_cover_closedBall_mul (E := E)
    (L := D_dist * (D_diam * K_bdp + 1)) (by positivity)
  let S_sum : ℝ≥0 :=
    Real.toNNReal (∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ (s : ℝ))).toReal
  have hS_sum_eq : (S_sum : ℝ≥0∞) =
      ∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ (s : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hsum.ne]
  let C_tot : ℝ≥0 := (M_cov : ℝ≥0) * C_P * S_sum * (2 : ℝ≥0) ^ (s : ℝ)
  refine upperBoxDim_le_of_hasBoxScaling (C := C_tot)
    ⟨h.isBounded_limitSet, fun ε hε0 hε1 ↦ ?_⟩
  let r : ℝ≥0 := ε / 2; have hr0 : 0 < r := half_pos hε0
  have hUr_fin : {u : Word ι | (r : ℝ) ≤ derivSupNorm S V u}.Finite :=
    h.finite_derivSupNorm_ge (NNReal.coe_pos.mpr hr0)
  let U_r : Finset (Word ι) := hUr_fin.toFinset
  let Y_u : Word ι → Set E :=
    fun u ↦ ⋃ j ∈ {j : ι | derivSupNorm S V (u ++ [j]) < (r : ℝ)}, S j '' X
  have hcov_lim : h.limitSet ⊆ ⋃ u ∈ U_r, wordMap S u '' Y_u u := by
    rintro _ ⟨ω, rfl⟩
    have hex : ∃ m : ℕ, derivSupNorm S V (seqRestrict ω m) < (r : ℝ) := by
      obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2).eventually
        (gt_mem_nhds (NNReal.coe_pos.mpr hr0))).exists
      exact ⟨m, (h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le)
        (seqRestrict ω m)).trans_lt (by simpa [length_seqRestrict] using hm)⟩
    let k : ℕ := Nat.find hex
    have hk0 : k ≠ 0 := fun h0 ↦ by
      have h1 : derivSupNorm S V ([] : Word ι) < (r : ℝ) := by
        simpa [k, h0] using Nat.find_spec hex
      rw [derivSupNorm_nil S h.nonempty_V] at h1
      exact not_le_of_gt h1 (NNReal.coe_le_coe.mpr ((NNReal.half_le_self ε).trans hε1))
    let m : ℕ := k - 1
    have hu_mem : seqRestrict ω m ∈ U_r := hUr_fin.mem_toFinset.mpr
      (not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one)))
    have hsucc_lt : derivSupNorm S V (seqRestrict ω m ++ [ω m]) < (r : ℝ) := by
      rw [← seqRestrict_succ_append, show m + 1 = k by omega]; exact Nat.find_spec hex
    refine mem_iUnion₂.mpr ⟨seqRestrict ω m, hu_mem,
      wordMap S [ω m] (h.codingMap (seqShift^[m + 1] ω)), mem_iUnion₂.mpr ⟨ω m, hsucc_lt,
        by rw [wordMap_singleton]; exact mem_image_of_mem _ (h.codingMap_mem_X _)⟩, ?_⟩
    rw [← Function.comp_apply (f := wordMap S (seqRestrict ω m)), ← wordMap_append,
      ← h.codingMap_seqAppendWord, ← seqRestrict_succ_append, show m + 1 = k by omega,
      seqAppendWord_seqRestrict_seqShift]
  have hcov_r : (externalCoveringNumber r h.limitSet : ℝ≥0∞) ≤
      ↑((M_cov : ℝ≥0) * C_P) *
        (∑' w : Word ι, ENNReal.ofReal (derivSupNorm S V w ^ (s : ℝ))) *
        ↑(r⁻¹ ^ (s : ℝ)) := by
    have h1 := ENat.toENNReal_mono ((externalCoveringNumber_mono_set hcov_lim).trans
      (externalCoveringNumber_biUnion_finset_le r U_r _))
    have hsum_fin :
        (∑ u ∈ U_r, (externalCoveringNumber r (wordMap S u '' Y_u u) : ℝ≥0∞)) ≤
        ↑((M_cov : ℝ≥0) * C_P) *
          (∑ u ∈ U_r, ENNReal.ofReal (derivSupNorm S V u ^ (s : ℝ))) *
          ↑(r⁻¹ ^ (s : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun u hu ↦
        (upperBoxDim_limitSet_cluster_le h hP (by exact_mod_cast ht_lt.le) hCP hK_ge1 hbdp
          hD_dist hdist hD_diam hdiam hcov_L hr0 (hUr_fin.mem_toFinset.mp hu)).trans_eq (by ring)
    have h2 : (∑ u ∈ U_r, (externalCoveringNumber r (wordMap S u '' Y_u u) : ℝ≥0∞)) =
        ((∑ u ∈ U_r, externalCoveringNumber r (wordMap S u '' Y_u u) : ℕ∞) : ℝ≥0∞) :=
      (map_sum ENat.toENNRealRingHom _ U_r).symm
    exact h1.trans (h2.symm ▸ hsum_fin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_le_tsum U_r) zero_le) zero_le))
  have hε_eq : 2 * r = ε := by dsimp [r]; ext; push_cast; ring
  have hr_inv : ((r⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) =
      ↑((2 : ℝ≥0) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ)) := by
    congr 1; dsimp [r]; rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow]
  calc (coveringNumber ε h.limitSet : ℝ≥0∞)
      ≤ (externalCoveringNumber r h.limitSet : ℝ≥0∞) := ENat.toENNReal_mono
          (hε_eq ▸ coveringNumber_two_mul_le_externalCoveringNumber r h.limitSet)
    _ ≤ ↑((M_cov : ℝ≥0) * C_P) * ↑S_sum * ↑((2 : ℝ≥0) ^ (s : ℝ) * ε⁻¹ ^ (s : ℝ)) := by
        rwa [← hS_sum_eq, hr_inv] at hcov_r
    _ = ↑(C_tot * ε⁻¹ ^ (s : ℝ)) := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]; congr 1; dsimp [C_tot]; ring

/-- **Pressure Upper Box Dimension Bound**: if `P` is a branch point set with `upperBoxDim P < s`
and `cifsPressure S V (s : ℝ) < 0`, then `upperBoxDim h.limitSet ≤ s`. -/
theorem IsConformalIFS.upperBoxDim_limitSet_le_of_cifsPressure_lt_zero [Nontrivial E]
    (h : IsConformalIFS S X V) {P : Set E} (hP : IsBranchPointSet S X P) {s : ℝ≥0}
    (hs_gt : upperBoxDim P < s) (hP_neg : cifsPressure S V (s : ℝ) < 0) :
    upperBoxDim h.limitSet ≤ s :=
  h.upperBoxDim_limitSet_le_of_tsum_derivSupNorm_lt_top hP hs_gt
    ((h.cifsPressure_lt_zero_iff_summable_word s).mp hP_neg)

end UpperBoxDimBound

/-! ### Section 2: Branch Point Lower Bound and Mauldin--Urbański / Banaji Formula -/

section UpperBoxDimFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma finite_words_of_diam_gt [Nontrivial E] (h : IsConformalIFS S X V) {r : ℝ}
    (hr : 0 < r) : {w : Word ι | r < diam (wordMap S w '' X)}.Finite := by
  obtain ⟨D, hD, hdiam⟩ := h.exists_diam_image_X_bounds
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  refine (h.finite_derivSupNorm_ge (div_pos hr hDpos)).subset fun w (hw : r < _) ↦ ?_
  rw [Set.mem_ofPred_eq, div_le_iff₀ hDpos]; linarith [(hdiam w).2]

private lemma branch_range_externalCoveringNumber_le [Nontrivial E] (h : IsConformalIFS S X V)
    {p q : ι → E} (hp : ∀ i, p i ∈ S i '' X) (hq : ∀ i, q i ∈ S i '' X) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {r : ℝ≥0}, 0 < r →
      externalCoveringNumber r (range p) ≤ (C : ℕ∞) * externalCoveringNumber r (range q) := by
  classical
  obtain ⟨A_cov, hA1, hcov2⟩ := exists_finset_cover_closedBall_mul (E := E) (L := 2) zero_le_two
  obtain ⟨M, hM1, hbo⟩ := h.exists_bounded_overlap
  refine ⟨A_cov + M, le_trans hA1 (Nat.le_add_right _ _), fun {r} hr ↦ ?_⟩
  by_cases htop : externalCoveringNumber r (range q) = ⊤
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr (by omega))]; exact le_top
  obtain ⟨C_T, hCT_fin, hCT_cov, hCT_card⟩ := exists_set_encard_eq_externalCoveringNumber htop
  rw [isCover_iff_subset_iUnion_closedBall] at hCT_cov
  have hdist : ∀ i, dist (p i) (q i) ≤ diam (wordMap S [i] '' X) := fun i ↦ by
    rw [wordMap_singleton]
    exact dist_le_diam_of_mem
      (by simpa [wordMap_singleton] using (h.isCompact_wordMap_image_X [i]).isBounded)
      (hp i) (hq i)
  let W₁ : Set ι := {i : ι | diam (wordMap S [i] '' X) ≤ (r : ℝ)}
  let W₂ : Set ι := {i : ι | (r : ℝ) < diam (wordMap S [i] '' X)}
  have hsub : range p ⊆ (p '' W₁) ∪ (p '' W₂) := by
    rintro _ ⟨i, rfl⟩
    rcases le_or_gt (diam (wordMap S [i] '' X)) (r : ℝ) with hle | hgt
    · exact Or.inl ⟨i, hle, rfl⟩
    · exact Or.inr ⟨i, hgt, rfl⟩
  choose B hB_card hB_cov using fun c : E ↦ hcov2 c hr
  have hcov₁ : p '' W₁ ⊆
      ⋃ z ∈ (hCT_fin.toFinset.biUnion B : Finset E), closedBall z r := by
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_iUnion₂.mp (hCT_cov (mem_range_self i)) with ⟨c, hc, hqc⟩
    have hi' : diam (wordMap S [i] '' X) ≤ (r : ℝ) := hi
    have hpc : p i ∈ closedBall c (2 * (r : ℝ)) := by
      rw [mem_closedBall] at hqc ⊢; linarith [dist_triangle (p i) (q i) c, hdist i, hi']
    rcases mem_iUnion₂.mp (hB_cov c hpc) with ⟨y, hyB, hpy⟩
    exact mem_iUnion₂.mpr
      ⟨y, Finset.mem_biUnion.mpr ⟨c, hCT_fin.mem_toFinset.mpr hc, hyB⟩, hpy⟩
  have h1 : externalCoveringNumber r (p '' W₁) ≤
      (A_cov : ℕ∞) * externalCoveringNumber r (range q) :=
    (isCover_biUnion_externalCoveringNumber_le hCT_fin.toFinset B (fun c _ ↦ hB_card c)
      hcov₁).trans_eq (by rw [← hCT_fin.encard_eq_coe_toFinset_card, hCT_card])
  let hW_fin := finite_words_of_diam_gt h (NNReal.coe_pos.mpr hr)
  let Wc : E → Finset (Word ι) := fun c ↦
    hW_fin.toFinset.filter fun w ↦ ∃ i : ι, w = [i] ∧ dist (q i) c ≤ (r : ℝ)
  have hWc_card : ∀ c, (Wc c).card ≤ M := fun c ↦
    hbo c (by positivity : (0 : ℝ) < 2 * r) (Wc c)
      (fun u hu v hv huv ↦ by
        rcases (Finset.mem_filter.mp hu).2 with ⟨i, rfl, _⟩
        rcases (Finset.mem_filter.mp hv).2 with ⟨j, rfl, _⟩
        constructor <;> rintro ⟨t, ht⟩ <;>
          (have ht0 : t = [] := List.length_eq_zero_iff.mp (by
             have hlen := congr_arg List.length ht
             simp only [List.length_append, List.length_singleton] at hlen
             omega)
           subst ht0)
        · exact huv (by simpa using ht)
        · exact huv (by simpa using ht.symm))
      fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hd, i, rfl, hqc⟩
        refine ⟨⟨q i, mem_ball.mpr (by linarith [NNReal.coe_pos.mpr hr]),
          by simpa [wordMap_singleton] using hq i⟩, ?_⟩
        rw [mul_div_cancel_left₀ _ two_ne_zero]; exact (hW_fin.mem_toFinset.mp hd).le
  let f' : Word ι → E := fun w ↦ match w with | [i] => p i | _ => 0
  have hcov₂ : p '' W₂ ⊆ ⋃ z ∈ (hCT_fin.toFinset.biUnion fun c ↦
      (Wc c).image f' : Finset E), closedBall z r := by
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_iUnion₂.mp (hCT_cov (mem_range_self i)) with ⟨c, hc, hqc⟩
    exact mem_iUnion₂.mpr ⟨p i, Finset.mem_biUnion.mpr ⟨c, hCT_fin.mem_toFinset.mpr hc,
      Finset.mem_image.mpr ⟨[i], Finset.mem_filter.mpr
        ⟨hW_fin.mem_toFinset.mpr hi, i, rfl, mem_closedBall.mp hqc⟩, rfl⟩⟩,
      mem_closedBall_self (NNReal.coe_nonneg r)⟩
  have h2 : externalCoveringNumber r (p '' W₂) ≤
      (M : ℕ∞) * externalCoveringNumber r (range q) :=
    (isCover_biUnion_externalCoveringNumber_le hCT_fin.toFinset (fun c ↦ (Wc c).image f')
      (fun c _ ↦ Finset.card_image_le.trans (hWc_card c)) hcov₂).trans_eq
      (by rw [← hCT_fin.encard_eq_coe_toFinset_card, hCT_card])
  calc externalCoveringNumber r (range p)
      ≤ externalCoveringNumber r ((p '' W₁) ∪ (p '' W₂)) :=
        externalCoveringNumber_mono_set hsub
    _ ≤ externalCoveringNumber r (p '' W₁) + externalCoveringNumber r (p '' W₂) :=
        externalCoveringNumber_union_le r _ _
    _ ≤ (A_cov : ℕ∞) * externalCoveringNumber r (range q) +
          (M : ℕ∞) * externalCoveringNumber r (range q) := add_le_add h1 h2
    _ = ((A_cov + M : ℕ) : ℕ∞) * externalCoveringNumber r (range q) := by push_cast; ring

/-- **Branch Point Lower Bound**: for any branch point set `P` of a CIFS,
`upperBoxDim P ≤ upperBoxDim h.limitSet`. -/
theorem IsConformalIFS.upperBoxDim_branchPointSet_le_limitSet [Nontrivial E]
    (h : IsConformalIFS S X V) {P : Set E} (hP : IsBranchPointSet S X P) :
    upperBoxDim P ≤ upperBoxDim h.limitSet := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty_interior_X; obtain ⟨p₀, hp₀⟩ := h.limitSet_nonempty
  let Q₁ : Set E := range fun i : ι ↦ S i x₀
  let Q₀ : Set E := range fun i : ι ↦ S i p₀
  have hPQ₁ : upperBoxDim P = upperBoxDim Q₁ :=
    h.upperBoxDim_eq_of_isCylinderPointSet hP (h.isBranchPointSet_range_of_mem_interior hx₀)
  have hQ₀_sub : Q₀ ⊆ h.limitSet := by
    rintro _ ⟨i, rfl⟩
    exact h.image_wordMap_limitSet_subset [i]
      (by rw [wordMap_singleton]; exact mem_image_of_mem _ hp₀)
  have hQ₁_le_Q₀ : upperBoxDim Q₁ ≤ upperBoxDim Q₀ := by
    obtain ⟨C, _, hcov⟩ := branch_range_externalCoveringNumber_le h
      (fun i ↦ mem_image_of_mem _ (interior_subset hx₀))
      (fun i ↦ mem_image_of_mem _ (h.limitSet_subset_X hp₀))
    rw [upperBoxDim_def]
    refine le_iInf₂ fun s ⟨C_Q, hCQ⟩ ↦ upperBoxDim_le_of_hasBoxScaling
      (C := (C : ℝ≥0) * (2 : ℝ≥0) ^ (s : ℝ) * C_Q)
      ⟨h.isCompact_X.isBounded.subset
          ((h.isBranchPointSet_range_of_mem_interior hx₀).subset_X h), fun ε hε0 hε1 ↦ ?_⟩
    have hε2_eq : 2 * (ε / 2) = ε := by ext; push_cast; ring
    have hcov_int : coveringNumber ε Q₁ ≤ (C : ℕ∞) * coveringNumber (ε / 2) Q₀ :=
      (hε2_eq ▸ coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) Q₁).trans
        ((hcov (half_pos hε0)).trans
          (by gcongr; exact externalCoveringNumber_le_coveringNumber _ _))
    have h1 := (ENat.toENNReal_mono hcov_int).trans (by
      simp only [ENat.toENNReal_mul, ENat.toENNReal_coe]
      exact mul_le_mul_of_nonneg_left (hCQ.2 (half_pos hε0) ((NNReal.half_le_self ε).trans hε1))
        zero_le)
    refine h1.trans_eq ?_; rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1
    rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow]; ring
  exact hPQ₁.trans_le (hQ₁_le_Q₀.trans (upperBoxDim_mono hQ₀_sub))

/-- **Mauldin--Urbański / Banaji Upper Box Dimension Formula (conditional on pressure bound for
`dimH`)**: if `P` is a branch point set and every `s : ℝ≥0` above `dimH h.limitSet` satisfies
`cifsPressure S V (s : ℝ) < 0`, then
`upperBoxDim h.limitSet = max (dimH h.limitSet) (upperBoxDim P)`. -/
theorem IsConformalIFS.upperBoxDim_limitSet_eq_max_of_forall_lt [Nontrivial E]
    (h : IsConformalIFS S X V) {P : Set E} (hP : IsBranchPointSet S X P)
    (hdimH : ∀ s : ℝ≥0, dimH h.limitSet < s → cifsPressure S V (s : ℝ) < 0) :
    upperBoxDim h.limitSet = max (dimH h.limitSet) (upperBoxDim P) := by
  refine le_antisymm ?_ (max_le
    ((dimH_le_lowerBoxDim h.limitSet).trans (lowerBoxDim_le_upperBoxDim h.limitSet))
    (h.upperBoxDim_branchPointSet_le_limitSet hP))
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · exact le_top
  · lift t to ℝ≥0 using ht_top; rw [max_lt_iff] at ht
    exact h.upperBoxDim_limitSet_le_of_cifsPressure_lt_zero hP ht.2 (hdimH t ht.1)

/-- **Mauldin--Urbański / Banaji Upper Box Dimension Formula**: for any conformal IFS on a
nontrivial finite-dimensional real inner product space and any branch point set `P`,
`upperBoxDim h.limitSet = max (dimH h.limitSet) (upperBoxDim P)`. -/
theorem IsConformalIFS.upperBoxDim_limitSet_eq_max_dimH_upperBoxDim [Nontrivial E]
    (h : IsConformalIFS S X V) {P : Set E} (hP : IsBranchPointSet S X P) :
    upperBoxDim h.limitSet = max (dimH h.limitSet) (upperBoxDim P) := by
  refine h.upperBoxDim_limitSet_eq_max_of_forall_lt hP fun s hs ↦ ?_
  have hlt_real : (dimH h.limitSet).toReal < (s : ℝ) :=
    (ENNReal.toReal_lt_toReal (Real.dimH_ne_top h.limitSet) ENNReal.coe_ne_top).mpr hs
  exact (h.cifsPressure_strictAnti_of_lt_top hlt_real
    (h.cifsPressure_dimH_le_zero.trans_lt (EReal.coe_lt_top 0))).trans_le
    h.cifsPressure_dimH_le_zero

end UpperBoxDimFormula

/-! ### Section 3: Non-Vacuity Witnesses -/

section NonVacuity

/-- Upper bound witness on the middle-thirds Cantor CIFS:
`upperBoxDim isConformalIFS_cantor.limitSet ≤ ENNReal.ofReal (Real.log 2 / Real.log 3)`. -/
theorem upperBoxDim_cantor_limitSet_le :
    upperBoxDim isConformalIFS_cantor.limitSet ≤ ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_pos : 0 < Real.log 2 / Real.log 3 := div_pos (Real.log_pos (by norm_num)) hlog3
  have hP0 : upperBoxDim ({1 / 6, 5 / 6} : Set ℝ) = 0 :=
    (Set.toFinite ({1 / 6, 5 / 6} : Set ℝ)).upperBoxDim_eq_zero
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · exact le_top
  · lift t to ℝ≥0 using ht_top
    have ht_gt : Real.log 2 / Real.log 3 < (t : ℝ) := by
      rwa [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hratio_pos.le] at ht
    have ht_pos : (0 : ℝ≥0∞) < (t : ℝ≥0∞) := by exact_mod_cast hratio_pos.trans ht_gt
    have hP_neg : cifsPressure (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
        (Ioo (-1 / 2 : ℝ) (3 / 2)) (t : ℝ) < 0 := by
      rw [cifsPressure_cantor, ← EReal.coe_zero, EReal.coe_lt_coe_iff, sub_lt_zero]
      exact (div_lt_iff₀ hlog3).mp ht_gt
    exact isConformalIFS_cantor.upperBoxDim_limitSet_le_of_cifsPressure_lt_zero
      isBranchPointSet_cantor (hP0.symm ▸ ht_pos) hP_neg

private lemma cantor_wordMap_dist_ge :
    ∀ (n : ℕ) (u v : Word Bool), u.length = n → v.length = n → u ≠ v →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, (3⁻¹ : ℝ) ^ n ≤
        dist (wordMap (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3) u x)
          (wordMap (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3) v y) := by
  let S : Bool → ℝ → ℝ := fun b x ↦ if b then x / 3 + 2 / 3 else x / 3
  intro n; induction n with
  | zero =>
      intro u v hu hv huv
      exact absurd ((List.length_eq_zero_iff.mp hu).trans (List.length_eq_zero_iff.mp hv).symm) huv
  | succ n ih =>
      rintro (_ | ⟨b₁, u'⟩) (_ | ⟨b₂, v'⟩) hu hv huv x hx y hy
      · simp at hu
      · simp at hu
      · simp at hv
      simp only [List.length_cons, Nat.succ.injEq] at hu hv
      change (3⁻¹ : ℝ) ^ (n + 1) ≤ dist (S b₁ (wordMap S u' x)) (S b₂ (wordMap S v' y))
      have huX := isConformalIFS_cantor.wordMap_mapsTo_X u' hx
      have hvX := isConformalIFS_cantor.wordMap_mapsTo_X v' hy
      by_cases hb : b₁ = b₂
      · subst hb
        have hscale : dist (S b₁ (wordMap S u' x)) (S b₁ (wordMap S v' y)) =
            3⁻¹ * dist (wordMap S u' x) (wordMap S v' y) := by
          cases b₁ <;> simp only [S, Bool.false_eq_true, ↓reduceIte, Real.dist_eq]
          · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_inv_mul]
          · rw [show wordMap S u' x / 3 + 2 / 3 - (wordMap S v' y / 3 + 2 / 3) =
                (wordMap S u' x - wordMap S v' y) / 3 by ring,
              abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_inv_mul]
        rw [hscale, pow_succ']
        exact mul_le_mul_of_nonneg_left
          (ih u' v' hu hv (fun h ↦ huv (by rw [h])) x hx y hy) (by positivity)
      · have hpow_le : (3⁻¹ : ℝ) ^ (n + 1) ≤ 1 / 3 := by
          rw [pow_succ', one_div]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by norm_num))
        refine hpow_le.trans ?_
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · simp only [S, Bool.false_eq_true, ↓reduceIte, Real.dist_eq]
          rw [abs_of_nonpos (by linarith [huX.2, hvX.1])]; linarith [huX.2, hvX.1]
        · simp only [S, Bool.false_eq_true, ↓reduceIte, Real.dist_eq]
          rw [abs_of_nonneg (by linarith [huX.1, hvX.2])]; linarith [huX.1, hvX.2]
        · exact absurd rfl hb

/-- Exact non-vacuity witness on the middle-thirds Cantor CIFS:
`upperBoxDim isConformalIFS_cantor.limitSet = ENNReal.ofReal (Real.log 2 / Real.log 3)`. -/
theorem upperBoxDim_cantor_limitSet_eq :
    upperBoxDim isConformalIFS_cantor.limitSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  refine le_antisymm upperBoxDim_cantor_limitSet_le ?_
  let S : Bool → ℝ → ℝ := fun b x ↦ if b then x / 3 + 2 / 3 else x / 3
  obtain ⟨p₀, hp₀⟩ := isConformalIFS_cantor.limitSet_nonempty
  have hp₀X : p₀ ∈ Icc (0 : ℝ) 1 := isConformalIFS_cantor.limitSet_subset_X hp₀
  rw [upperBoxDim_def]; refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
  by_contra hlt; push Not at hlt
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h3s_lt : (3 : ℝ) ^ (s : ℝ) < 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr (by linarith [(lt_div_iff₀ hlog3).mp hlt])
  have h3s_pos : 0 < (3 : ℝ) ^ (s : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C : ℝ) * (3 : ℝ) ^ (s : ℝ))
    ((one_lt_div h3s_pos).mpr h3s_lt)
  let ε : ℝ≥0 := (3⁻¹ : ℝ≥0) ^ (n + 1)
  have hε0 : 0 < ε := pow_pos (by norm_num) _
  have hε1 : ε ≤ 1 := pow_le_one₀ zero_le (by rw [← NNReal.coe_le_coe]; norm_num)
  have hcard : ((2 ^ n : ℕ) : ℕ∞) ≤ coveringNumber ε isConformalIFS_cantor.limitSet := by
    refine (le_iInf₂ fun D hD ↦ ?_).trans (externalCoveringNumber_le_coveringNumber ε _)
    rw [isCover_iff_subset_iUnion_closedBall] at hD
    have hf_mem : ∀ v : Fin n → Bool,
        wordMap S (List.ofFn v) p₀ ∈ isConformalIFS_cantor.limitSet := fun v ↦
      isConformalIFS_cantor.image_wordMap_limitSet_subset (List.ofFn v) (mem_image_of_mem _ hp₀)
    choose g hgD hgd using fun v : Fin n → Bool ↦ mem_iUnion₂.mp (hD (hf_mem v))
    have hginj : Function.Injective g := fun u v huv ↦ by
      by_contra hne
      have hdist := cantor_wordMap_dist_ge n (List.ofFn u) (List.ofFn v) List.length_ofFn
        List.length_ofFn (fun heq ↦ hne (List.ofFn_injective heq)) p₀ hp₀X p₀ hp₀X
      have h1 : dist (wordMap S (List.ofFn u) p₀) (g u) ≤ (3⁻¹ : ℝ) ^ (n + 1) := by
        simpa [ε] using mem_closedBall.mp (hgd u)
      have h2 : dist (g u) (wordMap S (List.ofFn v) p₀) ≤ (3⁻¹ : ℝ) ^ (n + 1) := by
        rw [huv, dist_comm]; simpa [ε] using mem_closedBall.mp (hgd v)
      have htri := (dist_triangle (wordMap S (List.ofFn u) p₀) (g u)
        (wordMap S (List.ofFn v) p₀)).trans (add_le_add h1 h2)
      have hpow : (0 : ℝ) < (3⁻¹ : ℝ) ^ n := pow_pos (by norm_num) n
      rw [pow_succ'] at htri; linarith
    have hle : (univ : Set (Fin n → Bool)).encard ≤ D.encard :=
      (hginj.encard_image univ).symm.trans_le
        (Set.encard_le_encard (Set.image_subset_iff.mpr fun v _ ↦ hgD v))
    simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card] using hle
  have hbound : ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
    (ENat.toENNReal_coe _ ▸ ENat.toENNReal_mono hcard).trans (hC.2 hε0 hε1)
  have hreal : (2 : ℝ) ^ n ≤ (C : ℝ) * ((ε : ℝ)⁻¹ ^ (s : ℝ)) := by
    have hnn : ((2 ^ n : ℕ) : ℝ≥0) ≤ C * ε⁻¹ ^ (s : ℝ) := by exact_mod_cast hbound
    simpa [NNReal.coe_rpow] using NNReal.coe_le_coe.mpr hnn
  have hε_inv : (ε : ℝ)⁻¹ ^ (s : ℝ) = (3 : ℝ) ^ (s : ℝ) * ((3 : ℝ) ^ (s : ℝ)) ^ n := by
    simp only [ε, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, inv_pow, inv_inv]
    rw [pow_succ, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) n,
      ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ), Real.rpow_mul (by norm_num),
      Real.rpow_natCast, mul_comm]
  have hdiv : ((2 : ℝ) / (3 : ℝ) ^ (s : ℝ)) ^ n ≤ (C : ℝ) * (3 : ℝ) ^ (s : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos h3s_pos n)]
    exact hreal.trans_eq (by rw [hε_inv, ← mul_assoc])
  linarith

end NonVacuity

end Dynamics
